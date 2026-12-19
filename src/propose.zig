//! Read-only `tlz check --propose-law "law ..."` hypothetical verifier
//! (RFC-0002 Section 3 & 4).
//!
//! 100% READ-ONLY on disk: NEVER writes or modifies `LAWS.tlz` or `.tlz.lock`.
//! Inserts the candidate law in memory, runs typecheck + lowering + BFS check +
//! witness check + optional mutation comparison, and emits a verified unified
//! `git diff` ready for human review, `git apply`, and `tlz lock LAWS.tlz`.

const std = @import("std");
const ast = @import("ast.zig");
const check = @import("check.zig");
const audit = @import("audit.zig");
const prep = @import("prep.zig");
const format = @import("format.zig");
const rt = @import("rt.zig");
const P = @import("tlz_parse.zig");
const T = @import("tlz_type.zig");
const L = @import("tlz_lower.zig");

pub const Opts = struct {
    profile: ?[]const u8 = null,
    search_paths: []const []const u8 = &.{},
    max_states: ?u64 = 500_000,
    timeout_s: f64 = 30.0,
    max_mem_bytes: ?u64 = null,
    check_mutants: bool = true,
    max_mutants: usize = 32,
    mutant_max_states: u64 = 100_000,
    mutant_timeout_s: f64 = 5.0,
    workers: usize = 1,
    interp_only: bool = true,
    no_deadlock: bool = false,
};

pub const MutantInfo = struct {
    id: u32,
    action: []const u8,
    line: u32,
    desc: []const u8,
    killed_by: []const u8,
};

pub const Report = struct {
    target_path: []const u8,
    law_name: []const u8,
    holds_on_model: bool,
    outcome: []const u8,
    failing_law: ?[]const u8 = null,
    witnesses_total: usize = 0,
    witnesses_reachable: usize = 0,
    witnesses_preserved: bool = true,
    broken_witnesses: []const []const u8 = &.{},
    baseline_survived: usize = 0,
    proposed_survived: usize = 0,
    newly_killed_mutants: []const MutantInfo = &.{},
    diff: []const u8,
    elapsed_s: f64 = 0,
    lock_hint: []const u8 = "",
    error_msg: ?[]const u8 = null,
};

pub const Error = error{
    ProposalFailed,
    OutOfMemory,
};

fn countLeadingSpaces(line: []const u8) usize {
    var i: usize = 0;
    while (i < line.len and line[i] == ' ') i += 1;
    return i;
}

fn isBlank(line: []const u8) bool {
    for (line) |ch| {
        if (ch != ' ' and ch != '\t' and ch != '\r') return false;
    }
    return true;
}

/// Inserts `law_text` into a `.tlz` source buffer in memory without modifying disk.
/// Places it right after the last existing `law` block (or before `witness`,
/// `min_check`, `terminal`, `constraint`, `view`, `check`, or EOF).
pub fn insertLawSource(a: std.mem.Allocator, src: []const u8, law_text: []const u8) ![]const u8 {
    const trimmed_law = std.mem.trim(u8, law_text, " \t\r\n");
    if (trimmed_law.len == 0) return error.ProposalFailed;

    var lines: std.ArrayList([]const u8) = .empty;
    var it = std.mem.splitScalar(u8, src, '\n');
    while (it.next()) |raw| {
        const line = if (raw.len > 0 and raw[raw.len - 1] == '\r') raw[0 .. raw.len - 1] else raw;
        try lines.append(a, line);
    }
    // Drop trailing empty split element if src ended with '\n'
    const had_trailing_nl = src.len > 0 and src[src.len - 1] == '\n';
    if (had_trailing_nl and lines.items.len > 0 and lines.items[lines.items.len - 1].len == 0) {
        _ = lines.pop();
    }

    // Detect body indentation level from existing top-level sections inside laws:/spec:
    var indent: usize = 2;
    var last_law_start: ?usize = null;
    var first_post_law: ?usize = null;
    for (lines.items, 0..) |ln, idx| {
        const tr = std.mem.trimStart(u8, ln, " ");
        if (tr.len == 0 or tr[0] == '#') continue;
        const ind = countLeadingSpaces(ln);
        if (ind > 0) {
            if (std.mem.startsWith(u8, tr, "law ")) {
                indent = ind;
                last_law_start = idx;
            } else if (last_law_start == null and
                (std.mem.startsWith(u8, tr, "witness ") or
                    std.mem.startsWith(u8, tr, "observable:") or
                    std.mem.startsWith(u8, tr, "state:") or
                    std.mem.startsWith(u8, tr, "const ")))
            {
                indent = ind;
            }
            if (first_post_law == null and ind == indent and
                (std.mem.startsWith(u8, tr, "witness ") or
                    std.mem.startsWith(u8, tr, "min_check:") or
                    std.mem.startsWith(u8, tr, "terminal:") or
                    std.mem.startsWith(u8, tr, "constraint:") or
                    std.mem.startsWith(u8, tr, "view:") or
                    std.mem.startsWith(u8, tr, "check ")))
            {
                first_post_law = idx;
            }
        }
    }

    var insert_at: usize = lines.items.len;
    if (last_law_start) |ls| {
        // Walk past the last law's indented body lines
        var j = ls + 1;
        while (j < lines.items.len) : (j += 1) {
            const ln = lines.items[j];
            if (isBlank(ln)) continue;
            const tr = std.mem.trimStart(u8, ln, " ");
            if (tr[0] == '#' and countLeadingSpaces(ln) > indent) continue;
            if (countLeadingSpaces(ln) <= indent) break;
        }
        // Step back over blank lines so we insert cleanly right after the last law
        while (j > ls + 1 and isBlank(lines.items[j - 1])) j -= 1;
        insert_at = j;
    } else if (first_post_law) |fp| {
        var j = fp;
        while (j > 0 and isBlank(lines.items[j - 1])) j -= 1;
        insert_at = j;
    } else {
        while (insert_at > 0 and isBlank(lines.items[insert_at - 1])) insert_at -= 1;
    }

    // Re-indent the candidate law lines preserving relative indentation
    var law_lines: std.ArrayList([]const u8) = .empty;
    var lit = std.mem.splitScalar(u8, trimmed_law, '\n');
    while (lit.next()) |raw| {
        const line = if (raw.len > 0 and raw[raw.len - 1] == '\r') raw[0 .. raw.len - 1] else raw;
        try law_lines.append(a, line);
    }

    var out: std.ArrayList(u8) = .empty;
    for (lines.items[0..insert_at]) |ln| {
        try out.appendSlice(a, ln);
        try out.append(a, '\n');
    }
    if (insert_at > 0 and !isBlank(lines.items[insert_at - 1])) {
        try out.append(a, '\n');
    }
    for (law_lines.items) |ln| {
        if (!isBlank(ln)) {
            for (0..indent) |_| try out.append(a, ' ');
            try out.appendSlice(a, ln);
        }
        try out.append(a, '\n');
    }
    if (insert_at < lines.items.len and !isBlank(lines.items[insert_at])) {
        try out.append(a, '\n');
    }
    for (lines.items[insert_at..]) |ln| {
        try out.appendSlice(a, ln);
        try out.append(a, '\n');
    }
    return out.items;
}

fn splitLines(a: std.mem.Allocator, src: []const u8) ![]const []const u8 {
    var out: std.ArrayList([]const u8) = .empty;
    if (src.len == 0) return out.items;
    var it = std.mem.splitScalar(u8, src, '\n');
    while (it.next()) |ln| try out.append(a, ln);
    if (src[src.len - 1] == '\n' and out.items.len > 0 and out.items[out.items.len - 1].len == 0) {
        _ = out.pop();
    }
    return out.items;
}

/// Generates a standard unified `git diff` between `old_src` and `new_src`
/// (with 3 lines of context) suitable for `git apply`.
pub fn unifiedDiff(a: std.mem.Allocator, path: []const u8, old_src: []const u8, new_src: []const u8) ![]const u8 {
    const old_lines = try splitLines(a, old_src);
    const new_lines = try splitLines(a, new_src);

    var prefix: usize = 0;
    while (prefix < old_lines.len and prefix < new_lines.len and
        std.mem.eql(u8, old_lines[prefix], new_lines[prefix]))
    {
        prefix += 1;
    }

    if (prefix == old_lines.len and prefix == new_lines.len) {
        return "";
    }

    var suffix: usize = 0;
    while (suffix < old_lines.len - prefix and suffix < new_lines.len - prefix and
        std.mem.eql(u8, old_lines[old_lines.len - 1 - suffix], new_lines[new_lines.len - 1 - suffix]))
    {
        suffix += 1;
    }

    const ctx: usize = 3;
    const old_change_end = old_lines.len - suffix;
    const new_change_end = new_lines.len - suffix;

    const hunk_old_start = prefix - @min(prefix, ctx);
    const hunk_new_start = prefix - @min(prefix, ctx);
    const hunk_old_end = @min(old_lines.len, old_change_end + ctx);
    const hunk_new_end = @min(new_lines.len, new_change_end + ctx);

    const old_count = hunk_old_end - hunk_old_start;
    const new_count = hunk_new_end - hunk_new_start;

    var out: std.ArrayList(u8) = .empty;
    try out.print(a, "--- a/{s}\n+++ b/{s}\n", .{ path, path });
    try out.print(a, "@@ -{d},{d} +{d},{d} @@\n", .{
        if (old_count == 0) hunk_old_start else hunk_old_start + 1,
        old_count,
        if (new_count == 0) hunk_new_start else hunk_new_start + 1,
        new_count,
    });

    for (old_lines[hunk_old_start..prefix]) |ln| try out.print(a, " {s}\n", .{ln});
    for (old_lines[prefix..old_change_end]) |ln| try out.print(a, "-{s}\n", .{ln});
    for (new_lines[prefix..new_change_end]) |ln| try out.print(a, "+{s}\n", .{ln});
    for (old_lines[old_change_end..hunk_old_end]) |ln| try out.print(a, " {s}\n", .{ln});
    return out.items;
}

fn validateSingleNewLaw(old_f: *const P.File, new_f: *const P.File) ?[]const u8 {
    if (new_f.laws.len != old_f.laws.len + 1) {
        return "proposed snippet must add exactly one `law` declaration";
    }
    if (new_f.consts.len != old_f.consts.len or
        new_f.symmetrics.len != old_f.symmetrics.len or
        new_f.types.len != old_f.types.len or
        new_f.observables.len != old_f.observables.len or
        new_f.internals.len != old_f.internals.len or
        new_f.states.len != old_f.states.len or
        new_f.pures.len != old_f.pures.len or
        new_f.steps.len != old_f.steps.len or
        new_f.actions.len != old_f.actions.len or
        new_f.fairs.len != old_f.fairs.len or
        new_f.witnesses.len != old_f.witnesses.len or
        new_f.min_checks.len != old_f.min_checks.len or
        new_f.terminals.len != old_f.terminals.len or
        new_f.constraints.len != old_f.constraints.len or
        new_f.views.len != old_f.views.len or
        new_f.checks.len != old_f.checks.len)
    {
        return "proposed snippet may only add a `law` declaration (no const/witness/constraint/terminal/action changes)";
    }
    for (new_f.laws) |nl| {
        var found = false;
        for (old_f.laws) |ol| {
            if (std.mem.eql(u8, ol.name, nl.name)) {
                if (found) return "duplicate law name in proposed snippet";
                found = true;
            }
        }
    }
    return null;
}

fn findAddedLawName(old_f: *const P.File, new_f: *const P.File) []const u8 {
    for (new_f.laws) |nl| {
        var existed = false;
        for (old_f.laws) |ol| if (std.mem.eql(u8, ol.name, nl.name)) {
            existed = true;
            break;
        };
        if (!existed) return nl.name;
    }
    return "";
}

fn prepareChecked(
    a: std.mem.Allocator,
    io: std.Io,
    cs: *const T.CheckedSpec,
    spath: []const u8,
    profile: ?[]const u8,
    no_deadlock: bool,
) !union(enum) { ok: *prep.Prep, err: []const u8 } {
    var ldiag = L.Diag{};
    const lowered = L.lower(a, cs, profile, &ldiag) catch |e| switch (e) {
        error.LowerFailed => return .{ .err = try std.fmt.allocPrint(a, "{s}:{d}:{d}: {s}", .{ ldiag.file, ldiag.line, ldiag.col, ldiag.msg }) },
        else => return e,
    };
    const pr = try a.create(prep.Prep);
    pr.* = .{
        .p = undefined,
        .cfg = undefined,
        .spath = spath,
        .cpath = spath,
        .invs = &.{},
        .prop_nodes = &.{},
        .live = .{},
        .check_deadlock = !no_deadlock,
    };
    var err_buf: std.Io.Writer.Allocating = .init(a);
    const rep = format.Rep{ .a = a, .io = io, .json = false, .quiet = true, .err_w = &err_buf.writer };
    const rc = try prep.prepareBuffers(a, io, .{
        .workers = 1,
        .profile = profile,
        .skip_lock = true,
        .no_deadlock = no_deadlock,
    }, rep, spath, spath, lowered.tla_src, lowered.cfg_src, pr);
    if (rc != 0) {
        return .{ .err = if (err_buf.written().len > 0) err_buf.written() else "failed to prepare lowered spec" };
    }
    pr.surface = lowered.surface;
    pr.tlz_checked = @constCast(cs);
    pr.lowered_tla = lowered.tla_src;
    pr.lowered_cfg = lowered.cfg_src;
    const tv = try a.alloc(bool, pr.p.var_names.len);
    for (pr.p.var_names, 0..) |vn, vi| tv[vi] = lowered.surface.isTableVar(vn);
    pr.p.table_vars = tv;
    return .{ .ok = pr };
}

fn findMatchingMutant(muts: []const audit.MutantResult, target: audit.MutantResult, hint_idx: usize) ?audit.MutantResult {
    if (hint_idx < muts.len and
        std.mem.eql(u8, muts[hint_idx].spec.action, target.spec.action) and
        std.mem.eql(u8, muts[hint_idx].spec.desc, target.spec.desc))
    {
        return muts[hint_idx];
    }
    for (muts) |pm| {
        if (std.mem.eql(u8, pm.spec.action, target.spec.action) and
            std.mem.eql(u8, pm.spec.desc, target.spec.desc) and
            pm.spec.line == target.spec.line)
        {
            return pm;
        }
    }
    return null;
}

/// Verifies a proposed `law <name>: <expr>` against `spec_path` completely
/// read-only on disk and returns a verified unified `git diff` for `LAWS.tlz`
/// (or the standalone `.tlz` spec if no `follows` module is used).
pub fn verifyProposal(
    a: std.mem.Allocator,
    io: std.Io,
    environ_map: ?*const std.process.Environ.Map,
    spec_path: []const u8,
    law_text: []const u8,
    opts: Opts,
) !Report {
    const t0 = std.Io.Timestamp.now(io, .awake);
    const trimmed = std.mem.trim(u8, law_text, " \t\r\n");
    if (!std.mem.startsWith(u8, trimmed, "law ")) {
        return .{
            .target_path = spec_path,
            .law_name = "",
            .holds_on_model = false,
            .outcome = "setup-error",
            .diff = "",
            .error_msg = "proposed text must start with `law <name>: <expr>`",
        };
    }

    const spec_src = std.Io.Dir.cwd().readFileAlloc(io, spec_path, a, .limited(1 << 24)) catch {
        return .{
            .target_path = spec_path,
            .law_name = "",
            .holds_on_model = false,
            .outcome = "setup-error",
            .diff = "",
            .error_msg = try std.fmt.allocPrint(a, "cannot read spec file '{s}'", .{spec_path}),
        };
    };

    var pdiag = P.Diag{};
    const old_sf = try a.create(P.File);
    old_sf.* = P.parse(a, spec_src, &pdiag) catch |e| switch (e) {
        error.ParseFailed => return .{
            .target_path = spec_path,
            .law_name = "",
            .holds_on_model = false,
            .outcome = "setup-error",
            .diff = "",
            .error_msg = try std.fmt.allocPrint(a, "{s}:{d}:{d}: {s}", .{ spec_path, pdiag.line, pdiag.col, pdiag.msg }),
        },
        else => return e,
    };

    var target_path: []const u8 = spec_path;
    var old_target_src: []const u8 = spec_src;
    var old_lf: ?*P.File = null;
    if (old_sf.follows) |fl| {
        const found = (try prep.resolveTlzLawsFile(a, io, spec_path, fl, old_sf.imports, opts.search_paths)) orelse {
            return .{
                .target_path = spec_path,
                .law_name = "",
                .holds_on_model = false,
                .outcome = "setup-error",
                .diff = "",
                .error_msg = try std.fmt.allocPrint(a, "cannot find followed laws module '{s}'", .{fl}),
            };
        };
        target_path = found.path;
        old_target_src = found.src;
        var ldiag = P.Diag{};
        const lf = try a.create(P.File);
        lf.* = P.parse(a, found.src, &ldiag) catch |e| switch (e) {
            error.ParseFailed => return .{
                .target_path = target_path,
                .law_name = "",
                .holds_on_model = false,
                .outcome = "setup-error",
                .diff = "",
                .error_msg = try std.fmt.allocPrint(a, "{s}:{d}:{d}: {s}", .{ target_path, ldiag.line, ldiag.col, ldiag.msg }),
            },
            else => return e,
        };
        old_lf = lf;
    }

    const old_target_file: *const P.File = if (old_lf) |lf| lf else old_sf;
    const new_target_src = insertLawSource(a, old_target_src, trimmed) catch |e| switch (e) {
        error.ProposalFailed => return .{
            .target_path = target_path,
            .law_name = "",
            .holds_on_model = false,
            .outcome = "setup-error",
            .diff = "",
            .error_msg = "empty proposed law",
        },
        else => return e,
    };

    var npdiag = P.Diag{};
    const new_target_file = try a.create(P.File);
    new_target_file.* = P.parse(a, new_target_src, &npdiag) catch |e| switch (e) {
        error.ParseFailed => return .{
            .target_path = target_path,
            .law_name = "",
            .holds_on_model = false,
            .outcome = "setup-error",
            .diff = "",
            .error_msg = try std.fmt.allocPrint(a, "proposed law parse error ({s}:{d}:{d}): {s}", .{ target_path, npdiag.line, npdiag.col, npdiag.msg }),
        },
        else => return e,
    };

    if (validateSingleNewLaw(old_target_file, new_target_file)) |err_msg| {
        return .{
            .target_path = target_path,
            .law_name = "",
            .holds_on_model = false,
            .outcome = "setup-error",
            .diff = "",
            .error_msg = err_msg,
        };
    }

    const law_name = findAddedLawName(old_target_file, new_target_file);
    const diff_text = try unifiedDiff(a, target_path, old_target_src, new_target_src);

    // Type-check baseline and proposed specs in memory
    var btdiag = T.Diag{};
    const base_cs = try a.create(T.CheckedSpec);
    base_cs.* = T.check(a, old_sf, spec_path, old_lf, if (old_lf != null) target_path else null, &btdiag) catch |e| switch (e) {
        error.TypeFailed => return .{
            .target_path = target_path,
            .law_name = law_name,
            .holds_on_model = false,
            .outcome = "setup-error",
            .diff = diff_text,
            .error_msg = try std.fmt.allocPrint(a, "baseline type error: {s}:{d}:{d}: {s}", .{ btdiag.file, btdiag.line, btdiag.col, btdiag.msg }),
        },
        else => return e,
    };

    var ptdiag = T.Diag{};
    const prop_cs = try a.create(T.CheckedSpec);
    const prop_sf: *const P.File = if (old_lf != null) old_sf else new_target_file;
    const prop_lf: ?*const P.File = if (old_lf != null) new_target_file else null;
    prop_cs.* = T.check(a, prop_sf, spec_path, prop_lf, if (old_lf != null) target_path else null, &ptdiag) catch |e| switch (e) {
        error.TypeFailed => return .{
            .target_path = target_path,
            .law_name = law_name,
            .holds_on_model = false,
            .outcome = "setup-error",
            .diff = diff_text,
            .error_msg = try std.fmt.allocPrint(a, "proposed law type error: {s}:{d}:{d}: {s}", .{ ptdiag.file, ptdiag.line, ptdiag.col, ptdiag.msg }),
        },
        else => return e,
    };

    const base_prep_res = try prepareChecked(a, io, base_cs, spec_path, opts.profile, opts.no_deadlock);
    const base_pr = switch (base_prep_res) {
        .ok => |pr| pr,
        .err => |msg| return .{
            .target_path = target_path,
            .law_name = law_name,
            .holds_on_model = false,
            .outcome = "setup-error",
            .diff = diff_text,
            .error_msg = msg,
        },
    };
    defer base_pr.deinit();

    const prop_prep_res = try prepareChecked(a, io, prop_cs, spec_path, opts.profile, opts.no_deadlock);
    const prop_pr = switch (prop_prep_res) {
        .ok => |pr| pr,
        .err => |msg| return .{
            .target_path = target_path,
            .law_name = law_name,
            .holds_on_model = false,
            .outcome = "setup-error",
            .diff = diff_text,
            .error_msg = msg,
        },
    };
    defer prop_pr.deinit();

    const deadline_ns: ?i96 = if (opts.timeout_s > 0)
        std.Io.Timestamp.now(io, .awake).nanoseconds + @as(i96, @intFromFloat(opts.timeout_s * 1e9))
    else
        null;

    // 1. Verify proposed model satisfies all laws (including the new law)
    const prop_res = try check.run(&prop_pr.p, .{
        .threads = @max(opts.workers, 1),
        .check_deadlock = prop_pr.check_deadlock,
        .io = io,
        .live = if (prop_pr.prop_nodes.len > 0) &prop_pr.live else null,
        .max_states = opts.max_states,
        .deadline_ns = deadline_ns,
        .max_mem_bytes = opts.max_mem_bytes,
    });
    const holds = prop_res.outcome == .ok;
    const outcome_str: []const u8 = switch (prop_res.outcome) {
        .ok => "ok",
        .invariant => "invariant",
        .property => "liveness",
        .deadlock => "deadlock",
        .bound, .budget => "incomplete",
        .eval_error => "error",
    };

    // 2. Compare witness reachability (baseline vs proposed)
    const base_wits = try audit.checkWitnesses(a, io, base_pr, if (base_pr.surface) |*s| s else null, opts.max_states, deadline_ns, opts.max_mem_bytes);
    const prop_wits = try audit.checkWitnesses(a, io, prop_pr, if (prop_pr.surface) |*s| s else null, opts.max_states, deadline_ns, opts.max_mem_bytes);
    var broken_wits: std.ArrayList([]const u8) = .empty;
    var reached_count: usize = 0;
    for (prop_wits, 0..) |pw, i| {
        if (pw.status == .reachable) {
            reached_count += 1;
        } else if (i < base_wits.len and base_wits[i].status == .reachable) {
            try broken_wits.append(a, pw.name);
        }
    }
    const witnesses_preserved = broken_wits.items.len == 0;

    // 3. Compare mutation scores to identify newly killed mutants
    var base_survived: usize = 0;
    var prop_survived: usize = 0;
    var newly_killed: std.ArrayList(MutantInfo) = .empty;
    if (opts.check_mutants) {
        var empty_env = std.process.Environ.Map.init(a);
        const env_ptr = environ_map orelse &empty_env;
        const mut_opts = audit.AuditOpts{
            .mutate = true,
            .max_mutants = opts.max_mutants,
            .mutant_max_states = opts.mutant_max_states,
            .mutant_timeout_s = opts.mutant_timeout_s,
            .max_mem_bytes = opts.max_mem_bytes,
            .workers = opts.workers,
            .interp_only = opts.interp_only or (environ_map == null),
        };
        const base_muts = (try audit.runMutate(a, io, env_ptr, base_pr, mut_opts)).results;
        const prop_muts = (try audit.runMutate(a, io, env_ptr, prop_pr, mut_opts)).results;

        for (base_muts) |bm| if (bm.bucket == .survived) {
            base_survived += 1;
        };
        for (prop_muts) |pm| if (pm.bucket == .survived) {
            prop_survived += 1;
        };

        for (base_muts, 0..) |bm, i| {
            if (bm.bucket == .survived) {
                if (findMatchingMutant(prop_muts, bm, i)) |pm| {
                    if (pm.bucket == .killed) {
                        try newly_killed.append(a, .{
                            .id = pm.spec.id,
                            .action = pm.spec.action,
                            .line = pm.spec.line,
                            .desc = pm.spec.desc,
                            .killed_by = pm.law,
                        });
                    }
                }
            }
        }
    }

    const elapsed_s = @as(f64, @floatFromInt(t0.durationTo(std.Io.Timestamp.now(io, .awake)).nanoseconds)) / 1e9;
    return .{
        .target_path = target_path,
        .law_name = law_name,
        .holds_on_model = holds,
        .outcome = outcome_str,
        .failing_law = if (prop_res.outcome == .invariant or prop_res.outcome == .property) prop_res.bad_invariant else null,
        .witnesses_total = prop_wits.len,
        .witnesses_reachable = reached_count,
        .witnesses_preserved = witnesses_preserved,
        .broken_witnesses = broken_wits.items,
        .baseline_survived = base_survived,
        .proposed_survived = prop_survived,
        .newly_killed_mutants = newly_killed.items,
        .diff = diff_text,
        .elapsed_s = elapsed_s,
        .lock_hint = try std.fmt.allocPrint(a, "Review diff, run `git apply`, then human reviewer runs `tlz lock {s}`.", .{target_path}),
    };
}

pub fn writeText(w: *std.Io.Writer, r: Report) !void {
    if (r.error_msg) |em| {
        try w.print("Proposal error: {s}\n", .{em});
        return;
    }
    try w.print("Proposed law `{s}` against `{s}` (read-only)\n", .{ r.law_name, r.target_path });
    try w.print("  Holds on model:       {s}", .{if (r.holds_on_model) "YES" else "NO"});
    if (r.failing_law) |fl| try w.print(" (violated: {s})", .{fl});
    try w.writeByte('\n');
    try w.print("  Witnesses preserved:  {s} ({d}/{d} reachable)\n", .{
        if (r.witnesses_preserved) "YES" else "NO",
        r.witnesses_reachable,
        r.witnesses_total,
    });
    if (r.broken_witnesses.len > 0) {
        try w.writeAll("  Broken witnesses:    ");
        for (r.broken_witnesses) |bw| try w.print(" {s}", .{bw});
        try w.writeByte('\n');
    }
    try w.print("  Newly killed mutants: {d} (survived: {d} -> {d})\n", .{
        r.newly_killed_mutants.len,
        r.baseline_survived,
        r.proposed_survived,
    });
    for (r.newly_killed_mutants) |km| {
        try w.print("    - #{d} ({s} line {d}): {s} [killed by {s}]\n", .{ km.id, km.action, km.line, km.desc, km.killed_by });
    }
    try w.print("  Elapsed:              {d:.3}s\n", .{r.elapsed_s});
    if (r.diff.len > 0) {
        try w.print("\n{s}", .{r.diff});
    }
    if (r.lock_hint.len > 0) {
        try w.print("\nNext step: {s}\n", .{r.lock_hint});
    }
}

pub fn writeJson(w: *std.Io.Writer, r: Report) !void {
    const status = if (r.error_msg != null) "setup-error" else if (r.holds_on_model and r.witnesses_preserved) "ok" else "failed";
    try w.print("{{\"status\":\"{s}\",\"readOnly\":true,\"targetPath\":", .{status});
    try rt.jsonStr(w, r.target_path);
    try w.writeAll(",\"lawName\":");
    try rt.jsonStr(w, r.law_name);
    if (r.error_msg) |em| {
        try w.writeAll(",\"message\":");
        try rt.jsonStr(w, em);
    }
    try w.print(",\"holdsOnModel\":{},\"outcome\":", .{r.holds_on_model});
    try rt.jsonStr(w, r.outcome);
    if (r.failing_law) |fl| {
        try w.writeAll(",\"failingLaw\":");
        try rt.jsonStr(w, fl);
    }
    try w.print(",\"witnessesTotal\":{d},\"witnessesReachable\":{d},\"witnessesPreserved\":{},\"brokenWitnesses\":[", .{
        r.witnesses_total,
        r.witnesses_reachable,
        r.witnesses_preserved,
    });
    for (r.broken_witnesses, 0..) |bw, i| {
        if (i > 0) try w.writeByte(',');
        try rt.jsonStr(w, bw);
    }
    try w.print("],\"baselineSurvived\":{d},\"proposedSurvived\":{d},\"newlyKilledMutants\":[", .{
        r.baseline_survived,
        r.proposed_survived,
    });
    for (r.newly_killed_mutants, 0..) |km, i| {
        if (i > 0) try w.writeByte(',');
        try w.print("{{\"id\":{d},\"action\":", .{km.id});
        try rt.jsonStr(w, km.action);
        try w.print(",\"line\":{d},\"desc\":", .{km.line});
        try rt.jsonStr(w, km.desc);
        try w.writeAll(",\"killedBy\":");
        try rt.jsonStr(w, km.killed_by);
        try w.writeByte('}');
    }
    try w.writeAll("],\"diff\":");
    try rt.jsonStr(w, r.diff);
    if (r.lock_hint.len > 0) {
        try w.writeAll(",\"lockHint\":");
        try rt.jsonStr(w, r.lock_hint);
    }
    try w.print(",\"elapsed\":{d:.3},\"version\":\"{s}\",\"schema\":{d}}}\n", .{ r.elapsed_s, rt.version, rt.schema });
}

// ------------------------------------------------------------------- Unit tests

test "insertLawSource places new law right after existing laws" {
    var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer arena.deinit();
    const a = arena.allocator();

    const laws =
        \\laws EscrowLaws:
        \\  observable:
        \\    cash : 0..10
        \\
        \\  law non_neg:
        \\    cash >= 0
        \\
        \\  witness can_spend:
        \\    cash < 10
        \\
    ;
    const updated = try insertLawSource(a, laws, "law bounded_cash: cash <= 10");
    var d1 = P.Diag{};
    const old_f = try P.parse(a, laws, &d1);
    var d2 = P.Diag{};
    const new_f = try P.parse(a, updated, &d2);
    try std.testing.expect(validateSingleNewLaw(&old_f, &new_f) == null);
    try std.testing.expectEqualStrings("bounded_cash", findAddedLawName(&old_f, &new_f));

    const diff = try unifiedDiff(a, "LAWS.tlz", laws, updated);
    try std.testing.expect(std.mem.indexOf(u8, diff, "--- a/LAWS.tlz") != null);
    try std.testing.expect(std.mem.indexOf(u8, diff, "+++ b/LAWS.tlz") != null);
    try std.testing.expect(std.mem.indexOf(u8, diff, "+  law bounded_cash: cash <= 10") != null);
}

test "validateSingleNewLaw rejects non-law additions" {
    var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer arena.deinit();
    const a = arena.allocator();

    const laws =
        \\laws Demo:
        \\  observable:
        \\    x : 0..5
        \\
        \\  law ok:
        \\    x >= 0
        \\
    ;
    const sneaky = try insertLawSource(a, laws, "law extra: x <= 5\nwitness sneaky_w: x == 0");
    var d1 = P.Diag{};
    const old_f = try P.parse(a, laws, &d1);
    var d2 = P.Diag{};
    const new_f = try P.parse(a, sneaky, &d2);
    try std.testing.expect(validateSingleNewLaw(&old_f, &new_f) != null);
}

test "verifyProposal runs read-only against tests/tlz/market/model.tlz" {
    var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const io = std.testing.io;

    const before = try std.Io.Dir.cwd().readFileAlloc(io, "tests/tlz/market/LAWS.tlz", a, .limited(1 << 20));
    const rep = try verifyProposal(
        a,
        io,
        null,
        "tests/tlz/market/model.tlz",
        "law escrow_non_neg: escrow >= 0",
        .{
            .max_states = 50_000,
            .timeout_s = 10.0,
            .check_mutants = false,
            .interp_only = true,
            .no_deadlock = true,
        },
    );
    const after = try std.Io.Dir.cwd().readFileAlloc(io, "tests/tlz/market/LAWS.tlz", a, .limited(1 << 20));
    try std.testing.expectEqualStrings(before, after);
    try std.testing.expect(rep.error_msg == null);
    try std.testing.expect(rep.holds_on_model);
    try std.testing.expect(rep.witnesses_preserved);
    try std.testing.expectEqualStrings("escrow_non_neg", rep.law_name);
    try std.testing.expect(std.mem.indexOf(u8, rep.diff, "+  law escrow_non_neg: escrow >= 0") != null);

    var jbuf: std.Io.Writer.Allocating = .init(a);
    try writeJson(&jbuf.writer, rep);
    try std.testing.expect(std.mem.indexOf(u8, jbuf.written(), "\"readOnly\":true") != null);

    // Also confirm a false proposed law is caught cleanly without touching disk
    const bad_rep = try verifyProposal(
        a,
        io,
        null,
        "tests/tlz/market/model.tlz",
        "law escrow_always_zero: escrow == 0",
        .{
            .max_states = 50_000,
            .timeout_s = 10.0,
            .check_mutants = false,
            .interp_only = true,
            .no_deadlock = true,
        },
    );
    try std.testing.expect(!bad_rep.holds_on_model);
    try std.testing.expectEqualStrings("escrow_always_zero", bad_rep.failing_law.?);
    const after_bad = try std.Io.Dir.cwd().readFileAlloc(io, "tests/tlz/market/LAWS.tlz", a, .limited(1 << 20));
    try std.testing.expectEqualStrings(before, after_bad);
}
