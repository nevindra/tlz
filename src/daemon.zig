//! Shared in-memory `WarmEngine`, warm loopback daemon (`tlz daemon`), and
//! automatic CLI routing client.
//!
//! Both `tlz daemon` and `tlz mcp` share `WarmEngine` so repeated `check`,
//! `eval`, `lint`, and `inspect` requests skip lexing, parsing, module loading,
//! `.tlz` lowering, type checking, constant folding, and VM bytecode
//! compilation. Cache entries are validated on every lookup by re-reading and
//! SHA-256 hashing every dependent file on disk (root spec, `.cfg`, `LAWS.tlz`,
//! `.tlz.lock`, and all `EXTENDS`/`INSTANCE` modules).

const std = @import("std");
const builtin = @import("builtin");
const ast = @import("ast.zig");
const parser = @import("parser.zig");
const cfgp = @import("cfg.zig");
const E = @import("eval.zig");
const V = @import("value.zig");
const check = @import("check.zig");
const L = @import("liveness.zig");
const rt = @import("rt.zig");
const format = @import("format.zig");
const prep = @import("prep.zig");
const cache = @import("cache.zig");
const lint = @import("lint.zig");
const evalcmd = @import("evalcmd.zig");
const audit = @import("audit.zig");
const lock = @import("lock.zig");
const reduce = @import("reduce.zig");
const vm = @import("vm.zig");
const hint = @import("hint.zig");
const guide = @import("guide.zig");

const Rep = format.Rep;
const Prep = prep.Prep;
const J = std.json.Value;

pub const max_specs = 16;
pub const max_results = 64;
pub const default_idle_secs: u64 = 600;

pub const Mode = enum { auto, interp, compiled };

pub const DepFile = struct {
    path: []const u8,
    /// `null` means the optional file (e.g. `.cfg` or `.tlz.lock`) did not exist when cached.
    sha256: ?[32]u8,
};

pub const ExecResult = struct {
    exit_code: u8,
    stdout: []const u8,
    stderr: []const u8,
    cache_hit: bool = false,
    used_vm: bool = false,
};

pub const CheckReq = struct {
    spec: []const u8,
    cfg_path: ?[]const u8 = null,
    cfg_content: ?[]const u8 = null,
    profile: ?[]const u8 = null,
    const_overrides: []const []const u8 = &.{},
    inv_overrides: []const []const u8 = &.{},
    search_paths: []const []const u8 = &.{},
    workers: usize = 1,
    no_deadlock: bool = false,
    seed: ?u64 = null,
    auto_symmetry: bool = false,
    auto_canonicalize: bool = false,
    por: bool = false,
    fast: bool = true,
    coverage: bool = false,
    trace_diff: bool = false,
    max_states: ?u64 = null,
    max_depth: ?u64 = null,
    budget: ?f64 = null,
    timeout: ?f64 = null,
    deadline_ns: ?i96 = null,
    max_mem_bytes: ?u64 = null,
    no_vm: bool = false,
    mode: Mode = .auto,
    require_lock: bool = false,
    strict_pack: bool = false,
    no_witness: bool = false,
    inductive_type: ?[]const u8 = null,
    json: bool = false,
    verbose: bool = false,
    cache_dir: ?[]const u8 = null,
};

pub const EvalReq = struct {
    spec: []const u8,
    expr: []const u8,
    state: ?[]const u8 = null,
    cfg_path: ?[]const u8 = null,
    cfg_content: ?[]const u8 = null,
    profile: ?[]const u8 = null,
    const_overrides: []const []const u8 = &.{},
    search_paths: []const []const u8 = &.{},
    why_not: bool = false,
    json: bool = false,
};

pub const LintReq = struct {
    spec: []const u8,
    cfg_path: ?[]const u8 = null,
    cfg_content: ?[]const u8 = null,
    profile: ?[]const u8 = null,
    const_overrides: []const []const u8 = &.{},
    search_paths: []const []const u8 = &.{},
    json: bool = false,
};

pub const InspectReq = struct {
    spec: []const u8,
    cfg_path: ?[]const u8 = null,
    cfg_content: ?[]const u8 = null,
    const_overrides: []const []const u8 = &.{},
    search_paths: []const []const u8 = &.{},
    json: bool = false,
};

pub const Stats = struct {
    requests: u64,
    cache_hits: u64,
    spec_hits: u64,
    result_hits: u64,
    cached_specs: usize,
    cached_results: usize,
    rss_bytes: u64,
};

const SpecEntry = struct {
    arena: std.heap.ArenaAllocator,
    key: [32]u8,
    last_used: u64,
    deps: []const DepFile,
    pr: *Prep,
    vm_prog: ?*vm.CompiledProgram = null,
    vm_tried: bool = false,
    fast_bin: ?[]const u8 = null,
    fast_consts: ?[]const u8 = null,
    fast_hash: ?[32]u8 = null,

    fn destroy(self: *SpecEntry, backing: std.mem.Allocator) void {
        if (self.vm_prog) |vp| vp.deinit();
        self.pr.deinit();
        self.arena.deinit();
        backing.destroy(self);
    }
};

const ResultEntry = struct {
    arena: std.heap.ArenaAllocator,
    key: [32]u8,
    last_used: u64,
    deps: []const DepFile,
    exit_code: u8,
    stdout: []const u8,
    stderr: []const u8,

    fn destroy(self: *ResultEntry, backing: std.mem.Allocator) void {
        self.arena.deinit();
        backing.destroy(self);
    }
};

pub const WarmEngine = struct {
    backing: std.mem.Allocator,
    io: std.Io,
    lock: E.SpinLock = .{},
    clock: u64 = 0,
    specs: [max_specs]?*SpecEntry = @splat(null),
    results: [max_results]?*ResultEntry = @splat(null),
    requests: u64 = 0,
    cache_hits: u64 = 0,
    spec_hits: u64 = 0,
    result_hits: u64 = 0,

    pub fn init(backing: std.mem.Allocator, io: std.Io) WarmEngine {
        return .{ .backing = backing, .io = io };
    }

    pub fn deinit(self: *WarmEngine) void {
        self.lock.lock();
        defer self.lock.unlock();
        for (&self.specs) |*slot| {
            if (slot.*) |e| {
                e.destroy(self.backing);
                slot.* = null;
            }
        }
        for (&self.results) |*slot| {
            if (slot.*) |e| {
                e.destroy(self.backing);
                slot.* = null;
            }
        }
    }

    pub fn stats(self: *WarmEngine) Stats {
        self.lock.lock();
        defer self.lock.unlock();
        var cs: usize = 0;
        for (self.specs) |s| if (s != null) {
            cs += 1;
        };
        var cr: usize = 0;
        for (self.results) |r| if (r != null) {
            cr += 1;
        };
        return .{
            .requests = self.requests,
            .cache_hits = self.cache_hits,
            .spec_hits = self.spec_hits,
            .result_hits = self.result_hits,
            .cached_specs = cs,
            .cached_results = cr,
            .rss_bytes = rt.currentRssBytes(),
        };
    }

    fn nextTick(self: *WarmEngine) u64 {
        self.clock += 1;
        return self.clock;
    }

    fn findSpec(self: *WarmEngine, scratch: std.mem.Allocator, key: [32]u8) ?*SpecEntry {
        for (&self.specs) |*slot| {
            const e = slot.* orelse continue;
            if (!std.mem.eql(u8, &e.key, &key)) continue;
            if (validateDeps(self.io, scratch, e.deps)) {
                e.last_used = self.nextTick();
                return e;
            }
            // Stale dependency detected: evict immediately.
            e.destroy(self.backing);
            slot.* = null;
            return null;
        }
        return null;
    }

    fn insertSpec(self: *WarmEngine, entry: *SpecEntry) void {
        entry.last_used = self.nextTick();
        var victim: usize = 0;
        var oldest: u64 = std.math.maxInt(u64);
        for (self.specs, 0..) |s, idx| {
            if (s == null) {
                self.specs[idx] = entry;
                return;
            }
            if (s.?.last_used < oldest) {
                oldest = s.?.last_used;
                victim = idx;
            }
        }
        self.specs[victim].?.destroy(self.backing);
        self.specs[victim] = entry;
    }

    fn findResult(self: *WarmEngine, scratch: std.mem.Allocator, key: [32]u8) ?*ResultEntry {
        for (&self.results) |*slot| {
            const e = slot.* orelse continue;
            if (!std.mem.eql(u8, &e.key, &key)) continue;
            if (validateDeps(self.io, scratch, e.deps)) {
                e.last_used = self.nextTick();
                return e;
            }
            e.destroy(self.backing);
            slot.* = null;
            return null;
        }
        return null;
    }

    fn insertResult(self: *WarmEngine, entry: *ResultEntry) void {
        entry.last_used = self.nextTick();
        var victim: usize = 0;
        var oldest: u64 = std.math.maxInt(u64);
        for (self.results, 0..) |r, idx| {
            if (r == null) {
                self.results[idx] = entry;
                return;
            }
            if (r.?.last_used < oldest) {
                oldest = r.?.last_used;
                victim = idx;
            }
        }
        self.results[victim].?.destroy(self.backing);
        self.results[victim] = entry;
    }

    fn storeResult(
        self: *WarmEngine,
        key: [32]u8,
        raw_dep_paths: []const []const u8,
        exit_code: u8,
        stdout: []const u8,
        stderr: []const u8,
        scratch: std.mem.Allocator,
    ) void {
        const entry = self.backing.create(ResultEntry) catch return;
        var arena = std.heap.ArenaAllocator.init(self.backing);
        errdefer {
            arena.deinit();
            self.backing.destroy(entry);
        }
        const ea = arena.allocator();
        const deps = snapshotDeps(ea, self.io, scratch, raw_dep_paths) catch {
            arena.deinit();
            self.backing.destroy(entry);
            return;
        };
        const out_cp = ea.dupe(u8, stdout) catch {
            arena.deinit();
            self.backing.destroy(entry);
            return;
        };
        const err_cp = ea.dupe(u8, stderr) catch {
            arena.deinit();
            self.backing.destroy(entry);
            return;
        };
        entry.* = .{
            .arena = arena,
            .key = key,
            .last_used = 0,
            .deps = deps,
            .exit_code = exit_code,
            .stdout = out_cp,
            .stderr = err_cp,
        };
        self.insertResult(entry);
    }

    /// Executes a `check` request in-process using the cached `Prep` and
    /// pre-compiled `vm.CompiledProgram`. Returns `null` when the request
    /// requires compiled-binary mode or exceeds the `auto` interpreter budget.
    pub fn execCheck(self: *WarmEngine, scratch: std.mem.Allocator, req: CheckReq) !?ExecResult {
        if (req.mode == .compiled) return null;

        self.lock.lock();
        defer self.lock.unlock();
        self.requests += 1;

        const cwd_path = std.process.currentPathAlloc(self.io, scratch) catch "";
        const key = buildCheckKey(cwd_path, req);

        var out_buf: std.Io.Writer.Allocating = .init(scratch);
        var err_buf: std.Io.Writer.Allocating = .init(scratch);
        const rep = Rep{
            .a = scratch,
            .io = self.io,
            .json = req.json,
            .out_w = &out_buf.writer,
            .err_w = &err_buf.writer,
        };

        const t0 = std.Io.Timestamp.now(self.io, .awake);
        var hit = false;
        var entry_opt = self.findSpec(scratch, key);
        if (entry_opt != null) {
            hit = true;
            self.cache_hits += 1;
            self.spec_hits += 1;
        } else {
            const entry = try self.backing.create(SpecEntry);
            var ea_state = std.heap.ArenaAllocator.init(self.backing);
            var ok = false;
            errdefer if (!ok) {
                ea_state.deinit();
                self.backing.destroy(entry);
            };
            const ea = ea_state.allocator();
            const pr = try ea.create(Prep);
            const po = prep.Opts{
                .spec = req.spec,
                .cfg_path = req.cfg_path,
                .cfg_content = req.cfg_content,
                .const_overrides = req.const_overrides,
                .workers = req.workers,
                .no_deadlock = req.no_deadlock or req.inductive_type != null,
                .seed = req.seed,
                .search_paths = req.search_paths,
                .auto_symmetry = req.auto_symmetry,
                .auto_canonicalize = req.auto_canonicalize,
                .por = req.por,
                .profile = req.profile,
                .require_lock = req.require_lock,
                .strict_pack = req.strict_pack,
                .inductive_type = req.inductive_type,
                .inv_overrides = req.inv_overrides,
            };
            const pc = try prep.prepare(ea, self.io, po, rep, pr);
            if (pc != 0) {
                ea_state.deinit();
                self.backing.destroy(entry);
                return .{
                    .exit_code = pc,
                    .stdout = out_buf.written(),
                    .stderr = err_buf.written(),
                    .cache_hit = false,
                };
            }
            const deps = try collectPrepDeps(ea, self.io, scratch, pr, req.spec, req.cfg_path, req.cfg_content != null);
            var fast_bin: ?[]const u8 = null;
            var fast_consts: ?[]const u8 = null;
            var fast_hash: ?[32]u8 = null;
            if (req.cache_dir) |cd| {
                const is_tlz = std.mem.endsWith(u8, req.spec, ".tlz");
                if (!is_tlz and !req.strict_pack and !req.require_lock and req.inductive_type == null and req.inv_overrides.len == 0) {
                    var fk: ?[32]u8 = null;
                    if (cache.lookupFastCache(
                        scratch,
                        self.io,
                        cd,
                        req.spec,
                        req.cfg_path,
                        req.cfg_content,
                        req.no_deadlock,
                        req.auto_symmetry,
                        req.auto_canonicalize,
                        req.por,
                        req.search_paths,
                        req.const_overrides,
                        &fk,
                    )) |fh| {
                        fast_bin = try ea.dupe(u8, fh.bin);
                        fast_consts = try ea.dupe(u8, fh.consts);
                        fast_hash = fk;
                    }
                }
            }
            entry.* = .{
                .arena = ea_state,
                .key = key,
                .last_used = 0,
                .deps = deps,
                .pr = pr,
                .fast_bin = fast_bin,
                .fast_consts = fast_consts,
                .fast_hash = fast_hash,
            };
            ok = true;
            self.insertSpec(entry);
            entry_opt = entry;
        }

        const entry = entry_opt.?;
        const pr = entry.pr;
        const p = &pr.p;

        // Reset mutable per-run fields on the cached E.Program before every run.
        p.rt.regs = @splat(null);
        _ = p.rt.regs_arena.reset(.retain_capacity);
        p.rt.random_set = false;
        p.seed = req.seed orelse 0;

        const deadline_ns = req.deadline_ns orelse if (req.timeout) |t|
            std.Io.Timestamp.now(self.io, .awake).nanoseconds + @as(i96, @intFromFloat(t * 1e9))
        else
            null;

        // Witness reachability gate for .tlz specs.
        if (!req.no_witness and !pr.inductive) {
            if (pr.surface) |*sm| if (sm.witness_names.len > 0) {
                const wts = try audit.checkWitnesses(scratch, self.io, pr, sm, req.max_states, deadline_ns, req.max_mem_bytes);
                for (wts) |wt| {
                    if (wt.status == .unreachable_) {
                        if (req.json) {
                            try out_buf.writer.writeAll("{\"status\":\"audit-failed\",\"kind\":\"unreachable-witness\",\"witness\":");
                            try rt.jsonStr(&out_buf.writer, wt.name);
                            try out_buf.writer.print(",\"message\":\"witness '{s}' is unreachable (vacuous spec)\",\"version\":\"{s}\",\"schema\":{d}}}\n", .{ wt.name, rt.version, rt.schema });
                        } else {
                            try out_buf.writer.print("Error: witness '{s}' is unreachable (vacuous spec; pass --no-witness to skip)\n", .{wt.name});
                        }
                        return .{
                            .exit_code = 15,
                            .stdout = out_buf.written(),
                            .stderr = err_buf.written(),
                            .cache_hit = hit,
                        };
                    }
                }
            };
        }

        // Inductive base case check (`Init => Inv`).
        if (pr.inductive) {
            if (pr.orig_init) |orig_init| {
                const saved_init = p.init;
                p.init = orig_init;
                defer p.init = saved_init;

                const bres = check.run(p, .{
                    .threads = req.workers,
                    .check_deadlock = false,
                    .io = self.io,
                    .max_depth = 1,
                    .max_states = req.max_states,
                    .deadline_ns = deadline_ns,
                    .max_mem_bytes = req.max_mem_bytes,
                    .no_vm = true,
                }) catch |e| {
                    const code = rep.fail("semantic", 255, "{s}", .{@errorName(e)});
                    return .{ .exit_code = code, .stdout = out_buf.written(), .stderr = err_buf.written(), .cache_hit = hit };
                };
                if (!(bres.outcome == .ok or (bres.outcome == .bound and bres.bound == .maxdepth))) {
                    const secs = format.secsSince(self.io, t0);
                    const bcode = format.exitCode(bres);
                    if (req.json) {
                        try format.jsonResult(scratch, &out_buf.writer, p, bres, false, .{
                            .path = "interp",
                            .secs = secs,
                            .spath = pr.spath,
                            .inductive = true,
                        });
                    } else if (bres.outcome == .invariant) {
                        try out_buf.writer.print("Error: Inductive base case failed: Invariant {s} is violated by Init.\n", .{bres.bad_invariant});
                        if (bres.trace) |tr| {
                            try format.printTraceText(scratch, &out_buf.writer, p, tr, bres.trace_labels);
                        } else if (bres.bad_state) |bs| {
                            for (bs, p.m.variables) |v, name| {
                                try out_buf.writer.print("/\\ {s} = ", .{name});
                                try V.format(v, p.intern.names.items, &out_buf.writer);
                                try out_buf.writer.writeByte('\n');
                            }
                        }
                    } else if (bres.outcome == .eval_error) {
                        try out_buf.writer.print("Error: {s}\n", .{bres.err_msg});
                    } else {
                        try out_buf.writer.print("Inductive base case check stopped early ({s}).\n", .{@tagName(bres.bound)});
                    }
                    return .{ .exit_code = bcode, .stdout = out_buf.written(), .stderr = err_buf.written(), .cache_hit = hit };
                }
            }
        }

        const live: ?*const L.Live = if (pr.prop_nodes.len > 0) &pr.live else null;
        var eff_workers = req.workers;
        var sw_reason: ?[]const u8 = null;
        if (pr.order_dep_builtin) |bname| {
            if (eff_workers > 1) {
                eff_workers = 1;
                p.workers = 1;
                sw_reason = bname;
                if (!req.json or req.verbose) {
                    try err_buf.writer.print("tlz: {s} depends on exploration order; using 1 worker\n", .{bname});
                }
            }
        } else {
            p.workers = @intCast(eff_workers);
        }

        if (req.verbose) {
            if (pr.auto_sym_orbits > 0) try err_buf.writer.print("tlz: auto-symmetry: {d} orbit(s)\n", .{pr.auto_sym_orbits});
            if (p.dead_rules.len > 0) {
                try err_buf.writer.print("tlz: auto-canonicalize: {d} rule(s)\n", .{p.dead_rules.len});
                for (p.dead_rules) |r| {
                    try err_buf.writer.print("tlz:   dead-var: {s} when {s}\n", .{ p.var_names[r.var_idx], r.guard_text });
                }
            }
            if (p.por) |pp| {
                try err_buf.writer.print("tlz: por: {d} action(s), {d} independent pair(s), {d} ample-eligible\n", .{
                    pp.actions.len,
                    pp.indep_pairs,
                    @popCount(pp.ample_ok),
                });
            }
        }
        if (!req.json) {
            try err_buf.writer.print("tlz: checking {s} with {s} on {d} worker(s)\n", .{ pr.spath, pr.cpath, eff_workers });
        }

        const eff_budget: ?f64 = if (req.mode == .auto) (req.budget orelse 2.0) else req.budget;
        const copts = check.Options{
            .threads = eff_workers,
            .check_deadlock = pr.check_deadlock,
            .io = self.io,
            .budget_s = eff_budget,
            .live = live,
            .coverage = req.coverage,
            .max_states = req.max_states,
            .max_depth = if (pr.inductive) @as(u64, 2) else req.max_depth,
            .deadline_ns = deadline_ns,
            .max_mem_bytes = req.max_mem_bytes,
            .no_vm = req.no_vm,
        };

        var used_vm = false;
        // kept with the entry when there are no temporal properties, whose code
        // depends on them; with them check.run compiles it
        const vm_eligible = !req.no_vm and live == null and !req.coverage and vm.eligible(p, null);
        var res_opt: ?check.Result = null;
        if (vm_eligible) {
            if (!entry.vm_tried) {
                entry.vm_prog = vm.compile(std.heap.page_allocator, p);
                entry.vm_tried = true;
            }
            if (entry.vm_prog) |prog| {
                if (prog.run(copts)) |vres| {
                    res_opt = vres;
                    used_vm = true;
                } else |e| switch (e) {
                    error.VmBailout => {},
                    error.OutOfMemory => return error.OutOfMemory,
                }
            }
        }
        const res = res_opt orelse (check.run(p, .{
            .threads = copts.threads,
            .check_deadlock = copts.check_deadlock,
            .io = copts.io,
            .budget_s = copts.budget_s,
            .live = copts.live,
            .coverage = copts.coverage,
            .max_states = copts.max_states,
            .max_depth = copts.max_depth,
            .deadline_ns = copts.deadline_ns,
            .max_mem_bytes = copts.max_mem_bytes,
            .no_vm = req.no_vm or live == null,
        }) catch |e| {
            const code = rep.fail("semantic", 255, "{s}", .{@errorName(e)});
            return .{ .exit_code = code, .stdout = out_buf.written(), .stderr = err_buf.written(), .cache_hit = hit };
        });

        // In auto mode, if we ran out of the interpreter budget, let the caller fall back to compiled tier.
        if (req.mode == .auto and res.outcome == .budget) return null;

        const secs = format.secsSince(self.io, t0);
        const ind_ok = pr.inductive and res.outcome == .bound and res.bound == .maxdepth;
        const is_cti = pr.inductive and res.outcome == .invariant and res.trace != null and res.trace.?.len >= 2;
        const code: u8 = if (ind_ok) 0 else format.exitCode(res);

        if (req.json) {
            try format.jsonResult(scratch, &out_buf.writer, p, res, req.coverage, .{
                .path = "interp",
                .secs = secs,
                .spath = pr.spath,
                .single_worker_reason = sw_reason,
                .inductive = pr.inductive,
            });
        } else {
            try writeCheckText(scratch, &out_buf.writer, p, pr.spath, res, req.coverage, req.trace_diff, ind_ok, is_cti, secs);
        }
        return .{
            .exit_code = code,
            .stdout = out_buf.written(),
            .stderr = err_buf.written(),
            .cache_hit = hit,
            .used_vm = used_vm,
        };
    }

    pub fn execEval(self: *WarmEngine, scratch: std.mem.Allocator, req: EvalReq) !ExecResult {
        self.lock.lock();
        defer self.lock.unlock();
        self.requests += 1;

        const cwd_path = std.process.currentPathAlloc(self.io, scratch) catch "";
        const key = buildEvalKey(cwd_path, req);

        if (self.findResult(scratch, key)) |hit| {
            self.cache_hits += 1;
            self.result_hits += 1;
            return .{
                .exit_code = hit.exit_code,
                .stdout = try scratch.dupe(u8, hit.stdout),
                .stderr = try scratch.dupe(u8, hit.stderr),
                .cache_hit = true,
            };
        }

        var out_buf: std.Io.Writer.Allocating = .init(scratch);
        var err_buf: std.Io.Writer.Allocating = .init(scratch);
        const rep = Rep{
            .a = scratch,
            .io = self.io,
            .json = req.json,
            .out_w = &out_buf.writer,
            .err_w = &err_buf.writer,
        };

        const pr = try scratch.create(Prep);
        const pc = try prep.prepare(scratch, self.io, .{
            .spec = req.spec,
            .cfg_path = req.cfg_path,
            .cfg_content = req.cfg_content,
            .const_overrides = req.const_overrides,
            .eval_mode = true,
            .eval_expr = req.expr,
            .eval_state = req.state,
            .search_paths = req.search_paths,
            .profile = req.profile,
        }, rep, pr);
        if (pc != 0) {
            return .{
                .exit_code = pc,
                .stdout = out_buf.written(),
                .stderr = err_buf.written(),
                .cache_hit = false,
            };
        }
        defer pr.deinit();

        const ec = try evalcmd.run(scratch, self.io, &pr.p, .{
            .json = req.json,
            .expr_text = req.expr,
            .has_state = req.state != null,
            .why_not = req.why_not,
            .spath = pr.spath,
            .out_w = &out_buf.writer,
            .err_w = &err_buf.writer,
        }, pr.line_base);

        // Memoize only when cfg wasn't passed inline via stdin.
        if (req.cfg_content == null) {
            const dep_paths = try collectPrepDepPaths(scratch, pr, req.spec, req.cfg_path);
            self.storeResult(key, dep_paths, ec, out_buf.written(), err_buf.written(), scratch);
        }
        return .{
            .exit_code = ec,
            .stdout = out_buf.written(),
            .stderr = err_buf.written(),
            .cache_hit = false,
        };
    }

    pub fn execLint(self: *WarmEngine, scratch: std.mem.Allocator, req: LintReq) !ExecResult {
        self.lock.lock();
        defer self.lock.unlock();
        self.requests += 1;

        const cwd_path = std.process.currentPathAlloc(self.io, scratch) catch "";
        const key = buildLintKey(cwd_path, req);

        if (self.findResult(scratch, key)) |hit| {
            self.cache_hits += 1;
            self.result_hits += 1;
            return .{
                .exit_code = hit.exit_code,
                .stdout = try scratch.dupe(u8, hit.stdout),
                .stderr = try scratch.dupe(u8, hit.stderr),
                .cache_hit = true,
            };
        }

        var out_buf: std.Io.Writer.Allocating = .init(scratch);
        var err_buf: std.Io.Writer.Allocating = .init(scratch);
        var dep_paths: std.ArrayList([]const u8) = .empty;
        const ec = try lint.run(scratch, self.io, .{
            .spec = req.spec,
            .cfg_path = req.cfg_path,
            .cfg_content = req.cfg_content,
            .profile = req.profile,
            .const_overrides = req.const_overrides,
            .search_paths = req.search_paths,
            .json = req.json,
            .out_w = &out_buf.writer,
            .err_w = &err_buf.writer,
            .deps_out = &dep_paths,
        });

        if (req.cfg_content == null and dep_paths.items.len > 0) {
            if (cache.exists(self.io, dep_paths.items[0])) {
                self.storeResult(key, dep_paths.items, ec, out_buf.written(), err_buf.written(), scratch);
            }
        }
        return .{
            .exit_code = ec,
            .stdout = out_buf.written(),
            .stderr = err_buf.written(),
            .cache_hit = false,
        };
    }

    pub fn execInspect(self: *WarmEngine, scratch: std.mem.Allocator, req: InspectReq) !ExecResult {
        self.lock.lock();
        defer self.lock.unlock();
        self.requests += 1;

        const cwd_path = std.process.currentPathAlloc(self.io, scratch) catch "";
        const key = buildInspectKey(cwd_path, req);

        if (self.findResult(scratch, key)) |hit| {
            self.cache_hits += 1;
            self.result_hits += 1;
            return .{
                .exit_code = hit.exit_code,
                .stdout = try scratch.dupe(u8, hit.stdout),
                .stderr = try scratch.dupe(u8, hit.stderr),
                .cache_hit = true,
            };
        }

        var out_buf: std.Io.Writer.Allocating = .init(scratch);
        var err_buf: std.Io.Writer.Allocating = .init(scratch);
        const rep = Rep{
            .a = scratch,
            .io = self.io,
            .json = req.json,
            .out_w = &out_buf.writer,
            .err_w = &err_buf.writer,
        };

        var base = req.spec;
        var spath = req.spec;
        if (std.mem.endsWith(u8, req.spec, ".tla")) {
            base = req.spec[0 .. req.spec.len - 4];
        } else {
            const t = try std.fmt.allocPrint(scratch, "{s}.tla", .{req.spec});
            if (cache.exists(self.io, t) or !cache.exists(self.io, req.spec)) spath = t;
        }
        const src = std.Io.Dir.cwd().readFileAlloc(self.io, spath, scratch, .limited(1 << 26)) catch {
            const code = rep.failAt("semantic", 150, .{ .file = spath }, "Cannot find source file {s}.", .{spath});
            return .{ .exit_code = code, .stdout = out_buf.written(), .stderr = err_buf.written() };
        };
        var diag: parser.Diag = .{};
        const m = parser.parse(scratch, src, &diag) catch {
            const code = rep.failAt("parse", 150, .{ .file = spath, .line = diag.line, .col = diag.col }, "{s}:{d}:{d}: {s} (near '{s}')", .{ spath, diag.line, diag.col, diag.msg, diag.near });
            return .{ .exit_code = code, .stdout = out_buf.written(), .stderr = err_buf.written() };
        };
        const cpath = req.cfg_path orelse try std.fmt.allocPrint(scratch, "{s}.cfg", .{base});
        var dep_paths: std.ArrayList([]const u8) = .empty;
        try dep_paths.append(scratch, spath);
        var cfg_val: ?cfgp.Config = null;
        if (req.cfg_content) |csrc| {
            var cdiag: cfgp.Diag = .{};
            if (cfgp.parse(scratch, csrc, &cdiag)) |parsed| cfg_val = parsed else |_| {}
        } else {
            try dep_paths.append(scratch, cpath);
            if (std.Io.Dir.cwd().readFileAlloc(self.io, cpath, scratch, .limited(1 << 22))) |csrc| {
                var cdiag: cfgp.Diag = .{};
                if (cfgp.parse(scratch, csrc, &cdiag)) |parsed| cfg_val = parsed else |_| {}
            } else |_| {}
        }
        if (req.const_overrides.len > 0) {
            if (cfg_val == null) cfg_val = .{};
            var odiag: cfgp.Diag = .{};
            cfgp.applyOverrides(scratch, &cfg_val.?, req.const_overrides, &odiag) catch {
                const code = rep.failAt("config", 151, .{ .hint = "use -const NAME=VALUE or -const NAME<-Def" }, "-const: {s}", .{odiag.msg});
                return .{ .exit_code = code, .stdout = out_buf.written(), .stderr = err_buf.written() };
            };
        }
        var dead_rules: []const reduce.DeadRule = &.{};
        var por_plan: ?reduce.PorPlan = null;
        if (cfg_val != null) {
            const ipr = try scratch.create(Prep);
            const silent_rep = Rep{ .a = scratch, .io = self.io, .json = false, .quiet = true };
            if (prep.prepare(scratch, self.io, .{
                .spec = req.spec,
                .cfg_path = req.cfg_path,
                .cfg_content = req.cfg_content,
                .const_overrides = req.const_overrides,
                .search_paths = req.search_paths,
                .auto_canonicalize = true,
                .por = true,
            }, silent_rep, ipr)) |prc| {
                if (prc == 0) {
                    dead_rules = ipr.p.dead_rules;
                    por_plan = ipr.p.por;
                    for (ipr.p.src_files) |sf| if (sf.path.len > 0) try dep_paths.append(scratch, sf.path);
                    ipr.deinit();
                }
            } else |_| {}
        }
        try format.writeInspect(&out_buf.writer, &m, if (cfg_val) |*cv| cv else null, spath, req.json, dead_rules, por_plan);

        if (req.cfg_content == null) {
            self.storeResult(key, dep_paths.items, 0, out_buf.written(), err_buf.written(), scratch);
        }
        return .{
            .exit_code = 0,
            .stdout = out_buf.written(),
            .stderr = err_buf.written(),
            .cache_hit = false,
        };
    }

    /// Parses a CLI argument slice (without `argv[0]`) for eligible hot
    /// commands (`check`, `eval`, `lint`, `inspect`) and executes via
    /// `WarmEngine`. Returns `null` to fall back cleanly to normal CLI.
    pub fn execArgv(
        self: *WarmEngine,
        scratch: std.mem.Allocator,
        argv: []const []const u8,
        no_vm_env: bool,
        tla_library_env: ?[]const u8,
        max_mem_env: ?[]const u8,
    ) !?ExecResult {
        if (!isArgvEligible(argv)) return null;

        const Cmd = enum { check_cmd, eval_cmd, lint_cmd, inspect_cmd };
        var cmd: Cmd = .check_cmd;
        var i: usize = 0;
        if (i < argv.len) {
            if (std.mem.eql(u8, argv[i], "check")) {
                cmd = .check_cmd;
                i += 1;
            } else if (std.mem.eql(u8, argv[i], "eval")) {
                cmd = .eval_cmd;
                i += 1;
            } else if (std.mem.eql(u8, argv[i], "lint")) {
                cmd = .lint_cmd;
                i += 1;
            } else if (std.mem.eql(u8, argv[i], "inspect")) {
                cmd = .inspect_cmd;
                i += 1;
            }
        }

        var workers: usize = std.Thread.getCpuCount() catch 1;
        var spec: ?[]const u8 = null;
        var eval_expr: ?[]const u8 = null;
        var eval_state: ?[]const u8 = null;
        var cfg_path: ?[]const u8 = null;
        var profile: ?[]const u8 = null;
        var const_overrides: std.ArrayList([]const u8) = .empty;
        var inv_overrides: std.ArrayList([]const u8) = .empty;
        var inc_paths: std.ArrayList([]const u8) = .empty;
        if (tla_library_env) |lib_env| {
            var it = std.mem.splitScalar(u8, lib_env, ':');
            while (it.next()) |dir| if (dir.len > 0) try inc_paths.append(scratch, dir);
        }
        var json = false;
        var no_deadlock = false;
        var mode: Mode = .auto;
        var fast = true;
        var auto_sym = false;
        var auto_canon = false;
        var por = false;
        var coverage = false;
        var trace_diff = false;
        var verbose = false;
        var why_not = false;
        var require_lock = false;
        var strict_pack = false;
        var no_witness = false;
        var inductive_type: ?[]const u8 = null;
        var max_states: ?u64 = null;
        var max_depth: ?u64 = null;
        var budget: ?f64 = null;
        var timeout: ?f64 = null;
        var max_mem: ?[]const u8 = max_mem_env;
        var seed: ?u64 = null;
        var paths: usize = 0;

        var end_opts = false;
        while (i < argv.len) : (i += 1) {
            const x = argv[i];
            if (!end_opts and std.mem.eql(u8, x, "--")) {
                end_opts = true;
                continue;
            }
            const looks_opt = !end_opts and x.len >= 2 and x[0] == '-' and blk: {
                if (cmd != .eval_cmd or spec == null or eval_expr != null) break :blk true;
                const nm = if (std.mem.startsWith(u8, x, "--")) x[2..] else x[1..];
                if (std.mem.eql(u8, nm, "state") or std.mem.eql(u8, nm, "why-not")) break :blk true;
                break :blk isKnownBasicOpt(nm);
            };
            if (!looks_opt) {
                if (cmd == .eval_cmd and spec != null) {
                    eval_expr = x;
                } else {
                    paths += 1;
                    spec = x;
                }
                continue;
            }
            const name = if (std.mem.startsWith(u8, x, "--")) x[2..] else x[1..];
            const eq = std.mem.eql;
            if (eq(u8, name, "config")) {
                i += 1;
                if (i >= argv.len or eq(u8, argv[i], "-")) return null;
                cfg_path = argv[i];
            } else if (eq(u8, name, "profile")) {
                i += 1;
                if (i >= argv.len) return null;
                profile = argv[i];
            } else if (eq(u8, name, "const") or eq(u8, name, "D")) {
                i += 1;
                if (i >= argv.len) return null;
                try const_overrides.append(scratch, argv[i]);
            } else if (eq(u8, name, "inv")) {
                i += 1;
                if (i >= argv.len) return null;
                try inv_overrides.append(scratch, argv[i]);
            } else if (eq(u8, name, "I")) {
                i += 1;
                if (i >= argv.len) return null;
                try inc_paths.append(scratch, argv[i]);
            } else if (eq(u8, name, "workers")) {
                i += 1;
                if (i >= argv.len) return null;
                if (!eq(u8, argv[i], "auto")) {
                    workers = std.fmt.parseInt(usize, argv[i], 10) catch return null;
                    if (workers == 0) workers = 1;
                }
            } else if (eq(u8, name, "json")) {
                json = true;
            } else if (eq(u8, name, "deadlock")) {
                no_deadlock = true;
            } else if (eq(u8, name, "interp")) {
                mode = .interp;
            } else if (eq(u8, name, "compiled")) {
                return null;
            } else if (eq(u8, name, "deterministic")) {
                fast = false;
            } else if (eq(u8, name, "reduce")) {
                auto_sym = true;
                auto_canon = true;
                por = true;
            } else if (std.mem.startsWith(u8, name, "reduce=")) {
                var it = std.mem.splitScalar(u8, name[7..], ',');
                while (it.next()) |raw| {
                    const part = std.mem.trim(u8, raw, " \t");
                    if (eq(u8, part, "all")) {
                        auto_sym = true;
                        auto_canon = true;
                        por = true;
                    } else if (eq(u8, part, "none")) {
                        auto_sym = false;
                        auto_canon = false;
                        por = false;
                    } else if (eq(u8, part, "sym") or eq(u8, part, "symmetry")) {
                        auto_sym = true;
                    } else if (eq(u8, part, "dead") or eq(u8, part, "canonicalize")) {
                        auto_canon = true;
                    } else if (eq(u8, part, "por")) {
                        por = true;
                    } else return null;
                }
            } else if (eq(u8, name, "auto-symmetry")) {
                auto_sym = true;
            } else if (eq(u8, name, "auto-canonicalize")) {
                auto_canon = true;
            } else if (eq(u8, name, "por")) {
                por = true;
            } else if (eq(u8, name, "coverage")) {
                coverage = true;
                if (i + 1 < argv.len) if (std.fmt.parseInt(u32, argv[i + 1], 10)) |_| {
                    i += 1;
                } else |_| {};
            } else if (eq(u8, name, "trace-diff") or eq(u8, name, "difftrace")) {
                trace_diff = true;
            } else if (eq(u8, name, "v") or eq(u8, name, "verbose")) {
                verbose = true;
            } else if (eq(u8, name, "why-not")) {
                why_not = true;
            } else if (eq(u8, name, "state")) {
                i += 1;
                if (i >= argv.len) return null;
                eval_state = argv[i];
            } else if (eq(u8, name, "require-lock")) {
                require_lock = true;
            } else if (eq(u8, name, "strict-pack")) {
                strict_pack = true;
            } else if (eq(u8, name, "no-witness")) {
                no_witness = true;
            } else if (eq(u8, name, "inductive")) {
                i += 1;
                if (i >= argv.len) return null;
                inductive_type = argv[i];
            } else if (eq(u8, name, "maxstates")) {
                i += 1;
                if (i >= argv.len) return null;
                max_states = std.fmt.parseInt(u64, argv[i], 10) catch return null;
            } else if (eq(u8, name, "maxdepth")) {
                i += 1;
                if (i >= argv.len) return null;
                max_depth = std.fmt.parseInt(u64, argv[i], 10) catch return null;
            } else if (eq(u8, name, "budget")) {
                i += 1;
                if (i >= argv.len) return null;
                const bval = std.fmt.parseFloat(f64, argv[i]) catch return null;
                if (!std.math.isFinite(bval) or bval < 0 or bval >= 1e9) return null;
                budget = bval;
            } else if (eq(u8, name, "timeout")) {
                i += 1;
                if (i >= argv.len) return null;
                const tval = std.fmt.parseFloat(f64, argv[i]) catch return null;
                if (!std.math.isFinite(tval) or tval < 0 or tval >= 1e9) return null;
                timeout = tval;
            } else if (eq(u8, name, "maxmem")) {
                i += 1;
                if (i >= argv.len) return null;
                max_mem = argv[i];
            } else if (eq(u8, name, "seed")) {
                i += 1;
                if (i >= argv.len) return null;
                seed = std.fmt.parseInt(u64, argv[i], 10) catch @bitCast(std.fmt.parseInt(i64, argv[i], 10) catch return null);
            } else {
                // Unknown or ineligible flag -> let full CLI handle error reporting / special behavior.
                return null;
            }
        }

        if (spec == null) return null;
        if (cmd == .check_cmd and paths > 1) return null;
        if (cmd == .eval_cmd and eval_expr == null) return null;

        const max_mem_bytes: ?u64 = if (max_mem) |ms|
            rt.parseMemLimit(self.io, ms) catch return null
        else
            null;

        return switch (cmd) {
            .check_cmd => try self.execCheck(scratch, .{
                .spec = spec.?,
                .cfg_path = cfg_path,
                .profile = profile,
                .const_overrides = const_overrides.items,
                .inv_overrides = inv_overrides.items,
                .search_paths = inc_paths.items,
                .workers = workers,
                .no_deadlock = no_deadlock,
                .seed = seed,
                .auto_symmetry = auto_sym,
                .auto_canonicalize = auto_canon,
                .por = por,
                .fast = fast,
                .coverage = coverage,
                .trace_diff = trace_diff,
                .max_states = max_states,
                .max_depth = max_depth,
                .budget = budget,
                .timeout = timeout,
                .max_mem_bytes = max_mem_bytes,
                .no_vm = no_vm_env,
                .mode = if (coverage) .interp else mode,
                .require_lock = require_lock,
                .strict_pack = strict_pack,
                .no_witness = no_witness,
                .inductive_type = inductive_type,
                .json = json,
                .verbose = verbose,
            }),
            .eval_cmd => try self.execEval(scratch, .{
                .spec = spec.?,
                .expr = eval_expr.?,
                .state = eval_state,
                .cfg_path = cfg_path,
                .profile = profile,
                .const_overrides = const_overrides.items,
                .search_paths = inc_paths.items,
                .why_not = why_not,
                .json = json,
            }),
            .lint_cmd => try self.execLint(scratch, .{
                .spec = spec.?,
                .cfg_path = cfg_path,
                .profile = profile,
                .const_overrides = const_overrides.items,
                .search_paths = inc_paths.items,
                .json = json,
            }),
            .inspect_cmd => try self.execInspect(scratch, .{
                .spec = spec.?,
                .cfg_path = cfg_path,
                .const_overrides = const_overrides.items,
                .search_paths = inc_paths.items,
                .json = json,
            }),
        };
    }
};

fn isKnownBasicOpt(nm: []const u8) bool {
    const list = [_][]const u8{
        "config",      "profile",       "const",             "D",         "inv",      "I",
        "workers",     "json",          "deadlock",          "interp",    "compiled", "deterministic",
        "reduce",      "auto-symmetry", "auto-canonicalize", "por",       "coverage", "trace-diff",
        "difftrace",   "v",             "verbose",           "why-not",   "state",    "require-lock",
        "strict-pack", "no-witness",    "inductive",         "maxstates", "maxdepth", "budget",
        "timeout",     "maxmem",        "seed",              "no-daemon",
    };
    for (list) |k| if (std.mem.eql(u8, nm, k)) return true;
    return std.mem.startsWith(u8, nm, "reduce=");
}

fn writeCheckText(
    a: std.mem.Allocator,
    w: *std.Io.Writer,
    p: *const E.Program,
    spath: []const u8,
    res: check.Result,
    coverage: bool,
    trace_diff: bool,
    ind_ok: bool,
    is_cti: bool,
    secs: f64,
) !void {
    const module = &p.m;
    if (ind_ok) {
        try w.print("Inductive check completed. All 1-step transitions preserve the invariant.\n", .{});
    } else switch (res.outcome) {
        .ok => try w.print("Model checking completed. No error has been found.\n", .{}),
        .invariant, .deadlock => {
            if (res.outcome == .invariant) {
                if (is_cti) {
                    try w.print("Error: Inductive invariant {s} is violated (CTI).\n", .{res.bad_invariant});
                } else {
                    try w.print("Error: Invariant {s} is violated.\n", .{res.bad_invariant});
                }
            } else {
                try w.print("Error: Deadlock reached.\n", .{});
            }
            if (res.trace) |trace| {
                try w.print("Error: The behavior up to this point is:\n", .{});
                if (trace_diff) try format.printTraceDiff(a, w, p, trace, res.trace_labels) else try format.printTraceText(a, w, p, trace, res.trace_labels);
            } else if (res.bad_state) |bs| {
                try w.print("The violating state (depth {d}):\n", .{res.depth + 1});
                for (bs, module.variables) |v, name| {
                    try w.print("/\\ {s} = ", .{name});
                    try V.format(v, p.intern.names.items, w);
                    try w.print("\n", .{});
                }
            }
        },
        .property => {
            switch (res.prop_kind) {
                .action_box => try w.print("Error: Action property {s} is violated.\nError: The behavior up to this point is:\n\n", .{res.bad_invariant}),
                .init_pred => try w.print("Error: Property {s} is violated by the initial state.\nError: The behavior up to this point is:\n\n", .{res.bad_invariant}),
                .recoverable => try w.print("Error: Recoverability property {s} is violated (unrecoverable state reached).\nError: The behavior up to this point is:\n\n", .{res.bad_invariant}),
                .within_leadsto, .within_eventually => try w.print("Error: Step-bounded deadline property {s} is violated.\nError: The behavior up to this point is:\n\n", .{res.bad_invariant}),
                else => try w.print("Error: Temporal properties were violated.\nProperty {s} is violated.\n\nError: The following behavior constitutes a counter-example:\n\n", .{res.bad_invariant}),
            }
            if (trace_diff) {
                try format.printTraceDiff(a, w, p, res.trace.?, res.trace_labels);
            } else {
                for (res.trace.?, 0..) |st, k| {
                    try w.print("State {d}: {s}\n", .{ k + 1, if (k == 0) "<Initial predicate>" else "<Next>" });
                    for (st, module.variables) |v, name| {
                        try w.print("/\\ {s} = ", .{name});
                        try V.format(v, p.intern.names.items, w);
                        try w.print("\n", .{});
                    }
                    try w.print("\n", .{});
                }
            }
            if (res.back_to) |k| try w.print("Back to state {d}: <Next>\n\n", .{k + 1});
            if (res.stutter) try w.print("Stuttering\n\n", .{});
            if (res.jumped) try w.print("Note: {s}.\n\n", .{rt.jumped_note});
        },
        .budget, .bound => {
            if (res.outcome == .bound and res.bound == .maxmem) {
                var pbuf: [32]u8 = undefined;
                var mbuf: [32]u8 = undefined;
                try w.print("Search stopped early (-maxmem {s} reached, RSS {s}): no error was found in the states explored so far, but not every state was explored.\n", .{ rt.formatMemBytes(&mbuf, res.max_mem_bytes), rt.formatMemBytes(&pbuf, res.peak_rss_bytes) });
            } else {
                const why = switch (res.bound) {
                    .maxstates => "-maxstates reached",
                    .maxdepth => "-maxdepth reached",
                    .timeout => "-timeout reached",
                    .maxmem => "-maxmem reached",
                    .none => "over the -budget",
                };
                try w.print("Search stopped early ({s}): no error was found in the states explored so far, but not every state was explored.\n", .{why});
            }
        },
        .eval_error => {
            const fl = ast.fileLine(p.src_files, spath, res.err_line);
            try w.print("Error: {s}:{d}: {s}\n", .{ fl.file, fl.line, res.err_msg });
            if (res.trace) |trace| {
                try w.print("Error: The error happened while expanding the last state of this behavior:\n", .{});
                if (trace_diff) try format.printTraceDiff(a, w, p, trace, res.trace_labels) else try format.printTraceText(a, w, p, trace, res.trace_labels);
            }
        },
    }
    if (coverage) {
        var never: std.ArrayList([]const u8) = .empty;
        const lines = try format.coverageReport(a, p, res, &never);
        try w.print("The coverage statistics (per action: distinct new states found, successors generated):\n", .{});
        for (lines) |l| try w.print("  <{s}>: {d} new, {d} generated\n", .{ l.name, l.distinct, l.generated });
        for (never.items) |nm| try w.print("Warning: action <{s}> was never enabled (it produced no successor state).\n", .{nm});
    }
    try w.print("{d} states generated, {d} distinct states found, {d} states left on queue.\n", .{ res.generated, res.distinct, res.queue_left });
    try w.print("The depth of the complete state graph search is {d}.\n", .{res.depth});
    const rate: f64 = if (secs > 0) @as(f64, @floatFromInt(res.generated)) / secs / 1e6 else 0;
    try w.print("Finished in {d:.2} s ({d:.1} M states/s).\n", .{ secs, rate });
}

// ============================================================ Content-Hash Keys & Deps

fn sha256Bytes(data: []const u8) [32]u8 {
    var dg: [32]u8 = undefined;
    std.crypto.hash.sha2.Sha256.hash(data, &dg, .{});
    return dg;
}

fn hashOptStr(sha: *std.crypto.hash.sha2.Sha256, s: ?[]const u8) void {
    if (s) |x| {
        sha.update(&.{1});
        sha.update(x);
        sha.update(&.{0});
    } else {
        sha.update(&.{0});
    }
}

fn hashStrList(sha: *std.crypto.hash.sha2.Sha256, list: []const []const u8) void {
    var lenbuf: [8]u8 = undefined;
    std.mem.writeInt(u64, &lenbuf, list.len, .little);
    sha.update(&lenbuf);
    for (list) |item| {
        sha.update(item);
        sha.update(&.{0});
    }
}

fn buildCheckKey(cwd_path: []const u8, req: CheckReq) [32]u8 {
    var sha = std.crypto.hash.sha2.Sha256.init(.{});
    sha.update("check\x00");
    sha.update(cwd_path);
    sha.update("\x00");
    sha.update(req.spec);
    sha.update("\x00");
    hashOptStr(&sha, req.cfg_path);
    hashOptStr(&sha, req.cfg_content);
    hashOptStr(&sha, req.profile);
    hashOptStr(&sha, req.inductive_type);
    hashStrList(&sha, req.const_overrides);
    hashStrList(&sha, req.inv_overrides);
    hashStrList(&sha, req.search_paths);
    sha.update(&.{
        @intFromBool(req.no_deadlock),
        @intFromBool(req.auto_symmetry),
        @intFromBool(req.auto_canonicalize),
        @intFromBool(req.por),
        @intFromBool(req.require_lock),
        @intFromBool(req.strict_pack),
    });
    var dg: [32]u8 = undefined;
    sha.final(&dg);
    return dg;
}

fn buildEvalKey(cwd_path: []const u8, req: EvalReq) [32]u8 {
    var sha = std.crypto.hash.sha2.Sha256.init(.{});
    sha.update("eval\x00");
    sha.update(cwd_path);
    sha.update("\x00");
    sha.update(req.spec);
    sha.update("\x00");
    sha.update(req.expr);
    sha.update("\x00");
    hashOptStr(&sha, req.state);
    hashOptStr(&sha, req.cfg_path);
    hashOptStr(&sha, req.cfg_content);
    hashOptStr(&sha, req.profile);
    hashStrList(&sha, req.const_overrides);
    hashStrList(&sha, req.search_paths);
    sha.update(&.{ @intFromBool(req.why_not), @intFromBool(req.json) });
    var dg: [32]u8 = undefined;
    sha.final(&dg);
    return dg;
}

fn buildLintKey(cwd_path: []const u8, req: LintReq) [32]u8 {
    var sha = std.crypto.hash.sha2.Sha256.init(.{});
    sha.update("lint\x00");
    sha.update(cwd_path);
    sha.update("\x00");
    sha.update(req.spec);
    sha.update("\x00");
    hashOptStr(&sha, req.cfg_path);
    hashOptStr(&sha, req.cfg_content);
    hashOptStr(&sha, req.profile);
    hashStrList(&sha, req.const_overrides);
    hashStrList(&sha, req.search_paths);
    sha.update(&.{@intFromBool(req.json)});
    var dg: [32]u8 = undefined;
    sha.final(&dg);
    return dg;
}

fn buildInspectKey(cwd_path: []const u8, req: InspectReq) [32]u8 {
    var sha = std.crypto.hash.sha2.Sha256.init(.{});
    sha.update("inspect\x00");
    sha.update(cwd_path);
    sha.update("\x00");
    sha.update(req.spec);
    sha.update("\x00");
    hashOptStr(&sha, req.cfg_path);
    hashOptStr(&sha, req.cfg_content);
    hashStrList(&sha, req.const_overrides);
    hashStrList(&sha, req.search_paths);
    sha.update(&.{@intFromBool(req.json)});
    var dg: [32]u8 = undefined;
    sha.final(&dg);
    return dg;
}

fn validateDeps(io: std.Io, scratch: std.mem.Allocator, deps: []const DepFile) bool {
    const cwd = std.Io.Dir.cwd();
    for (deps) |dep| {
        if (dep.sha256) |want| {
            const bytes = cwd.readFileAlloc(io, dep.path, scratch, .limited(1 << 26)) catch return false;
            const got = sha256Bytes(bytes);
            if (!std.mem.eql(u8, &want, &got)) return false;
        } else {
            // Optional file did not exist when cached; invalidate if it now exists.
            if (cache.exists(io, dep.path)) return false;
        }
    }
    return true;
}

fn appendUniquePath(a: std.mem.Allocator, list: *std.ArrayList([]const u8), path: []const u8) !void {
    if (path.len == 0 or std.mem.eql(u8, path, "<stdin>")) return;
    for (list.items) |existing| if (std.mem.eql(u8, existing, path)) return;
    try list.append(a, path);
}

fn collectPrepDepPaths(
    scratch: std.mem.Allocator,
    pr: *const Prep,
    spec_arg: []const u8,
    cfg_arg: ?[]const u8,
) ![]const []const u8 {
    var paths: std.ArrayList([]const u8) = .empty;
    try appendUniquePath(scratch, &paths, pr.spath);
    if (pr.cpath.len > 0 and !std.mem.eql(u8, pr.cpath, pr.spath)) {
        try appendUniquePath(scratch, &paths, pr.cpath);
    }
    if (cfg_arg) |ca| try appendUniquePath(scratch, &paths, ca);
    for (pr.p.src_files) |sf| try appendUniquePath(scratch, &paths, sf.path);
    if (pr.tlz_checked) |cs| {
        if (cs.laws_path) |lp| {
            try appendUniquePath(scratch, &paths, lp);
            const llp = try lock.lockPathFor(scratch, lp);
            try appendUniquePath(scratch, &paths, llp);
        }
        const slp = try lock.lockPathFor(scratch, cs.spec_path);
        try appendUniquePath(scratch, &paths, slp);
    }
    if (pr.lock_status) |lst| try appendUniquePath(scratch, &paths, lst.lock_path);
    _ = spec_arg;
    return paths.items;
}

fn snapshotDeps(
    ea: std.mem.Allocator,
    io: std.Io,
    scratch: std.mem.Allocator,
    raw_paths: []const []const u8,
) ![]const DepFile {
    const cwd = std.Io.Dir.cwd();
    var unique: std.ArrayList([]const u8) = .empty;
    for (raw_paths) |p| try appendUniquePath(scratch, &unique, p);

    const out = try ea.alloc(DepFile, unique.items.len);
    for (unique.items, out) |p, *dst| {
        const dup_p = try ea.dupe(u8, p);
        if (cwd.readFileAlloc(io, p, scratch, .limited(1 << 26))) |bytes| {
            dst.* = .{ .path = dup_p, .sha256 = sha256Bytes(bytes) };
        } else |_| {
            dst.* = .{ .path = dup_p, .sha256 = null };
        }
    }
    return out;
}

fn collectPrepDeps(
    ea: std.mem.Allocator,
    io: std.Io,
    scratch: std.mem.Allocator,
    pr: *const Prep,
    spec_arg: []const u8,
    cfg_arg: ?[]const u8,
    has_inline_cfg: bool,
) ![]const DepFile {
    const paths = try collectPrepDepPaths(scratch, pr, spec_arg, if (has_inline_cfg) null else cfg_arg);
    return snapshotDeps(ea, io, scratch, paths);
}

// ============================================================ Daemon Eligibility

/// Returns `true` when the CLI argv can potentially be routed to a running
/// local daemon. Never auto-spawns a daemon and skips flags that stream,
/// read stdin, compile binaries, or invoke non-cached subcommands.
pub fn isArgvEligible(argv: []const []const u8) bool {
    if (argv.len == 0) return false;
    const first = argv[0];
    // Reject non-eligible subcommands immediately.
    const skip_cmds = [_][]const u8{
        "sim",   "conform",     "audit", "explain", "viz",     "studio",
        "lock",  "lock-status", "fmt",   "mbt",     "testgen", "diff",
        "guide", "mcp",         "cache", "version", "daemon",
    };
    for (skip_cmds) |sc| if (std.mem.eql(u8, first, sc)) return false;

    var i: usize = 0;
    if (std.mem.eql(u8, first, "check") or std.mem.eql(u8, first, "eval") or std.mem.eql(u8, first, "lint") or std.mem.eql(u8, first, "inspect")) {
        i = 1;
    }
    var end_opts = false;
    while (i < argv.len) : (i += 1) {
        const x = argv[i];
        if (!end_opts and std.mem.eql(u8, x, "--")) {
            end_opts = true;
            continue;
        }
        if (end_opts) continue;
        if (x.len < 2 or x[0] != '-') continue;
        const name = if (std.mem.startsWith(u8, x, "--")) x[2..] else x[1..];
        const eq = std.mem.eql;
        if (eq(u8, name, "no-daemon") or eq(u8, name, "compiled") or eq(u8, name, "verdict") or
            eq(u8, name, "emit-tla") or eq(u8, name, "emit-zig") or eq(u8, name, "dumpTrace") or
            eq(u8, name, "simulate") or eq(u8, name, "progress") or eq(u8, name, "json=stream") or
            eq(u8, name, "help") or eq(u8, name, "h") or eq(u8, name, "version"))
        {
            return false;
        }
        if (eq(u8, name, "config")) {
            if (i + 1 < argv.len and eq(u8, argv[i + 1], "-")) return false;
            i += 1;
        } else if (eq(u8, name, "profile") or eq(u8, name, "const") or eq(u8, name, "D") or
            eq(u8, name, "inv") or eq(u8, name, "I") or eq(u8, name, "workers") or
            eq(u8, name, "state") or eq(u8, name, "inductive") or eq(u8, name, "maxstates") or
            eq(u8, name, "maxdepth") or eq(u8, name, "budget") or eq(u8, name, "timeout") or
            eq(u8, name, "maxmem") or eq(u8, name, "seed"))
        {
            i += 1;
        }
    }
    return true;
}

pub fn envDisablesDaemon(env: *const std.process.Environ.Map) bool {
    const v = env.get("TLZ_NO_DAEMON") orelse return false;
    return std.mem.eql(u8, v, "1") or std.ascii.eqlIgnoreCase(v, "true");
}

// ============================================================ Daemon State & Wire Protocol

const StateInfo = struct {
    version: []const u8,
    exe_fp: []const u8,
    pid: i32,
    port: u16,
    token: []const u8,
    idle_timeout_secs: u64,
};

fn statePath(a: std.mem.Allocator, cache_dir: []const u8) ![]const u8 {
    return std.fmt.allocPrint(a, "{s}/daemon.json", .{cache_dir});
}

fn exeFingerprintHex(a: std.mem.Allocator, io: std.Io) ?[32]u8 {
    const fp = cache.selfExeFingerprint(a, io) orelse return null;
    var out: [32]u8 = undefined;
    cache.hex(&out, &fp);
    return out;
}

fn writeStateAtomic(a: std.mem.Allocator, io: std.Io, cache_dir: []const u8, info: StateInfo) !void {
    const cwd = std.Io.Dir.cwd();
    cwd.createDirPath(io, cache_dir) catch {};
    const final_path = try statePath(a, cache_dir);
    var rs: [8]u8 = undefined;
    cache.randomSuffix(io, &rs);
    const tmp_path = try std.fmt.allocPrint(a, "{s}/daemon.json.tmp.{s}", .{ cache_dir, rs });

    var buf: std.Io.Writer.Allocating = .init(a);
    const w = &buf.writer;
    try w.writeAll("{\"version\":");
    try rt.jsonStr(w, info.version);
    try w.writeAll(",\"exeFingerprint\":");
    try rt.jsonStr(w, info.exe_fp);
    try w.print(",\"pid\":{d},\"port\":{d},\"token\":", .{ info.pid, info.port });
    try rt.jsonStr(w, info.token);
    try w.print(",\"idleTimeoutSecs\":{d}}}\n", .{info.idle_timeout_secs});

    const f = try cwd.createFile(io, tmp_path, .{ .truncate = true });
    errdefer {
        f.close(io);
        cwd.deleteFile(io, tmp_path) catch {};
    }
    if (builtin.os.tag != .windows) {
        f.setPermissions(io, std.Io.File.Permissions.fromMode(0o600)) catch {};
    }
    var wbuf: [1024]u8 = undefined;
    var fw = f.writer(io, &wbuf);
    try fw.interface.writeAll(buf.written());
    try fw.interface.flush();
    f.close(io);
    try cwd.rename(tmp_path, cwd, final_path, io);
}

fn readState(a: std.mem.Allocator, io: std.Io, cache_dir: []const u8) ?StateInfo {
    const path = statePath(a, cache_dir) catch return null;
    const raw = std.Io.Dir.cwd().readFileAlloc(io, path, a, .limited(64 * 1024)) catch return null;
    const parsed = std.json.parseFromSlice(J, a, raw, .{}) catch return null;
    if (parsed.value != .object) return null;
    const obj = parsed.value.object;
    const ver = jStr(obj, "version") orelse return null;
    const fp = jStr(obj, "exeFingerprint") orelse return null;
    const pid_i = jInt(obj, "pid") orelse return null;
    const port_i = jInt(obj, "port") orelse return null;
    const tok = jStr(obj, "token") orelse return null;
    const idle_i = jInt(obj, "idleTimeoutSecs") orelse @as(i64, @intCast(default_idle_secs));
    if (port_i <= 0 or port_i > 65535) return null;
    return .{
        .version = ver,
        .exe_fp = fp,
        .pid = @intCast(pid_i),
        .port = @intCast(port_i),
        .token = tok,
        .idle_timeout_secs = if (idle_i > 0) @intCast(idle_i) else default_idle_secs,
    };
}

fn removeStateFile(a: std.mem.Allocator, io: std.Io, cache_dir: []const u8) void {
    const path = statePath(a, cache_dir) catch return;
    std.Io.Dir.cwd().deleteFile(io, path) catch {};
}

fn jStr(obj: std.json.ObjectMap, k: []const u8) ?[]const u8 {
    const v = obj.get(k) orelse return null;
    return if (v == .string) v.string else null;
}

fn jInt(obj: std.json.ObjectMap, k: []const u8) ?i64 {
    const v = obj.get(k) orelse return null;
    return if (v == .integer) v.integer else null;
}

fn jBool(obj: std.json.ObjectMap, k: []const u8) bool {
    const v = obj.get(k) orelse return false;
    return v == .bool and v.bool;
}

fn rpcCall(a: std.mem.Allocator, io: std.Io, port: u16, req_line: []const u8) ?[]const u8 {
    const addr: std.Io.net.IpAddress = .{ .ip4 = std.Io.net.Ip4Address.loopback(port) };
    var stream = addr.connect(io, .{ .mode = .stream }) catch return null;
    defer stream.close(io);

    var wbuf: [16 * 1024]u8 = undefined;
    var sw = stream.writer(io, &wbuf);
    sw.interface.writeAll(req_line) catch return null;
    sw.interface.writeByte('\n') catch return null;
    sw.interface.flush() catch return null;

    var rbuf: [64 * 1024]u8 = undefined;
    var sr = stream.reader(io, &rbuf);
    var resp: std.Io.Writer.Allocating = .init(a);
    _ = sr.interface.streamDelimiter(&resp.writer, '\n') catch return null;
    if (resp.written().len == 0) return null;
    return resp.written();
}

fn readLineAlloc(a: std.mem.Allocator, r: *std.Io.Reader) !?[]const u8 {
    var out: std.Io.Writer.Allocating = .init(a);
    const n = r.streamDelimiter(&out.writer, '\n') catch |e| switch (e) {
        error.EndOfStream => return if (out.written().len > 0) out.written() else null,
        else => return e,
    };
    _ = n;
    _ = r.takeByte() catch {};
    return out.written();
}

fn tokenMatches(want: []const u8, got: []const u8) bool {
    if (want.len != 32 or got.len != 32) return false;
    return std.crypto.timing_safe.eql([32]u8, want[0..32].*, got[0..32].*);
}

fn currentPid() i32 {
    if (builtin.os.tag == .linux) return @intCast(std.os.linux.getpid());
    if (builtin.link_libc and builtin.os.tag != .windows) return @intCast(std.c.getpid());
    return 0;
}

const ServerCtx = struct {
    io: std.Io,
    cache_dir: []const u8,
    token: [32]u8,
    idle_secs: u64,
    started_ns: i96,
    last_activity_ns: std.atomic.Value(i64),
    in_flight: std.atomic.Value(u32) = .init(0),
    stopping: std.atomic.Value(bool) = .init(false),
    engine: *WarmEngine,

    fn touch(self: *ServerCtx) void {
        const now: i64 = @truncate(std.Io.Timestamp.now(self.io, .awake).nanoseconds);
        self.last_activity_ns.store(now, .release);
    }
};

fn idleWatchdog(ctx: *ServerCtx) void {
    const idle_ns: i64 = @intCast(ctx.idle_secs *| 1_000_000_000);
    while (!ctx.stopping.load(.acquire)) {
        ctx.io.sleep(std.Io.Duration.fromMilliseconds(500), .awake) catch {};
        if (ctx.stopping.load(.acquire)) break;
        if (ctx.in_flight.load(.acquire) > 0) continue;
        const now: i64 = @truncate(std.Io.Timestamp.now(ctx.io, .awake).nanoseconds);
        const last = ctx.last_activity_ns.load(.acquire);
        if (now - last >= idle_ns) {
            ctx.stopping.store(true, .release);
            removeStateFile(std.heap.page_allocator, ctx.io, ctx.cache_dir);
            std.process.exit(0);
        }
    }
}

fn writeStatusJson(w: *std.Io.Writer, ctx: *ServerCtx, port: u16, already_running: ?bool) !void {
    const st = ctx.engine.stats();
    const now_ns = std.Io.Timestamp.now(ctx.io, .awake).nanoseconds;
    const uptime_s = @as(f64, @floatFromInt(@max(0, now_ns - ctx.started_ns))) / 1e9;
    try w.print(
        "{{\"status\":\"ok\",\"running\":true,\"pid\":{d},\"port\":{d},\"uptimeSecs\":{d:.3},\"requests\":{d},\"cacheHits\":{d},\"specHits\":{d},\"resultHits\":{d},\"cachedSpecs\":{d},\"cachedResults\":{d},\"rssBytes\":{d},\"idleTimeoutSecs\":{d}",
        .{
            currentPid(),
            port,
            uptime_s,
            st.requests,
            st.cache_hits,
            st.spec_hits,
            st.result_hits,
            st.cached_specs,
            st.cached_results,
            st.rss_bytes,
            ctx.idle_secs,
        },
    );
    if (already_running) |ar| try w.print(",\"alreadyRunning\":{}", .{ar});
    try format.jsonTail(w);
    try w.writeAll("}\n");
}

pub fn runServe(io: std.Io, env: *const std.process.Environ.Map, idle_secs: u64) !u8 {
    const pa = std.heap.page_allocator;
    const cache_dir = try cache.cacheDir(pa, io, env);
    const exe_fp = exeFingerprintHex(pa, io) orelse return 1;

    var tok_bytes: [16]u8 = undefined;
    io.random(&tok_bytes);
    var token: [32]u8 = undefined;
    cache.hex(&token, &tok_bytes);

    var engine = WarmEngine.init(pa, io);
    defer engine.deinit();

    const addr: std.Io.net.IpAddress = .{ .ip4 = std.Io.net.Ip4Address.loopback(0) };
    var server = try addr.listen(io, .{ .reuse_address = true });
    defer server.deinit(io);
    const port = server.socket.address.getPort();

    const started_ns = std.Io.Timestamp.now(io, .awake).nanoseconds;
    var ctx = ServerCtx{
        .io = io,
        .cache_dir = cache_dir,
        .token = token,
        .idle_secs = if (idle_secs > 0) idle_secs else default_idle_secs,
        .started_ns = started_ns,
        .last_activity_ns = .init(@truncate(started_ns)),
        .engine = &engine,
    };

    try writeStateAtomic(pa, io, cache_dir, .{
        .version = rt.version,
        .exe_fp = &exe_fp,
        .pid = currentPid(),
        .port = port,
        .token = &token,
        .idle_timeout_secs = ctx.idle_secs,
    });
    defer removeStateFile(pa, io, cache_dir);

    const wd_thread = std.Thread.spawn(.{}, idleWatchdog, .{&ctx}) catch null;
    defer {
        ctx.stopping.store(true, .release);
        if (wd_thread) |t| t.join();
    }

    const orig_cwd = std.process.currentPathAlloc(io, pa) catch "";
    defer if (orig_cwd.len > 0) pa.free(orig_cwd);

    while (!ctx.stopping.load(.acquire)) {
        var stream = server.accept(io) catch continue;
        defer stream.close(io);
        ctx.touch();

        var arena = std.heap.ArenaAllocator.init(pa);
        defer arena.deinit();
        const a = arena.allocator();

        var rbuf: [16 * 1024]u8 = undefined;
        var wbuf: [16 * 1024]u8 = undefined;
        var sr = stream.reader(io, &rbuf);
        var sw = stream.writer(io, &wbuf);

        const line = (readLineAlloc(a, &sr.interface) catch continue) orelse continue;
        const parsed = std.json.parseFromSlice(J, a, line, .{}) catch {
            sw.interface.writeAll("{\"status\":\"error\",\"message\":\"invalid json\"}\n") catch {};
            sw.interface.flush() catch {};
            continue;
        };
        if (parsed.value != .object) continue;
        const obj = parsed.value.object;
        const tok = jStr(obj, "token") orelse "";
        if (!tokenMatches(&ctx.token, tok)) {
            sw.interface.writeAll("{\"status\":\"error\",\"message\":\"unauthorized\"}\n") catch {};
            sw.interface.flush() catch {};
            continue;
        }
        const op = jStr(obj, "op") orelse "";
        if (std.mem.eql(u8, op, "status") or std.mem.eql(u8, op, "ping")) {
            var out: std.Io.Writer.Allocating = .init(a);
            writeStatusJson(&out.writer, &ctx, port, null) catch continue;
            sw.interface.writeAll(out.written()) catch {};
            sw.interface.flush() catch {};
        } else if (std.mem.eql(u8, op, "shutdown")) {
            sw.interface.writeAll("{\"status\":\"ok\",\"stopping\":true}\n") catch {};
            sw.interface.flush() catch {};
            ctx.stopping.store(true, .release);
            removeStateFile(pa, io, cache_dir);
            break;
        } else if (std.mem.eql(u8, op, "run")) {
            _ = ctx.in_flight.fetchAdd(1, .acq_rel);
            defer _ = ctx.in_flight.fetchSub(1, .acq_rel);
            ctx.touch();

            const req_cwd = jStr(obj, "cwd") orelse "";
            const no_vm_env = jBool(obj, "noVm");
            const tla_lib = jStr(obj, "tlaLibrary");
            const max_mem_env = jStr(obj, "maxMemEnv");

            var argv_list: std.ArrayList([]const u8) = .empty;
            if (obj.get("argv")) |av| if (av == .array) {
                for (av.array.items) |it| {
                    if (it == .string) argv_list.append(a, it.string) catch {};
                }
            };

            var chdir_ok = true;
            if (req_cwd.len > 0) {
                std.process.setCurrentPath(io, req_cwd) catch {
                    chdir_ok = false;
                };
            }
            defer if (orig_cwd.len > 0) {
                std.process.setCurrentPath(io, orig_cwd) catch {};
            };

            var out: std.Io.Writer.Allocating = .init(a);
            const ow = &out.writer;
            const res_opt = if (chdir_ok)
                engine.execArgv(a, argv_list.items, no_vm_env, tla_lib, max_mem_env) catch null
            else
                null;
            if (res_opt) |r| {
                ow.print("{{\"status\":\"ok\",\"handled\":true,\"exitCode\":{d},\"cacheHit\":{},\"stdout\":", .{ r.exit_code, r.cache_hit }) catch continue;
                rt.jsonStr(ow, r.stdout) catch continue;
                ow.writeAll(",\"stderr\":") catch continue;
                rt.jsonStr(ow, r.stderr) catch continue;
                ow.writeAll("}\n") catch continue;
            } else {
                ow.writeAll("{\"status\":\"ok\",\"handled\":false}\n") catch continue;
            }
            sw.interface.writeAll(out.written()) catch {};
            sw.interface.flush() catch {};
            ctx.touch();
        } else {
            sw.interface.writeAll("{\"status\":\"error\",\"message\":\"unknown op\"}\n") catch {};
            sw.interface.flush() catch {};
        }
    }
    return 0;
}

// ============================================================ Client & Subcommands

pub const ClientResult = struct {
    exit_code: u8,
    stdout: []const u8,
    stderr: []const u8,
};

/// Attempts to route an eligible CLI invocation to an already-running local
/// daemon matching this binary's version and fingerprint. Silently returns
/// `null` on any miss/mismatch/failure so the CLI falls back transparently.
pub fn tryClientRun(
    a: std.mem.Allocator,
    io: std.Io,
    env: *const std.process.Environ.Map,
    argv: []const []const u8,
) ?ClientResult {
    if (envDisablesDaemon(env)) return null;
    if (!isArgvEligible(argv)) return null;

    const cache_dir = cache.cacheDir(a, io, env) catch return null;
    const st = readState(a, io, cache_dir) orelse return null;
    if (!std.mem.eql(u8, st.version, rt.version)) return null;
    const my_fp = exeFingerprintHex(a, io) orelse return null;
    if (!std.mem.eql(u8, st.exe_fp, &my_fp)) return null;

    const cwd_path = std.process.currentPathAlloc(io, a) catch return null;
    const no_vm = if (env.get("TLZ_NO_VM")) |v| (v.len > 0 and !std.mem.eql(u8, v, "0")) else false;
    const tla_lib = env.get("TLA_LIBRARY");
    const max_mem_env = env.get("TLZ_MAXMEM");

    var req: std.Io.Writer.Allocating = .init(a);
    const rw = &req.writer;
    rw.writeAll("{\"token\":") catch return null;
    rt.jsonStr(rw, st.token) catch return null;
    rw.writeAll(",\"op\":\"run\",\"cwd\":") catch return null;
    rt.jsonStr(rw, cwd_path) catch return null;
    rw.print(",\"noVm\":{}", .{no_vm}) catch return null;
    if (tla_lib) |tl| {
        rw.writeAll(",\"tlaLibrary\":") catch return null;
        rt.jsonStr(rw, tl) catch return null;
    }
    if (max_mem_env) |mm| {
        rw.writeAll(",\"maxMemEnv\":") catch return null;
        rt.jsonStr(rw, mm) catch return null;
    }
    rw.writeAll(",\"argv\":[") catch return null;
    for (argv, 0..) |arg, idx| {
        if (idx > 0) rw.writeByte(',') catch return null;
        rt.jsonStr(rw, arg) catch return null;
    }
    rw.writeAll("]}") catch return null;

    const resp = rpcCall(a, io, st.port, req.written()) orelse return null;
    const parsed = std.json.parseFromSlice(J, a, resp, .{}) catch return null;
    if (parsed.value != .object) return null;
    const obj = parsed.value.object;
    if (!jBool(obj, "handled")) return null;
    const code_i = jInt(obj, "exitCode") orelse return null;
    return .{
        .exit_code = @intCast(std.math.clamp(code_i, 0, 255)),
        .stdout = jStr(obj, "stdout") orelse "",
        .stderr = jStr(obj, "stderr") orelse "",
    };
}

fn pingDaemon(a: std.mem.Allocator, io: std.Io, st: StateInfo) ?[]const u8 {
    var req: std.Io.Writer.Allocating = .init(a);
    req.writer.writeAll("{\"token\":") catch return null;
    rt.jsonStr(&req.writer, st.token) catch return null;
    req.writer.writeAll(",\"op\":\"status\"}") catch return null;
    const resp = rpcCall(a, io, st.port, req.written()) orelse return null;
    const parsed = std.json.parseFromSlice(J, a, resp, .{}) catch return null;
    if (parsed.value != .object) return null;
    if (!jBool(parsed.value.object, "running")) return null;
    return resp;
}

fn printDaemonHelp(io: std.Io) !u8 {
    var buf: [1024]u8 = undefined;
    var fw = std.Io.File.stdout().writerStreaming(io, &buf);
    try fw.interface.writeAll(
        \\Usage:
        \\  tlz daemon start [-idle SECS] [-json]   start the warm local daemon (default idle: 600s)
        \\  tlz daemon status [-json]               show daemon status and cache stats
        \\  tlz daemon stop [-json]                 stop the running daemon
        \\
    );
    try fw.interface.flush();
    return 0;
}

pub fn runCmd(
    a: std.mem.Allocator,
    io: std.Io,
    env: *const std.process.Environ.Map,
    args: []const []const u8,
) !u8 {
    if (args.len == 0) return printDaemonHelp(io);
    const sub = args[0];
    if (std.mem.eql(u8, sub, "-h") or std.mem.eql(u8, sub, "-help") or std.mem.eql(u8, sub, "--help")) {
        return printDaemonHelp(io);
    }

    var json = false;
    var idle_secs: u64 = default_idle_secs;
    var i: usize = 1;
    while (i < args.len) : (i += 1) {
        const x = args[i];
        if (std.mem.eql(u8, x, "-json") or std.mem.eql(u8, x, "--json")) {
            json = true;
        } else if (std.mem.eql(u8, x, "-idle") or std.mem.eql(u8, x, "--idle")) {
            i += 1;
            if (i >= args.len) {
                const rep = Rep{ .a = a, .io = io, .json = json };
                return rep.fail("config", 151, "-idle needs a number of seconds", .{});
            }
            idle_secs = std.fmt.parseInt(u64, args[i], 10) catch {
                const rep = Rep{ .a = a, .io = io, .json = json };
                return rep.fail("config", 151, "-idle needs a positive integer number of seconds", .{});
            };
        } else {
            const rep = Rep{ .a = a, .io = io, .json = json };
            return rep.failAt("config", 151, .{ .hint = hint.didYouMean(a, x, &.{ "-json", "-idle" }) }, "unknown daemon option '{s}'", .{x});
        }
    }

    if (std.mem.eql(u8, sub, "serve")) {
        return runServe(io, env, idle_secs);
    }

    const cache_dir = try cache.cacheDir(a, io, env);
    var obuf: [4096]u8 = undefined;
    var fw = std.Io.File.stdout().writerStreaming(io, &obuf);
    const w = &fw.interface;

    if (std.mem.eql(u8, sub, "status")) {
        if (readState(a, io, cache_dir)) |st| {
            if (std.mem.eql(u8, st.version, rt.version)) {
                if (exeFingerprintHex(a, io)) |my_fp| {
                    if (std.mem.eql(u8, st.exe_fp, &my_fp)) {
                        if (pingDaemon(a, io, st)) |resp| {
                            if (json) {
                                try w.writeAll(resp);
                                try w.writeByte('\n');
                            } else {
                                const parsed = std.json.parseFromSlice(J, a, resp, .{}) catch unreachable;
                                const obj = parsed.value.object;
                                try w.print("tlz daemon running (pid={d}, port={d}, requests={d}, cacheHits={d}, cachedSpecs={d}, idle={d}s)\n", .{
                                    jInt(obj, "pid") orelse 0,
                                    jInt(obj, "port") orelse 0,
                                    jInt(obj, "requests") orelse 0,
                                    jInt(obj, "cacheHits") orelse 0,
                                    jInt(obj, "cachedSpecs") orelse 0,
                                    jInt(obj, "idleTimeoutSecs") orelse 0,
                                });
                            }
                            try w.flush();
                            return 0;
                        }
                    }
                }
            }
            removeStateFile(a, io, cache_dir);
        }
        if (json) {
            try w.writeAll("{\"status\":\"stopped\",\"running\":false");
            try format.jsonTail(w);
            try w.writeAll("}\n");
        } else {
            try w.writeAll("tlz daemon is not running\n");
        }
        try w.flush();
        return 0;
    }

    if (std.mem.eql(u8, sub, "stop")) {
        var was_running = false;
        if (readState(a, io, cache_dir)) |st| {
            if (pingDaemon(a, io, st) != null) {
                was_running = true;
                var req: std.Io.Writer.Allocating = .init(a);
                try req.writer.writeAll("{\"token\":");
                try rt.jsonStr(&req.writer, st.token);
                try req.writer.writeAll(",\"op\":\"shutdown\"}");
                _ = rpcCall(a, io, st.port, req.written());
                // Wait briefly until daemon releases the socket.
                var tries: usize = 0;
                while (tries < 50) : (tries += 1) {
                    if (pingDaemon(a, io, st) == null) break;
                    io.sleep(std.Io.Duration.fromMilliseconds(20), .awake) catch {};
                }
            }
            removeStateFile(a, io, cache_dir);
        }
        if (json) {
            try w.print("{{\"status\":\"ok\",\"running\":false,\"stopped\":true,\"wasRunning\":{}", .{was_running});
            try format.jsonTail(w);
            try w.writeAll("}\n");
        } else {
            if (was_running) {
                try w.writeAll("tlz daemon stopped\n");
            } else {
                try w.writeAll("tlz daemon was not running\n");
            }
        }
        try w.flush();
        return 0;
    }

    if (std.mem.eql(u8, sub, "start")) {
        // Check if a matching daemon is already running.
        if (readState(a, io, cache_dir)) |st| {
            if (std.mem.eql(u8, st.version, rt.version)) {
                if (exeFingerprintHex(a, io)) |my_fp| {
                    if (std.mem.eql(u8, st.exe_fp, &my_fp)) {
                        if (pingDaemon(a, io, st)) |resp| {
                            if (json) {
                                const trimmed = std.mem.trimEnd(u8, resp, " \r\n");
                                if (trimmed.len >= 2 and trimmed[trimmed.len - 1] == '}') {
                                    try w.writeAll(trimmed[0 .. trimmed.len - 1]);
                                    try w.writeAll(",\"alreadyRunning\":true}\n");
                                } else {
                                    try w.writeAll(resp);
                                    try w.writeByte('\n');
                                }
                            } else {
                                try w.print("tlz daemon already running (pid={d}, port={d})\n", .{ st.pid, st.port });
                            }
                            try w.flush();
                            return 0;
                        }
                    }
                }
            }
            removeStateFile(a, io, cache_dir);
        }

        const self_exe = try std.process.executablePathAlloc(io, a);
        const idle_str = try std.fmt.allocPrint(a, "{d}", .{if (idle_secs > 0) idle_secs else default_idle_secs});
        _ = std.process.spawn(io, .{
            .argv = &.{ self_exe, "daemon", "serve", "--idle", idle_str },
            .stdin = .ignore,
            .stdout = .ignore,
            .stderr = .ignore,
        }) catch |e| {
            const rep = Rep{ .a = a, .io = io, .json = json };
            return rep.fail("internal", 150, "failed to spawn daemon: {s}", .{@errorName(e)});
        };

        var tries: usize = 0;
        while (tries < 100) : (tries += 1) {
            io.sleep(std.Io.Duration.fromMilliseconds(20), .awake) catch {};
            if (readState(a, io, cache_dir)) |st| {
                if (pingDaemon(a, io, st)) |resp| {
                    if (json) {
                        const trimmed = std.mem.trimEnd(u8, resp, " \r\n");
                        if (trimmed.len >= 2 and trimmed[trimmed.len - 1] == '}') {
                            try w.writeAll(trimmed[0 .. trimmed.len - 1]);
                            try w.writeAll(",\"alreadyRunning\":false}\n");
                        } else {
                            try w.writeAll(resp);
                            try w.writeByte('\n');
                        }
                    } else {
                        try w.print("tlz daemon started (pid={d}, port={d}, idle={d}s)\n", .{ st.pid, st.port, st.idle_timeout_secs });
                    }
                    try w.flush();
                    return 0;
                }
            }
        }
        const rep = Rep{ .a = a, .io = io, .json = json };
        return rep.fail("internal", 150, "daemon did not become ready within 2s", .{});
    }

    const rep = Rep{ .a = a, .io = io, .json = json };
    return rep.failAt("config", 151, .{ .hint = "use `tlz daemon start|stop|status`" }, "unknown daemon subcommand '{s}'", .{sub});
}

// ============================================================ Unit Tests

test "WarmEngine caches check/lint/eval/inspect and invalidates on content change" {
    const io = std.testing.io;
    const alloc = std.testing.allocator;

    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();

    const spec_v1 =
        \\---- MODULE WTest ----
        \\EXTENDS Naturals
        \\CONSTANT N
        \\VARIABLE x
        \\Init == x = 0
        \\Next == x < N /\ x' = x + 1
        \\Inv == x <= N
        \\====
    ;
    const cfg_v1 =
        \\INIT Init
        \\NEXT Next
        \\CONSTANT N = 3
        \\INVARIANT Inv
    ;
    try tmp.dir.writeFile(io, .{ .sub_path = "WTest.tla", .data = spec_v1 });
    try tmp.dir.writeFile(io, .{ .sub_path = "WTest.cfg", .data = cfg_v1 });

    var pbuf: [std.fs.max_path_bytes]u8 = undefined;
    const dir_len = try tmp.dir.realPath(io, &pbuf);
    const dir_path = pbuf[0..dir_len];
    const spec_path = try std.fmt.allocPrint(alloc, "{s}/WTest.tla", .{dir_path});
    defer alloc.free(spec_path);
    const cfg_path = try std.fmt.allocPrint(alloc, "{s}/WTest.cfg", .{dir_path});
    defer alloc.free(cfg_path);

    var eng = WarmEngine.init(alloc, io);
    defer eng.deinit();

    // 1. Check miss then hit
    {
        var arena = std.heap.ArenaAllocator.init(alloc);
        defer arena.deinit();
        const r1 = (try eng.execCheck(arena.allocator(), .{
            .spec = spec_path,
            .cfg_path = cfg_path,
            .json = true,
            .no_deadlock = true,
            .mode = .interp,
        })).?;
        try std.testing.expectEqual(@as(u8, 0), r1.exit_code);
        try std.testing.expect(!r1.cache_hit);
        try std.testing.expect(std.mem.indexOf(u8, r1.stdout, "\"distinct\":4") != null);
    }
    {
        var arena = std.heap.ArenaAllocator.init(alloc);
        defer arena.deinit();
        const r2 = (try eng.execCheck(arena.allocator(), .{
            .spec = spec_path,
            .cfg_path = cfg_path,
            .json = true,
            .no_deadlock = true,
            .mode = .interp,
        })).?;
        try std.testing.expectEqual(@as(u8, 0), r2.exit_code);
        try std.testing.expect(r2.cache_hit);
        try std.testing.expect(std.mem.indexOf(u8, r2.stdout, "\"distinct\":4") != null);
    }

    // 2. Edit cfg -> immediate content-hash invalidation
    const cfg_v2 =
        \\INIT Init
        \\NEXT Next
        \\CONSTANT N = 5
        \\INVARIANT Inv
    ;
    try tmp.dir.writeFile(io, .{ .sub_path = "WTest.cfg", .data = cfg_v2 });
    {
        var arena = std.heap.ArenaAllocator.init(alloc);
        defer arena.deinit();
        const r3 = (try eng.execCheck(arena.allocator(), .{
            .spec = spec_path,
            .cfg_path = cfg_path,
            .json = true,
            .no_deadlock = true,
            .mode = .interp,
        })).?;
        try std.testing.expectEqual(@as(u8, 0), r3.exit_code);
        try std.testing.expect(!r3.cache_hit);
        try std.testing.expect(std.mem.indexOf(u8, r3.stdout, "\"distinct\":6") != null);
    }

    // 3. Lint miss then hit then invalidate on spec change
    {
        var arena = std.heap.ArenaAllocator.init(alloc);
        defer arena.deinit();
        const l1 = try eng.execLint(arena.allocator(), .{ .spec = spec_path, .cfg_path = cfg_path, .json = true });
        try std.testing.expectEqual(@as(u8, 0), l1.exit_code);
        try std.testing.expect(!l1.cache_hit);
        const l2 = try eng.execLint(arena.allocator(), .{ .spec = spec_path, .cfg_path = cfg_path, .json = true });
        try std.testing.expectEqual(@as(u8, 0), l2.exit_code);
        try std.testing.expect(l2.cache_hit);
        try std.testing.expectEqualStrings(l1.stdout, l2.stdout);
    }

    // 4. Eval miss then hit
    {
        var arena = std.heap.ArenaAllocator.init(alloc);
        defer arena.deinit();
        const e1 = try eng.execEval(arena.allocator(), .{ .spec = spec_path, .cfg_path = cfg_path, .expr = "N + 1", .json = true });
        try std.testing.expectEqual(@as(u8, 0), e1.exit_code);
        try std.testing.expect(!e1.cache_hit);
        try std.testing.expect(std.mem.indexOf(u8, e1.stdout, "\"value\":6") != null);

        const e2 = try eng.execEval(arena.allocator(), .{ .spec = spec_path, .cfg_path = cfg_path, .expr = "N + 1", .json = true });
        try std.testing.expectEqual(@as(u8, 0), e2.exit_code);
        try std.testing.expect(e2.cache_hit);
        try std.testing.expectEqualStrings(e1.stdout, e2.stdout);
    }

    // 5. Inspect miss then hit
    {
        var arena = std.heap.ArenaAllocator.init(alloc);
        defer arena.deinit();
        const ins1 = try eng.execInspect(arena.allocator(), .{ .spec = spec_path, .cfg_path = cfg_path, .json = true });
        try std.testing.expectEqual(@as(u8, 0), ins1.exit_code);
        try std.testing.expect(!ins1.cache_hit);
        try std.testing.expect(std.mem.indexOf(u8, ins1.stdout, "\"module\":\"WTest\"") != null);

        const ins2 = try eng.execInspect(arena.allocator(), .{ .spec = spec_path, .cfg_path = cfg_path, .json = true });
        try std.testing.expectEqual(@as(u8, 0), ins2.exit_code);
        try std.testing.expect(ins2.cache_hit);
        try std.testing.expectEqualStrings(ins1.stdout, ins2.stdout);
    }

    // 6. Edit spec -> invalidates check, eval, lint, inspect
    const spec_v2 =
        \\---- MODULE WTest ----
        \\EXTENDS Naturals
        \\CONSTANT N
        \\VARIABLE x
        \\Init == x = 0
        \\Next == x < N /\ x' = x + 1
        \\Inv == x < N
        \\====
    ;
    try tmp.dir.writeFile(io, .{ .sub_path = "WTest.tla", .data = spec_v2 });
    {
        var arena = std.heap.ArenaAllocator.init(alloc);
        defer arena.deinit();
        const r4 = (try eng.execCheck(arena.allocator(), .{
            .spec = spec_path,
            .cfg_path = cfg_path,
            .json = true,
            .no_deadlock = true,
            .mode = .interp,
        })).?;
        try std.testing.expectEqual(@as(u8, 12), r4.exit_code);
        try std.testing.expect(!r4.cache_hit);
        try std.testing.expect(std.mem.indexOf(u8, r4.stdout, "\"status\":\"invariant\"") != null);
    }
    const st = eng.stats();
    try std.testing.expect(st.cache_hits >= 4);
    try std.testing.expect(st.cached_specs >= 1);
    try std.testing.expect(st.cached_results >= 3);
}
