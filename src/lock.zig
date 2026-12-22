//! Cryptographic canonical-AST contract lock (`.tlz.lock`) and `--require-lock`
//! anti-cheating verification (RFC-0001 Section 5.1).

const std = @import("std");
const P = @import("tlz_parse.zig");
const T = @import("tlz_type.zig");
const rt = @import("rt.zig");

pub const lock_filename = ".tlz.lock";

pub const NamedDigest = struct {
    name: []const u8,
    digest: [71]u8, // "sha256:" + 64 hex chars
};

pub const ContractDigests = struct {
    file: []const u8,
    consts: [71]u8,
    symmetrics: [71]u8,
    types: [71]u8,
    observable: [71]u8,
    min_check: [71]u8,
    laws: []const NamedDigest,
    witnesses: []const NamedDigest,
};

pub const VerifyStatus = struct {
    ok: bool,
    locked: bool,
    lock_path: []const u8,
    reason: ?[]const u8 = null,
    tampered_item: ?[]const u8 = null,
};

fn sha256Hex(data: []const u8) [71]u8 {
    var digest: [32]u8 = undefined;
    std.crypto.hash.sha2.Sha256.hash(data, &digest, .{});
    var out: [71]u8 = undefined;
    @memcpy(out[0..7], "sha256:");
    const hex_chars = "0123456789abcdef";
    for (digest, 0..) |b, i| {
        out[7 + i * 2] = hex_chars[b >> 4];
        out[7 + i * 2 + 1] = hex_chars[b & 0x0f];
    }
    return out;
}

fn lessByName(comptime Item: type) fn (void, Item, Item) bool {
    return struct {
        fn cmp(_: void, a: Item, b: Item) bool {
            return std.mem.lessThan(u8, a.name, b.name);
        }
    }.cmp;
}

/// Computes canonical AST SHA-256 digests of the full verification contract
/// (`const`, `symmetric`, `type`, `observable`/`state` types, `law`, `witness`, `min_check`).
pub fn computeDigests(a: std.mem.Allocator, f: *const P.File, rel_name: []const u8) !ContractDigests {
    // 1. Constants (sorted by name)
    var cbuf: std.ArrayList(u8) = .empty;
    const cs = try a.dupe(P.ConstDecl, f.consts);
    std.mem.sort(P.ConstDecl, cs, {}, lessByName(P.ConstDecl));
    for (cs) |c| {
        try cbuf.print(a, "const:{s}:", .{c.name});
        if (c.ty) |ty| try P.fmtType(a, &cbuf, ty);
        try cbuf.append(a, '=');
        if (c.val) |v| try P.fmtExpr(a, &cbuf, v);
        try cbuf.append(a, '\n');
    }

    // 2. Symmetrics (sorted by name)
    var sbuf: std.ArrayList(u8) = .empty;
    const ss = try a.dupe(P.SymDecl, f.symmetrics);
    std.mem.sort(P.SymDecl, ss, {}, lessByName(P.SymDecl));
    for (ss) |s| try sbuf.print(a, "sym:{s}\n", .{s.name});

    // 3. Types (sorted by name)
    var tbuf: std.ArrayList(u8) = .empty;
    const ts = try a.dupe(P.TypeDecl, f.types);
    std.mem.sort(P.TypeDecl, ts, {}, lessByName(P.TypeDecl));
    for (ts) |td| {
        try tbuf.print(a, "type:{s}=", .{td.name});
        try P.fmtType(a, &tbuf, td.ty);
        try tbuf.append(a, '\n');
    }

    // 4. Observable / state contract signature (sorted by name)
    var obuf: std.ArrayList(u8) = .empty;
    const obs_src = if (f.observables.len > 0) f.observables else f.states;
    const os = try a.dupe(P.FieldDecl, obs_src);
    std.mem.sort(P.FieldDecl, os, {}, lessByName(P.FieldDecl));
    for (os) |o| {
        try obuf.print(a, "obs:{s}:", .{o.name});
        if (o.ty) |ty| try P.fmtType(a, &obuf, ty);
        try obuf.append(a, '\n');
    }

    // 5. min_check bounds
    var mbuf: std.ArrayList(u8) = .empty;
    for (f.min_checks) |mc| {
        try P.fmtExpr(a, &mbuf, mc);
        try mbuf.append(a, '\n');
    }

    // 6. Individual laws (sorted by name)
    const ls = try a.dupe(P.LawDecl, f.laws);
    std.mem.sort(P.LawDecl, ls, {}, lessByName(P.LawDecl));
    const law_digests = try a.alloc(NamedDigest, ls.len);
    for (ls, 0..) |lw, i| {
        var lb: std.ArrayList(u8) = .empty;
        try lb.print(a, "law:{s}:{s}:", .{ lw.name, if (lw.always_step) "step" else "state" });
        try P.fmtExpr(a, &lb, lw.body);
        law_digests[i] = .{ .name = lw.name, .digest = sha256Hex(lb.items) };
    }

    // 7. Individual witnesses (sorted by name)
    const ws = try a.dupe(P.WitnessDecl, f.witnesses);
    std.mem.sort(P.WitnessDecl, ws, {}, lessByName(P.WitnessDecl));
    const wit_digests = try a.alloc(NamedDigest, ws.len);
    for (ws, 0..) |wt, i| {
        var wb: std.ArrayList(u8) = .empty;
        try wb.print(a, "witness:{s}:", .{wt.name});
        try P.fmtExpr(a, &wb, wt.body);
        wit_digests[i] = .{ .name = wt.name, .digest = sha256Hex(wb.items) };
    }

    return .{
        .file = rel_name,
        .consts = sha256Hex(cbuf.items),
        .symmetrics = sha256Hex(sbuf.items),
        .types = sha256Hex(tbuf.items),
        .observable = sha256Hex(obuf.items),
        .min_check = sha256Hex(mbuf.items),
        .laws = law_digests,
        .witnesses = wit_digests,
    };
}

pub fn lockPathFor(a: std.mem.Allocator, target_path: []const u8) ![]const u8 {
    if (std.fs.path.dirname(target_path)) |dir| {
        return std.fmt.allocPrint(a, "{s}/{s}", .{ dir, lock_filename });
    }
    return lock_filename;
}

pub fn serializeLock(a: std.mem.Allocator, d: *const ContractDigests) ![]const u8 {
    var out: std.ArrayList(u8) = .empty;
    try out.appendSlice(a, "{\n  \"schema\": 1,\n  \"file\": ");
    try writeJsonStr(a, &out, d.file);
    try out.print(a, ",\n  \"consts\": \"{s}\",\n  \"symmetrics\": \"{s}\",\n  \"types\": \"{s}\",\n  \"observable\": \"{s}\",\n  \"min_check\": \"{s}\",\n  \"laws\": {{", .{
        &d.consts,
        &d.symmetrics,
        &d.types,
        &d.observable,
        &d.min_check,
    });
    for (d.laws, 0..) |lw, i| {
        if (i > 0) try out.append(a, ',');
        try out.appendSlice(a, "\n    ");
        try writeJsonStr(a, &out, lw.name);
        try out.print(a, ": \"{s}\"", .{&lw.digest});
    }
    if (d.laws.len > 0) try out.appendSlice(a, "\n  ");
    try out.appendSlice(a, "},\n  \"witnesses\": {");
    for (d.witnesses, 0..) |wt, i| {
        if (i > 0) try out.append(a, ',');
        try out.appendSlice(a, "\n    ");
        try writeJsonStr(a, &out, wt.name);
        try out.print(a, ": \"{s}\"", .{&wt.digest});
    }
    if (d.witnesses.len > 0) try out.appendSlice(a, "\n  ");
    try out.appendSlice(a, "}\n}\n");
    return out.items;
}

fn writeJsonStr(a: std.mem.Allocator, out: *std.ArrayList(u8), s: []const u8) !void {
    try out.append(a, '"');
    for (s) |ch| switch (ch) {
        '"' => try out.appendSlice(a, "\\\""),
        '\\' => try out.appendSlice(a, "\\\\"),
        '\n' => try out.appendSlice(a, "\\n"),
        else => try out.append(a, ch),
    };
    try out.append(a, '"');
}

/// Writes `.tlz.lock` next to `target_path` (`LAWS.tlz` or standalone `Spec.tlz`).
pub fn writeLockFile(a: std.mem.Allocator, io: std.Io, target_path: []const u8, f: *const P.File) !struct { path: []const u8, digests: ContractDigests } {
    const lpath = try lockPathFor(a, target_path);
    const digests = try computeDigests(a, f, std.fs.path.basename(target_path));
    const json = try serializeLock(a, &digests);
    try std.Io.Dir.cwd().writeFile(io, .{ .sub_path = lpath, .data = json });
    return .{ .path = lpath, .digests = digests };
}

/// Verifies `.tlz.lock` against `cs`, enforces the Bend-style sibling `LAWS.tlz`
/// rule (a `spec` sitting next to `LAWS.tlz` must declare `follows <LawsName>`),
/// and rejects unapproved `constraint:` additions whenever a lock file is present.
pub fn verify(a: std.mem.Allocator, io: std.Io, cs: *const T.CheckedSpec, require_lock: bool) !VerifyStatus {
    const target_path = cs.laws_path orelse cs.spec_path;
    const target_file = cs.laws_file orelse cs.spec_file;
    const lpath = try lockPathFor(a, target_path);

    // Sibling LAWS.tlz rule: if a `spec` sits next to `LAWS.tlz` without `follows`,
    // refuse to check it silently so agents cannot bypass a directory's laws file.
    if (cs.spec_file.kind == .spec and cs.follows == null) {
        const base = std.fs.path.basename(cs.spec_path);
        if (!std.mem.eql(u8, base, "LAWS.tlz")) {
            const sib_laws = if (std.fs.path.dirname(cs.spec_path)) |dir|
                try std.fmt.allocPrint(a, "{s}/LAWS.tlz", .{dir})
            else
                try a.dupe(u8, "LAWS.tlz");
            if (std.Io.Dir.cwd().statFile(io, sib_laws, .{})) |_| {
                return .{
                    .ok = false,
                    .locked = false,
                    .lock_path = lpath,
                    .reason = try std.fmt.allocPrint(a, "sibling LAWS.tlz exists next to '{s}' but spec does not declare 'follows <LawsName>'", .{cs.spec_path}),
                    .tampered_item = "follows",
                };
            } else |_| {}
        }
    }

    const raw = std.Io.Dir.cwd().readFileAlloc(io, lpath, a, .limited(1 << 20)) catch {
        if (require_lock) {
            return .{
                .ok = false,
                .locked = false,
                .lock_path = lpath,
                .reason = try std.fmt.allocPrint(a, "missing required lock file '{s}' (run `tlz lock {s}` as a human reviewer)", .{ lpath, target_path }),
            };
        }
        return .{ .ok = true, .locked = false, .lock_path = lpath };
    };

    const parsed = std.json.parseFromSlice(std.json.Value, a, raw, .{}) catch {
        return .{ .ok = false, .locked = true, .lock_path = lpath, .reason = "malformed .tlz.lock JSON" };
    };
    if (parsed.value != .object) {
        return .{ .ok = false, .locked = true, .lock_path = lpath, .reason = ".tlz.lock root is not a JSON object" };
    }
    const obj = parsed.value.object;
    const target_base = std.fs.path.basename(target_path);
    if (obj.get("file")) |fv| {
        if (fv == .string and !std.mem.eql(u8, fv.string, target_base)) {
            return .{
                .ok = false,
                .locked = true,
                .lock_path = lpath,
                .reason = try std.fmt.allocPrint(a, ".tlz.lock locks '{s}', not '{s}' (did the spec drop 'follows'?)", .{ fv.string, target_base }),
                .tampered_item = "file",
            };
        }
    }
    const cur = try computeDigests(a, target_file, target_base);

    const checks = [_]struct { key: []const u8, val: []const u8 }{
        .{ .key = "consts", .val = &cur.consts },
        .{ .key = "symmetrics", .val = &cur.symmetrics },
        .{ .key = "types", .val = &cur.types },
        .{ .key = "observable", .val = &cur.observable },
        .{ .key = "min_check", .val = &cur.min_check },
    };
    for (checks) |ck| {
        const expected = obj.get(ck.key) orelse return .{
            .ok = false,
            .locked = true,
            .lock_path = lpath,
            .reason = try std.fmt.allocPrint(a, ".tlz.lock missing section '{s}'", .{ck.key}),
            .tampered_item = ck.key,
        };
        if (expected != .string or !std.mem.eql(u8, expected.string, ck.val)) {
            return .{
                .ok = false,
                .locked = true,
                .lock_path = lpath,
                .reason = try std.fmt.allocPrint(a, "locked contract section '{s}' in '{s}' was modified after `tlz lock`", .{ ck.key, target_path }),
                .tampered_item = ck.key,
            };
        }
    }

    // Verify every locked law still exists and has identical canonical AST hash
    if (obj.get("laws")) |lv| {
        if (lv != .object) return .{ .ok = false, .locked = true, .lock_path = lpath, .reason = ".tlz.lock 'laws' is not an object" };
        var it = lv.object.iterator();
        while (it.next()) |kv| {
            const lname = kv.key_ptr.*;
            const expected_hash = if (kv.value_ptr.* == .string) kv.value_ptr.string else "";
            var found: ?[]const u8 = null;
            for (cur.laws) |lw| if (std.mem.eql(u8, lw.name, lname)) {
                found = &lw.digest;
                break;
            };
            if (found == null) {
                return .{
                    .ok = false,
                    .locked = true,
                    .lock_path = lpath,
                    .reason = try std.fmt.allocPrint(a, "locked law '{s}' was deleted from '{s}'", .{ lname, target_path }),
                    .tampered_item = lname,
                };
            }
            if (!std.mem.eql(u8, found.?, expected_hash)) {
                return .{
                    .ok = false,
                    .locked = true,
                    .lock_path = lpath,
                    .reason = try std.fmt.allocPrint(a, "locked law '{s}' in '{s}' was modified after `tlz lock`", .{ lname, target_path }),
                    .tampered_item = lname,
                };
            }
        }
    }

    // Verify every locked witness still exists and is unchanged
    if (obj.get("witnesses")) |wv| {
        if (wv != .object) return .{ .ok = false, .locked = true, .lock_path = lpath, .reason = ".tlz.lock 'witnesses' is not an object" };
        var it = wv.object.iterator();
        while (it.next()) |kv| {
            const wname = kv.key_ptr.*;
            const expected_hash = if (kv.value_ptr.* == .string) kv.value_ptr.string else "";
            var found: ?[]const u8 = null;
            for (cur.witnesses) |wt| if (std.mem.eql(u8, wt.name, wname)) {
                found = &wt.digest;
                break;
            };
            if (found == null) {
                return .{
                    .ok = false,
                    .locked = true,
                    .lock_path = lpath,
                    .reason = try std.fmt.allocPrint(a, "locked witness '{s}' was deleted from '{s}'", .{ wname, target_path }),
                    .tampered_item = wname,
                };
            }
            if (!std.mem.eql(u8, found.?, expected_hash)) {
                return .{
                    .ok = false,
                    .locked = true,
                    .lock_path = lpath,
                    .reason = try std.fmt.allocPrint(a, "locked witness '{s}' in '{s}' was modified after `tlz lock`", .{ wname, target_path }),
                    .tampered_item = wname,
                };
            }
        }
    }

    // Anti-narrowing check: whenever a `.tlz.lock` file is active on a `follows` model,
    // reject unapproved `constraint:` or `terminal:` additions even without `--require-lock`.
    if (cs.follows != null and cs.constraints.len > 0) {
        return .{
            .ok = false,
            .locked = true,
            .lock_path = lpath,
            .reason = "unapproved 'constraint:' in model.tlz is rejected when following a locked laws file",
            .tampered_item = "constraint",
        };
    }
    if (cs.follows != null and cs.spec_file.terminals.len > 0) {
        return .{
            .ok = false,
            .locked = true,
            .lock_path = lpath,
            .reason = "unapproved 'terminal:' in model.tlz is rejected when following a locked laws file (declare terminal states in LAWS.tlz)",
            .tampered_item = "terminal",
        };
    }

    return .{ .ok = true, .locked = true, .lock_path = lpath };
}

pub fn writeLockStatusJson(w: *std.Io.Writer, st: VerifyStatus) !void {
    try w.print("{{\"status\":\"{s}\",\"locked\":{},\"lockPath\":", .{
        if (st.ok) "ok" else "law-tampered",
        st.locked,
    });
    try rt.jsonStr(w, st.lock_path);
    if (st.reason) |r| {
        try w.writeAll(",\"message\":");
        try rt.jsonStr(w, r);
    }
    if (st.tampered_item) |ti| {
        try w.writeAll(",\"tampered\":");
        try rt.jsonStr(w, ti);
    }
    try w.print(",\"version\":\"{s}\",\"schema\":{d}}}\n", .{ rt.version, rt.schema });
}

pub fn printLockStatusJson(io: std.Io, st: VerifyStatus) !void {
    var buf: [4096]u8 = undefined;
    var fw = std.Io.File.stdout().writerStreaming(io, &buf);
    try writeLockStatusJson(&fw.interface, st);
    try fw.interface.flush();
}
