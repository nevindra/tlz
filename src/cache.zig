//! Compiled checker cache, Zig build invocation with watchdog timeout, and
//! subprocess runner.

const std = @import("std");
const builtin = @import("builtin");
const ast = @import("ast.zig");
const check = @import("check.zig");
const rt = @import("rt.zig");
const format = @import("format.zig");

pub const Emitted = struct { code: []const u8, blob: []const u8 };

pub fn exists(io: std.Io, path: []const u8) bool {
    std.Io.Dir.cwd().access(io, path, .{}) catch return false;
    return true;
}

pub fn hex(buf: []u8, bytes: []const u8) void {
    const d = "0123456789abcdef";
    for (bytes, 0..) |b, i| {
        buf[2 * i] = d[b >> 4];
        buf[2 * i + 1] = d[b & 15];
    }
}

pub fn randomSuffix(io: std.Io, buf: *[8]u8) void {
    var r: [4]u8 = undefined;
    io.random(&r);
    hex(buf, &r);
}

pub fn childCode(term: std.process.Child.Term) u8 {
    return switch (term) {
        .exited => |c| c,
        .signal => |s| @intCast(128 + @as(u32, @backingInt(s)) % 128),
        else => 255,
    };
}

pub fn haveZig(io: std.Io) bool {
    var child = std.process.spawn(io, .{
        .argv = &.{ "zig", "version" },
        .stdin = .ignore,
        .stdout = .ignore,
        .stderr = .ignore,
    }) catch return false;
    const term = child.wait(io) catch return false;
    return childCode(term) == 0;
}

/// Fast check (no subprocess spawn) for a `zig` file in `$PATH`.
pub fn zigInPath(a: std.mem.Allocator, io: std.Io, env: *const std.process.Environ.Map) bool {
    const path_env = env.get("PATH") orelse return false;
    const sep: u8 = if (builtin.os.tag == .windows) ';' else ':';
    const exe_name = if (builtin.os.tag == .windows) "zig.exe" else "zig";
    var it = std.mem.splitScalar(u8, path_env, sep);
    while (it.next()) |dir| {
        if (dir.len == 0) continue;
        const cand = std.fs.path.join(a, &.{ dir, exe_name }) catch continue;
        const st = std.Io.Dir.cwd().statFile(io, cand, .{}) catch continue;
        if (st.kind == .file) return true;
    }
    return false;
}

/// Resolves the cache directory (TLZ_CACHE > XDG_CACHE_HOME/tlz > HOME/.cache/tlz > user-scoped tmp).
pub fn cacheDir(a: std.mem.Allocator, io: std.Io, env: *const std.process.Environ.Map) ![]const u8 {
    var cache: []const u8 = undefined;
    if (env.get("TLZ_CACHE")) |c| {
        cache = c;
    } else if (env.get("XDG_CACHE_HOME")) |x| {
        cache = try std.fmt.allocPrint(a, "{s}/tlz", .{x});
    } else if (env.get("HOME")) |h| {
        cache = try std.fmt.allocPrint(a, "{s}/.cache/tlz", .{h});
    } else if (env.get("USER")) |u| {
        cache = try std.fmt.allocPrint(a, "/tmp/tlz-cache-{s}", .{u});
    } else if (builtin.os.tag == .linux) {
        cache = try std.fmt.allocPrint(a, "/tmp/tlz-cache-{d}", .{std.os.linux.getuid()});
    } else {
        var rs: [8]u8 = undefined;
        randomSuffix(io, &rs);
        cache = try std.fmt.allocPrint(a, "/tmp/tlz-cache-{s}", .{rs});
    }
    if (!std.fs.path.isAbsolute(cache)) {
        const cwd_path = try std.process.currentPathAlloc(io, a);
        cache = try std.fs.path.join(a, &.{ cwd_path, cache });
    }
    return cache;
}

/// Target CPU tuning for locally cached compiled checkers (`-mcpu=native` by default;
/// override with `TLZ_MCPU=baseline` if portable cached binaries are needed).
pub fn targetMcpu(env: *const std.process.Environ.Map) []const u8 {
    if (env.get("TLZ_MCPU")) |m| if (m.len > 0) return m;
    return "native";
}

/// Computes the 128-bit hex cache key for emitted Zig source + embedded runtime + toolchain/platform/CPU.
pub fn cacheKey(code: []const u8) [32]u8 {
    return cacheKeyFor(code, "native");
}

pub fn cacheKeyFor(code: []const u8, mcpu: []const u8) [32]u8 {
    var dg: [32]u8 = undefined;
    var sha = std.crypto.hash.sha2.Sha256.init(.{});
    sha.update(rt.version);
    sha.update("\x00");
    sha.update(builtin.zig_version_string);
    sha.update("\x00");
    sha.update(@tagName(builtin.os.tag));
    sha.update("-");
    sha.update(@tagName(builtin.cpu.arch));
    sha.update("\x00");
    sha.update(mcpu);
    sha.update("\x00");
    sha.update(builtin.cpu.model.name);
    sha.update(std.mem.asBytes(&builtin.cpu.features.ints));
    sha.update("\x00");
    sha.update(code);
    sha.update("\x00");
    sha.update(@embedFile("rt.zig"));
    sha.update("\x00");
    sha.update(@embedFile("graph.zig"));
    sha.final(&dg);
    var hh: [32]u8 = undefined;
    hex(&hh, dg[0..16]);
    return hh;
}

pub const FastHit = struct {
    bin: []const u8,
    consts: []const u8,
    spath: []const u8,
    src_files: []const ast.SrcFile,
};

pub fn sha256Hex(data: []const u8) [64]u8 {
    var dg: [32]u8 = undefined;
    std.crypto.hash.sha2.Sha256.hash(data, &dg, .{});
    var out: [64]u8 = undefined;
    hex(&out, &dg);
    return out;
}

pub fn selfExeFingerprint(a: std.mem.Allocator, io: std.Io) ?[16]u8 {
    const exe = std.process.executablePathAlloc(io, a) catch return null;
    const st = std.Io.Dir.cwd().statFile(io, exe, .{}) catch return null;
    var buf: [16]u8 = undefined;
    std.mem.writeInt(u64, buf[0..8], st.size, .little);
    std.mem.writeInt(i64, buf[8..16], @truncate(st.mtime.nanoseconds), .little);
    return buf;
}

/// Computes a fast front-end cache key from `(tlz exe stat, spec_src, cfg_src, flags, search_paths, const_overrides)`.
pub fn fastCacheKey(
    a: std.mem.Allocator,
    io: std.Io,
    spec_src: []const u8,
    cfg_src: []const u8,
    no_deadlock: bool,
    auto_symmetry: bool,
    auto_canonicalize: bool,
    por: bool,
    search_paths: []const []const u8,
    const_overrides: []const []const u8,
) ?[32]u8 {
    const exe_fp = selfExeFingerprint(a, io) orelse return null;
    var sha = std.crypto.hash.sha2.Sha256.init(.{});
    sha.update(&exe_fp);
    sha.update("\x00");
    sha.update(spec_src);
    sha.update("\x00");
    sha.update(cfg_src);
    sha.update(&.{ @intFromBool(no_deadlock), @intFromBool(auto_symmetry), @intFromBool(auto_canonicalize), @intFromBool(por) });
    for (search_paths) |sp| {
        sha.update("\x00");
        sha.update(sp);
    }
    sha.update("\x01");
    for (const_overrides) |co| {
        sha.update("\x00");
        sha.update(co);
    }
    var dg: [32]u8 = undefined;
    sha.final(&dg);
    var hh: [32]u8 = undefined;
    hex(&hh, dg[0..16]);
    return hh;
}

/// Checks if a verified fast-cache entry exists for `(spath, cpath, flags)`.
/// Re-hashes every imported `.tla` file listed in the manifest so stale imports never hit.
pub fn lookupFastCache(
    a: std.mem.Allocator,
    io: std.Io,
    cache_dir: []const u8,
    spec_arg: []const u8,
    cfg_arg: ?[]const u8,
    cfg_content: ?[]const u8,
    no_deadlock: bool,
    auto_symmetry: bool,
    auto_canonicalize: bool,
    por: bool,
    search_paths: []const []const u8,
    const_overrides: []const []const u8,
    fast_key_out: *?[32]u8,
) ?FastHit {
    var base = spec_arg;
    var spath = spec_arg;
    if (std.mem.endsWith(u8, spec_arg, ".tla")) {
        base = spec_arg[0 .. spec_arg.len - 4];
    } else {
        const t = std.fmt.allocPrint(a, "{s}.tla", .{spec_arg}) catch return null;
        if (exists(io, t) or !exists(io, spec_arg)) spath = t;
    }
    const cwd = std.Io.Dir.cwd();
    const spec_src = cwd.readFileAlloc(io, spath, a, .limited(1 << 26)) catch return null;
    const cfg_src = cfg_content orelse blk: {
        const cpath = cfg_arg orelse (std.fmt.allocPrint(a, "{s}.cfg", .{base}) catch return null);
        break :blk cwd.readFileAlloc(io, cpath, a, .limited(1 << 22)) catch return null;
    };
    const fk = fastCacheKey(a, io, spec_src, cfg_src, no_deadlock, auto_symmetry, auto_canonicalize, por, search_paths, const_overrides) orelse return null;
    fast_key_out.* = fk;

    const meta_path = std.fmt.allocPrint(a, "{s}/fast/{s}.meta", .{ cache_dir, &fk }) catch return null;
    const consts_path = std.fmt.allocPrint(a, "{s}/fast/{s}.consts", .{ cache_dir, &fk }) catch return null;
    if (!exists(io, consts_path)) return null;
    const meta = cwd.readFileAlloc(io, meta_path, a, .limited(1 << 20)) catch return null;

    var it = std.mem.splitScalar(u8, meta, '\n');
    const bin_hash = std.mem.trim(u8, it.next() orelse return null, " \r\t");
    if (bin_hash.len != 32) return null;
    const bin_path = std.fmt.allocPrint(a, "{s}/{s}/spec", .{ cache_dir, bin_hash }) catch return null;
    if (!exists(io, bin_path)) return null;
    if (readSpill(a, io, cache_dir, bin_hash) != null) return null;

    var files: std.ArrayList(ast.SrcFile) = .empty;
    files.append(a, .{ .path = spath, .module = "", .src = "" }) catch return null;
    while (it.next()) |line0| {
        const line = std.mem.trim(u8, line0, " \r\t");
        if (line.len == 0) continue;
        if (line.len < 66 or line[64] != ' ') return null;
        const want_hash = line[0..64];
        const fpath = line[65..];
        const fdata = cwd.readFileAlloc(io, fpath, a, .limited(1 << 26)) catch return null;
        const got_hash = sha256Hex(fdata);
        if (!std.mem.eql(u8, want_hash, &got_hash)) return null;
        files.append(a, .{ .path = fpath, .module = "", .src = "" }) catch return null;
    }
    return .{ .bin = bin_path, .consts = consts_path, .spath = spath, .src_files = files.items };
}

/// The file that says a value did not fit in the layout of a cached binary, and
/// where (see rt.noteSpill): that binary is not run again.
fn spillNote(a: std.mem.Allocator, cache_dir: []const u8, hash: []const u8) ![]const u8 {
    return std.fmt.allocPrint(a, "{s}/{s}/spill", .{ cache_dir, hash });
}

pub fn readSpill(a: std.mem.Allocator, io: std.Io, cache_dir: []const u8, hash: []const u8) ?u32 {
    return readNumber(a, io, spillNote(a, cache_dir, hash) catch return null);
}

pub fn saveSpill(a: std.mem.Allocator, io: std.Io, cache_dir: []const u8, hash: []const u8, spill: u32) void {
    const path = spillNote(a, cache_dir, hash) catch return;
    const text = std.fmt.allocPrint(a, "{d}", .{spill}) catch return;
    std.Io.Dir.cwd().writeFile(io, .{ .sub_path = path, .data = text }) catch {};
}

/// What the compiled spec run with `consts` says did not fit, taken once.
pub fn takeSpill(a: std.mem.Allocator, io: std.Io, consts: []const u8) ?u32 {
    const path = rt.spillPath(a, consts) catch return null;
    defer std.Io.Dir.cwd().deleteFile(io, path) catch {};
    return readNumber(a, io, path);
}

fn readNumber(a: std.mem.Allocator, io: std.Io, path: []const u8) ?u32 {
    const text = std.Io.Dir.cwd().readFileAlloc(io, path, a, .limited(64)) catch return null;
    return std.fmt.parseInt(u32, std.mem.trim(u8, text, " \r\n"), 10) catch null;
}

pub fn saveFastCache(
    a: std.mem.Allocator,
    io: std.Io,
    cache_dir: []const u8,
    fk: [32]u8,
    bin_hash: []const u8,
    consts_blob: []const u8,
    src_files: []const ast.SrcFile,
) void {
    const cwd = std.Io.Dir.cwd();
    const fdir = std.fmt.allocPrint(a, "{s}/fast", .{cache_dir}) catch return;
    cwd.createDirPath(io, fdir) catch return;
    var meta: std.ArrayList(u8) = .empty;
    meta.appendSlice(a, bin_hash) catch return;
    meta.append(a, '\n') catch return;
    if (src_files.len > 1) {
        for (src_files[1..]) |f| {
            const h = sha256Hex(f.src);
            meta.appendSlice(a, &h) catch return;
            meta.append(a, ' ') catch return;
            meta.appendSlice(a, f.path) catch return;
            meta.append(a, '\n') catch return;
        }
    }
    var sfx: [8]u8 = undefined;
    randomSuffix(io, &sfx);
    const c_tmp = std.fmt.allocPrint(a, "{s}/{s}.consts.{s}", .{ fdir, &fk, sfx }) catch return;
    const c_dst = std.fmt.allocPrint(a, "{s}/{s}.consts", .{ fdir, &fk }) catch return;
    const m_tmp = std.fmt.allocPrint(a, "{s}/{s}.meta.{s}", .{ fdir, &fk, sfx }) catch return;
    const m_dst = std.fmt.allocPrint(a, "{s}/{s}.meta", .{ fdir, &fk }) catch return;
    cwd.writeFile(io, .{ .sub_path = c_tmp, .data = consts_blob }) catch return;
    cwd.rename(c_tmp, cwd, c_dst, io) catch {
        cwd.deleteFile(io, c_tmp) catch {};
        return;
    };
    cwd.writeFile(io, .{ .sub_path = m_tmp, .data = meta.items }) catch return;
    cwd.rename(m_tmp, cwd, m_dst, io) catch {
        cwd.deleteFile(io, m_tmp) catch {};
    };
}

pub const RunOpts = struct {
    workers: usize,
    json: bool,
    progress: bool,
    fast: bool = true,
    trace_diff: bool = false,
    simulate: bool = false,
    sim_guided: bool = false,
    sim_num: u64 = 1000,
    sim_depth: u64 = 100,
    sim_seed: u64 = 1,
    max_states: ?u64,
    max_depth: ?u64,
    deadline_ns: ?i96,
    max_mem_bytes: ?u64 = null,
    inductive: bool = false,
};

pub fn runBinary(a: std.mem.Allocator, io: std.Io, o: RunOpts, bin: []const u8, consts: []const u8, spath: []const u8, src_files: []const ast.SrcFile) !u8 {
    var argv: std.ArrayList([]const u8) = .empty;
    try argv.appendSlice(a, &.{ bin, "-workers", try std.fmt.allocPrint(a, "{d}", .{o.workers}), "-consts", consts, "-file", spath });
    if (src_files.len > 1) for (src_files[1..]) |f| try argv.appendSlice(a, &.{ "-file", f.path });
    if (o.json) try argv.append(a, "-json");
    if (o.progress) try argv.append(a, "-progress");
    if (!o.fast) try argv.append(a, "-deterministic");
    if (o.trace_diff) try argv.append(a, "-trace-diff");
    if (o.simulate) {
        try argv.appendSlice(a, &.{
            "-simulate", try std.fmt.allocPrint(a, "{d}", .{o.sim_num}),
            "-depth",    try std.fmt.allocPrint(a, "{d}", .{o.sim_depth}),
            "-seed",     try std.fmt.allocPrint(a, "{d}", .{o.sim_seed}),
        });
        if (o.sim_guided) try argv.append(a, "-guided");
    }
    if (o.max_states) |n| try argv.appendSlice(a, &.{ "-maxstates", try std.fmt.allocPrint(a, "{d}", .{n}) });
    if (o.max_depth) |n| try argv.appendSlice(a, &.{ "-maxdepth", try std.fmt.allocPrint(a, "{d}", .{n}) });
    if (o.deadline_ns) |d| {
        const left = @max(0, d - std.Io.Timestamp.now(io, .awake).nanoseconds);
        try argv.appendSlice(a, &.{ "-timeout", try std.fmt.allocPrint(a, "{d:.3}", .{@as(f64, @floatFromInt(left)) / 1e9}) });
    }
    if (o.max_mem_bytes) |mm| try argv.appendSlice(a, &.{ "-maxmem", try std.fmt.allocPrint(a, "{d}", .{mm}) });
    if (o.inductive) try argv.append(a, "-inductive");
    const rep = format.Rep{ .a = a, .io = io, .json = o.json };
    var child = std.process.spawn(io, .{ .argv = argv.items }) catch |e| {
        return rep.fail("semantic", 255, "cannot run {s}: {s}", .{ bin, @errorName(e) });
    };
    const term = try child.wait(io);
    if (term == .signal) {
        const code = childCode(term);
        if (o.json) {
            var buf: [1024]u8 = undefined;
            var fw = std.Io.File.stdout().writerStreaming(io, &buf);
            const w = &fw.interface;
            try w.print("\n{{\"status\":\"error\",\"message\":\"the compiled checker was killed by signal {d}\",\"hint\":\"often out of memory: add a CONSTRAINT, use -maxstates, or fewer -workers\",\"generated\":0,\"distinct\":0,\"queue\":0,\"depth\":0,\"path\":\"compiled\"", .{@backingInt(term.signal)});
            try format.jsonTail(w);
            try w.writeAll("}\n");
            try w.flush();
        } else std.debug.print("Error: the compiled checker was killed by signal {d} (often out of memory)\n", .{@backingInt(term.signal)});
        return code;
    }
    return childCode(term);
}

/// Kills a child process (the zig build) at a deadline, or when it is no longer
/// wanted, unless it is done first.
const Watchdog = struct {
    io: std.Io,
    pid: std.process.Child.Id,
    deadline_ns: ?i96,
    cancel: ?*const std.atomic.Value(u32) = null,
    done: std.atomic.Value(bool) = .init(false),

    fn run(d: *Watchdog) void {
        while (!d.done.load(.acquire)) {
            const late = d.deadline_ns != null and std.Io.Timestamp.now(d.io, .awake).nanoseconds >= d.deadline_ns.?;
            if (late or (d.cancel != null and d.cancel.?.load(.acquire) != 0)) {
                std.posix.kill(d.pid, .KILL) catch {};
                return;
            }
            d.io.sleep(.fromMilliseconds(if (d.cancel != null) 5 else 50), .awake) catch return;
        }
    }
};

/// Extracts the first meaningful compiler error line from `zig build-exe` stderr,
/// stripping ANSI escapes and temporary build directory prefixes.
fn firstZigError(a: std.mem.Allocator, raw: []const u8, tmp_prefix: []const u8) ?[]const u8 {
    if (raw.len == 0) return null;
    // Strip ANSI escape sequences into a scratch buffer
    var clean: std.ArrayList(u8) = .empty;
    var i: usize = 0;
    while (i < raw.len) {
        if (raw[i] == 0x1b and i + 1 < raw.len and raw[i + 1] == '[') {
            i += 2;
            while (i < raw.len and raw[i] != 'm') : (i += 1) {}
            if (i < raw.len) i += 1;
            continue;
        }
        clean.append(a, raw[i]) catch return null;
        i += 1;
    }
    var fallback: ?[]const u8 = null;
    var it = std.mem.splitScalar(u8, clean.items, '\n');
    while (it.next()) |line0| {
        var line = std.mem.trim(u8, line0, " \t\r");
        if (line.len == 0) continue;
        if (tmp_prefix.len > 0 and std.mem.startsWith(u8, line, tmp_prefix)) {
            line = line[tmp_prefix.len..];
            if (line.len > 0 and (line[0] == '/' or line[0] == '\\')) line = line[1..];
        }
        if (fallback == null) fallback = line;
        if (std.mem.indexOf(u8, line, ": error:") != null or std.mem.startsWith(u8, line, "error:")) {
            const cap = @min(line.len, 400);
            return a.dupe(u8, line[0..cap]) catch null;
        }
    }
    if (fallback) |fb| {
        const cap = @min(fb.len, 400);
        return a.dupe(u8, fb[0..cap]) catch null;
    }
    return null;
}

/// Builds the binary for spec.zig/rt.zig into `<cache>/<hash>/spec`; null if zig
/// fails (or is killed at `deadline_ns`). Shares `<cache>/zig-global` across distinct
/// specs so Zig reuses compiled `std`/`compiler-rt` artifacts and targets `-mcpu=native`
/// by default (override via `TLZ_MCPU`). When `err_out` is non-null and the build fails,
/// it receives the first Zig compiler error line captured from stderr.
pub fn buildBinary(a: std.mem.Allocator, io: std.Io, cache: []const u8, hash: []const u8, em: Emitted, mcpu: []const u8, deadline_ns: ?i96, cancel: ?*const std.atomic.Value(u32), err_out: ?*?[]const u8) !?[]const u8 {
    if (err_out) |eo| eo.* = null;
    const cwd = std.Io.Dir.cwd();
    var sfx: [8]u8 = undefined;
    randomSuffix(io, &sfx);
    const tmp = try std.fmt.allocPrint(a, "{s}/{s}.tmp-{s}", .{ cache, hash, sfx });
    const final = try std.fmt.allocPrint(a, "{s}/{s}", .{ cache, hash });
    const global_cache = try std.fmt.allocPrint(a, "{s}/zig-global", .{cache});
    const mcpu_flag = try std.fmt.allocPrint(a, "-mcpu={s}", .{mcpu});
    try cwd.createDirPath(io, tmp);
    cwd.createDirPath(io, global_cache) catch {};
    try cwd.writeFile(io, .{ .sub_path = try std.fmt.allocPrint(a, "{s}/spec.zig", .{tmp}), .data = em.code });
    try cwd.writeFile(io, .{ .sub_path = try std.fmt.allocPrint(a, "{s}/rt.zig", .{tmp}), .data = @embedFile("rt.zig") });
    try cwd.writeFile(io, .{ .sub_path = try std.fmt.allocPrint(a, "{s}/graph.zig", .{tmp}), .data = @embedFile("graph.zig") });
    var child = std.process.spawn(io, .{
        .argv = &.{ "zig", "build-exe", "-OReleaseFast", "-fstrip", mcpu_flag, "--global-cache-dir", global_cache, "spec.zig" },
        .cwd = .{ .path = tmp },
        .stdin = .ignore,
        .stdout = .ignore,
        .stderr = .pipe,
    }) catch {
        cwd.deleteTree(io, tmp) catch {};
        return null;
    };
    var dog = Watchdog{ .io = io, .pid = child.id.?, .deadline_ns = deadline_ns, .cancel = cancel };
    const dog_t: ?std.Thread = if (deadline_ns != null or cancel != null) std.Thread.spawn(.{}, Watchdog.run, .{&dog}) catch null else null;
    var stderr_buf: std.ArrayList(u8) = .empty;
    if (child.stderr) |ef| {
        var rbuf: [4096]u8 = undefined;
        var rr = ef.reader(io, &rbuf);
        while (true) {
            const chunk = rr.interface.takeDelimiterInclusive('\n') catch |e| switch (e) {
                error.EndOfStream => blk: {
                    const rem = rr.interface.buffered();
                    if (rem.len > 0 and stderr_buf.items.len < 16384) {
                        const take = @min(rem.len, 16384 - stderr_buf.items.len);
                        stderr_buf.appendSlice(a, rem[0..take]) catch {};
                    }
                    break :blk null;
                },
                error.StreamTooLong => {
                    const rem = rr.interface.buffered();
                    if (rem.len > 0 and stderr_buf.items.len < 16384) {
                        const take = @min(rem.len, 16384 - stderr_buf.items.len);
                        stderr_buf.appendSlice(a, rem[0..take]) catch {};
                    }
                    rr.interface.tossBuffered();
                    continue;
                },
                else => break,
            };
            const line = chunk orelse break;
            if (stderr_buf.items.len < 16384) {
                const take = @min(line.len, 16384 - stderr_buf.items.len);
                stderr_buf.appendSlice(a, line[0..take]) catch {};
            }
        }
    }
    const term = child.wait(io);
    dog.done.store(true, .release);
    if (dog_t) |t| t.join();
    const ok = childCode(try term) == 0;
    if (!ok) {
        if (err_out) |eo| eo.* = firstZigError(a, stderr_buf.items, tmp);
        cwd.deleteTree(io, tmp) catch {};
        return null;
    }
    cwd.deleteTree(io, try std.fmt.allocPrint(a, "{s}/.zig-cache", .{tmp})) catch {};
    cwd.deleteTree(io, try std.fmt.allocPrint(a, "{s}/spec.o", .{tmp})) catch {};
    // publish atomically; a concurrent build of the same code may have won
    cwd.rename(tmp, cwd, final, io) catch {
        cwd.deleteTree(io, tmp) catch {};
    };
    const bin = try std.fmt.allocPrint(a, "{s}/spec", .{final});
    if (!exists(io, bin)) return null;
    return bin;
}

/// The compiled checker of an auto run, built while the interpreter already
/// searches: whichever is done first gives the result.
pub const Background = struct {
    io: std.Io,
    cache_dir: []const u8,
    hash: []const u8,
    em: Emitted,
    mcpu: []const u8,
    deadline_ns: ?i96,
    arena: std.heap.ArenaAllocator = .init(std.heap.page_allocator),
    thread: ?std.Thread = null,
    /// 1: the interpreter was done first (also a futex, to end the head start)
    cancel: std.atomic.Value(u32) = .init(0),
    /// the checker is there: the interpreter gives up (check.Options.give_up)
    ready: std.atomic.Value(bool) = .init(false),
    /// zig could not build it: the interpreter goes on to the end
    failed: std.atomic.Value(bool) = .init(false),
    bin: ?[]const u8 = null,
    err: ?[]const u8 = null,
    build_s: f64 = 0,

    /// Most specs are done by then, without having started zig at all.
    const head_start_ms = 150;

    pub fn start(b: *Background) void {
        b.thread = std.Thread.spawn(.{}, Background.run, .{b}) catch null;
        if (b.thread == null) b.failed.store(true, .release);
    }

    fn run(b: *Background) void {
        b.io.futexWaitTimeout(u32, &b.cancel.raw, 0, .{ .duration = .{ .raw = .fromMilliseconds(head_start_ms), .clock = .awake } }) catch {};
        if (b.cancel.load(.acquire) != 0) return;
        const t0 = std.Io.Timestamp.now(b.io, .awake);
        std.Io.Dir.cwd().createDirPath(b.io, b.cache_dir) catch {};
        b.bin = buildBinary(b.arena.allocator(), b.io, b.cache_dir, b.hash, b.em, b.mcpu, b.deadline_ns, &b.cancel, &b.err) catch null;
        b.build_s = format.secsSince(b.io, t0);
        if (b.bin != null) b.ready.store(true, .release) else b.failed.store(true, .release);
    }

    /// Ends the build if it still runs, and waits for its thread.
    pub fn stop(b: *Background) void {
        b.cancel.store(1, .release);
        b.io.futexWake(u32, &b.cancel.raw, 1);
        b.join();
    }

    pub fn join(b: *Background) void {
        if (b.thread) |t| t.join();
        b.thread = null;
    }
};

/// -timeout ran out while the compiled checker was being built.
pub fn timedOutBuilding(rep: format.Rep, json: bool, stats: check.Stats, secs: f64) u8 {
    if (json) {
        var buf: [1024]u8 = undefined;
        var fw = std.Io.File.stdout().writerStreaming(rep.io, &buf);
        const w = &fw.interface;
        w.print("{{\"status\":\"incomplete\",\"reason\":\"timeout\",\"hint\":\"-timeout ran out while compiling the spec (the interpreter alone did not finish within -budget). Raise -timeout, or use -interp\",\"generated\":{d},\"distinct\":{d},\"queue\":{d},\"depth\":{d},\"path\":\"interp\",\"elapsed\":{d:.3}", .{ stats.generated, stats.distinct, stats.queue, stats.depth, secs }) catch return 98;
        format.jsonTail(w) catch return 98;
        w.writeAll("}\n") catch return 98;
        w.flush() catch return 98;
    } else std.debug.print("Search stopped early (-timeout reached while compiling the spec): no error was found, but not every state was explored.\n", .{});
    return 98;
}

/// Computes total byte size of a directory tree recursively.
fn dirSize(a: std.mem.Allocator, io: std.Io, path: []const u8) u64 {
    var total: u64 = 0;
    var dir = std.Io.Dir.cwd().openDir(io, path, .{ .iterate = true }) catch return 0;
    defer dir.close(io);
    var it = dir.iterate();
    while (it.next(io) catch null) |entry| {
        const sub = std.fs.path.join(a, &.{ path, entry.name }) catch continue;
        switch (entry.kind) {
            .directory => total += dirSize(a, io, sub),
            .file => {
                const st = dir.statFile(io, entry.name, .{}) catch continue;
                total += st.size;
            },
            else => {},
        }
    }
    return total;
}

/// `tlz cache [path | size | list | clean]`
pub fn runCmd(a: std.mem.Allocator, io: std.Io, env: *const std.process.Environ.Map, args: []const []const u8) !u8 {
    var json = false;
    var sub: []const u8 = "size";
    for (args) |x| {
        if (std.mem.eql(u8, x, "-json") or std.mem.eql(u8, x, "--json")) json = true else if (std.mem.eql(u8, x, "-h") or std.mem.eql(u8, x, "-help") or std.mem.eql(u8, x, "--help")) {
            var hb: [1024]u8 = undefined;
            var fw = std.Io.File.stdout().writerStreaming(io, &hb);
            try fw.interface.writeAll(
                \\Usage:
                \\  tlz cache path [-json]   print the compiled-checker cache directory
                \\  tlz cache size [-json]   print number of cached checkers and total size
                \\  tlz cache list [-json]   list cached entries with their sizes
                \\  tlz cache clean [-json]  remove all cached entries
                \\
            );
            try fw.interface.flush();
            return 0;
        } else sub = x;
    }
    const dir_path = try cacheDir(a, io, env);
    var buf: [4096]u8 = undefined;
    var fw = std.Io.File.stdout().writerStreaming(io, &buf);
    const w = &fw.interface;

    if (std.mem.eql(u8, sub, "path")) {
        if (json) {
            try w.writeAll("{\"status\":\"ok\",\"path\":");
            try rt.jsonStr(w, dir_path);
            try format.jsonTail(w);
            try w.writeAll("}\n");
        } else try w.print("{s}\n", .{dir_path});
        try w.flush();
        return 0;
    }

    const Entry = struct { name: []const u8, bytes: u64 };
    var entries: std.ArrayList(Entry) = .empty;
    var total: u64 = 0;
    if (std.Io.Dir.cwd().openDir(io, dir_path, .{ .iterate = true })) |d0| {
        var dir = d0;
        defer dir.close(io);
        var it = dir.iterate();
        while (it.next(io) catch null) |e| {
            const sub_path = try std.fs.path.join(a, &.{ dir_path, e.name });
            const sz: u64 = if (e.kind == .directory) dirSize(a, io, sub_path) else blk: {
                const st = dir.statFile(io, e.name, .{}) catch break :blk 0;
                break :blk st.size;
            };
            try entries.append(a, .{ .name = try a.dupe(u8, e.name), .bytes = sz });
            total += sz;
        }
    } else |_| {}

    if (std.mem.eql(u8, sub, "size")) {
        if (json) {
            try w.writeAll("{\"status\":\"ok\",\"path\":");
            try rt.jsonStr(w, dir_path);
            try w.print(",\"entries\":{d},\"bytes\":{d}", .{ entries.items.len, total });
            try format.jsonTail(w);
            try w.writeAll("}\n");
        } else try w.print("{s}: {d} entries, {d:.2} MB ({d} bytes)\n", .{ dir_path, entries.items.len, @as(f64, @floatFromInt(total)) / (1024.0 * 1024.0), total });
        try w.flush();
        return 0;
    }

    if (std.mem.eql(u8, sub, "list")) {
        if (json) {
            try w.writeAll("{\"status\":\"ok\",\"path\":");
            try rt.jsonStr(w, dir_path);
            try w.writeAll(",\"entries\":[");
            for (entries.items, 0..) |e, k| {
                if (k > 0) try w.writeByte(',');
                try w.writeAll("{\"name\":");
                try rt.jsonStr(w, e.name);
                try w.print(",\"bytes\":{d}}}", .{e.bytes});
            }
            try w.print("],\"bytes\":{d}", .{total});
            try format.jsonTail(w);
            try w.writeAll("}\n");
        } else {
            for (entries.items) |e| try w.print("{s}  {d} KB\n", .{ e.name, (e.bytes + 1023) / 1024 });
            try w.print("Total: {d} entries, {d:.2} MB\n", .{ entries.items.len, @as(f64, @floatFromInt(total)) / (1024.0 * 1024.0) });
        }
        try w.flush();
        return 0;
    }

    if (std.mem.eql(u8, sub, "clean")) {
        var removed: usize = 0;
        for (entries.items) |e| {
            const sub_path = try std.fs.path.join(a, &.{ dir_path, e.name });
            std.Io.Dir.cwd().deleteTree(io, sub_path) catch continue;
            removed += 1;
        }
        if (json) {
            try w.writeAll("{\"status\":\"ok\",\"path\":");
            try rt.jsonStr(w, dir_path);
            try w.print(",\"removed\":{d},\"bytesFreed\":{d}", .{ removed, total });
            try format.jsonTail(w);
            try w.writeAll("}\n");
        } else try w.print("Removed {d} entries ({d:.2} MB) from {s}\n", .{ removed, @as(f64, @floatFromInt(total)) / (1024.0 * 1024.0), dir_path });
        try w.flush();
        return 0;
    }

    const rep = format.Rep{ .a = a, .io = io, .json = json };
    return rep.failAt("config", 151, .{ .hint = "use `tlz cache path | size | list | clean`" }, "unknown cache subcommand '{s}'", .{sub});
}

test "cacheKey is deterministic and sensitive to emitted code" {
    const k1 = cacheKey("pub const x = 1;");
    const k2 = cacheKey("pub const x = 1;");
    const k3 = cacheKey("pub const x = 2;");
    try std.testing.expectEqualSlices(u8, &k1, &k2);
    try std.testing.expect(!std.mem.eql(u8, &k1, &k3));
}
