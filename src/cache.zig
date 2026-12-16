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

/// Computes the 128-bit hex cache key for emitted Zig source + embedded runtime + toolchain/platform.
pub fn cacheKey(code: []const u8) [32]u8 {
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

pub const RunOpts = struct {
    workers: usize,
    json: bool,
    progress: bool,
    fast: bool = true,
    trace_diff: bool = false,
    simulate: bool = false,
    sim_num: u64 = 1000,
    sim_depth: u64 = 100,
    sim_seed: u64 = 1,
    max_states: ?u64,
    max_depth: ?u64,
    deadline_ns: ?i96,
};

pub fn runBinary(a: std.mem.Allocator, io: std.Io, o: RunOpts, bin: []const u8, consts: []const u8, spath: []const u8, src_files: []const ast.SrcFile) !u8 {
    var argv: std.ArrayList([]const u8) = .empty;
    try argv.appendSlice(a, &.{ bin, "-workers", try std.fmt.allocPrint(a, "{d}", .{o.workers}), "-consts", consts, "-file", spath });
    if (src_files.len > 1) for (src_files[1..]) |f| try argv.appendSlice(a, &.{ "-file", f.path });
    if (o.json) try argv.append(a, "-json");
    if (o.progress) try argv.append(a, "-progress");
    if (o.fast) try argv.append(a, "-fast") else try argv.append(a, "-deterministic");
    if (o.trace_diff) try argv.append(a, "-trace-diff");
    if (o.simulate) {
        try argv.appendSlice(a, &.{
            "-simulate", try std.fmt.allocPrint(a, "{d}", .{o.sim_num}),
            "-depth",    try std.fmt.allocPrint(a, "{d}", .{o.sim_depth}),
            "-seed",     try std.fmt.allocPrint(a, "{d}", .{o.sim_seed}),
        });
    }
    if (o.max_states) |n| try argv.appendSlice(a, &.{ "-maxstates", try std.fmt.allocPrint(a, "{d}", .{n}) });
    if (o.max_depth) |n| try argv.appendSlice(a, &.{ "-maxdepth", try std.fmt.allocPrint(a, "{d}", .{n}) });
    if (o.deadline_ns) |d| {
        const left = @max(0, d - std.Io.Timestamp.now(io, .awake).nanoseconds);
        try argv.appendSlice(a, &.{ "-timeout", try std.fmt.allocPrint(a, "{d:.3}", .{@as(f64, @floatFromInt(left)) / 1e9}) });
    }
    const rep = format.Rep{ .a = a, .io = io, .json = o.json };
    var child = std.process.spawn(io, .{ .argv = argv.items }) catch |e| {
        return rep.fail("semantic", 255, "cannot run {s}: {s}", .{ bin, @errorName(e) });
    };
    const term = try child.wait(io);
    if (term == .signal) {
        const code = childCode(term);
        if (o.json) {
            var buf: [1024]u8 = undefined;
            var fw = std.Io.File.stdout().writer(io, &buf);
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

/// Kills a child process (the zig build) at a deadline, unless it is done first.
const Watchdog = struct {
    io: std.Io,
    pid: std.process.Child.Id,
    deadline_ns: ?i96,
    done: std.atomic.Value(bool) = .init(false),

    fn run(d: *Watchdog) void {
        while (!d.done.load(.acquire)) {
            if (std.Io.Timestamp.now(d.io, .awake).nanoseconds >= d.deadline_ns.?) {
                std.posix.kill(d.pid, .KILL) catch {};
                return;
            }
            d.io.sleep(.fromMilliseconds(50), .awake) catch return;
        }
    }
};

/// Builds the binary for spec.zig/rt.zig into `<cache>/<hash>/spec`; null if zig
/// fails (or is killed at `deadline_ns`).
pub fn buildBinary(a: std.mem.Allocator, io: std.Io, cache: []const u8, hash: []const u8, em: Emitted, deadline_ns: ?i96) !?[]const u8 {
    const cwd = std.Io.Dir.cwd();
    var sfx: [8]u8 = undefined;
    randomSuffix(io, &sfx);
    const tmp = try std.fmt.allocPrint(a, "{s}/{s}.tmp-{s}", .{ cache, hash, sfx });
    const final = try std.fmt.allocPrint(a, "{s}/{s}", .{ cache, hash });
    try cwd.createDirPath(io, tmp);
    try cwd.writeFile(io, .{ .sub_path = try std.fmt.allocPrint(a, "{s}/spec.zig", .{tmp}), .data = em.code });
    try cwd.writeFile(io, .{ .sub_path = try std.fmt.allocPrint(a, "{s}/rt.zig", .{tmp}), .data = @embedFile("rt.zig") });
    try cwd.writeFile(io, .{ .sub_path = try std.fmt.allocPrint(a, "{s}/graph.zig", .{tmp}), .data = @embedFile("graph.zig") });
    var child = std.process.spawn(io, .{
        .argv = &.{ "zig", "build-exe", "-OReleaseFast", "-fstrip", "spec.zig" },
        .cwd = .{ .path = tmp },
        .stdin = .ignore,
        .stdout = .ignore,
        .stderr = .ignore,
    }) catch {
        cwd.deleteTree(io, tmp) catch {};
        return null;
    };
    var dog = Watchdog{ .io = io, .pid = child.id.?, .deadline_ns = deadline_ns };
    const dog_t: ?std.Thread = if (deadline_ns != null) std.Thread.spawn(.{}, Watchdog.run, .{&dog}) catch null else null;
    const term = child.wait(io);
    dog.done.store(true, .release);
    if (dog_t) |t| t.join();
    const ok = childCode(try term) == 0;
    if (!ok) {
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

/// -timeout ran out while the compiled checker was being built.
pub fn timedOutBuilding(rep: format.Rep, json: bool, stats: check.Stats, secs: f64) u8 {
    if (json) {
        var buf: [1024]u8 = undefined;
        var fw = std.Io.File.stdout().writer(rep.io, &buf);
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
            var fw = std.Io.File.stdout().writer(io, &hb);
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
    var fw = std.Io.File.stdout().writer(io, &buf);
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
