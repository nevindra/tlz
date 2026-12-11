//! `tlz update`: replace this binary with the latest release from GitHub.
//!
//! A release has, for each platform, the bare binary `tlz-<os>-<arch>`, and
//! `SHA256SUMS` and `VERSION` (the version, without the v). The binary is
//! checked against SHA256SUMS, written next to the running one, and renamed
//! over it (atomic on POSIX; the running process keeps its old file).

const std = @import("std");
const builtin = @import("builtin");
const rt = @import("rt.zig");

pub const repo = "nevindra/tlz";
const base = "https://github.com/" ++ repo ++ "/releases";

/// The release asset for this build, or null on a platform with no release.
pub const asset: ?[]const u8 = blk: {
    const os = switch (builtin.os.tag) {
        .linux => "linux",
        .macos => "macos",
        else => break :blk null,
    };
    const arch = switch (builtin.cpu.arch) {
        .x86_64 => "x86_64",
        .aarch64 => "aarch64",
        else => break :blk null,
    };
    break :blk "tlz-" ++ os ++ "-" ++ arch;
};

const usage =
    \\Usage: tlz update [-check]
    \\
    \\Replaces this tlz with the latest release from github.com/
++ repo ++
    \\.
    \\  -check   only say whether there is a newer release
    \\
;

pub fn run(init: std.process.Init, args: []const []const u8) !u8 {
    const io = init.io;
    const a = init.arena.allocator();
    var out_buf: [512]u8 = undefined;
    var fw = std.Io.File.stdout().writer(io, &out_buf);
    const out = &fw.interface;
    defer out.flush() catch {};

    var check_only = false;
    for (args) |x| {
        const nm = if (std.mem.startsWith(u8, x, "--")) x[2..] else if (std.mem.startsWith(u8, x, "-")) x[1..] else x;
        if (std.mem.eql(u8, nm, "check")) {
            check_only = true;
        } else if (std.mem.eql(u8, nm, "help") or std.mem.eql(u8, nm, "h")) {
            try out.writeAll(usage);
            return 0;
        } else {
            std.debug.print("tlz update: unknown argument '{s}'\n{s}", .{ x, usage });
            return 2;
        }
    }

    var client: std.http.Client = .{ .allocator = a, .io = io };
    defer client.deinit();
    client.initDefaultProxies(a, init.environ_map) catch {};

    const latest_raw = get(&client, a, base ++ "/latest/download/VERSION") catch |e| {
        std.debug.print("tlz update: cannot read the latest release from {s}: {s}\n", .{ base, @errorName(e) });
        return 1;
    };
    const latest = std.mem.trim(u8, latest_raw, " \t\r\n");
    const cmp = compareVersions(latest, rt.version);
    if (cmp != .gt) {
        try out.print("tlz {s} is the latest release\n", .{rt.version});
        return 0;
    }
    if (check_only) {
        try out.print("tlz {s} is out (this is {s}): run `tlz update`\n", .{ latest, rt.version });
        return 0;
    }
    const name = asset orelse {
        std.debug.print("tlz update: there is no release binary for this platform; build tlz {s} from source\n", .{latest});
        return 1;
    };

    const dir_url = try std.fmt.allocPrint(a, base ++ "/download/v{s}/", .{latest});
    try out.print("downloading tlz {s} ({s})...\n", .{ latest, name });
    try out.flush();
    const sums = get(&client, a, try std.mem.concat(a, u8, &.{ dir_url, "SHA256SUMS" })) catch |e| {
        std.debug.print("tlz update: cannot download SHA256SUMS: {s}\n", .{@errorName(e)});
        return 1;
    };
    const want = sumFor(sums, name) orelse {
        std.debug.print("tlz update: SHA256SUMS of {s} has no line for {s}\n", .{ latest, name });
        return 1;
    };
    const bin = get(&client, a, try std.mem.concat(a, u8, &.{ dir_url, name })) catch |e| {
        std.debug.print("tlz update: cannot download {s}: {s}\n", .{ name, @errorName(e) });
        return 1;
    };
    var digest: [32]u8 = undefined;
    std.crypto.hash.sha2.Sha256.hash(bin, &digest, .{});
    const got = std.fmt.bytesToHex(digest, .lower);
    if (!std.ascii.eqlIgnoreCase(&got, want)) {
        std.debug.print("tlz update: the download does not match SHA256SUMS; nothing was changed\n", .{});
        return 1;
    }

    // next to the running binary, then over it
    const self = try std.process.executablePathAlloc(io, a);
    const tmp = try std.fmt.allocPrint(a, "{s}.update", .{self});
    const cwd = std.Io.Dir.cwd();
    cwd.writeFile(io, .{ .sub_path = tmp, .data = bin, .flags = .{ .permissions = .executable_file } }) catch |e| {
        std.debug.print("tlz update: cannot write {s}: {s} (is the directory writable? try with sudo)\n", .{ tmp, @errorName(e) });
        return 1;
    };
    std.Io.Dir.renameAbsolute(tmp, self, io) catch |e| {
        cwd.deleteFile(io, tmp) catch {};
        std.debug.print("tlz update: cannot replace {s}: {s}\n", .{ self, @errorName(e) });
        return 1;
    };
    try out.print("tlz {s} -> {s} ({s})\n", .{ rt.version, latest, self });
    return 0;
}

fn get(client: *std.http.Client, a: std.mem.Allocator, url: []const u8) ![]u8 {
    var aw: std.Io.Writer.Allocating = .init(a);
    const r = try client.fetch(.{
        .location = .{ .url = url },
        .response_writer = &aw.writer,
        .headers = .{ .user_agent = .{ .override = "tlz-update" } },
        .redirect_behavior = @enumFromInt(5),
    });
    if (r.status != .ok) return error.HttpNotFound;
    return aw.written();
}

/// The hex digest SHA256SUMS gives for name (lines "<hex>  <name>").
fn sumFor(sums: []const u8, name: []const u8) ?[]const u8 {
    var lines = std.mem.tokenizeScalar(u8, sums, '\n');
    while (lines.next()) |line| {
        var it = std.mem.tokenizeAny(u8, line, " \t*\r");
        const hex = it.next() orelse continue;
        const file = it.next() orelse continue;
        if (std.mem.eql(u8, file, name) and hex.len == 64) return hex;
    }
    return null;
}

/// Compares dotted versions numerically ("0.10.0" > "0.9.1").
pub fn compareVersions(x: []const u8, y: []const u8) std.math.Order {
    var i = std.mem.tokenizeScalar(u8, std.mem.trimStart(u8, x, "v"), '.');
    var j = std.mem.tokenizeScalar(u8, std.mem.trimStart(u8, y, "v"), '.');
    while (true) {
        const p = i.next();
        const q = j.next();
        if (p == null and q == null) return .eq;
        const a = if (p) |s| std.fmt.parseInt(u64, s, 10) catch 0 else 0;
        const b = if (q) |s| std.fmt.parseInt(u64, s, 10) catch 0 else 0;
        if (a != b) return std.math.order(a, b);
    }
}

test "versions" {
    try std.testing.expectEqual(std.math.Order.gt, compareVersions("0.10.0", "0.9.1"));
    try std.testing.expectEqual(std.math.Order.eq, compareVersions("v0.1.0", "0.1"));
    try std.testing.expectEqual(std.math.Order.lt, compareVersions("0.1.0", "0.1.1"));
}

test "sums" {
    const s = "abc  x\n" ++ "0123456789012345678901234567890123456789012345678901234567890123  tlz-linux-x86_64\n";
    try std.testing.expect(sumFor(s, "tlz-linux-x86_64") != null);
    try std.testing.expect(sumFor(s, "x") == null);
}
