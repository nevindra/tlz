//! "Did you mean ...?" suggestions for error messages.

const std = @import("std");

/// Edit distance between `a` and `b` (Levenshtein; ASCII case differences cost 0.5
/// rounded down, so `inv` is close to `Inv`). Gives up above 16.
fn distance(a: []const u8, b: []const u8) usize {
    if (a.len > 64 or b.len > 64) return 99;
    var prev: [65]usize = undefined;
    var cur: [65]usize = undefined;
    for (0..b.len + 1) |j| prev[j] = j * 2;
    for (a, 0..) |ca, i| {
        cur[0] = (i + 1) * 2;
        for (b, 0..) |cb, j| {
            const sub: usize = if (ca == cb) 0 else if (std.ascii.toLower(ca) == std.ascii.toLower(cb)) 1 else 2;
            cur[j + 1] = @min(@min(prev[j + 1] + 2, cur[j] + 2), prev[j] + sub);
        }
        @memcpy(prev[0 .. b.len + 1], cur[0 .. b.len + 1]);
    }
    return prev[b.len] / 2;
}

/// The candidate closest to `name`, if it is close enough to be a likely typo.
pub fn closest(name: []const u8, candidates: []const []const u8) ?[]const u8 {
    var best: ?[]const u8 = null;
    var best_d: usize = std.math.maxInt(usize);
    const limit = @max(@as(usize, 2), name.len / 3);
    for (candidates) |c| {
        if (std.mem.eql(u8, c, name)) continue;
        const d = distance(name, c);
        if (d <= limit and d < best_d) {
            best = c;
            best_d = d;
        }
    }
    return best;
}

/// "did you mean 'X'?" or null.
pub fn didYouMean(a: std.mem.Allocator, name: []const u8, candidates: []const []const u8) ?[]const u8 {
    const c = closest(name, candidates) orelse return null;
    return std.fmt.allocPrint(a, "did you mean '{s}'?", .{c}) catch null;
}

test "closest" {
    const cs = [_][]const u8{ "Init", "Next", "TypeOK", "Inv" };
    try std.testing.expectEqualStrings("Inv", closest("inv", &cs).?);
    try std.testing.expectEqualStrings("TypeOK", closest("TypeOk", &cs).?);
    try std.testing.expect(closest("Zebra", &cs) == null);
}
