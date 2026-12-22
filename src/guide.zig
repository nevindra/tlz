//! `tlz guide`: version-locked embedded documentation for humans and coding agents.

const std = @import("std");
const rt = @import("rt.zig");

pub const Topic = enum {
    tlz,
    tla,
    mbt,
    patterns,

    pub fn name(t: Topic) []const u8 {
        return switch (t) {
            .tlz => "tlz",
            .tla => "tla",
            .mbt => "mbt",
            .patterns => "patterns",
        };
    }

    pub fn content(t: Topic) []const u8 {
        return switch (t) {
            .tlz => @embedFile("guides/tlz.md"),
            .tla => @embedFile("guides/tla.md"),
            .mbt => @embedFile("guides/mbt.md"),
            .patterns => @embedFile("guides/patterns.md"),
        };
    }
};

pub fn writeTo(w: *std.Io.Writer, topic: Topic, json: bool) !void {
    const text = topic.content();
    if (json) {
        try w.print("{{\"status\":\"ok\",\"version\":\"{s}\",\"schema\":{d},\"topic\":\"{s}\",\"guide\":", .{
            rt.version,
            rt.schema,
            topic.name(),
        });
        try std.json.Stringify.value(text, .{}, w);
        try w.writeAll("}\n");
    } else {
        try w.writeAll(text);
    }
}

pub fn run(io: std.Io, topic: Topic, json: bool) !u8 {
    var outbuf: [16 * 1024]u8 = undefined;
    var outw = std.Io.File.stdout().writerStreaming(io, &outbuf);
    try writeTo(&outw.interface, topic, json);
    try outw.interface.flush();
    return 0;
}
