//! TLC model config (.cfg) parser.

const std = @import("std");
const lx = @import("lexer.zig");

pub const CValue = union(enum) {
    int: i64,
    boolean: bool,
    str: []const u8,
    model: []const u8,
    set: []CValue,
};

pub const Config = struct {
    specification: ?[]const u8 = null,
    init: ?[]const u8 = null,
    next: ?[]const u8 = null,
    constants: std.ArrayList(struct { name: []const u8, val: CValue }) = .empty,
    invariants: std.ArrayList([]const u8) = .empty,
    properties: std.ArrayList([]const u8) = .empty,
    constraints: std.ArrayList([]const u8) = .empty,
    action_constraints: std.ArrayList([]const u8) = .empty,
    check_deadlock: bool = true,
    unsupported: ?[]const u8 = null,
};

const Section = enum { none, constants, invariants, properties, constraints, action_constraints, other };

pub fn parse(a: std.mem.Allocator, src: []const u8, err: *[]const u8) !Config {
    var l = lx.Lexer{ .src = src };
    var toks: std.ArrayList(lx.Token) = .empty;
    while (true) {
        const t = l.next() catch {
            err.* = l.err_msg;
            return error.CfgError;
        };
        try toks.append(a, t);
        if (t.tag == .eof) break;
    }
    var c = Config{};
    var i: usize = 0;
    var sec: Section = .none;
    const ts = toks.items;
    while (ts[i].tag != .eof) {
        const t = ts[i];
        const word = t.text;
        if (t.tag == .kw_constant) {
            sec = .constants;
            i += 1;
            continue;
        }
        if (t.tag == .ident) {
            if (eq(word, "SPECIFICATION")) {
                c.specification = ts[i + 1].text;
                i += 2;
                sec = .none;
                continue;
            } else if (eq(word, "INIT")) {
                c.init = ts[i + 1].text;
                i += 2;
                sec = .none;
                continue;
            } else if (eq(word, "NEXT")) {
                c.next = ts[i + 1].text;
                i += 2;
                sec = .none;
                continue;
            } else if (eq(word, "INVARIANT") or eq(word, "INVARIANTS")) {
                sec = .invariants;
                i += 1;
                continue;
            } else if (eq(word, "PROPERTY") or eq(word, "PROPERTIES")) {
                sec = .properties;
                i += 1;
                continue;
            } else if (eq(word, "CHECK_DEADLOCK")) {
                c.check_deadlock = ts[i + 1].tag == .kw_true;
                i += 2;
                sec = .none;
                continue;
            } else if (eq(word, "CONSTRAINT") or eq(word, "CONSTRAINTS")) {
                sec = .constraints;
                i += 1;
                continue;
            } else if (eq(word, "ACTION_CONSTRAINT") or eq(word, "ACTION_CONSTRAINTS")) {
                sec = .action_constraints;
                i += 1;
                continue;
            } else if (eq(word, "SYMMETRY") or eq(word, "VIEW") or eq(word, "ALIAS")) {
                c.unsupported = word;
                sec = .other;
                i += 1;
                continue;
            }
        }
        switch (sec) {
            .constants => {
                if (t.tag != .ident or ts[i + 1].tag != .eq) {
                    err.* = "expected NAME = value in CONSTANTS (substitutions with <- are not supported)";
                    return error.CfgError;
                }
                i += 2;
                const v = try value(a, ts, &i, err);
                try c.constants.append(a, .{ .name = word, .val = v });
            },
            .invariants => {
                try c.invariants.append(a, word);
                i += 1;
            },
            .properties => {
                try c.properties.append(a, word);
                i += 1;
            },
            .constraints => {
                try c.constraints.append(a, word);
                i += 1;
            },
            .action_constraints => {
                try c.action_constraints.append(a, word);
                i += 1;
            },
            else => {
                err.* = "unexpected token in cfg";
                return error.CfgError;
            },
        }
    }
    return c;
}

fn eq(a: []const u8, b: []const u8) bool {
    return std.mem.eql(u8, a, b);
}

fn value(a: std.mem.Allocator, ts: []const lx.Token, i: *usize, err: *[]const u8) !CValue {
    const t = ts[i.*];
    i.* += 1;
    switch (t.tag) {
        .number => return .{ .int = try std.fmt.parseInt(i64, t.text, 10) },
        .minus => {
            const n = ts[i.*];
            i.* += 1;
            return .{ .int = -(try std.fmt.parseInt(i64, n.text, 10)) };
        },
        .kw_true => return .{ .boolean = true },
        .kw_false => return .{ .boolean = false },
        .string => return .{ .str = t.text[1 .. t.text.len - 1] },
        .ident => return .{ .model = t.text },
        .lbrace => {
            var items: std.ArrayList(CValue) = .empty;
            if (ts[i.*].tag == .rbrace) {
                i.* += 1;
                return .{ .set = &.{} };
            }
            while (true) {
                try items.append(a, try value(a, ts, i, err));
                if (ts[i.*].tag == .comma) {
                    i.* += 1;
                    continue;
                }
                if (ts[i.*].tag != .rbrace) {
                    err.* = "expected } in a cfg set";
                    return error.CfgError;
                }
                i.* += 1;
                break;
            }
            return .{ .set = try items.toOwnedSlice(a) };
        },
        else => {
            err.* = "unsupported constant value in cfg";
            return error.CfgError;
        },
    }
}
