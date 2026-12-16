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
    constants: std.ArrayList(struct { name: []const u8, val: CValue, module: ?[]const u8 = null }) = .empty,
    /// CONSTANT N <- Def: N (a constant or a definition) means the spec's definition Def
    substs: std.ArrayList(Subst) = .empty,
    invariants: std.ArrayList([]const u8) = .empty,
    properties: std.ArrayList([]const u8) = .empty,
    constraints: std.ArrayList([]const u8) = .empty,
    action_constraints: std.ArrayList([]const u8) = .empty,
    check_deadlock: bool = true,
    /// SYMMETRY / VIEW / ALIAS / POSTCONDITION: a definition's name, and where it is
    symmetry: ?Named = null,
    view: ?Named = null,
    alias: ?Named = null,
    postcondition: ?Named = null,
};

pub const Named = struct { name: []const u8, line: u32, col: u32 };

/// module: N <- [M] Def, a substitution for N in module M only.
pub const Subst = struct { name: []const u8, def: []const u8, line: u32, col: u32, module: ?[]const u8 = null };

/// Where and why a cfg could not be read.
pub const Diag = struct { msg: []const u8 = "", line: u32 = 0, col: u32 = 0 };

/// The keywords a cfg may use, for messages.
pub const keywords = "SPECIFICATION, INIT, NEXT, CONSTANT(S), INVARIANT(S), PROPERTY/PROPERTIES, CONSTRAINT(S), ACTION_CONSTRAINT(S), CHECK_DEADLOCK, SYMMETRY, VIEW, ALIAS, POSTCONDITION";

const Section = enum { none, constants, invariants, properties, constraints, action_constraints };

/// Reads an identifier or qualified name (`M!Op`, `M!N!Op`).
fn readName(a: std.mem.Allocator, ts: []const lx.Token, i: *usize) !?[]const u8 {
    if (ts[i.*].tag != .ident) return null;
    var name = ts[i.*].text;
    i.* += 1;
    while (ts[i.*].tag == .bang and (ts[i.* + 1].tag == .ident or ts[i.* + 1].tag == .number)) {
        name = try std.fmt.allocPrint(a, "{s}!{s}", .{ name, ts[i.* + 1].text });
        i.* += 2;
    }
    return name;
}

pub fn parse(a: std.mem.Allocator, src: []const u8, d: *Diag) !Config {
    var l = lx.Lexer{ .src = src };
    var toks: std.ArrayList(lx.Token) = .empty;
    var msg: []const u8 = "";
    const err = &msg;
    errdefer d.msg = msg;
    while (true) {
        const t = l.next() catch {
            err.* = l.err_msg;
            d.line = l.err_line;
            d.col = l.err_col;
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
            if (eq(word, "SPECIFICATION") or eq(word, "INIT") or eq(word, "NEXT")) {
                i += 1;
                const nm = (try readName(a, ts, &i)) orelse {
                    err.* = std.fmt.allocPrint(a, "expected a definition's name after {s}", .{word}) catch "expected a name";
                    d.line = t.line;
                    d.col = t.col;
                    return error.CfgError;
                };
                if (eq(word, "SPECIFICATION")) c.specification = nm else if (eq(word, "INIT")) c.init = nm else c.next = nm;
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
                const nt = ts[i + 1];
                if (nt.tag != .kw_true and nt.tag != .kw_false) {
                    err.* = "expected TRUE or FALSE after CHECK_DEADLOCK";
                    d.line = t.line;
                    d.col = t.col;
                    return error.CfgError;
                }
                c.check_deadlock = nt.tag == .kw_true;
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
            } else if (eq(word, "SYMMETRY") or eq(word, "VIEW") or eq(word, "ALIAS") or eq(word, "POSTCONDITION")) {
                const nt = ts[i + 1];
                i += 1;
                const nm = (try readName(a, ts, &i)) orelse {
                    err.* = std.fmt.allocPrint(a, "expected a definition's name after {s}", .{word}) catch "expected a name";
                    d.line = t.line;
                    d.col = t.col;
                    return error.CfgError;
                };
                const named: Named = .{ .name = nm, .line = nt.line, .col = nt.col };
                if (eq(word, "SYMMETRY")) c.symmetry = named else if (eq(word, "VIEW")) c.view = named else if (eq(word, "ALIAS")) c.alias = named else c.postcondition = named;
                sec = .none;
                continue;
            }
        }
        d.line = t.line;
        d.col = t.col;
        switch (sec) {
            .constants => {
                // N <- Def (the lexer reads <- as < -)
                if (t.tag == .ident and ts[i + 1].tag == .lt and ts[i + 2].tag == .minus and ts[i + 2].line == ts[i + 1].line and ts[i + 2].col == ts[i + 1].col + 1) {
                    i += 3;
                    var smod: ?[]const u8 = null;
                    if (ts[i].tag == .lbrack) {
                        if (ts[i + 1].tag != .ident or ts[i + 2].tag != .rbrack) {
                            err.* = "expected N <- [Module] Def";
                            return error.CfgError;
                        }
                        smod = ts[i + 1].text;
                        i += 3;
                    }
                    const def_name = (try readName(a, ts, &i)) orelse {
                        err.* = "expected a definition's name after <-";
                        return error.CfgError;
                    };
                    try c.substs.append(a, .{ .name = word, .def = def_name, .line = t.line, .col = t.col, .module = smod });
                    continue;
                }
                if (t.tag != .ident or ts[i + 1].tag != .eq) {
                    err.* = "expected NAME = value or NAME <- Def in CONSTANTS";
                    return error.CfgError;
                }
                i += 2;
                // N = [M] v: N of module M (merged, so the same N)
                var vmod: ?[]const u8 = null;
                if (ts[i].tag == .lbrack and ts[i + 1].tag == .ident and ts[i + 2].tag == .rbrack) {
                    vmod = ts[i + 1].text;
                    i += 3;
                }
                const v = try value(a, ts, &i, err);
                try c.constants.append(a, .{ .name = word, .val = v, .module = vmod });
            },
            .invariants, .properties, .constraints, .action_constraints => {
                const nm = (try readName(a, ts, &i)) orelse {
                    err.* = std.fmt.allocPrint(a, "expected a definition's name in cfg, got '{s}'", .{word}) catch "expected a name in cfg";
                    return error.CfgError;
                };
                switch (sec) {
                    .invariants => try c.invariants.append(a, nm),
                    .properties => try c.properties.append(a, nm),
                    .constraints => try c.constraints.append(a, nm),
                    .action_constraints => try c.action_constraints.append(a, nm),
                    else => unreachable,
                }
            },
            .none => {
                err.* = if (t.tag == .ident)
                    std.fmt.allocPrint(a, "unexpected '{s}' in cfg: not a cfg keyword (" ++ keywords ++ ")", .{word}) catch "unexpected token in cfg"
                else
                    std.fmt.allocPrint(a, "unexpected '{s}' in cfg", .{word}) catch "unexpected token in cfg";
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
    if (t.tag == .eof) {
        err.* = "unexpected end of cfg where a constant value was expected";
        return error.CfgError;
    }
    i.* += 1;
    switch (t.tag) {
        .number => {
            const v = std.fmt.parseInt(i64, t.text, 10) catch {
                err.* = "invalid integer in cfg";
                return error.CfgError;
            };
            return .{ .int = v };
        },
        .minus => {
            const n = ts[i.*];
            if (n.tag != .number) {
                err.* = "expected integer after '-' in cfg";
                return error.CfgError;
            }
            i.* += 1;
            const mag = std.fmt.parseInt(i128, n.text, 10) catch {
                err.* = "invalid integer in cfg";
                return error.CfgError;
            };
            const neg = -mag;
            if (neg < std.math.minInt(i64) or neg > std.math.maxInt(i64)) {
                err.* = "integer out of range in cfg";
                return error.CfgError;
            }
            return .{ .int = @intCast(neg) };
        },
        .kw_true => return .{ .boolean = true },
        .kw_false => return .{ .boolean = false },
        .string => return .{ .str = try lx.unescapeString(a, t.text) },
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

test "cfg: parses standard directives, qualified names, and rejects truncated input" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var diag: Diag = .{};
    const c = try parse(a,
        \\SPECIFICATION Spec
        \\CONSTANTS
        \\  N = 3
        \\  Procs = {p1, p2}
        \\  Op <- [M] MyOp
        \\INVARIANT M!Inv
        \\PROPERTY Live
        \\SYMMETRY Perms
        \\VIEW V
        \\CHECK_DEADLOCK FALSE
    , &diag);
    try std.testing.expectEqualStrings("Spec", c.specification.?);
    try std.testing.expectEqual(@as(usize, 2), c.constants.items.len);
    try std.testing.expectEqual(@as(usize, 1), c.substs.items.len);
    try std.testing.expectEqualStrings("M!Inv", c.invariants.items[0]);
    try std.testing.expect(!c.check_deadlock);

    // Truncated / malformed cfg inputs must return CfgError, never panic OOB
    const bads = [_][]const u8{ "INIT", "CONSTANTS X =", "CONSTANTS X = {1,", "CHECK_DEADLOCK MAYBE", "SYMMETRY" };
    for (bads) |src| {
        try std.testing.expectError(error.CfgError, parse(a, src, &diag));
    }
}

test "fuzz cfg parser never panics" {
    const Context = struct {
        fn testOne(_: @This(), smith: *std.testing.Smith) anyerror!void {
            var buf: [4096]u8 = undefined;
            const input = buf[0..smith.slice(&buf)];
            var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
            defer arena.deinit();
            var diag: Diag = .{};
            _ = parse(arena.allocator(), input, &diag) catch {};
        }
    };
    try std.testing.fuzz(Context{}, Context.testOne, .{ .corpus = &.{
        "INIT Init\nNEXT Next\nCONSTANTS N = {1, 2}\nINVARIANT Inv\n",
        "CONSTANTS X = {",
    } });
}
