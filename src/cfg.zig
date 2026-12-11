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
    /// SYMMETRY / VIEW / ALIAS: a definition's name, and where it is
    symmetry: ?Named = null,
    view: ?Named = null,
    alias: ?Named = null,
    unsupported: ?[]const u8 = null,
    unsupported_line: u32 = 0,
    unsupported_col: u32 = 0,
};

pub const Named = struct { name: []const u8, line: u32, col: u32 };

/// module: N <- [M] Def, a substitution for N in module M only.
pub const Subst = struct { name: []const u8, def: []const u8, line: u32, col: u32, module: ?[]const u8 = null };

/// Where and why a cfg could not be read.
pub const Diag = struct { msg: []const u8 = "", line: u32 = 0, col: u32 = 0 };

/// The keywords a cfg may use, for messages.
pub const keywords = "SPECIFICATION, INIT, NEXT, CONSTANT(S), INVARIANT(S), PROPERTY/PROPERTIES, CONSTRAINT(S), ACTION_CONSTRAINT(S), CHECK_DEADLOCK, SYMMETRY, VIEW, ALIAS";

const Section = enum { none, constants, invariants, properties, constraints, action_constraints, other };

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
                const nt = ts[i + 1];
                if (nt.tag != .ident) {
                    err.* = std.fmt.allocPrint(a, "expected a definition's name after {s}", .{word}) catch "expected a name";
                    d.line = t.line;
                    d.col = t.col;
                    return error.CfgError;
                }
                const named: Named = .{ .name = nt.text, .line = nt.line, .col = nt.col };
                if (eq(word, "SYMMETRY")) c.symmetry = named else if (eq(word, "VIEW")) c.view = named else c.alias = named;
                i += 2;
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
                    var dn = ts[i + 3];
                    var smod: ?[]const u8 = null;
                    if (dn.tag == .lbrack) {
                        // N <- [M] Def: N of module M; tlz has merged the modules, so
                        // it is the same N (unless two modules declare one each)
                        if (ts[i + 4].tag != .ident or ts[i + 5].tag != .rbrack) {
                            err.* = "expected N <- [Module] Def";
                            return error.CfgError;
                        }
                        smod = ts[i + 4].text;
                        i += 3;
                        dn = ts[i + 3];
                    }
                    if (dn.tag != .ident) {
                        err.* = "expected a definition's name after <-";
                        return error.CfgError;
                    }
                    try c.substs.append(a, .{ .name = word, .def = dn.text, .line = t.line, .col = t.col, .module = smod });
                    i += 4;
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
            // the operands of an unsupported section (SYMMETRY S): reported by the caller
            .other => i += 1,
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
