//! TLA+ lexer. Keeps line and column on every token: junction lists
//! (bulleted /\ and \/) are delimited by column, so the parser needs them.

const std = @import("std");

pub const Tag = enum {
    eof,
    ident,
    number,
    string,
    // punctuation
    lparen,
    rparen,
    lbrack,
    rbrack,
    lbrace,
    rbrace,
    langle, // <<
    rangle, // >>
    comma,
    colon,
    dot,
    dotdot,
    prime,
    bang,
    at,
    at_at, // @@
    colon_gt, // :>
    underscore,
    caret, // ^
    colon_colon, // :: (a label)
    def_eq, // ==
    sep, // ---- (4 or more)
    end_module, // ==== (4 or more)
    // operators
    eq,
    neq, // # or /=
    lt,
    gt,
    le,
    ge,
    plus,
    minus,
    star,
    percent,
    land, // /\
    lor, // \/
    lnot, // ~
    implies, // =>
    equiv, // <=>
    mapsto, // |->
    arrow, // ->
    box, // []
    diamond, // <>
    leadsto, // ~>
    in, // \in
    notin,
    cup,
    cap,
    setminus, // \ (alone)
    subseteq,
    times, // \X
    div, // \div
    exists, // \E
    forall, // \A
    infix_op, // any other \word: a user-defined infix operator, or \o
    // keywords
    kw_module,
    kw_extends,
    kw_constant,
    kw_variable,
    kw_if,
    kw_then,
    kw_else,
    kw_let,
    kw_in,
    kw_choose,
    kw_except,
    kw_unchanged,
    kw_case,
    kw_other,
    kw_subset,
    kw_union,
    kw_domain,
    kw_enabled,
    kw_true,
    kw_false,
    kw_boolean,
    kw_assume,
};

pub const Token = struct {
    tag: Tag,
    text: []const u8,
    line: u32,
    col: u32, // 1-based
};

const keywords = std.StaticStringMap(Tag).initComptime(.{
    .{ "MODULE", .kw_module },
    .{ "EXTENDS", .kw_extends },
    .{ "CONSTANT", .kw_constant },
    .{ "CONSTANTS", .kw_constant },
    .{ "VARIABLE", .kw_variable },
    .{ "VARIABLES", .kw_variable },
    .{ "IF", .kw_if },
    .{ "THEN", .kw_then },
    .{ "ELSE", .kw_else },
    .{ "LET", .kw_let },
    .{ "IN", .kw_in },
    .{ "CHOOSE", .kw_choose },
    .{ "EXCEPT", .kw_except },
    .{ "UNCHANGED", .kw_unchanged },
    .{ "CASE", .kw_case },
    .{ "OTHER", .kw_other },
    .{ "SUBSET", .kw_subset },
    .{ "UNION", .kw_union },
    .{ "DOMAIN", .kw_domain },
    .{ "ENABLED", .kw_enabled },
    .{ "TRUE", .kw_true },
    .{ "FALSE", .kw_false },
    .{ "BOOLEAN", .kw_boolean },
    .{ "ASSUME", .kw_assume },
});

const backslash_ops = std.StaticStringMap(Tag).initComptime(.{
    .{ "in", .in },
    .{ "notin", .notin },
    .{ "cup", .cup },
    .{ "union", .cup },
    .{ "cap", .cap },
    .{ "intersect", .cap },
    .{ "subseteq", .subseteq },
    .{ "X", .times },
    .{ "times", .times },
    .{ "div", .div },
    .{ "E", .exists },
    .{ "A", .forall },
    .{ "land", .land },
    .{ "lor", .lor },
    .{ "lnot", .lnot },
    .{ "neg", .lnot },
    .{ "equiv", .equiv },
    .{ "leq", .le },
    .{ "geq", .ge },
});

pub const Error = error{ LexError, OutOfMemory };

pub const Lexer = struct {
    src: []const u8,
    i: usize = 0,
    line: u32 = 1,
    line_start: usize = 0,
    prev_tag: Tag = .eof,
    prev_line: u32 = 0,
    err_msg: []const u8 = "",
    err_line: u32 = 0,
    err_col: u32 = 0,

    fn col(l: *const Lexer, at: usize) u32 {
        return @intCast(at - l.line_start + 1);
    }

    fn fail(l: *Lexer, msg: []const u8) Error {
        l.err_msg = msg;
        l.err_line = l.line;
        l.err_col = l.col(l.i);
        return error.LexError;
    }

    fn newline(l: *Lexer) void {
        l.line += 1;
        l.line_start = l.i + 1;
    }

    fn skipSpaceAndComments(l: *Lexer) Error!void {
        const s = l.src;
        while (l.i < s.len) {
            const c = s[l.i];
            if (c == '\n') {
                l.newline();
                l.i += 1;
            } else if (c == ' ' or c == '\t' or c == '\r') {
                l.i += 1;
            } else if (c == '\\' and l.i + 1 < s.len and s[l.i + 1] == '*') {
                while (l.i < s.len and s[l.i] != '\n') l.i += 1;
            } else if (c == '(' and l.i + 1 < s.len and s[l.i + 1] == '*') {
                // nested block comment
                var depth: usize = 1;
                l.i += 2;
                while (l.i < s.len and depth > 0) {
                    if (s[l.i] == '\n') {
                        l.newline();
                        l.i += 1;
                    } else if (s[l.i] == '(' and l.i + 1 < s.len and s[l.i + 1] == '*') {
                        depth += 1;
                        l.i += 2;
                    } else if (s[l.i] == '*' and l.i + 1 < s.len and s[l.i + 1] == ')') {
                        depth -= 1;
                        l.i += 2;
                    } else l.i += 1;
                }
                if (depth > 0) return l.fail("unterminated comment");
            } else break;
        }
    }

    fn isIdentChar(c: u8) bool {
        return std.ascii.isAlphanumeric(c) or c == '_';
    }

    pub fn next(l: *Lexer) Error!Token {
        try l.skipSpaceAndComments();
        const s = l.src;
        const start = l.i;
        const line = l.line;
        const c0 = l.col(start);
        if (l.i >= s.len) return .{ .tag = .eof, .text = "", .line = line, .col = c0 };
        const c = s[l.i];
        const rest = s[l.i..];

        const tok = struct {
            fn mk(lx: *Lexer, tag: Tag, len: usize, st: usize, ln: u32, cl: u32) Token {
                lx.i = st + len;
                lx.prev_tag = tag;
                lx.prev_line = ln;
                return .{ .tag = tag, .text = lx.src[st .. st + len], .line = ln, .col = cl };
            }
        }.mk;

        if (std.ascii.isDigit(c)) {
            var j = l.i;
            while (j < s.len and std.ascii.isDigit(s[j])) j += 1;
            // identifiers may start with digits (e.g. "1a"); treat as ident then
            if (j < s.len and (std.ascii.isAlphabetic(s[j]) or s[j] == '_')) {
                while (j < s.len and isIdentChar(s[j])) j += 1;
                return tok(l, .ident, j - l.i, start, line, c0);
            }
            return tok(l, .number, j - l.i, start, line, c0);
        }
        // _x is an identifier, except immediately after ] or >> on the same line ([A]_vars, <<A>>_v)
        const ident_us = c == '_' and l.i + 1 < s.len and isIdentChar(s[l.i + 1]) and
            (l.prev_line != line or (l.prev_tag != .rbrack and l.prev_tag != .rangle));
        if (std.ascii.isAlphabetic(c) or ident_us) {
            var j = l.i;
            while (j < s.len and isIdentChar(s[j])) j += 1;
            const word = s[l.i..j];
            if (keywords.get(word)) |kw| return tok(l, kw, j - l.i, start, line, c0);
            return tok(l, .ident, j - l.i, start, line, c0);
        }
        if (c == '"') {
            var j = l.i + 1;
            while (j < s.len and s[j] != '"') {
                if (s[j] == '\\') j += 1;
                if (j < s.len and s[j] == '\n') return l.fail("newline in string");
                j += 1;
            }
            if (j >= s.len) return l.fail("unterminated string");
            return tok(l, .string, j + 1 - l.i, start, line, c0);
        }
        if (c == '-' and std.mem.startsWith(u8, rest, "----")) {
            var j = l.i;
            while (j < s.len and s[j] == '-') j += 1;
            return tok(l, .sep, j - l.i, start, line, c0);
        }
        if (c == '=' and std.mem.startsWith(u8, rest, "====")) {
            var j = l.i;
            while (j < s.len and s[j] == '=') j += 1;
            return tok(l, .end_module, j - l.i, start, line, c0);
        }
        if (c == '\\') {
            if (std.mem.startsWith(u8, rest, "\\/")) return tok(l, .lor, 2, start, line, c0);
            if (l.i + 2 < s.len) {
                const rad = s[l.i + 1];
                if (rad == 'b' or rad == 'B') {
                    if (s[l.i + 2] == '0' or s[l.i + 2] == '1') {
                        var j = l.i + 2;
                        while (j < s.len and isIdentChar(s[j])) j += 1;
                        for (s[l.i + 2 .. j]) |ch| if (ch != '0' and ch != '1') return l.fail("invalid binary literal");
                        return tok(l, .number, j - l.i, start, line, c0);
                    }
                } else if (rad == 'o' or rad == 'O') {
                    if (s[l.i + 2] >= '0' and s[l.i + 2] <= '7') {
                        var j = l.i + 2;
                        while (j < s.len and isIdentChar(s[j])) j += 1;
                        for (s[l.i + 2 .. j]) |ch| if (ch < '0' or ch > '7') return l.fail("invalid octal literal");
                        return tok(l, .number, j - l.i, start, line, c0);
                    }
                } else if (rad == 'h' or rad == 'H') {
                    if (std.ascii.isHex(s[l.i + 2])) {
                        var j = l.i + 2;
                        while (j < s.len and isIdentChar(s[j])) j += 1;
                        const all_hex = for (s[l.i + 2 .. j]) |ch| {
                            if (!std.ascii.isHex(ch)) break false;
                        } else true;
                        if (all_hex) return tok(l, .number, j - l.i, start, line, c0);
                        if (std.ascii.isDigit(s[l.i + 2])) return l.fail("invalid hexadecimal literal");
                    }
                }
            }
            var j = l.i + 1;
            while (j < s.len and std.ascii.isAlphabetic(s[j])) j += 1;
            if (j > l.i + 1) {
                if (backslash_ops.get(s[l.i + 1 .. j])) |t| return tok(l, t, j - l.i, start, line, c0);
                return tok(l, .infix_op, j - l.i, start, line, c0);
            }
            return tok(l, .setminus, 1, start, line, c0);
        }

        const Multi = struct { s: []const u8, t: Tag };
        const multis = [_]Multi{
            .{ .s = "-+->", .t = .infix_op },
            .{ .s = "(\\X)", .t = .infix_op }, // \otimes
            .{ .s = "<=>", .t = .equiv },
            .{ .s = "(+)", .t = .infix_op }, // \oplus
            .{ .s = "(-)", .t = .infix_op }, // \ominus
            .{ .s = "(.)", .t = .infix_op }, // \odot
            .{ .s = "(/)", .t = .infix_op }, // \oslash
            .{ .s = "|->", .t = .mapsto },
            .{ .s = "::=", .t = .infix_op },
            .{ .s = "...", .t = .infix_op },
            .{ .s = "==", .t = .def_eq },
            .{ .s = "/\\", .t = .land },
            .{ .s = "/=", .t = .neq },
            .{ .s = "//", .t = .infix_op },
            .{ .s = "=>", .t = .implies },
            .{ .s = "=<", .t = .le },
            .{ .s = "<=", .t = .le },
            .{ .s = "<:", .t = .infix_op },
            .{ .s = ">=", .t = .ge },
            .{ .s = "<<", .t = .langle },
            .{ .s = ">>", .t = .rangle },
            .{ .s = "->", .t = .arrow },
            .{ .s = "[]", .t = .box },
            .{ .s = "<>", .t = .diamond },
            .{ .s = "~>", .t = .leadsto },
            .{ .s = "..", .t = .dotdot },
            .{ .s = "@@", .t = .at_at },
            .{ .s = ":>", .t = .colon_gt },
            .{ .s = "::", .t = .colon_colon },
            .{ .s = ":=", .t = .infix_op },
            .{ .s = "++", .t = .infix_op },
            .{ .s = "--", .t = .infix_op },
            .{ .s = "%%", .t = .infix_op },
            .{ .s = "&&", .t = .infix_op },
            .{ .s = "||", .t = .infix_op },
            .{ .s = "|-", .t = .infix_op },
            .{ .s = "|=", .t = .infix_op },
            .{ .s = "-|", .t = .infix_op },
            .{ .s = "=|", .t = .infix_op },
            .{ .s = "!!", .t = .infix_op },
            .{ .s = "##", .t = .infix_op },
            .{ .s = "$$", .t = .infix_op },
            .{ .s = "??", .t = .infix_op },
            .{ .s = "^^", .t = .infix_op },
            .{ .s = "**", .t = .infix_op },
            .{ .s = "&", .t = .infix_op },
        };
        for (multis) |m| if (std.mem.startsWith(u8, rest, m.s)) return tok(l, m.t, m.s.len, start, line, c0);

        const single: ?Tag = switch (c) {
            '(' => .lparen,
            ')' => .rparen,
            '[' => .lbrack,
            ']' => .rbrack,
            '{' => .lbrace,
            '}' => .rbrace,
            ',' => .comma,
            ':' => .colon,
            '.' => .dot,
            '\'' => .prime,
            '!' => .bang,
            '@' => .at,
            '_' => .underscore,
            '^' => .caret,
            '=' => .eq,
            '#' => .neq,
            '<' => .lt,
            '>' => .gt,
            '+' => .plus,
            '-' => .minus,
            '*' => .star,
            '%' => .percent,
            '~' => .lnot,
            '/' => .infix_op,
            '|' => .infix_op,
            '$' => .infix_op,
            '?' => .infix_op,
            else => null,
        };
        if (single) |t| return tok(l, t, 1, start, line, c0);
        return l.fail("unexpected character");
    }
};

/// Parses a TLA+ integer literal: decimal or radix (\b, \o, \h, case-insensitive).
pub fn parseNumber(comptime T: type, text: []const u8) std.fmt.ParseIntError!T {
    if (text.len > 2 and text[0] == '\\') {
        const base: u8 = switch (text[1]) {
            'b', 'B' => 2,
            'o', 'O' => 8,
            'h', 'H' => 16,
            else => return error.InvalidCharacter,
        };
        return std.fmt.parseInt(T, text[2..], base);
    }
    return std.fmt.parseInt(T, text, 10);
}

/// Unescapes a quoted TLA+ string literal (`"a\"b\nc"` -> `a"b<LF>c`).
pub fn unescapeString(a: std.mem.Allocator, raw: []const u8) error{OutOfMemory}![]const u8 {
    if (raw.len < 2) return raw;
    const inner = raw[1 .. raw.len - 1];
    if (std.mem.indexOfScalar(u8, inner, '\\') == null) return inner;
    var out = try a.alloc(u8, inner.len);
    var n: usize = 0;
    var i: usize = 0;
    while (i < inner.len) : (i += 1) {
        if (inner[i] == '\\' and i + 1 < inner.len) {
            i += 1;
            switch (inner[i]) {
                '"' => out[n] = '"',
                '\\' => out[n] = '\\',
                'n' => out[n] = '\n',
                't' => out[n] = '\t',
                'r' => out[n] = '\r',
                'f' => out[n] = '\x0c',
                else => |ch| {
                    out[n] = '\\';
                    n += 1;
                    out[n] = ch;
                },
            }
        } else {
            out[n] = inner[i];
        }
        n += 1;
    }
    return out[0..n];
}

/// Lexes the module: tokens from the "---- MODULE" line to "====".
pub fn tokenize(gpa: std.mem.Allocator, src0: []const u8, err_out: *[]const u8, err_line: *u32, err_col: *u32) Error![]Token {
    const src = if (std.mem.startsWith(u8, src0, "\xEF\xBB\xBF")) src0[3..] else src0;
    var l = Lexer{ .src = src };
    // Start at the first line that holds the module header; prose before it
    // need not be lexable.
    var search: usize = 0;
    while (std.mem.indexOfPos(u8, src, search, "MODULE")) |at| {
        var ls = at;
        while (ls > 0 and src[ls - 1] != '\n') ls -= 1;
        const before_mod = std.mem.trim(u8, src[ls..at], " \t");
        const is_dashes = before_mod.len >= 4 and for (before_mod) |ch| {
            if (ch != '-') break false;
        } else true;
        const after_ok = at + 6 >= src.len or src[at + 6] == ' ' or src[at + 6] == '\t';
        if (is_dashes and after_ok) {
            l.i = ls;
            l.line_start = ls;
            l.line = @intCast(std.mem.count(u8, src[0..ls], "\n") + 1);
            break;
        }
        search = at + 6;
    }
    var out: std.ArrayList(Token) = .empty;
    errdefer out.deinit(gpa);
    while (true) {
        const t = l.next() catch |e| {
            err_out.* = l.err_msg;
            err_line.* = l.err_line;
            err_col.* = l.err_col;
            return e;
        };
        try out.append(gpa, t);
        if (t.tag == .eof or t.tag == .end_module) break;
    }
    if (out.items[out.items.len - 1].tag != .eof)
        try out.append(gpa, .{ .tag = .eof, .text = "", .line = l.line, .col = 1 });
    return out.toOwnedSlice(gpa);
}

test "lexer: BOM, nested comments, string escapes, and bag operators" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var msg: []const u8 = "";
    var line: u32 = 0;
    var col: u32 = 0;

    const src = "\xef\xbb\xbf---- MODULE T ----\n(* outer (* inner *) outer *)\nA == \"a\\\"b\\\\c\\n\\t\" \\* comment\nB == x (+) y (-) z\n====\n";
    const toks = try tokenize(a, src, &msg, &line, &col);
    var saw_str = false;
    var saw_bplus = false;
    var saw_bminus = false;
    for (toks) |t| {
        if (t.tag == .string) {
            saw_str = true;
            const unesc = try unescapeString(a, t.text);
            try std.testing.expectEqualStrings("a\"b\\c\n\t", unesc);
        }
        if (t.tag == .infix_op and std.mem.eql(u8, t.text, "(+)")) saw_bplus = true;
        if (t.tag == .infix_op and std.mem.eql(u8, t.text, "(-)")) saw_bminus = true;
    }
    try std.testing.expect(saw_str and saw_bplus and saw_bminus);
}

test "lexer: rejects unterminated string and preserves unknown escapes" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try std.testing.expectEqualStrings("\\q", try unescapeString(a, "\"\\q\""));
    var msg: []const u8 = "";
    var line: u32 = 0;
    var col: u32 = 0;
    try std.testing.expectError(error.LexError, tokenize(a, "---- MODULE T ----\nA == \"unterminated\n====\n", &msg, &line, &col));
}

test "lexer: radix integer literals and SANY ASCII user-definable operators" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var msg: []const u8 = "";
    var line: u32 = 0;
    var col: u32 = 0;

    const src =
        \\---- MODULE Ops ----
        \\N == <<\b1010, \B11, \o77, \O10, \hFF, \H1a>>
        \\S == <<1>> \o <<2>>
        \\A == a ++ b -- c // d %% e && f || g | h
        \\B == a !! b ## c $$ d ?? e ::= f := g |- h |= i -| j =| k
        \\C == a ... b (/) c (\X) d (.) e / f $ g ? h <: i -+-> j
        \\====
    ;
    const toks = try tokenize(a, src, &msg, &line, &col);
    var nums: std.ArrayList(i64) = .empty;
    var saw_concat = false;
    var ops: std.ArrayList([]const u8) = .empty;
    for (toks) |t| {
        if (t.tag == .number and t.text.len > 2 and t.text[0] == '\\') {
            try nums.append(a, try parseNumber(i64, t.text));
        } else if (t.tag == .infix_op) {
            if (std.mem.eql(u8, t.text, "\\o")) saw_concat = true else try ops.append(a, t.text);
        }
    }
    try std.testing.expectEqualSlices(i64, &.{ 10, 3, 63, 8, 255, 26 }, nums.items);
    try std.testing.expect(saw_concat);
    const expected = [_][]const u8{
        "++", "--", "//", "%%",  "&&",   "||",    "|",
        "!!", "##", "$$", "??",  "::=",  ":=",    "|-",
        "|=", "-|", "=|", "...", "(/)",  "(\\X)", "(.)",
        "/",  "$",  "?",  "<:",  "-+->",
    };
    try std.testing.expectEqual(expected.len, ops.items.len);
    for (expected, ops.items) |want, got| try std.testing.expectEqualStrings(want, got);

    try std.testing.expectError(error.LexError, tokenize(a, "---- MODULE T ----\nX == \\b102\n====\n", &msg, &line, &col));
    try std.testing.expectError(error.LexError, tokenize(a, "---- MODULE T ----\nX == \\o79\n====\n", &msg, &line, &col));
}

test "fuzz lexer never panics" {
    const Context = struct {
        fn testOne(_: @This(), smith: *std.testing.Smith) anyerror!void {
            var buf: [4096]u8 = undefined;
            const input = buf[0..smith.slice(&buf)];
            var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
            defer arena.deinit();
            var msg: []const u8 = "";
            var line: u32 = 0;
            var col: u32 = 0;
            _ = tokenize(arena.allocator(), input, &msg, &line, &col) catch {};
        }
    };
    try std.testing.fuzz(Context{}, Context.testOne, .{ .corpus = &.{
        "---- MODULE M ----\nInit == x = 0\n====\n",
        "\"\\n\\\"\\\\\"",
        "(* (* nested *) *)",
    } });
}
