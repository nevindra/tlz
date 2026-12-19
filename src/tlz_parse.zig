//! Indentation-aware lexer, LL(1) recursive-descent parser, AST, and
//! canonical 2-space formatter for the `.tlz` v0.1 surface language (RFC-0001).

const std = @import("std");

pub const Diag = struct {
    msg: []const u8 = "",
    line: u32 = 0,
    col: u32 = 0,
    near: []const u8 = "",
};

pub const Err = error{ ParseFailed, OutOfMemory };

// ------------------------------------------------------------------- AST

pub const FileKind = enum { laws, spec };

pub const File = struct {
    imports: []const []const u8 = &.{},
    kind: FileKind,
    name: []const u8,
    follows: ?[]const u8 = null,
    line: u32,
    col: u32,
    consts: []const ConstDecl = &.{},
    symmetrics: []const SymDecl = &.{},
    types: []const TypeDecl = &.{},
    observables: []const FieldDecl = &.{},
    internals: []const FieldDecl = &.{},
    states: []const FieldDecl = &.{},
    pures: []const PureDecl = &.{},
    steps: []const StepDecl = &.{},
    actions: []const ActionDecl = &.{},
    fairs: []const FairDecl = &.{},
    laws: []const LawDecl = &.{},
    witnesses: []const WitnessDecl = &.{},
    min_checks: []const *Expr = &.{},
    terminals: []const *Expr = &.{},
    constraints: []const *Expr = &.{},
    views: []const *Expr = &.{},
    checks: []const CheckDecl = &.{},
};

pub const ConstDecl = struct {
    name: []const u8,
    ty: ?*TypeExpr = null,
    val: ?*Expr = null,
    line: u32,
    col: u32,
};

pub const SymDecl = struct {
    name: []const u8,
    line: u32,
    col: u32,
};

pub const TypeDecl = struct {
    name: []const u8,
    ty: *TypeExpr,
    line: u32,
    col: u32,
};

pub const TypedParam = struct {
    name: []const u8,
    ty: *TypeExpr,
    line: u32,
    col: u32,
};

pub const BindParam = struct {
    names: []const []const u8,
    domain: *Expr,
    line: u32,
    col: u32,
};

pub const FieldDecl = struct {
    name: []const u8,
    ty: ?*TypeExpr = null,
    init: ?*Expr = null,
    line: u32,
    col: u32,
};

pub const PureDecl = struct {
    name: []const u8,
    params: []const TypedParam,
    ret: *TypeExpr,
    body: *Expr,
    line: u32,
    col: u32,
};

pub const StepDecl = struct {
    name: []const u8,
    params: []const TypedParam,
    body: []const *Stmt,
    line: u32,
    col: u32,
};

pub const ActionDecl = struct {
    is_fault: bool,
    name: []const u8,
    params: []const BindParam,
    body: []const *Stmt,
    line: u32,
    col: u32,
};

pub const FairCall = struct {
    name: []const u8,
    args: []const *Expr = &.{},
};

pub const FairDecl = struct {
    strong: bool = false,
    binds: []const BindParam = &.{},
    calls: []const FairCall,
    line: u32,
    col: u32,
};

pub const LawDecl = struct {
    name: []const u8,
    always_step: bool = false,
    body: *Expr,
    line: u32,
    col: u32,
};

pub const WitnessDecl = struct {
    name: []const u8,
    body: *Expr,
    line: u32,
    col: u32,
};

pub const CheckAssign = struct {
    name: []const u8,
    val: *Expr,
    line: u32,
    col: u32,
};

pub const CheckDecl = struct {
    name: []const u8,
    assigns: []const CheckAssign,
    line: u32,
    col: u32,
};

pub const VariantArm = union(enum) {
    sym: []const u8,
    ctor: struct {
        name: []const u8,
        fields: []const TypedParam,
    },
};

pub const TypeExpr = struct {
    line: u32,
    col: u32,
    data: Data,

    pub const Data = union(enum) {
        bool_,
        int_,
        nat_,
        named: []const u8,
        range: struct { lo: *Expr, hi: *Expr },
        variant: []const VariantArm,
        record: []const TypedParam,
        tuple: []const *TypeExpr,
        set: *TypeExpr,
        map: struct { k: *TypeExpr, v: *TypeExpr },
        table: struct { k: *TypeExpr, v: *TypeExpr },
        seq: struct { elem: *TypeExpr, max: *Expr },
        option: *TypeExpr,
    };
};

pub const UnOp = enum { not, neg, eventually, always };

pub const BinOp = enum {
    leads_to,
    implies,
    or_,
    and_,
    eq,
    neq,
    lt,
    le,
    gt,
    ge,
    in_,
    not_in,
    dotdot,
    plus,
    minus,
    times,
    fdiv,
    mod,
};

pub const QuantKind = enum { all, any, no };
pub const AggKind = enum { sum, union_ };

pub const MapEntry = struct { key: *Expr, val: *Expr };
pub const RecField = struct { name: []const u8, val: *Expr };
pub const CallArg = struct { name: ?[]const u8 = null, val: *Expr };

pub const MatchPat = union(enum) {
    wildcard,
    sym: []const u8,
    num: i64,
    boolean: bool,
    ident: []const u8,
    variant: struct { tag: []const u8, fields: []const []const u8 },
};

pub const MatchExprArm = struct {
    pat: MatchPat,
    guard: ?*Expr = null,
    body: *Expr,
    line: u32,
};

pub const MatchStmtArm = struct {
    pat: MatchPat,
    guard: ?*Expr = null,
    body: []const *Stmt,
    line: u32,
};

pub const Expr = struct {
    line: u32,
    col: u32,
    data: Data,

    pub const Data = union(enum) {
        num: i64,
        boolean: bool,
        str: []const u8,
        sym: []const u8,
        ident: []const u8,
        prime: *Expr,
        unop: struct { op: UnOp, e: *Expr },
        binop: struct { op: BinOp, l: *Expr, r: *Expr },
        if_then_else: struct { c: *Expr, t: *Expr, e: *Expr },
        let_expr: struct { name: []const u8, val: *Expr, body: *Expr },
        quant: struct { kind: QuantKind, binds: []const BindParam, body: *Expr },
        agg: struct {
            kind: AggKind,
            direct: ?*Expr = null,
            expr: ?*Expr = null,
            binds: []const BindParam = &.{},
            filter: ?*Expr = null,
        },
        set_lit: []const *Expr,
        set_comp: struct { expr: *Expr, binds: []const BindParam, filter: ?*Expr },
        seq_lit: []const *Expr,
        map_lit: []const MapEntry,
        map_comp: struct { key: *Expr, val: *Expr, binds: []const BindParam, filter: ?*Expr },
        rec_lit: struct { spread: ?*Expr = null, fields: []const RecField },
        tuple_lit: []const *Expr,
        call: struct { callee: *Expr, args: []const CallArg },
        field: struct { target: *Expr, name: []const u8 },
        index: struct { target: *Expr, idx: *Expr },
        match_expr: struct { scrutinee: *Expr, arms: []const MatchExprArm },
        within: struct { bound: u32, body: *Expr },
    };
};

pub const AssignOp = enum { eq, add_eq, sub_eq, push_set };

pub const Stmt = struct {
    line: u32,
    col: u32,
    data: Data,

    pub const Data = union(enum) {
        when: *Expr,
        require_: struct { cond: *Expr, err_code: []const u8 },
        pick: struct { name: []const u8, domain: *Expr, filter: ?*Expr },
        let_: struct { name: []const u8, val: *Expr },
        with_: struct { target: *Expr, alias: []const u8, body: []const *Stmt },
        if_: struct { cond: *Expr, then_body: []const *Stmt, else_body: ?[]const *Stmt },
        match_: struct { scrutinee: *Expr, arms: []const MatchStmtArm },
        either_: []const []const *Stmt,
        for_where: struct {
            key: []const u8,
            val: ?[]const u8 = null,
            iter: *Expr,
            filter: ?*Expr = null,
            body: []const *Stmt,
        },
        noop,
        reject,
        assign: struct { target: *Expr, op: AssignOp, val: *Expr },
        swap: struct { lhs1: *Expr, lhs2: *Expr, rhs1: *Expr, rhs2: *Expr },
        expr_call: *Expr,
    };
};

// ------------------------------------------------------------------- Lexer

const TokTag = enum {
    eof,
    newline,
    indent,
    dedent,
    ident,
    sym, // :ident
    number,
    str,
    // punctuation
    colon,
    comma,
    dot,
    dotdot,
    ellipsis, // ...
    lparen,
    rparen,
    lbrack,
    rbrack,
    lbrace,
    rbrace,
    pipe,
    prime,
    arrow, // ->
    fat_arrow, // =>
    leads_to, // ~>
    // operators
    eq,
    eq_eq,
    bang_eq,
    lt,
    le,
    gt,
    ge,
    plus,
    minus,
    star,
    fdiv, // //
    percent,
    plus_eq,
    minus_eq,
    lshift, // <<
    // keywords
    kw_import,
    kw_laws,
    kw_spec,
    kw_follows,
    kw_const,
    kw_symmetric,
    kw_type,
    kw_observable,
    kw_internal,
    kw_state,
    kw_pure,
    kw_step,
    kw_on,
    kw_fault,
    kw_fair,
    kw_weak,
    kw_strong,
    kw_law,
    kw_witness,
    kw_min_check,
    kw_terminal,
    kw_constraint,
    kw_view,
    kw_check,
    kw_when,
    kw_require,
    kw_pick,
    kw_let,
    kw_with,
    kw_as,
    kw_if,
    kw_then,
    kw_else,
    kw_match,
    kw_case,
    kw_either,
    kw_or,
    kw_and,
    kw_not,
    kw_implies,
    kw_in,
    kw_for,
    kw_where,
    kw_all,
    kw_any,
    kw_no,
    kw_sum,
    kw_union,
    kw_noop,
    kw_reject,
    kw_always_step,
    kw_eventually,
    kw_always,
    kw_true,
    kw_false,
};

const Tok = struct {
    tag: TokTag,
    text: []const u8,
    line: u32,
    col: u32,
};

fn keywordTag(s: []const u8) TokTag {
    const map = std.StaticStringMap(TokTag).initComptime(.{
        .{ "import", .kw_import },
        .{ "laws", .kw_laws },
        .{ "spec", .kw_spec },
        .{ "follows", .kw_follows },
        .{ "const", .kw_const },
        .{ "symmetric", .kw_symmetric },
        .{ "type", .kw_type },
        .{ "observable", .kw_observable },
        .{ "internal", .kw_internal },
        .{ "state", .kw_state },
        .{ "pure", .kw_pure },
        .{ "step", .kw_step },
        .{ "on", .kw_on },
        .{ "fault", .kw_fault },
        .{ "fair", .kw_fair },
        .{ "weak", .kw_weak },
        .{ "strong", .kw_strong },
        .{ "law", .kw_law },
        .{ "witness", .kw_witness },
        .{ "min_check", .kw_min_check },
        .{ "terminal", .kw_terminal },
        .{ "constraint", .kw_constraint },
        .{ "view", .kw_view },
        .{ "check", .kw_check },
        .{ "when", .kw_when },
        .{ "require", .kw_require },
        .{ "pick", .kw_pick },
        .{ "let", .kw_let },
        .{ "with", .kw_with },
        .{ "as", .kw_as },
        .{ "if", .kw_if },
        .{ "then", .kw_then },
        .{ "else", .kw_else },
        .{ "match", .kw_match },
        .{ "case", .kw_case },
        .{ "either", .kw_either },
        .{ "or", .kw_or },
        .{ "and", .kw_and },
        .{ "not", .kw_not },
        .{ "implies", .kw_implies },
        .{ "in", .kw_in },
        .{ "for", .kw_for },
        .{ "where", .kw_where },
        .{ "all", .kw_all },
        .{ "any", .kw_any },
        .{ "no", .kw_no },
        .{ "sum", .kw_sum },
        .{ "union", .kw_union },
        .{ "noop", .kw_noop },
        .{ "reject", .kw_reject },
        .{ "always_step", .kw_always_step },
        .{ "eventually", .kw_eventually },
        .{ "always", .kw_always },
        .{ "true", .kw_true },
        .{ "false", .kw_false },
    });
    return map.get(s) orelse .ident;
}

fn isIdentStart(c: u8) bool {
    return std.ascii.isAlphabetic(c) or c == '_';
}

fn isIdentCont(c: u8) bool {
    return std.ascii.isAlphanumeric(c) or c == '_';
}

fn isContEnding(t: TokTag) bool {
    return switch (t) {
        .kw_and, .kw_or, .kw_implies, .leads_to, .plus, .minus, .star, .fdiv, .percent, .pipe => true,
        else => false,
    };
}

fn isContStarting(t: TokTag) bool {
    return switch (t) {
        .kw_and, .kw_or, .kw_implies, .leads_to, .pipe => true,
        else => false,
    };
}

fn lex(a: std.mem.Allocator, src: []const u8, diag: *Diag) Err![]Tok {
    var raw: std.ArrayList(Tok) = .empty;
    var indents: std.ArrayList(u32) = .empty;
    try indents.append(a, 0);

    var pos: usize = 0;
    var line: u32 = 1;
    var bracket_depth: u32 = 0;

    while (pos < src.len) {
        // Measure leading spaces on a physical line when outside brackets.
        const line_start = pos;
        var col: u32 = 1;
        while (pos < src.len and (src[pos] == ' ' or src[pos] == '\t')) {
            if (src[pos] == '\t') {
                diag.* = .{ .msg = "tabs are not allowed for indentation in .tlz; use 2 spaces", .line = line, .col = col, .near = "\\t" };
                return error.ParseFailed;
            }
            pos += 1;
            col += 1;
        }
        // Blank or comment-only line
        if (pos >= src.len or src[pos] == '\n' or src[pos] == '\r' or src[pos] == '#') {
            while (pos < src.len and src[pos] != '\n') pos += 1;
            if (pos < src.len and src[pos] == '\n') {
                pos += 1;
                line += 1;
            }
            continue;
        }

        const cur_indent: u32 = @intCast(pos - line_start);

        // Peek first token of this physical line to check continuation rules.
        var line_toks: std.ArrayList(Tok) = .empty;
        while (pos < src.len and src[pos] != '\n' and src[pos] != '\r') {
            while (pos < src.len and (src[pos] == ' ' or src[pos] == '\t')) {
                pos += 1;
                col += 1;
            }
            if (pos >= src.len or src[pos] == '\n' or src[pos] == '\r' or src[pos] == '#') {
                while (pos < src.len and src[pos] != '\n') pos += 1;
                break;
            }
            const t_start = pos;
            const t_col = col;
            const ch = src[pos];
            const next_ch: u8 = if (pos + 1 < src.len) src[pos + 1] else 0;
            const next2_ch: u8 = if (pos + 2 < src.len) src[pos + 2] else 0;

            if (ch == '"') {
                pos += 1;
                col += 1;
                const str_start = pos;
                while (pos < src.len and src[pos] != '"' and src[pos] != '\n') {
                    if (src[pos] == '\\' and pos + 1 < src.len) {
                        pos += 2;
                        col += 2;
                    } else {
                        pos += 1;
                        col += 1;
                    }
                }
                if (pos >= src.len or src[pos] != '"') {
                    diag.* = .{ .msg = "unterminated string literal", .line = line, .col = t_col, .near = "\"" };
                    return error.ParseFailed;
                }
                const txt = src[str_start..pos];
                pos += 1;
                col += 1;
                try line_toks.append(a, .{ .tag = .str, .text = txt, .line = line, .col = t_col });
            } else if (std.ascii.isDigit(ch)) {
                while (pos < src.len and (std.ascii.isDigit(src[pos]) or src[pos] == '_')) {
                    pos += 1;
                    col += 1;
                }
                try line_toks.append(a, .{ .tag = .number, .text = src[t_start..pos], .line = line, .col = t_col });
            } else if (isIdentStart(ch)) {
                while (pos < src.len and isIdentCont(src[pos])) {
                    pos += 1;
                    col += 1;
                }
                const txt = src[t_start..pos];
                try line_toks.append(a, .{ .tag = keywordTag(txt), .text = txt, .line = line, .col = t_col });
            } else if (ch == ':' and isIdentStart(next_ch)) {
                // Atomic enum symbol `:ident` (no space after colon)
                pos += 1;
                col += 1;
                const sym_start = pos;
                while (pos < src.len and isIdentCont(src[pos])) {
                    pos += 1;
                    col += 1;
                }
                try line_toks.append(a, .{ .tag = .sym, .text = src[sym_start..pos], .line = line, .col = t_col });
            } else if (ch == '.' and next_ch == '.' and next2_ch == '.') {
                pos += 3;
                col += 3;
                try line_toks.append(a, .{ .tag = .ellipsis, .text = "...", .line = line, .col = t_col });
            } else if (ch == '.' and next_ch == '.') {
                pos += 2;
                col += 2;
                try line_toks.append(a, .{ .tag = .dotdot, .text = "..", .line = line, .col = t_col });
            } else if (ch == '-' and next_ch == '>') {
                pos += 2;
                col += 2;
                try line_toks.append(a, .{ .tag = .arrow, .text = "->", .line = line, .col = t_col });
            } else if (ch == '=' and next_ch == '>') {
                pos += 2;
                col += 2;
                try line_toks.append(a, .{ .tag = .fat_arrow, .text = "=>", .line = line, .col = t_col });
            } else if (ch == '~' and next_ch == '>') {
                pos += 2;
                col += 2;
                try line_toks.append(a, .{ .tag = .leads_to, .text = "~>", .line = line, .col = t_col });
            } else if (ch == '=' and next_ch == '=') {
                pos += 2;
                col += 2;
                try line_toks.append(a, .{ .tag = .eq_eq, .text = "==", .line = line, .col = t_col });
            } else if (ch == '!' and next_ch == '=') {
                pos += 2;
                col += 2;
                try line_toks.append(a, .{ .tag = .bang_eq, .text = "!=", .line = line, .col = t_col });
            } else if (ch == '<' and next_ch == '=') {
                pos += 2;
                col += 2;
                try line_toks.append(a, .{ .tag = .le, .text = "<=", .line = line, .col = t_col });
            } else if (ch == '>' and next_ch == '=') {
                pos += 2;
                col += 2;
                try line_toks.append(a, .{ .tag = .ge, .text = ">=", .line = line, .col = t_col });
            } else if (ch == '<' and next_ch == '<') {
                pos += 2;
                col += 2;
                try line_toks.append(a, .{ .tag = .lshift, .text = "<<", .line = line, .col = t_col });
            } else if (ch == '+' and next_ch == '=') {
                pos += 2;
                col += 2;
                try line_toks.append(a, .{ .tag = .plus_eq, .text = "+=", .line = line, .col = t_col });
            } else if (ch == '-' and next_ch == '=') {
                pos += 2;
                col += 2;
                try line_toks.append(a, .{ .tag = .minus_eq, .text = "-=", .line = line, .col = t_col });
            } else if (ch == '/' and next_ch == '/') {
                pos += 2;
                col += 2;
                try line_toks.append(a, .{ .tag = .fdiv, .text = "//", .line = line, .col = t_col });
            } else {
                const tag: TokTag = switch (ch) {
                    ':' => .colon,
                    ',' => .comma,
                    '.' => .dot,
                    '(' => .lparen,
                    ')' => .rparen,
                    '[' => .lbrack,
                    ']' => .rbrack,
                    '{' => .lbrace,
                    '}' => .rbrace,
                    '|' => .pipe,
                    '\'' => .prime,
                    '=' => .eq,
                    '<' => .lt,
                    '>' => .gt,
                    '+' => .plus,
                    '-' => .minus,
                    '*' => .star,
                    '%' => .percent,
                    else => {
                        diag.* = .{
                            .msg = try std.fmt.allocPrint(a, "unexpected character '{c}'", .{ch}),
                            .line = line,
                            .col = t_col,
                            .near = src[pos .. pos + 1],
                        };
                        return error.ParseFailed;
                    },
                };
                pos += 1;
                col += 1;
                try line_toks.append(a, .{ .tag = tag, .text = src[t_start..pos], .line = line, .col = t_col });
            }
        }
        if (pos < src.len and src[pos] == '\r') pos += 1;
        if (pos < src.len and src[pos] == '\n') {
            pos += 1;
            line += 1;
        }
        if (line_toks.items.len == 0) continue;

        const first = line_toks.items[0];
        const first_is_or_branch = first.tag == .kw_or and line_toks.items.len >= 2 and line_toks.items[1].tag == .colon;
        const starts_cont = !first_is_or_branch and isContStarting(first.tag);
        const prev_tag: ?TokTag = if (raw.items.len > 0) raw.items[raw.items.len - 1].tag else null;
        const is_cont = bracket_depth > 0 or
            (prev_tag != null and isContEnding(prev_tag.?)) or
            (prev_tag != null and prev_tag.? != .newline and prev_tag.? != .indent and prev_tag.? != .dedent and starts_cont) or
            (prev_tag == .newline and starts_cont);

        if (is_cont) {
            // Strip trailing newline if we're continuing an expression via leading binary operator.
            if (bracket_depth == 0 and raw.items.len > 0 and raw.items[raw.items.len - 1].tag == .newline and starts_cont) {
                _ = raw.pop();
            }
        } else {
            const top = indents.items[indents.items.len - 1];
            if (cur_indent > top) {
                try indents.append(a, cur_indent);
                try raw.append(a, .{ .tag = .indent, .text = "", .line = first.line, .col = 1 });
            } else if (cur_indent < top) {
                while (indents.items.len > 1 and indents.items[indents.items.len - 1] > cur_indent) {
                    _ = indents.pop();
                    try raw.append(a, .{ .tag = .dedent, .text = "", .line = first.line, .col = 1 });
                }
                if (indents.items[indents.items.len - 1] != cur_indent) {
                    diag.* = .{ .msg = "inconsistent dedent level", .line = first.line, .col = 1, .near = first.text };
                    return error.ParseFailed;
                }
            }
        }

        for (line_toks.items) |tk| {
            switch (tk.tag) {
                .lparen, .lbrack, .lbrace => bracket_depth += 1,
                .rparen, .rbrack, .rbrace => {
                    if (bracket_depth == 0) {
                        diag.* = .{ .msg = "unmatched closing bracket", .line = tk.line, .col = tk.col, .near = tk.text };
                        return error.ParseFailed;
                    }
                    bracket_depth -= 1;
                },
                else => {},
            }
            try raw.append(a, tk);
        }

        const last = line_toks.items[line_toks.items.len - 1];
        if (bracket_depth == 0 and !isContEnding(last.tag)) {
            try raw.append(a, .{ .tag = .newline, .text = "\\n", .line = last.line, .col = last.col });
        }
    }

    if (bracket_depth != 0) {
        diag.* = .{ .msg = "unclosed bracket before end of file", .line = line, .col = 1, .near = "EOF" };
        return error.ParseFailed;
    }

    while (indents.items.len > 1) {
        _ = indents.pop();
        try raw.append(a, .{ .tag = .dedent, .text = "", .line = line, .col = 1 });
    }
    try raw.append(a, .{ .tag = .eof, .text = "EOF", .line = line, .col = 1 });
    return raw.items;
}

// ------------------------------------------------------------------- Parser

const Parser = struct {
    a: std.mem.Allocator,
    toks: []const Tok,
    i: usize = 0,
    diag: *Diag,

    fn peek(p: *const Parser) Tok {
        return p.toks[p.i];
    }

    fn peekAt(p: *const Parser, off: usize) Tok {
        if (p.i + off >= p.toks.len) return p.toks[p.toks.len - 1];
        return p.toks[p.i + off];
    }

    fn adv(p: *Parser) Tok {
        const t = p.toks[p.i];
        if (p.i + 1 < p.toks.len) p.i += 1;
        return t;
    }

    fn fail(p: *Parser, t: Tok, comptime fmt: []const u8, args: anytype) Err {
        p.diag.* = .{
            .msg = std.fmt.allocPrint(p.a, fmt, args) catch "parse error",
            .line = t.line,
            .col = t.col,
            .near = t.text,
        };
        return error.ParseFailed;
    }

    fn expect(p: *Parser, tag: TokTag, what: []const u8) Err!Tok {
        const t = p.peek();
        if (t.tag != tag) return p.fail(t, "expected {s}, got '{s}'", .{ what, t.text });
        return p.adv();
    }

    fn eat(p: *Parser, tag: TokTag) bool {
        if (p.peek().tag == tag) {
            _ = p.adv();
            return true;
        }
        return false;
    }

    fn skipNewlines(p: *Parser) void {
        while (p.peek().tag == .newline) _ = p.adv();
    }

    fn expectIdentOrKwName(p: *Parser) Err!Tok {
        const t = p.peek();
        if (t.tag == .ident) return p.adv();
        // Allow non-structural keywords as record field names if needed
        return p.fail(t, "expected identifier, got '{s}'", .{t.text});
    }

    fn mkExpr(p: *Parser, t: Tok, data: Expr.Data) Err!*Expr {
        const n = try p.a.create(Expr);
        n.* = .{ .line = t.line, .col = t.col, .data = data };
        return n;
    }

    fn mkType(p: *Parser, t: Tok, data: TypeExpr.Data) Err!*TypeExpr {
        const n = try p.a.create(TypeExpr);
        n.* = .{ .line = t.line, .col = t.col, .data = data };
        return n;
    }

    fn mkStmt(p: *Parser, t: Tok, data: Stmt.Data) Err!*Stmt {
        const n = try p.a.create(Stmt);
        n.* = .{ .line = t.line, .col = t.col, .data = data };
        return n;
    }

    // ---- Top-level file ----

    fn parseFile(p: *Parser) Err!File {
        p.skipNewlines();
        var imports: std.ArrayList([]const u8) = .empty;
        while (p.peek().tag == .kw_import) {
            _ = p.adv();
            const nt = p.peek();
            if (nt.tag == .ident or nt.tag == .str) {
                _ = p.adv();
                try imports.append(p.a, nt.text);
            } else return p.fail(nt, "expected module name or path after 'import'", .{});
            p.skipNewlines();
        }

        const hdr = p.peek();
        const kind: FileKind = switch (hdr.tag) {
            .kw_laws => .laws,
            .kw_spec => .spec,
            else => return p.fail(hdr, "expected 'laws' or 'spec' at top level, got '{s}'", .{hdr.text}),
        };
        _ = p.adv();
        const name_tok = try p.expect(.ident, "module name");
        var follows: ?[]const u8 = null;
        if (kind == .spec and p.eat(.kw_follows)) {
            follows = (try p.expect(.ident, "laws module name")).text;
        }
        _ = try p.expect(.colon, "':'");
        _ = try p.expect(.newline, "newline");
        _ = try p.expect(.indent, "indented block");

        var consts: std.ArrayList(ConstDecl) = .empty;
        var syms: std.ArrayList(SymDecl) = .empty;
        var types: std.ArrayList(TypeDecl) = .empty;
        var observables: std.ArrayList(FieldDecl) = .empty;
        var internals: std.ArrayList(FieldDecl) = .empty;
        var states: std.ArrayList(FieldDecl) = .empty;
        var pures: std.ArrayList(PureDecl) = .empty;
        var steps: std.ArrayList(StepDecl) = .empty;
        var actions: std.ArrayList(ActionDecl) = .empty;
        var fairs: std.ArrayList(FairDecl) = .empty;
        var laws: std.ArrayList(LawDecl) = .empty;
        var witnesses: std.ArrayList(WitnessDecl) = .empty;
        var min_checks: std.ArrayList(*Expr) = .empty;
        var terminals: std.ArrayList(*Expr) = .empty;
        var constraints: std.ArrayList(*Expr) = .empty;
        var views: std.ArrayList(*Expr) = .empty;
        var checks: std.ArrayList(CheckDecl) = .empty;

        while (p.peek().tag != .dedent and p.peek().tag != .eof) {
            p.skipNewlines();
            if (p.peek().tag == .dedent or p.peek().tag == .eof) break;
            const t = p.peek();
            switch (t.tag) {
                .kw_const => {
                    _ = p.adv();
                    const nm = try p.expect(.ident, "constant name");
                    var ty: ?*TypeExpr = null;
                    if (p.eat(.colon)) ty = try p.parseType();
                    var val: ?*Expr = null;
                    if (p.eat(.eq)) val = try p.parseExpr();
                    try consts.append(p.a, .{ .name = nm.text, .ty = ty, .val = val, .line = nm.line, .col = nm.col });
                    p.skipNewlines();
                },
                .kw_symmetric => {
                    _ = p.adv();
                    const nm = try p.expect(.ident, "symmetric set name");
                    try syms.append(p.a, .{ .name = nm.text, .line = nm.line, .col = nm.col });
                    p.skipNewlines();
                },
                .kw_type => {
                    _ = p.adv();
                    const nm = try p.expect(.ident, "type name");
                    _ = try p.expect(.eq, "'='");
                    const ty = try p.parseType();
                    try types.append(p.a, .{ .name = nm.text, .ty = ty, .line = nm.line, .col = nm.col });
                    p.skipNewlines();
                },
                .kw_observable => {
                    _ = p.adv();
                    try p.parseFieldBlock(&observables, false);
                },
                .kw_internal => {
                    if (kind == .laws) return p.fail(t, "'internal:' is only allowed inside 'spec', not 'laws'", .{});
                    _ = p.adv();
                    try p.parseFieldBlock(&internals, true);
                },
                .kw_state => {
                    if (kind == .laws) return p.fail(t, "'state:' is only allowed inside 'spec' (use 'observable:' in 'laws')", .{});
                    _ = p.adv();
                    try p.parseFieldBlock(&states, true);
                },
                .kw_pure => {
                    try pures.append(p.a, try p.parsePure());
                },
                .kw_step => {
                    if (kind == .laws) return p.fail(t, "'step' is only allowed inside 'spec'", .{});
                    try steps.append(p.a, try p.parseStep());
                },
                .kw_on, .kw_fault => {
                    if (kind == .laws) return p.fail(t, "'{s}' is only allowed inside 'spec'", .{t.text});
                    try actions.append(p.a, try p.parseAction());
                },
                .kw_fair => {
                    if (kind == .laws) return p.fail(t, "'fair' is only allowed inside 'spec'", .{});
                    try fairs.append(p.a, try p.parseFair());
                },
                .kw_law => {
                    try laws.append(p.a, try p.parseLaw());
                },
                .kw_witness => {
                    try witnesses.append(p.a, try p.parseWitness());
                },
                .kw_min_check => {
                    _ = p.adv();
                    _ = try p.expect(.colon, "':'");
                    try min_checks.append(p.a, try p.parseExprOrBlock());
                },
                .kw_terminal => {
                    _ = p.adv();
                    _ = try p.expect(.colon, "':'");
                    try terminals.append(p.a, try p.parseExprOrBlock());
                },
                .kw_constraint => {
                    if (kind == .laws) return p.fail(t, "'constraint:' is only allowed inside 'spec'", .{});
                    _ = p.adv();
                    _ = try p.expect(.colon, "':'");
                    try constraints.append(p.a, try p.parseExprOrBlock());
                },
                .kw_view => {
                    if (kind == .laws) return p.fail(t, "'view:' is only allowed inside 'spec'", .{});
                    _ = p.adv();
                    _ = try p.expect(.colon, "':'");
                    try views.append(p.a, try p.parseExprOrBlock());
                },
                .kw_check => {
                    if (kind == .laws) return p.fail(t, "'check' profiles belong in 'spec', not 'laws' (use 'min_check:' in 'laws')", .{});
                    try checks.append(p.a, try p.parseCheck());
                },
                else => return p.fail(t, "unexpected declaration '{s}'", .{t.text}),
            }
        }
        _ = p.eat(.dedent);
        p.skipNewlines();
        if (p.peek().tag != .eof) return p.fail(p.peek(), "unexpected trailing token '{s}'", .{p.peek().text});

        return .{
            .imports = imports.items,
            .kind = kind,
            .name = name_tok.text,
            .follows = follows,
            .line = hdr.line,
            .col = hdr.col,
            .consts = consts.items,
            .symmetrics = syms.items,
            .types = types.items,
            .observables = observables.items,
            .internals = internals.items,
            .states = states.items,
            .pures = pures.items,
            .steps = steps.items,
            .actions = actions.items,
            .fairs = fairs.items,
            .laws = laws.items,
            .witnesses = witnesses.items,
            .min_checks = min_checks.items,
            .terminals = terminals.items,
            .constraints = constraints.items,
            .views = views.items,
            .checks = checks.items,
        };
    }

    fn parseFieldBlock(p: *Parser, out: *std.ArrayList(FieldDecl), allow_init: bool) Err!void {
        _ = try p.expect(.colon, "':'");
        _ = try p.expect(.newline, "newline");
        _ = try p.expect(.indent, "indented field list");
        while (p.peek().tag != .dedent and p.peek().tag != .eof) {
            p.skipNewlines();
            if (p.peek().tag == .dedent or p.peek().tag == .eof) break;
            const nm = try p.expect(.ident, "variable name");
            var ty: ?*TypeExpr = null;
            var init_e: ?*Expr = null;
            if (p.eat(.colon)) {
                ty = try p.parseType();
            }
            if (p.eat(.eq)) {
                if (!allow_init) return p.fail(nm, "initial value not allowed in 'observable:' block", .{});
                init_e = try p.parseExpr();
            }
            if (ty == null and init_e == null) return p.fail(nm, "expected ': Type' or '= init' for '{s}'", .{nm.text});
            try out.append(p.a, .{ .name = nm.text, .ty = ty, .init = init_e, .line = nm.line, .col = nm.col });
            p.skipNewlines();
        }
        _ = try p.expect(.dedent, "dedent");
    }

    fn parseTypedParams(p: *Parser) Err![]TypedParam {
        var out: std.ArrayList(TypedParam) = .empty;
        if (!p.eat(.lparen)) return &.{};
        while (p.peek().tag != .rparen and p.peek().tag != .eof) {
            const nm = try p.expect(.ident, "parameter name");
            _ = try p.expect(.colon, "':'");
            const ty = try p.parseType();
            try out.append(p.a, .{ .name = nm.text, .ty = ty, .line = nm.line, .col = nm.col });
            if (!p.eat(.comma)) break;
        }
        _ = try p.expect(.rparen, "')'");
        return out.items;
    }

    fn parseBindList(p: *Parser, end_tag: TokTag) Err![]BindParam {
        var out: std.ArrayList(BindParam) = .empty;
        while (p.peek().tag != end_tag and p.peek().tag != .eof) {
            var names: std.ArrayList([]const u8) = .empty;
            const first = try p.expect(.ident, "bound variable name");
            try names.append(p.a, first.text);
            while (p.peek().tag == .comma) {
                _ = p.adv();
                const nx = try p.expect(.ident, "bound variable name");
                try names.append(p.a, nx.text);
            }
            _ = try p.expect(.kw_in, "'in'");
            const dom = try p.parseExpr();
            try out.append(p.a, .{ .names = names.items, .domain = dom, .line = first.line, .col = first.col });
            if (!p.eat(.comma)) break;
        }
        return out.items;
    }

    fn parsePure(p: *Parser) Err!PureDecl {
        const kw = p.adv();
        const nm = try p.expect(.ident, "pure function name");
        const params = try p.parseTypedParams();
        _ = try p.expect(.arrow, "'->'");
        const ret = try p.parseType();
        _ = try p.expect(.colon, "':'");
        const body = try p.parseExprOrBlock();
        return .{ .name = nm.text, .params = params, .ret = ret, .body = body, .line = kw.line, .col = kw.col };
    }

    fn parseStep(p: *Parser) Err!StepDecl {
        const kw = p.adv();
        const nm = try p.expect(.ident, "step helper name");
        const params = try p.parseTypedParams();
        _ = try p.expect(.colon, "':'");
        const body = try p.parseStmtBlock();
        return .{ .name = nm.text, .params = params, .body = body, .line = kw.line, .col = kw.col };
    }

    fn parseAction(p: *Parser) Err!ActionDecl {
        const kw = p.adv();
        const is_fault = kw.tag == .kw_fault;
        const nm = try p.expect(.ident, "action name");
        var params: []BindParam = &.{};
        if (p.eat(.lparen)) {
            params = try p.parseBindList(.rparen);
            _ = try p.expect(.rparen, "')'");
        }
        _ = try p.expect(.colon, "':'");
        const body = try p.parseStmtBlock();
        return .{ .is_fault = is_fault, .name = nm.text, .params = params, .body = body, .line = kw.line, .col = kw.col };
    }

    fn parseFair(p: *Parser) Err!FairDecl {
        const kw = p.adv();
        var strong = false;
        if (p.eat(.kw_weak)) {
            strong = false;
        } else if (p.eat(.kw_strong)) {
            strong = true;
        }
        var binds: []BindParam = &.{};
        if (p.eat(.kw_all)) {
            binds = try p.parseBindList(.colon);
            _ = try p.expect(.colon, "':'");
        }
        var calls: std.ArrayList(FairCall) = .empty;
        while (true) {
            const nm = try p.expect(.ident, "action name");
            var args: std.ArrayList(*Expr) = .empty;
            if (p.eat(.lparen)) {
                while (p.peek().tag != .rparen and p.peek().tag != .eof) {
                    try args.append(p.a, try p.parseExpr());
                    if (!p.eat(.comma)) break;
                }
                _ = try p.expect(.rparen, "')'");
            }
            try calls.append(p.a, .{ .name = nm.text, .args = args.items });
            if (!p.eat(.comma)) break;
        }
        p.skipNewlines();
        return .{ .strong = strong, .binds = binds, .calls = calls.items, .line = kw.line, .col = kw.col };
    }

    fn parseLaw(p: *Parser) Err!LawDecl {
        const kw = p.adv();
        const nm = try p.expect(.ident, "law name");
        _ = try p.expect(.colon, "':'");
        var always_step = false;
        if (p.peek().tag == .newline) {
            _ = p.adv();
            _ = try p.expect(.indent, "indented law body");
            p.skipNewlines();
            if (p.eat(.kw_always_step)) {
                _ = try p.expect(.colon, "':'");
                always_step = true;
                const body = try p.parseExprOrBlock();
                p.skipNewlines();
                _ = try p.expect(.dedent, "dedent");
                return .{ .name = nm.text, .always_step = true, .body = body, .line = kw.line, .col = kw.col };
            }
            const body = try p.parseBlockExpr();
            p.skipNewlines();
            _ = try p.expect(.dedent, "dedent");
            return .{ .name = nm.text, .always_step = false, .body = body, .line = kw.line, .col = kw.col };
        }
        if (p.eat(.kw_always_step)) {
            _ = try p.expect(.colon, "':'");
            always_step = true;
        }
        const body = try p.parseExpr();
        p.skipNewlines();
        return .{ .name = nm.text, .always_step = always_step, .body = body, .line = kw.line, .col = kw.col };
    }

    fn parseWitness(p: *Parser) Err!WitnessDecl {
        const kw = p.adv();
        const nm = try p.expect(.ident, "witness name");
        _ = try p.expect(.colon, "':'");
        const body = try p.parseExprOrBlock();
        return .{ .name = nm.text, .body = body, .line = kw.line, .col = kw.col };
    }

    fn parseCheck(p: *Parser) Err!CheckDecl {
        const kw = p.adv();
        const nm = try p.expect(.ident, "check profile name");
        _ = try p.expect(.colon, "':'");
        var assigns: std.ArrayList(CheckAssign) = .empty;
        if (p.peek().tag == .newline) {
            _ = p.adv();
            _ = try p.expect(.indent, "indented check assignments");
            while (p.peek().tag != .dedent and p.peek().tag != .eof) {
                p.skipNewlines();
                if (p.peek().tag == .dedent or p.peek().tag == .eof) break;
                const cn = try p.expect(.ident, "constant name");
                _ = try p.expect(.eq, "'='");
                const val = try p.parseExpr();
                try assigns.append(p.a, .{ .name = cn.text, .val = val, .line = cn.line, .col = cn.col });
                _ = p.eat(.comma);
                p.skipNewlines();
            }
            _ = try p.expect(.dedent, "dedent");
        } else {
            while (p.peek().tag != .newline and p.peek().tag != .eof and p.peek().tag != .dedent) {
                const cn = try p.expect(.ident, "constant name");
                _ = try p.expect(.eq, "'='");
                const val = try p.parseExpr();
                try assigns.append(p.a, .{ .name = cn.text, .val = val, .line = cn.line, .col = cn.col });
                if (!p.eat(.comma)) break;
            }
            p.skipNewlines();
        }
        return .{ .name = nm.text, .assigns = assigns.items, .line = kw.line, .col = kw.col };
    }

    // ---- Types ----

    fn parseType(p: *Parser) Err!*TypeExpr {
        const first = try p.parseTypeAtom();
        if (p.peek().tag != .pipe) return first;

        // Variant union: `:a | :b` or `Prepared(rm: RM) | :commit | :abort`
        var arms: std.ArrayList(VariantArm) = .empty;
        try p.appendVariantArm(&arms, first);
        while (p.eat(.pipe)) {
            const next_t = try p.parseTypeAtom();
            try p.appendVariantArm(&arms, next_t);
        }
        return p.mkType(.{ .tag = .pipe, .text = "|", .line = first.line, .col = first.col }, .{ .variant = arms.items });
    }

    fn appendVariantArm(p: *Parser, arms: *std.ArrayList(VariantArm), t: *TypeExpr) Err!void {
        switch (t.data) {
            .variant => |vs| try arms.appendSlice(p.a, vs),
            else => return p.fail(.{ .tag = .ident, .text = "", .line = t.line, .col = t.col }, "variant union arms must be :symbol or Constructor(field: Type)", .{}),
        }
    }

    fn parseTypeAtom(p: *Parser) Err!*TypeExpr {
        const t = p.peek();
        if (t.tag == .sym) {
            _ = p.adv();
            const arms = try p.a.alloc(VariantArm, 1);
            arms[0] = .{ .sym = t.text };
            return p.mkType(t, .{ .variant = arms });
        }
        if (t.tag == .lbrace) {
            _ = p.adv();
            var fields: std.ArrayList(TypedParam) = .empty;
            while (p.peek().tag != .rbrace and p.peek().tag != .eof) {
                const fnm = try p.expect(.ident, "record field name");
                _ = try p.expect(.colon, "':'");
                const fty = try p.parseType();
                try fields.append(p.a, .{ .name = fnm.text, .ty = fty, .line = fnm.line, .col = fnm.col });
                if (!p.eat(.comma)) break;
            }
            _ = try p.expect(.rbrace, "'}'");
            return p.mkType(t, .{ .record = fields.items });
        }
        if (t.tag == .lparen) {
            _ = p.adv();
            const first = try p.parseType();
            if (p.eat(.comma)) {
                var elems: std.ArrayList(*TypeExpr) = .empty;
                try elems.append(p.a, first);
                while (p.peek().tag != .rparen and p.peek().tag != .eof) {
                    try elems.append(p.a, try p.parseType());
                    if (!p.eat(.comma)) break;
                }
                _ = try p.expect(.rparen, "')'");
                return p.mkType(t, .{ .tuple = elems.items });
            }
            _ = try p.expect(.rparen, "')'");
            return first;
        }
        // Range type: `0..MaxCash`, `-5..5`, `1..3`
        if (t.tag == .number or t.tag == .minus) {
            const lo = try p.parseAddExpr();
            _ = try p.expect(.dotdot, "'..'");
            const hi = try p.parseAddExpr();
            return p.mkType(t, .{ .range = .{ .lo = lo, .hi = hi } });
        }
        if (t.tag == .ident) {
            if (std.mem.eql(u8, t.text, "Bool")) {
                _ = p.adv();
                return p.mkType(t, .bool_);
            }
            if (std.mem.eql(u8, t.text, "Int")) {
                _ = p.adv();
                return p.mkType(t, .int_);
            }
            if (std.mem.eql(u8, t.text, "Nat")) {
                _ = p.adv();
                return p.mkType(t, .nat_);
            }
            if (std.mem.eql(u8, t.text, "Set")) {
                _ = p.adv();
                _ = try p.expect(.lbrack, "'['");
                const elem = try p.parseType();
                _ = try p.expect(.rbrack, "']'");
                return p.mkType(t, .{ .set = elem });
            }
            if (std.mem.eql(u8, t.text, "Map")) {
                _ = p.adv();
                _ = try p.expect(.lbrack, "'['");
                const k = try p.parseType();
                _ = try p.expect(.comma, "','");
                const v = try p.parseType();
                _ = try p.expect(.rbrack, "']'");
                return p.mkType(t, .{ .map = .{ .k = k, .v = v } });
            }
            if (std.mem.eql(u8, t.text, "Table")) {
                _ = p.adv();
                _ = try p.expect(.lbrack, "'['");
                const k = try p.parseType();
                _ = try p.expect(.comma, "','");
                const v = try p.parseType();
                _ = try p.expect(.rbrack, "']'");
                return p.mkType(t, .{ .table = .{ .k = k, .v = v } });
            }
            if (std.mem.eql(u8, t.text, "Option")) {
                _ = p.adv();
                _ = try p.expect(.lbrack, "'['");
                const inner = try p.parseType();
                _ = try p.expect(.rbrack, "']'");
                return p.mkType(t, .{ .option = inner });
            }
            if (std.mem.eql(u8, t.text, "Seq")) {
                _ = p.adv();
                _ = try p.expect(.lbrack, "'['");
                const elem = try p.parseType();
                _ = try p.expect(.comma, "','");
                const mt = try p.expect(.ident, "'max'");
                if (!std.mem.eql(u8, mt.text, "max")) return p.fail(mt, "expected 'max: N' in Seq[T, max: N]", .{});
                _ = try p.expect(.colon, "':'");
                const max_e = try p.parseExpr();
                _ = try p.expect(.rbrack, "']'");
                return p.mkType(t, .{ .seq = .{ .elem = elem, .max = max_e } });
            }
            // Variant constructor `Prepared(rm: RM)`
            if (p.peekAt(1).tag == .lparen) {
                _ = p.adv();
                const fields = try p.parseTypedParams();
                const arms = try p.a.alloc(VariantArm, 1);
                arms[0] = .{ .ctor = .{ .name = t.text, .fields = fields } };
                return p.mkType(t, .{ .variant = arms });
            }
            // Named range `Lo..Hi`
            if (p.peekAt(1).tag == .dotdot) {
                const lo = try p.parseAddExpr();
                _ = try p.expect(.dotdot, "'..'");
                const hi = try p.parseAddExpr();
                return p.mkType(t, .{ .range = .{ .lo = lo, .hi = hi } });
            }
            _ = p.adv();
            return p.mkType(t, .{ .named = t.text });
        }
        return p.fail(t, "expected type expression, got '{s}'", .{t.text});
    }

    // ---- Statements ----

    fn parseStmtBlock(p: *Parser) Err![]const *Stmt {
        if (p.peek().tag == .newline) {
            _ = p.adv();
            _ = try p.expect(.indent, "indented statement block");
            var stmts: std.ArrayList(*Stmt) = .empty;
            while (p.peek().tag != .dedent and p.peek().tag != .eof) {
                p.skipNewlines();
                if (p.peek().tag == .dedent or p.peek().tag == .eof) break;
                try stmts.append(p.a, try p.parseStmt());
                p.skipNewlines();
            }
            _ = try p.expect(.dedent, "dedent");
            return stmts.items;
        }
        // Inline single statement (e.g. `case :reserved: orders[id].status = :paid`)
        const one = try p.a.alloc(*Stmt, 1);
        one[0] = try p.parseStmt();
        p.skipNewlines();
        return one;
    }

    fn parseStmt(p: *Parser) Err!*Stmt {
        const t = p.peek();
        switch (t.tag) {
            .kw_when => {
                _ = p.adv();
                const e = try p.parseExpr();
                p.skipNewlines();
                return p.mkStmt(t, .{ .when = e });
            },
            .kw_require => {
                _ = p.adv();
                const cond = try p.parseExpr();
                _ = try p.expect(.kw_else, "'else'");
                const sym_tok = try p.expect(.sym, "error code symbol (e.g. :insufficient_funds)");
                p.skipNewlines();
                return p.mkStmt(t, .{ .require_ = .{ .cond = cond, .err_code = sym_tok.text } });
            },
            .kw_pick => {
                _ = p.adv();
                const nm = try p.expect(.ident, "variable name");
                _ = try p.expect(.kw_in, "'in'");
                const dom = try p.parseExpr();
                var filt: ?*Expr = null;
                if (p.eat(.kw_where)) filt = try p.parseExpr();
                p.skipNewlines();
                return p.mkStmt(t, .{ .pick = .{ .name = nm.text, .domain = dom, .filter = filt } });
            },
            .kw_let => {
                _ = p.adv();
                const nm = try p.expect(.ident, "local variable name");
                _ = try p.expect(.eq, "'='");
                const val = try p.parseExpr();
                p.skipNewlines();
                return p.mkStmt(t, .{ .let_ = .{ .name = nm.text, .val = val } });
            },
            .kw_with => {
                _ = p.adv();
                const target = try p.parsePostfixExpr();
                _ = try p.expect(.kw_as, "'as'");
                const alias = try p.expect(.ident, "alias name");
                _ = try p.expect(.colon, "':'");
                const body = try p.parseStmtBlock();
                return p.mkStmt(t, .{ .with_ = .{ .target = target, .alias = alias.text, .body = body } });
            },
            .kw_if => {
                _ = p.adv();
                const cond = try p.parseExpr();
                _ = try p.expect(.colon, "':'");
                const then_body = try p.parseStmtBlock();
                p.skipNewlines();
                var else_body: ?[]const *Stmt = null;
                if (p.eat(.kw_else)) {
                    if (p.peek().tag == .kw_if) {
                        const elif_stmt = try p.a.alloc(*Stmt, 1);
                        elif_stmt[0] = try p.parseStmt();
                        else_body = elif_stmt;
                    } else {
                        _ = try p.expect(.colon, "':'");
                        else_body = try p.parseStmtBlock();
                    }
                }
                return p.mkStmt(t, .{ .if_ = .{ .cond = cond, .then_body = then_body, .else_body = else_body } });
            },
            .kw_match => {
                _ = p.adv();
                const scrut = try p.parseExpr();
                _ = try p.expect(.colon, "':'");
                _ = try p.expect(.newline, "newline");
                _ = try p.expect(.indent, "indented match cases");
                var arms: std.ArrayList(MatchStmtArm) = .empty;
                while (p.peek().tag != .dedent and p.peek().tag != .eof) {
                    p.skipNewlines();
                    if (p.peek().tag == .dedent or p.peek().tag == .eof) break;
                    const ct = try p.expect(.kw_case, "'case'");
                    const pat = try p.parseMatchPat();
                    var guard: ?*Expr = null;
                    if (p.eat(.kw_where)) guard = try p.parseExpr();
                    _ = try p.expect(.colon, "':'");
                    const body = try p.parseStmtBlock();
                    try arms.append(p.a, .{ .pat = pat, .guard = guard, .body = body, .line = ct.line });
                }
                _ = try p.expect(.dedent, "dedent");
                return p.mkStmt(t, .{ .match_ = .{ .scrutinee = scrut, .arms = arms.items } });
            },
            .kw_either => {
                _ = p.adv();
                _ = try p.expect(.colon, "':'");
                var branches: std.ArrayList([]const *Stmt) = .empty;
                try branches.append(p.a, try p.parseStmtBlock());
                p.skipNewlines();
                while (p.eat(.kw_or)) {
                    _ = try p.expect(.colon, "':'");
                    try branches.append(p.a, try p.parseStmtBlock());
                    p.skipNewlines();
                }
                return p.mkStmt(t, .{ .either_ = branches.items });
            },
            .kw_for => {
                _ = p.adv();
                const k = try p.expect(.ident, "loop key variable");
                var v: ?[]const u8 = null;
                if (p.eat(.comma)) v = (try p.expect(.ident, "loop value variable")).text;
                _ = try p.expect(.kw_in, "'in'");
                const iter = try p.parseExpr();
                var filt: ?*Expr = null;
                if (p.eat(.kw_where)) filt = try p.parseExpr();
                _ = try p.expect(.colon, "':'");
                const body = try p.parseStmtBlock();
                return p.mkStmt(t, .{ .for_where = .{ .key = k.text, .val = v, .iter = iter, .filter = filt, .body = body } });
            },
            .kw_noop => {
                _ = p.adv();
                p.skipNewlines();
                return p.mkStmt(t, .noop);
            },
            .kw_reject => {
                _ = p.adv();
                p.skipNewlines();
                return p.mkStmt(t, .reject);
            },
            else => {
                const lhs = try p.parsePostfixExpr();
                if (p.eat(.comma)) {
                    // Simultaneous swap: `a, b = b, a`
                    const lhs2 = try p.parsePostfixExpr();
                    _ = try p.expect(.eq, "'='");
                    const rhs1 = try p.parseExpr();
                    _ = try p.expect(.comma, "','");
                    const rhs2 = try p.parseExpr();
                    p.skipNewlines();
                    return p.mkStmt(t, .{ .swap = .{ .lhs1 = lhs, .lhs2 = lhs2, .rhs1 = rhs1, .rhs2 = rhs2 } });
                }
                const op: ?AssignOp = switch (p.peek().tag) {
                    .eq => .eq,
                    .plus_eq => .add_eq,
                    .minus_eq => .sub_eq,
                    .lshift => .push_set,
                    else => null,
                };
                if (op) |aop| {
                    _ = p.adv();
                    const rhs = try p.parseExpr();
                    p.skipNewlines();
                    return p.mkStmt(t, .{ .assign = .{ .target = lhs, .op = aop, .val = rhs } });
                }
                if (lhs.data == .call) {
                    p.skipNewlines();
                    return p.mkStmt(t, .{ .expr_call = lhs });
                }
                return p.fail(p.peek(), "expected assignment ('=', '+=', '-=', '<<') or call statement, got '{s}'", .{p.peek().text});
            },
        }
    }

    fn parseMatchPat(p: *Parser) Err!MatchPat {
        const t = p.peek();
        if (t.tag == .ident and std.mem.eql(u8, t.text, "_")) {
            _ = p.adv();
            return .wildcard;
        }
        if (t.tag == .sym) {
            _ = p.adv();
            return .{ .sym = t.text };
        }
        if (t.tag == .kw_true) {
            _ = p.adv();
            return .{ .boolean = true };
        }
        if (t.tag == .kw_false) {
            _ = p.adv();
            return .{ .boolean = false };
        }
        if (t.tag == .number) {
            _ = p.adv();
            return .{ .num = parseIntLit(t.text) orelse return p.fail(t, "invalid integer literal", .{}) };
        }
        if (t.tag == .ident) {
            _ = p.adv();
            if (p.eat(.lparen)) {
                var fs: std.ArrayList([]const u8) = .empty;
                while (p.peek().tag != .rparen and p.peek().tag != .eof) {
                    const fnm = try p.expect(.ident, "pattern binding name");
                    try fs.append(p.a, fnm.text);
                    if (!p.eat(.comma)) break;
                }
                _ = try p.expect(.rparen, "')'");
                return .{ .variant = .{ .tag = t.text, .fields = fs.items } };
            }
            return .{ .ident = t.text };
        }
        return p.fail(t, "expected match pattern, got '{s}'", .{t.text});
    }

    // ---- Expressions ----

    fn parseExprOrBlock(p: *Parser) Err!*Expr {
        if (p.peek().tag == .newline) {
            _ = p.adv();
            _ = try p.expect(.indent, "indented expression block");
            const e = try p.parseBlockExpr();
            p.skipNewlines();
            _ = try p.expect(.dedent, "dedent");
            return e;
        }
        const e = try p.parseExpr();
        p.skipNewlines();
        return e;
    }

    /// Parses an expression block that may begin with one or more `let x = e` lines.
    fn parseBlockExpr(p: *Parser) Err!*Expr {
        p.skipNewlines();
        if (p.peek().tag == .kw_let) {
            const lt = p.adv();
            const nm = try p.expect(.ident, "local variable name");
            _ = try p.expect(.eq, "'='");
            const val = try p.parseExpr();
            p.skipNewlines();
            const rest = try p.parseBlockExpr();
            return p.mkExpr(lt, .{ .let_expr = .{ .name = nm.text, .val = val, .body = rest } });
        }
        return p.parseExpr();
    }

    fn parseExpr(p: *Parser) Err!*Expr {
        const t = p.peek();
        if (t.tag == .ident and std.mem.eql(u8, t.text, "within") and p.peekAt(1).tag == .lparen) {
            _ = p.adv(); // within
            _ = p.adv(); // (
            const num_tok = try p.expect(.number, "step bound integer in within(k)");
            const k = std.fmt.parseInt(u32, num_tok.text, 10) catch
                return p.fail(num_tok, "within(...) bound must be a non-negative integer", .{});
            _ = try p.expect(.rparen, "')'");
            _ = try p.expect(.colon, "':' after within(k)");
            const body = try p.parseExprOrBlock();
            return p.mkExpr(t, .{ .within = .{ .bound = k, .body = body } });
        }
        if (t.tag == .kw_if) {
            _ = p.adv();
            const c = try p.parseExpr();
            _ = try p.expect(.kw_then, "'then'");
            const th = try p.parseExpr();
            _ = try p.expect(.kw_else, "'else'");
            const el = try p.parseExpr();
            return p.mkExpr(t, .{ .if_then_else = .{ .c = c, .t = th, .e = el } });
        }
        if (t.tag == .kw_match) {
            _ = p.adv();
            const scrut = try p.parseExpr();
            _ = try p.expect(.colon, "':'");
            _ = try p.expect(.newline, "newline");
            _ = try p.expect(.indent, "indented match arms");
            var arms: std.ArrayList(MatchExprArm) = .empty;
            while (p.peek().tag != .dedent and p.peek().tag != .eof) {
                p.skipNewlines();
                if (p.peek().tag == .dedent or p.peek().tag == .eof) break;
                const ct = try p.expect(.kw_case, "'case'");
                const pat = try p.parseMatchPat();
                var guard: ?*Expr = null;
                if (p.eat(.kw_where)) guard = try p.parseExpr();
                _ = try p.expect(.colon, "':'");
                const body = try p.parseExprOrBlock();
                try arms.append(p.a, .{ .pat = pat, .guard = guard, .body = body, .line = ct.line });
            }
            _ = try p.expect(.dedent, "dedent");
            return p.mkExpr(t, .{ .match_expr = .{ .scrutinee = scrut, .arms = arms.items } });
        }
        if (t.tag == .kw_all or t.tag == .kw_any or t.tag == .kw_no) {
            _ = p.adv();
            const kind: QuantKind = switch (t.tag) {
                .kw_all => .all,
                .kw_any => .any,
                .kw_no => .no,
                else => unreachable,
            };
            const binds = try p.parseBindList(.colon);
            const body = if (p.eat(.colon))
                try p.parseExprOrBlock()
            else if (kind == .any or kind == .no)
                try p.mkExpr(t, .{ .boolean = true })
            else
                return p.fail(p.peek(), "expected ':' after 'all' bindings", .{});
            return p.mkExpr(t, .{ .quant = .{ .kind = kind, .binds = binds, .body = body } });
        }
        return p.parseLeadsTo();
    }

    fn parseLeadsTo(p: *Parser) Err!*Expr {
        var left = try p.parseImplies();
        while (p.peek().tag == .leads_to) {
            const op = p.adv();
            const right = try p.parseImplies();
            left = try p.mkExpr(op, .{ .binop = .{ .op = .leads_to, .l = left, .r = right } });
        }
        return left;
    }

    fn parseImplies(p: *Parser) Err!*Expr {
        const left = try p.parseOr();
        if (p.peek().tag == .kw_implies) {
            const op = p.adv();
            const right = try p.parseExpr();
            return p.mkExpr(op, .{ .binop = .{ .op = .implies, .l = left, .r = right } });
        }
        return left;
    }

    fn parseOr(p: *Parser) Err!*Expr {
        var left = try p.parseAnd();
        while (p.peek().tag == .kw_or) {
            const op = p.adv();
            const right = try p.parseAnd();
            left = try p.mkExpr(op, .{ .binop = .{ .op = .or_, .l = left, .r = right } });
        }
        return left;
    }

    fn parseAnd(p: *Parser) Err!*Expr {
        var left = try p.parseNot();
        while (p.peek().tag == .kw_and) {
            const op = p.adv();
            const right = try p.parseNot();
            left = try p.mkExpr(op, .{ .binop = .{ .op = .and_, .l = left, .r = right } });
        }
        return left;
    }

    fn parseNot(p: *Parser) Err!*Expr {
        const t = p.peek();
        if (t.tag == .kw_not) {
            _ = p.adv();
            return p.mkExpr(t, .{ .unop = .{ .op = .not, .e = try p.parseNot() } });
        }
        if (t.tag == .kw_eventually) {
            _ = p.adv();
            return p.mkExpr(t, .{ .unop = .{ .op = .eventually, .e = try p.parseExpr() } });
        }
        if (t.tag == .kw_always) {
            _ = p.adv();
            return p.mkExpr(t, .{ .unop = .{ .op = .always, .e = try p.parseExpr() } });
        }
        if (t.tag == .kw_all or t.tag == .kw_any or t.tag == .kw_no or t.tag == .kw_if or t.tag == .kw_match) {
            return p.parseExpr();
        }
        return p.parseCmp();
    }

    fn parseCmp(p: *Parser) Err!*Expr {
        var left = try p.parseRangeExpr();
        while (true) {
            const t = p.peek();
            if (t.tag == .kw_not and p.peekAt(1).tag == .kw_in) {
                _ = p.adv();
                _ = p.adv();
                const right = try p.parseRangeExpr();
                left = try p.mkExpr(t, .{ .binop = .{ .op = .not_in, .l = left, .r = right } });
                continue;
            }
            const op: ?BinOp = switch (t.tag) {
                .eq_eq => .eq,
                .bang_eq => .neq,
                .lt => .lt,
                .le => .le,
                .gt => .gt,
                .ge => .ge,
                .kw_in => .in_,
                else => null,
            };
            if (op) |bo| {
                _ = p.adv();
                const right = try p.parseRangeExpr();
                left = try p.mkExpr(t, .{ .binop = .{ .op = bo, .l = left, .r = right } });
            } else break;
        }
        return left;
    }

    fn parseRangeExpr(p: *Parser) Err!*Expr {
        const left = try p.parseAddExpr();
        if (p.peek().tag == .dotdot) {
            const op = p.adv();
            const right = try p.parseAddExpr();
            return p.mkExpr(op, .{ .binop = .{ .op = .dotdot, .l = left, .r = right } });
        }
        return left;
    }

    fn parseAddExpr(p: *Parser) Err!*Expr {
        var left = try p.parseMulExpr();
        while (p.peek().tag == .plus or p.peek().tag == .minus) {
            const op = p.adv();
            const right = try p.parseMulExpr();
            left = try p.mkExpr(op, .{ .binop = .{ .op = if (op.tag == .plus) .plus else .minus, .l = left, .r = right } });
        }
        return left;
    }

    fn parseMulExpr(p: *Parser) Err!*Expr {
        var left = try p.parseUnaryExpr();
        while (p.peek().tag == .star or p.peek().tag == .fdiv or p.peek().tag == .percent) {
            const op = p.adv();
            const right = try p.parseUnaryExpr();
            const bo: BinOp = switch (op.tag) {
                .star => .times,
                .fdiv => .fdiv,
                .percent => .mod,
                else => unreachable,
            };
            left = try p.mkExpr(op, .{ .binop = .{ .op = bo, .l = left, .r = right } });
        }
        return left;
    }

    fn parseUnaryExpr(p: *Parser) Err!*Expr {
        const t = p.peek();
        if (t.tag == .minus) {
            _ = p.adv();
            return p.mkExpr(t, .{ .unop = .{ .op = .neg, .e = try p.parseUnaryExpr() } });
        }
        return p.parsePostfixExpr();
    }

    fn parsePostfixExpr(p: *Parser) Err!*Expr {
        var e = try p.parsePrimaryExpr();
        while (true) {
            const t = p.peek();
            if (t.tag == .prime) {
                _ = p.adv();
                e = try p.mkExpr(t, .{ .prime = e });
            } else if (t.tag == .dot) {
                _ = p.adv();
                const fnm = p.peek();
                if (fnm.tag != .ident) return p.fail(fnm, "expected field name after '.'", .{});
                _ = p.adv();
                e = try p.mkExpr(t, .{ .field = .{ .target = e, .name = fnm.text } });
            } else if (t.tag == .lbrack) {
                _ = p.adv();
                const idx = try p.parseExpr();
                _ = try p.expect(.rbrack, "']'");
                e = try p.mkExpr(t, .{ .index = .{ .target = e, .idx = idx } });
            } else if (t.tag == .lparen) {
                _ = p.adv();
                var args: std.ArrayList(CallArg) = .empty;
                while (p.peek().tag != .rparen and p.peek().tag != .eof) {
                    if (p.peek().tag == .ident and p.peekAt(1).tag == .colon) {
                        const an = p.adv();
                        _ = p.adv();
                        const av = try p.parseExpr();
                        try args.append(p.a, .{ .name = an.text, .val = av });
                    } else {
                        const av = try p.parseExpr();
                        try args.append(p.a, .{ .val = av });
                    }
                    if (!p.eat(.comma)) break;
                }
                _ = try p.expect(.rparen, "')'");
                e = try p.mkExpr(t, .{ .call = .{ .callee = e, .args = args.items } });
            } else break;
        }
        return e;
    }

    fn parsePrimaryExpr(p: *Parser) Err!*Expr {
        const t = p.peek();
        switch (t.tag) {
            .number => {
                _ = p.adv();
                const n = parseIntLit(t.text) orelse return p.fail(t, "invalid integer literal '{s}'", .{t.text});
                return p.mkExpr(t, .{ .num = n });
            },
            .kw_true => {
                _ = p.adv();
                return p.mkExpr(t, .{ .boolean = true });
            },
            .kw_false => {
                _ = p.adv();
                return p.mkExpr(t, .{ .boolean = false });
            },
            .str => {
                _ = p.adv();
                return p.mkExpr(t, .{ .str = t.text });
            },
            .sym => {
                _ = p.adv();
                return p.mkExpr(t, .{ .sym = t.text });
            },
            .ident => {
                _ = p.adv();
                return p.mkExpr(t, .{ .ident = t.text });
            },
            .kw_sum, .kw_union => {
                _ = p.adv();
                const kind: AggKind = if (t.tag == .kw_sum) .sum else .union_;
                _ = try p.expect(.lparen, "'('");
                const first = try p.parseExpr();
                if (p.eat(.kw_for)) {
                    const binds = try p.parseCompBinds();
                    var filt: ?*Expr = null;
                    if (p.eat(.kw_where)) filt = try p.parseExpr();
                    _ = try p.expect(.rparen, "')'");
                    return p.mkExpr(t, .{ .agg = .{ .kind = kind, .expr = first, .binds = binds, .filter = filt } });
                }
                _ = try p.expect(.rparen, "')'");
                return p.mkExpr(t, .{ .agg = .{ .kind = kind, .direct = first } });
            },
            .lparen => {
                _ = p.adv();
                const first = try p.parseExpr();
                if (p.eat(.comma)) {
                    var elems: std.ArrayList(*Expr) = .empty;
                    try elems.append(p.a, first);
                    while (p.peek().tag != .rparen and p.peek().tag != .eof) {
                        try elems.append(p.a, try p.parseExpr());
                        if (!p.eat(.comma)) break;
                    }
                    _ = try p.expect(.rparen, "')'");
                    return p.mkExpr(t, .{ .tuple_lit = elems.items });
                }
                _ = try p.expect(.rparen, "')'");
                return first;
            },
            .lbrack => {
                _ = p.adv();
                var elems: std.ArrayList(*Expr) = .empty;
                while (p.peek().tag != .rbrack and p.peek().tag != .eof) {
                    try elems.append(p.a, try p.parseExpr());
                    if (!p.eat(.comma)) break;
                }
                _ = try p.expect(.rbrack, "']'");
                return p.mkExpr(t, .{ .seq_lit = elems.items });
            },
            .lbrace => return p.parseBraceExpr(),
            else => return p.fail(t, "unexpected token '{s}' in expression", .{t.text}),
        }
    }

    fn parseCompBinds(p: *Parser) Err![]BindParam {
        var out: std.ArrayList(BindParam) = .empty;
        while (true) {
            var names: std.ArrayList([]const u8) = .empty;
            const first = try p.expect(.ident, "comprehension variable");
            try names.append(p.a, first.text);
            while (p.peek().tag == .comma) {
                _ = p.adv();
                try names.append(p.a, (try p.expect(.ident, "comprehension variable")).text);
            }
            _ = try p.expect(.kw_in, "'in'");
            const dom = try p.parseCmp();
            try out.append(p.a, .{ .names = names.items, .domain = dom, .line = first.line, .col = first.col });
            if (!p.eat(.comma)) break;
        }
        return out.items;
    }

    fn parseBraceExpr(p: *Parser) Err!*Expr {
        const t = p.adv(); // '{'
        // Empty set `{}`
        if (p.eat(.rbrace)) return p.mkExpr(t, .{ .set_lit = &.{} });
        // Empty map/table `{=>}`
        if (p.eat(.fat_arrow)) {
            _ = try p.expect(.rbrace, "'}'");
            return p.mkExpr(t, .{ .map_lit = &.{} });
        }
        // Record spread `{ ...base, field: val }`
        if (p.eat(.ellipsis)) {
            const spread = try p.parseExpr();
            var fields: std.ArrayList(RecField) = .empty;
            while (p.eat(.comma)) {
                if (p.peek().tag == .rbrace) break;
                const fnm = try p.expect(.ident, "record field name");
                _ = try p.expect(.colon, "':'");
                const fv = try p.parseExpr();
                try fields.append(p.a, .{ .name = fnm.text, .val = fv });
            }
            _ = try p.expect(.rbrace, "'}'");
            return p.mkExpr(t, .{ .rec_lit = .{ .spread = spread, .fields = fields.items } });
        }
        // Record literal `{ field: val, ... }`
        if (p.peek().tag == .ident and p.peekAt(1).tag == .colon) {
            var fields: std.ArrayList(RecField) = .empty;
            while (p.peek().tag != .rbrace and p.peek().tag != .eof) {
                const fnm = try p.expect(.ident, "record field name");
                _ = try p.expect(.colon, "':'");
                const fv = try p.parseExpr();
                try fields.append(p.a, .{ .name = fnm.text, .val = fv });
                if (!p.eat(.comma)) break;
            }
            _ = try p.expect(.rbrace, "'}'");
            return p.mkExpr(t, .{ .rec_lit = .{ .fields = fields.items } });
        }

        const first = try p.parseExpr();
        // Map comprehension `{ k => v for x in S [where P] }` or Map literal `{ k => v, ... }`
        if (p.eat(.fat_arrow)) {
            const val0 = try p.parseExpr();
            if (p.eat(.kw_for)) {
                const binds = try p.parseCompBinds();
                var filt: ?*Expr = null;
                if (p.eat(.kw_where)) filt = try p.parseExpr();
                _ = try p.expect(.rbrace, "'}'");
                return p.mkExpr(t, .{ .map_comp = .{ .key = first, .val = val0, .binds = binds, .filter = filt } });
            }
            var entries: std.ArrayList(MapEntry) = .empty;
            try entries.append(p.a, .{ .key = first, .val = val0 });
            while (p.eat(.comma)) {
                if (p.peek().tag == .rbrace) break;
                const k = try p.parseExpr();
                _ = try p.expect(.fat_arrow, "'=>'");
                const v = try p.parseExpr();
                try entries.append(p.a, .{ .key = k, .val = v });
            }
            _ = try p.expect(.rbrace, "'}'");
            return p.mkExpr(t, .{ .map_lit = entries.items });
        }
        // Set comprehension `{ expr for x in S [where P] }`
        if (p.eat(.kw_for)) {
            const binds = try p.parseCompBinds();
            var filt: ?*Expr = null;
            if (p.eat(.kw_where)) filt = try p.parseExpr();
            _ = try p.expect(.rbrace, "'}'");
            return p.mkExpr(t, .{ .set_comp = .{ .expr = first, .binds = binds, .filter = filt } });
        }
        // Set literal `{ a, b, c }`
        var elems: std.ArrayList(*Expr) = .empty;
        try elems.append(p.a, first);
        while (p.eat(.comma)) {
            if (p.peek().tag == .rbrace) break;
            try elems.append(p.a, try p.parseExpr());
        }
        _ = try p.expect(.rbrace, "'}'");
        return p.mkExpr(t, .{ .set_lit = elems.items });
    }
};

fn parseIntLit(s: []const u8) ?i64 {
    var acc: i64 = 0;
    for (s) |ch| {
        if (ch == '_') continue;
        if (!std.ascii.isDigit(ch)) return null;
        acc = std.math.mul(i64, acc, 10) catch return null;
        acc = std.math.add(i64, acc, ch - '0') catch return null;
    }
    return acc;
}

pub fn parse(a: std.mem.Allocator, src: []const u8, diag: *Diag) Err!File {
    const toks = try lex(a, src, diag);
    var p = Parser{ .a = a, .toks = toks, .diag = diag };
    return p.parseFile();
}

// ------------------------------------------------------------------- Canonical 2-space Formatter (`tlz fmt`)

pub fn formatFile(a: std.mem.Allocator, f: *const File) ![]const u8 {
    var out: std.ArrayList(u8) = .empty;
    for (f.imports) |imp| {
        try out.print(a, "import {s}\n", .{imp});
    }
    if (f.imports.len > 0) try out.append(a, '\n');

    switch (f.kind) {
        .laws => try out.print(a, "laws {s}:\n", .{f.name}),
        .spec => {
            if (f.follows) |fl| {
                try out.print(a, "spec {s} follows {s}:\n", .{ f.name, fl });
            } else {
                try out.print(a, "spec {s}:\n", .{f.name});
            }
        },
    }

    for (f.symmetrics) |s| try out.print(a, "  symmetric {s}\n", .{s.name});
    for (f.consts) |c| {
        try out.print(a, "  const {s}", .{c.name});
        if (c.ty) |ty| {
            try out.appendSlice(a, " : ");
            try fmtType(a, &out, ty);
        }
        if (c.val) |v| {
            try out.appendSlice(a, " = ");
            try fmtExpr(a, &out, v);
        }
        try out.append(a, '\n');
    }
    for (f.types) |td| {
        try out.print(a, "  type {s} = ", .{td.name});
        try fmtType(a, &out, td.ty);
        try out.append(a, '\n');
    }
    if (f.observables.len > 0) {
        try out.appendSlice(a, "\n  observable:\n");
        for (f.observables) |fld| try fmtField(a, &out, fld);
    }
    if (f.internals.len > 0) {
        try out.appendSlice(a, "\n  internal:\n");
        for (f.internals) |fld| try fmtField(a, &out, fld);
    }
    if (f.states.len > 0) {
        try out.appendSlice(a, "\n  state:\n");
        for (f.states) |fld| try fmtField(a, &out, fld);
    }
    for (f.fairs) |fr| {
        try out.print(a, "\n  fair {s}", .{if (fr.strong) "strong " else "weak "});
        if (fr.binds.len > 0) {
            try out.appendSlice(a, "all ");
            try fmtBinds(a, &out, fr.binds);
            try out.appendSlice(a, ": ");
        }
        for (fr.calls, 0..) |cl, idx| {
            if (idx > 0) try out.appendSlice(a, ", ");
            try out.appendSlice(a, cl.name);
            if (cl.args.len > 0) {
                try out.append(a, '(');
                for (cl.args, 0..) |arg, j| {
                    if (j > 0) try out.appendSlice(a, ", ");
                    try fmtExpr(a, &out, arg);
                }
                try out.append(a, ')');
            }
        }
        try out.append(a, '\n');
    }
    for (f.pures) |pr| {
        try out.print(a, "\n  pure {s}(", .{pr.name});
        for (pr.params, 0..) |pm, idx| {
            if (idx > 0) try out.appendSlice(a, ", ");
            try out.print(a, "{s}: ", .{pm.name});
            try fmtType(a, &out, pm.ty);
        }
        try out.appendSlice(a, ") -> ");
        try fmtType(a, &out, pr.ret);
        try out.appendSlice(a, ":\n    ");
        try fmtExpr(a, &out, pr.body);
        try out.append(a, '\n');
    }
    for (f.steps) |st| {
        try out.print(a, "\n  step {s}(", .{st.name});
        for (st.params, 0..) |pm, idx| {
            if (idx > 0) try out.appendSlice(a, ", ");
            try out.print(a, "{s}: ", .{pm.name});
            try fmtType(a, &out, pm.ty);
        }
        try out.appendSlice(a, "):\n");
        for (st.body) |s| try fmtStmt(a, &out, s, 4);
    }
    for (f.actions) |act| {
        try out.print(a, "\n  {s} {s}", .{ if (act.is_fault) "fault" else "on", act.name });
        if (act.params.len > 0) {
            try out.append(a, '(');
            try fmtBinds(a, &out, act.params);
            try out.append(a, ')');
        }
        try out.appendSlice(a, ":\n");
        for (act.body) |s| try fmtStmt(a, &out, s, 4);
    }
    for (f.witnesses) |wt| {
        try out.print(a, "\n  witness {s}:\n    ", .{wt.name});
        try fmtExpr(a, &out, wt.body);
        try out.append(a, '\n');
    }
    for (f.laws) |lw| {
        try out.print(a, "\n  law {s}:\n    ", .{lw.name});
        if (lw.always_step) try out.appendSlice(a, "always_step: ");
        try fmtExpr(a, &out, lw.body);
        try out.append(a, '\n');
    }
    for (f.min_checks) |mc| {
        try out.appendSlice(a, "\n  min_check:\n    ");
        try fmtExpr(a, &out, mc);
        try out.append(a, '\n');
    }
    for (f.terminals) |tm| {
        try out.appendSlice(a, "\n  terminal:\n    ");
        try fmtExpr(a, &out, tm);
        try out.append(a, '\n');
    }
    for (f.constraints) |cs| {
        try out.appendSlice(a, "\n  constraint:\n    ");
        try fmtExpr(a, &out, cs);
        try out.append(a, '\n');
    }
    for (f.views) |vw| {
        try out.appendSlice(a, "\n  view:\n    ");
        try fmtExpr(a, &out, vw);
        try out.append(a, '\n');
    }
    if (f.checks.len > 0) try out.append(a, '\n');
    for (f.checks) |ch| {
        try out.print(a, "  check {s}: ", .{ch.name});
        for (ch.assigns, 0..) |as, idx| {
            if (idx > 0) try out.appendSlice(a, ", ");
            try out.print(a, "{s} = ", .{as.name});
            try fmtExpr(a, &out, as.val);
        }
        try out.append(a, '\n');
    }
    return out.items;
}

fn fmtField(a: std.mem.Allocator, out: *std.ArrayList(u8), fld: FieldDecl) error{OutOfMemory}!void {
    try out.print(a, "    {s}", .{fld.name});
    if (fld.ty) |ty| {
        try out.appendSlice(a, " : ");
        try fmtType(a, out, ty);
    }
    if (fld.init) |v| {
        try out.appendSlice(a, " = ");
        try fmtExpr(a, out, v);
    }
    try out.append(a, '\n');
}

fn fmtBinds(a: std.mem.Allocator, out: *std.ArrayList(u8), binds: []const BindParam) error{OutOfMemory}!void {
    for (binds, 0..) |b, i| {
        if (i > 0) try out.appendSlice(a, ", ");
        for (b.names, 0..) |nm, j| {
            if (j > 0) try out.appendSlice(a, ", ");
            try out.appendSlice(a, nm);
        }
        try out.appendSlice(a, " in ");
        try fmtExpr(a, out, b.domain);
    }
}

pub fn fmtType(a: std.mem.Allocator, out: *std.ArrayList(u8), ty: *const TypeExpr) error{OutOfMemory}!void {
    switch (ty.data) {
        .bool_ => try out.appendSlice(a, "Bool"),
        .int_ => try out.appendSlice(a, "Int"),
        .nat_ => try out.appendSlice(a, "Nat"),
        .named => |nm| try out.appendSlice(a, nm),
        .range => |rg| {
            try fmtExpr(a, out, rg.lo);
            try out.appendSlice(a, "..");
            try fmtExpr(a, out, rg.hi);
        },
        .variant => |arms| {
            for (arms, 0..) |arm, i| {
                if (i > 0) try out.appendSlice(a, " | ");
                switch (arm) {
                    .sym => |s| try out.print(a, ":{s}", .{s}),
                    .ctor => |ct| {
                        try out.print(a, "{s}(", .{ct.name});
                        for (ct.fields, 0..) |f, j| {
                            if (j > 0) try out.appendSlice(a, ", ");
                            try out.print(a, "{s}: ", .{f.name});
                            try fmtType(a, out, f.ty);
                        }
                        try out.append(a, ')');
                    },
                }
            }
        },
        .record => |fs| {
            try out.appendSlice(a, "{ ");
            for (fs, 0..) |f, i| {
                if (i > 0) try out.appendSlice(a, ", ");
                try out.print(a, "{s}: ", .{f.name});
                try fmtType(a, out, f.ty);
            }
            try out.appendSlice(a, " }");
        },
        .tuple => |ts| {
            try out.append(a, '(');
            for (ts, 0..) |et, i| {
                if (i > 0) try out.appendSlice(a, ", ");
                try fmtType(a, out, et);
            }
            try out.append(a, ')');
        },
        .set => |et| {
            try out.appendSlice(a, "Set[");
            try fmtType(a, out, et);
            try out.append(a, ']');
        },
        .map => |m| {
            try out.appendSlice(a, "Map[");
            try fmtType(a, out, m.k);
            try out.appendSlice(a, ", ");
            try fmtType(a, out, m.v);
            try out.append(a, ']');
        },
        .table => |m| {
            try out.appendSlice(a, "Table[");
            try fmtType(a, out, m.k);
            try out.appendSlice(a, ", ");
            try fmtType(a, out, m.v);
            try out.append(a, ']');
        },
        .seq => |sq| {
            try out.appendSlice(a, "Seq[");
            try fmtType(a, out, sq.elem);
            try out.appendSlice(a, ", max: ");
            try fmtExpr(a, out, sq.max);
            try out.append(a, ']');
        },
        .option => |et| {
            try out.appendSlice(a, "Option[");
            try fmtType(a, out, et);
            try out.append(a, ']');
        },
    }
}

pub fn fmtExpr(a: std.mem.Allocator, out: *std.ArrayList(u8), e: *const Expr) error{OutOfMemory}!void {
    switch (e.data) {
        .num => |n| try out.print(a, "{d}", .{n}),
        .boolean => |b| try out.appendSlice(a, if (b) "true" else "false"),
        .str => |s| try out.print(a, "\"{s}\"", .{s}),
        .sym => |s| try out.print(a, ":{s}", .{s}),
        .ident => |nm| try out.appendSlice(a, nm),
        .prime => |inner| {
            try fmtExpr(a, out, inner);
            try out.append(a, '\'');
        },
        .unop => |u| {
            switch (u.op) {
                .not => try out.appendSlice(a, "not "),
                .neg => try out.append(a, '-'),
                .eventually => try out.appendSlice(a, "eventually "),
                .always => try out.appendSlice(a, "always "),
            }
            try fmtExpr(a, out, u.e);
        },
        .binop => |b| {
            try out.append(a, '(');
            try fmtExpr(a, out, b.l);
            const s = switch (b.op) {
                .leads_to => " ~> ",
                .implies => " implies ",
                .or_ => " or ",
                .and_ => " and ",
                .eq => " == ",
                .neq => " != ",
                .lt => " < ",
                .le => " <= ",
                .gt => " > ",
                .ge => " >= ",
                .in_ => " in ",
                .not_in => " not in ",
                .dotdot => "..",
                .plus => " + ",
                .minus => " - ",
                .times => " * ",
                .fdiv => " // ",
                .mod => " % ",
            };
            try out.appendSlice(a, s);
            try fmtExpr(a, out, b.r);
            try out.append(a, ')');
        },
        .if_then_else => |x| {
            try out.appendSlice(a, "if ");
            try fmtExpr(a, out, x.c);
            try out.appendSlice(a, " then ");
            try fmtExpr(a, out, x.t);
            try out.appendSlice(a, " else ");
            try fmtExpr(a, out, x.e);
        },
        .let_expr => |l| {
            try out.print(a, "(let {s} = ", .{l.name});
            try fmtExpr(a, out, l.val);
            try out.appendSlice(a, "; ");
            try fmtExpr(a, out, l.body);
            try out.append(a, ')');
        },
        .quant => |q| {
            try out.appendSlice(a, switch (q.kind) {
                .all => "all ",
                .any => "any ",
                .no => "no ",
            });
            try fmtBinds(a, out, q.binds);
            try out.appendSlice(a, ": ");
            try fmtExpr(a, out, q.body);
        },
        .agg => |ag| {
            try out.appendSlice(a, if (ag.kind == .sum) "sum(" else "union(");
            if (ag.direct) |d| {
                try fmtExpr(a, out, d);
            } else {
                try fmtExpr(a, out, ag.expr.?);
                try out.appendSlice(a, " for ");
                try fmtBinds(a, out, ag.binds);
                if (ag.filter) |flt| {
                    try out.appendSlice(a, " where ");
                    try fmtExpr(a, out, flt);
                }
            }
            try out.append(a, ')');
        },
        .set_lit => |xs| {
            try out.append(a, '{');
            for (xs, 0..) |x, i| {
                if (i > 0) try out.appendSlice(a, ", ");
                try fmtExpr(a, out, x);
            }
            try out.append(a, '}');
        },
        .set_comp => |sc| {
            try out.appendSlice(a, "{ ");
            try fmtExpr(a, out, sc.expr);
            try out.appendSlice(a, " for ");
            try fmtBinds(a, out, sc.binds);
            if (sc.filter) |flt| {
                try out.appendSlice(a, " where ");
                try fmtExpr(a, out, flt);
            }
            try out.appendSlice(a, " }");
        },
        .seq_lit => |xs| {
            try out.append(a, '[');
            for (xs, 0..) |x, i| {
                if (i > 0) try out.appendSlice(a, ", ");
                try fmtExpr(a, out, x);
            }
            try out.append(a, ']');
        },
        .map_lit => |ms| {
            if (ms.len == 0) {
                try out.appendSlice(a, "{=>}");
            } else {
                try out.appendSlice(a, "{ ");
                for (ms, 0..) |m, i| {
                    if (i > 0) try out.appendSlice(a, ", ");
                    try fmtExpr(a, out, m.key);
                    try out.appendSlice(a, " => ");
                    try fmtExpr(a, out, m.val);
                }
                try out.appendSlice(a, " }");
            }
        },
        .map_comp => |mc| {
            try out.appendSlice(a, "{ ");
            try fmtExpr(a, out, mc.key);
            try out.appendSlice(a, " => ");
            try fmtExpr(a, out, mc.val);
            try out.appendSlice(a, " for ");
            try fmtBinds(a, out, mc.binds);
            if (mc.filter) |flt| {
                try out.appendSlice(a, " where ");
                try fmtExpr(a, out, flt);
            }
            try out.appendSlice(a, " }");
        },
        .rec_lit => |rc| {
            try out.appendSlice(a, "{ ");
            var first = true;
            if (rc.spread) |sp| {
                try out.appendSlice(a, "...");
                try fmtExpr(a, out, sp);
                first = false;
            }
            for (rc.fields) |f| {
                if (!first) try out.appendSlice(a, ", ");
                first = false;
                try out.print(a, "{s}: ", .{f.name});
                try fmtExpr(a, out, f.val);
            }
            try out.appendSlice(a, " }");
        },
        .tuple_lit => |xs| {
            try out.append(a, '(');
            for (xs, 0..) |x, i| {
                if (i > 0) try out.appendSlice(a, ", ");
                try fmtExpr(a, out, x);
            }
            try out.append(a, ')');
        },
        .call => |cl| {
            try fmtExpr(a, out, cl.callee);
            try out.append(a, '(');
            for (cl.args, 0..) |arg, i| {
                if (i > 0) try out.appendSlice(a, ", ");
                if (arg.name) |nm| try out.print(a, "{s}: ", .{nm});
                try fmtExpr(a, out, arg.val);
            }
            try out.append(a, ')');
        },
        .field => |fd| {
            try fmtExpr(a, out, fd.target);
            try out.print(a, ".{s}", .{fd.name});
        },
        .index => |ix| {
            try fmtExpr(a, out, ix.target);
            try out.append(a, '[');
            try fmtExpr(a, out, ix.idx);
            try out.append(a, ']');
        },
        .match_expr => |me| {
            try out.appendSlice(a, "match ");
            try fmtExpr(a, out, me.scrutinee);
            try out.appendSlice(a, ":");
            for (me.arms) |arm| {
                try out.appendSlice(a, " case ");
                try fmtPat(a, out, arm.pat);
                try out.appendSlice(a, ": ");
                try fmtExpr(a, out, arm.body);
            }
        },
        .within => |w| {
            try out.print(a, "within({d}): ", .{w.bound});
            try fmtExpr(a, out, w.body);
        },
    }
}

fn fmtPat(a: std.mem.Allocator, out: *std.ArrayList(u8), pat: MatchPat) error{OutOfMemory}!void {
    switch (pat) {
        .wildcard => try out.append(a, '_'),
        .sym => |s| try out.print(a, ":{s}", .{s}),
        .num => |n| try out.print(a, "{d}", .{n}),
        .boolean => |b| try out.appendSlice(a, if (b) "true" else "false"),
        .ident => |nm| try out.appendSlice(a, nm),
        .variant => |v| {
            try out.print(a, "{s}(", .{v.tag});
            for (v.fields, 0..) |f, i| {
                if (i > 0) try out.appendSlice(a, ", ");
                try out.appendSlice(a, f);
            }
            try out.append(a, ')');
        },
    }
}

fn writeIndent(a: std.mem.Allocator, out: *std.ArrayList(u8), n: usize) !void {
    var k: usize = 0;
    while (k < n) : (k += 1) try out.append(a, ' ');
}

fn fmtStmt(a: std.mem.Allocator, out: *std.ArrayList(u8), s: *const Stmt, ind: usize) error{OutOfMemory}!void {
    try writeIndent(a, out, ind);
    switch (s.data) {
        .when => |e| {
            try out.appendSlice(a, "when ");
            try fmtExpr(a, out, e);
            try out.append(a, '\n');
        },
        .require_ => |rq| {
            try out.appendSlice(a, "require ");
            try fmtExpr(a, out, rq.cond);
            try out.print(a, " else :{s}\n", .{rq.err_code});
        },
        .pick => |pk| {
            try out.print(a, "pick {s} in ", .{pk.name});
            try fmtExpr(a, out, pk.domain);
            if (pk.filter) |flt| {
                try out.appendSlice(a, " where ");
                try fmtExpr(a, out, flt);
            }
            try out.append(a, '\n');
        },
        .let_ => |l| {
            try out.print(a, "let {s} = ", .{l.name});
            try fmtExpr(a, out, l.val);
            try out.append(a, '\n');
        },
        .with_ => |w| {
            try out.appendSlice(a, "with ");
            try fmtExpr(a, out, w.target);
            try out.print(a, " as {s}:\n", .{w.alias});
            for (w.body) |sub| try fmtStmt(a, out, sub, ind + 2);
        },
        .if_ => |x| {
            try out.appendSlice(a, "if ");
            try fmtExpr(a, out, x.cond);
            try out.appendSlice(a, ":\n");
            for (x.then_body) |sub| try fmtStmt(a, out, sub, ind + 2);
            if (x.else_body) |eb| {
                try writeIndent(a, out, ind);
                try out.appendSlice(a, "else:\n");
                for (eb) |sub| try fmtStmt(a, out, sub, ind + 2);
            }
        },
        .match_ => |m| {
            try out.appendSlice(a, "match ");
            try fmtExpr(a, out, m.scrutinee);
            try out.appendSlice(a, ":\n");
            for (m.arms) |arm| {
                try writeIndent(a, out, ind + 2);
                try out.appendSlice(a, "case ");
                try fmtPat(a, out, arm.pat);
                if (arm.guard) |g| {
                    try out.appendSlice(a, " where ");
                    try fmtExpr(a, out, g);
                }
                try out.appendSlice(a, ":\n");
                for (arm.body) |sub| try fmtStmt(a, out, sub, ind + 4);
            }
        },
        .either_ => |bs| {
            for (bs, 0..) |b, i| {
                if (i > 0) try writeIndent(a, out, ind);
                try out.appendSlice(a, if (i == 0) "either:\n" else "or:\n");
                for (b) |sub| try fmtStmt(a, out, sub, ind + 2);
            }
        },
        .for_where => |fw| {
            try out.print(a, "for {s}", .{fw.key});
            if (fw.val) |v| try out.print(a, ", {s}", .{v});
            try out.appendSlice(a, " in ");
            try fmtExpr(a, out, fw.iter);
            if (fw.filter) |flt| {
                try out.appendSlice(a, " where ");
                try fmtExpr(a, out, flt);
            }
            try out.appendSlice(a, ":\n");
            for (fw.body) |sub| try fmtStmt(a, out, sub, ind + 2);
        },
        .noop => try out.appendSlice(a, "noop\n"),
        .reject => try out.appendSlice(a, "reject\n"),
        .assign => |as| {
            try fmtExpr(a, out, as.target);
            try out.appendSlice(a, switch (as.op) {
                .eq => " = ",
                .add_eq => " += ",
                .sub_eq => " -= ",
                .push_set => " << ",
            });
            try fmtExpr(a, out, as.val);
            try out.append(a, '\n');
        },
        .swap => |sw| {
            try fmtExpr(a, out, sw.lhs1);
            try out.appendSlice(a, ", ");
            try fmtExpr(a, out, sw.lhs2);
            try out.appendSlice(a, " = ");
            try fmtExpr(a, out, sw.rhs1);
            try out.appendSlice(a, ", ");
            try fmtExpr(a, out, sw.rhs2);
            try out.append(a, '\n');
        },
        .expr_call => |cl| {
            try fmtExpr(a, out, cl);
            try out.append(a, '\n');
        },
    }
}
