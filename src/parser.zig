//! Recursive-descent / Pratt parser for the TLA+ subset in use.
//!
//! Junction lists: a bulleted /\ or \/ at column c makes every token at
//! column <= c end the current item (except the next bullet of the same kind
//! at exactly column c, which starts the next item). This is done with a
//! column limit that peek() honours by reporting such tokens as `eof`.

const std = @import("std");
const lx = @import("lexer.zig");
const ast = @import("ast.zig");
const Node = ast.Node;
const Tag = lx.Tag;

pub const Error = error{ ParseError, OutOfMemory };

/// The set of an unbounded \\A x : P; see ast.Builtin.unbounded.
const unbounded_set = ast.unbounded_set;

pub const Parser = struct {
    a: std.mem.Allocator,
    toks: []lx.Token,
    pos: usize = 0,
    limit: u32 = 0,
    /// bound tuples named so far (see tupleName)
    tuples: u32 = 0,
    err_msg: []const u8 = "",
    err_tok: lx.Token = undefined,

    const eof_tok = lx.Token{ .tag = .eof, .text = "", .line = 0, .col = 0 };

    fn raw(p: *Parser) lx.Token {
        return p.toks[p.pos];
    }

    fn rawAt(p: *Parser, off: usize) lx.Token {
        const i = @min(p.pos + off, p.toks.len - 1);
        return p.toks[i];
    }

    fn peek(p: *Parser) lx.Token {
        const t = p.toks[p.pos];
        if (t.col <= p.limit) return eof_tok;
        return t;
    }

    fn peekTag(p: *Parser) Tag {
        return p.peek().tag;
    }

    fn advance(p: *Parser) lx.Token {
        const t = p.toks[p.pos];
        if (p.pos < p.toks.len - 1) p.pos += 1;
        return t;
    }

    fn fail(p: *Parser, msg: []const u8) Error {
        p.err_msg = msg;
        p.err_tok = p.toks[p.pos];
        return error.ParseError;
    }

    fn expect(p: *Parser, tag: Tag, msg: []const u8) Error!lx.Token {
        if (p.peekTag() != tag) return p.fail(msg);
        return p.advance();
    }

    fn accept(p: *Parser, tag: Tag) bool {
        if (p.peekTag() == tag) {
            _ = p.advance();
            return true;
        }
        return false;
    }

    fn node(p: *Parser, line: u32, data: Node.Data) Error!*Node {
        const n = try p.a.create(Node);
        n.* = .{ .line = line, .data = data };
        return n;
    }

    // ------------------------------------------------------------------ module

    pub fn parseModule(p: *Parser) Error!ast.Module {
        _ = try p.expect(.sep, "expected ---- MODULE");
        _ = try p.expect(.kw_module, "expected MODULE");
        const name = (try p.expect(.ident, "expected module name")).text;
        _ = try p.expect(.sep, "expected ---- after module name");

        var extends: std.ArrayList([]const u8) = .empty;
        var consts: std.ArrayList([]const u8) = .empty;
        var vars: std.ArrayList([]const u8) = .empty;
        var defs: std.ArrayList(*ast.Def) = .empty;
        var assumes: std.ArrayList(ast.Assume) = .empty;
        var instances: std.ArrayList(ast.Instance) = .empty;

        while (true) {
            const t = p.raw();
            switch (t.tag) {
                .eof, .end_module => break,
                .sep => _ = p.advance(),
                .kw_extends => {
                    _ = p.advance();
                    try p.identList(&extends);
                },
                .kw_constant => {
                    _ = p.advance();
                    try p.identList(&consts);
                },
                .kw_variable => {
                    _ = p.advance();
                    try p.identList(&vars);
                },
                .kw_assume => {
                    _ = p.advance();
                    try p.assume(&assumes);
                },
                .ident => if (std.mem.eql(u8, t.text, "LOCAL")) {
                    _ = p.advance();
                    const nt = p.raw();
                    if (nt.tag == .ident and std.mem.eql(u8, nt.text, "INSTANCE")) {
                        var inst = try p.parseInstance(null, &.{});
                        inst.local = true;
                        try instances.append(p.a, inst);
                    } else if (p.startsNamedInstance()) {
                        var inst = try p.parseNamedInstance();
                        inst.local = true;
                        try instances.append(p.a, inst);
                    } else {
                        const d = try p.parseDef();
                        d.local = true;
                        try defs.append(p.a, d);
                    }
                } else if (std.mem.eql(u8, t.text, "INSTANCE")) {
                    try instances.append(p.a, try p.parseInstance(null, &.{}));
                } else if (p.startsNamedInstance()) {
                    try instances.append(p.a, try p.parseNamedInstance());
                } else if (std.mem.eql(u8, t.text, "RECURSIVE")) {
                    try p.skipRecursive();
                } else if (isProofWord(t.text)) {
                    // theorems and proofs: TLC does not check them, and neither
                    // does tlz; THEOREM T == e names e (ASSUME T uses it)
                    if (try p.namedTheorem()) |d| try defs.append(p.a, d);
                    p.skipProof();
                } else if (std.mem.eql(u8, t.text, "AXIOM") or std.mem.eql(u8, t.text, "ASSUMPTION")) {
                    _ = p.advance();
                    try p.assume(&assumes);
                } else try defs.append(p.a, try p.parseDef()),
                else => return p.fail("expected a definition"),
            }
        }
        return .{
            .name = name,
            .assumes = try assumes.toOwnedSlice(p.a),
            .instances = try instances.toOwnedSlice(p.a),
            .extends = try extends.toOwnedSlice(p.a),
            .constants = try consts.toOwnedSlice(p.a),
            .variables = try vars.toOwnedSlice(p.a),
            .defs = try defs.toOwnedSlice(p.a),
        };
    }

    fn assume(p: *Parser, assumes: *std.ArrayList(ast.Assume)) Error!void {
        var aname: ?[]const u8 = null;
        if (p.raw().tag == .ident and p.rawAt(1).tag == .def_eq) {
            aname = p.raw().text;
            _ = p.advance();
            _ = p.advance();
        }
        const first = p.raw();
        const e = try p.parseExpr(0);
        const last = p.toks[p.pos - 1];
        try assumes.append(p.a, .{ .node = e, .name = aname, .l1 = first.line, .c1 = first.col, .l2 = last.line, .c2 = last.col + @as(u32, @intCast(last.text.len)) - 1 });
    }

    /// TRUE when pos starts `Name == INSTANCE` or `Name(p1, p2) == INSTANCE`.
    fn startsNamedInstance(p: *Parser) bool {
        if (p.raw().tag != .ident) return false;
        var k: usize = 1;
        if (p.rawAt(k).tag == .lparen) {
            k += 1;
            var d: usize = 1;
            while (d > 0) : (k += 1) {
                const tg = p.rawAt(k).tag;
                if (tg == .eof) return false;
                if (tg == .lparen) d += 1 else if (tg == .rparen) d -= 1;
            }
        }
        return p.rawAt(k).tag == .def_eq and p.rawAt(k + 1).tag == .ident and std.mem.eql(u8, p.rawAt(k + 1).text, "INSTANCE");
    }

    fn parseNamedInstance(p: *Parser) Error!ast.Instance {
        const iname = p.advance().text;
        var ips: std.ArrayList([]const u8) = .empty;
        if (p.accept(.lparen)) {
            while (true) {
                const nm = try p.expect(.ident, "expected instance parameter name");
                try ips.append(p.a, nm.text);
                if (!p.accept(.comma)) break;
            }
            _ = try p.expect(.rparen, "expected )");
        }
        _ = try p.expect(.def_eq, "expected ==");
        return p.parseInstance(iname, try ips.toOwnedSlice(p.a));
    }

    /// INSTANCE M [WITH p <- e, ...], the INSTANCE keyword at pos.
    fn parseInstance(p: *Parser, name: ?[]const u8, params: []const []const u8) Error!ast.Instance {
        const kw = p.advance();
        const mod = try p.expect(.ident, "expected a module name after INSTANCE");
        var substs: std.ArrayList(ast.InstSubst) = .empty;
        if (p.raw().tag == .ident and std.mem.eql(u8, p.raw().text, "WITH")) {
            _ = p.advance();
            while (true) {
                const param = try p.expect(.ident, "expected a parameter of the instantiated module");
                const lt = try p.expect(.lt, "expected <-");
                const mi = try p.expect(.minus, "expected <-");
                if (mi.line != lt.line or mi.col != lt.col + 1) return p.fail("expected <-");
                try substs.append(p.a, .{ .param = param.text, .e = try p.parseExpr(0) });
                if (!p.accept(.comma)) break;
            }
        }
        return .{ .name = name, .params = params, .module = mod.text, .substs = try substs.toOwnedSlice(p.a), .line = kw.line, .col = kw.col };
    }

    /// RECURSIVE F(_, _), G(_): only a forward declaration, and tlz resolves
    /// every name after parsing, so it is not needed.
    fn skipRecursive(p: *Parser) Error!void {
        _ = p.advance();
        while (true) {
            _ = try p.expect(.ident, "expected an operator name after RECURSIVE");
            if (p.accept(.lparen)) {
                while (p.peekTag() != .rparen and p.peekTag() != .eof) _ = p.advance();
                _ = try p.expect(.rparen, "expected )");
            }
            if (!p.accept(.comma)) break;
        }
    }

    const proof_words = [_][]const u8{ "THEOREM", "LEMMA", "PROPOSITION", "COROLLARY", "USE", "HIDE", "PROOF", "BY", "OBVIOUS", "OMITTED", "QED" };

    fn isProofWord(w: []const u8) bool {
        for (proof_words) |x| if (std.mem.eql(u8, w, x)) return true;
        return false;
    }

    /// THEOREM Name == e (or LEMMA ...): Name as a definition of e, when e is
    /// an expression (not ASSUME ... PROVE). Leaves pos on THEOREM for skipProof.
    fn namedTheorem(p: *Parser) Error!?*ast.Def {
        const kw = p.raw().text;
        if (!(std.mem.eql(u8, kw, "THEOREM") or std.mem.eql(u8, kw, "LEMMA") or std.mem.eql(u8, kw, "PROPOSITION") or std.mem.eql(u8, kw, "COROLLARY"))) return null;
        if (p.rawAt(1).tag != .ident or p.rawAt(2).tag != .def_eq) return null;
        const start = p.pos;
        // the statement ends where its proof (or the next unit) starts
        var stop = start + 3;
        while (stop < p.toks.len - 1) : (stop += 1) {
            const t = p.toks[stop];
            if (t.col == 1 or t.tag == .eof) break;
            if (t.tag == .ident and isProofWord(t.text)) break;
            if (t.tag == .lt and p.toks[stop - 1].line != t.line) break; // <1>1. a step
        }
        const saved = p.toks[stop];
        p.toks[stop] = .{ .tag = .eof, .text = "", .line = saved.line, .col = saved.col };
        defer p.toks[stop] = saved;
        p.pos = start + 1;
        const d = p.parseDef() catch null;
        const whole = p.pos == stop;
        p.pos = start;
        return if (whole) d else null;
    }

    /// Skips a theorem (or USE / HIDE) and its proof: everything up to the next
    /// unit of the module, which starts in column 1.
    fn skipProof(p: *Parser) void {
        _ = p.advance();
        while (true) {
            const t = p.raw();
            if (t.tag == .eof) return;
            if (t.col == 1) switch (t.tag) {
                .sep, .end_module, .kw_extends, .kw_constant, .kw_variable, .kw_assume => return,
                .ident => if (isProofWord(t.text) or std.mem.eql(u8, t.text, "LOCAL") or std.mem.eql(u8, t.text, "INSTANCE") or std.mem.eql(u8, t.text, "RECURSIVE") or std.mem.eql(u8, t.text, "AXIOM") or std.mem.eql(u8, t.text, "ASSUMPTION") or p.startsDef()) return,
                else => {},
            };
            _ = p.advance();
        }
    }

    /// The identifier at pos starts a definition: Name ==, Name(..) ==, f[..] ==, a \op b ==.
    fn startsDef(p: *Parser) bool {
        var i = p.pos + 1;
        if (i >= p.toks.len) return false;
        const open = p.toks[i].tag;
        if (open == .def_eq) return true;
        if (open == .infix_op and i + 2 < p.toks.len and p.toks[i + 1].tag == .ident and p.toks[i + 2].tag == .def_eq) return true;
        if (open != .lparen and open != .lbrack) return false;
        const close: Tag = if (open == .lparen) .rparen else .rbrack;
        var depth: u32 = 0;
        while (i < p.toks.len) : (i += 1) {
            const tg = p.toks[i].tag;
            if (tg == open) depth += 1;
            if (tg == close) {
                depth -= 1;
                if (depth == 0) return i + 1 < p.toks.len and p.toks[i + 1].tag == .def_eq;
            }
            if (tg == .eof) return false;
        }
        return false;
    }

    fn identList(p: *Parser, out: *std.ArrayList([]const u8)) Error!void {
        while (true) {
            if (p.peekTag() == .underscore and p.rawAt(1).tag == .infix_op and p.rawAt(2).tag == .underscore) {
                _ = p.advance();
                const op = p.advance();
                _ = p.advance();
                try out.append(p.a, canonOp(op.text));
            } else {
                const t = try p.expect(.ident, "expected identifier");
                try out.append(p.a, t.text);
                _ = try p.opArity(); // CONSTANT Op(_, _): an operator the cfg substitutes
            }
            if (!p.accept(.comma)) break;
        }
    }

    /// `(_, _, ..)` after an operator parameter's name: its arity (0: none).
    fn opArity(p: *Parser) Error!u8 {
        if (p.peekTag() != .lparen or p.rawAt(1).tag != .underscore) return 0;
        _ = p.advance();
        var k: u8 = 0;
        while (true) {
            _ = try p.expect(.underscore, "expected _");
            k += 1;
            if (!p.accept(.comma)) break;
        }
        _ = try p.expect(.rparen, "expected )");
        return k;
    }

    /// The precedence of an infix \op, as in the TLA+ book (most user operators: 5).
    /// One name for the two spellings of an infix operator ((+) is \oplus).
    fn canonOp(op: []const u8) []const u8 {
        if (std.mem.eql(u8, op, "(+)")) return "\\oplus";
        if (std.mem.eql(u8, op, "(-)")) return "\\ominus";
        if (std.mem.eql(u8, op, "(.)")) return "\\odot";
        if (std.mem.eql(u8, op, "(/)")) return "\\oslash";
        if (std.mem.eql(u8, op, "(\\X)")) return "\\otimes";
        return op;
    }

    fn userInfixBp(op: []const u8) u8 {
        const tbl = [_]struct { []const u8, u8 }{
            .{ "^^", 14 },
            .{ "**", 13 },
            .{ "&", 13 },
            .{ "&&", 13 },
            .{ "/", 13 },
            .{ "//", 13 },
            .{ "%%", 13 },
            .{ "\\o", 13 },
            .{ "\\circ", 13 },
            .{ "\\cdot", 13 },
            .{ "\\star", 13 },
            .{ "\\bullet", 13 },
            .{ "\\bigcirc", 13 },
            .{ "\\otimes", 13 },
            .{ "\\odot", 13 },
            .{ "\\oslash", 13 },
            .{ "--", 11 },
            .{ "\\ominus", 11 },
            .{ "++", 10 },
            .{ "|", 10 },
            .{ "||", 10 },
            .{ "\\oplus", 10 },
            .{ "...", 9 },
            .{ "!!", 9 },
            .{ "##", 9 },
            .{ "$", 9 },
            .{ "$$", 9 },
            .{ "?", 9 },
            .{ "??", 9 },
            .{ "\\uplus", 9 },
            .{ "\\sqcap", 9 },
            .{ "\\sqcup", 9 },
            .{ "<:", 7 },
            .{ "-+->", 2 },
        };
        for (tbl) |e| if (std.mem.eql(u8, e[0], op)) return e[1];
        return 5;
    }

    fn parseDef(p: *Parser) Error!*ast.Def {
        const name_tok = try p.expect(.ident, "expected definition name");
        if (p.peekTag() == .infix_op) {
            // a \op b == body
            const op = p.advance();
            const rhs = try p.expect(.ident, "expected the right operand's name");
            _ = try p.expect(.def_eq, "expected ==");
            const body = try p.parseExpr(0);
            const ps = try p.a.alloc([]const u8, 2);
            ps[0] = name_tok.text;
            ps[1] = rhs.text;
            const d = try p.a.create(ast.Def);
            d.* = .{ .name = canonOp(op.text), .params = ps, .body = body, .line = name_tok.line };
            return d;
        }
        var params: std.ArrayList([]const u8) = .empty;
        var arity: std.ArrayList(u8) = .empty;
        var higher = false;
        if (p.accept(.lparen)) {
            while (true) {
                try params.append(p.a, (try p.expect(.ident, "expected parameter")).text);
                const k = try p.opArity();
                if (k > 0) higher = true;
                try arity.append(p.a, k);
                if (!p.accept(.comma)) break;
            }
            _ = try p.expect(.rparen, "expected )");
        }
        var fn_binds: ?[]ast.Bind = null;
        if (params.items.len == 0 and p.accept(.lbrack)) {
            fn_binds = try p.parseBinds();
            _ = try p.expect(.rbrack, "expected ]");
        }
        _ = try p.expect(.def_eq, "expected ==");
        var body = try p.parseExpr(0);
        if (fn_binds) |bs| body = try p.unpack(bs, body);
        const d = try p.a.create(ast.Def);
        d.* = .{ .name = name_tok.text, .params = try params.toOwnedSlice(p.a), .body = body, .line = name_tok.line, .fn_binds = fn_binds, .arity = if (higher) arity.items else &.{} };
        return d;
    }

    // ------------------------------------------------------------- expressions

    const Infix = struct { bp: u8, right: bool = false, op: union(enum) { bin: ast.Binop, land, lor, cross } };

    fn infixOf(tag: Tag) ?Infix {
        return switch (tag) {
            .implies => .{ .bp = 1, .right = true, .op = .{ .bin = .implies } },
            .equiv => .{ .bp = 2, .op = .{ .bin = .equiv } },
            .leadsto => .{ .bp = 2, .op = .{ .bin = .leadsto } },
            .land => .{ .bp = 3, .op = .land },
            .lor => .{ .bp = 3, .op = .lor },
            .eq => .{ .bp = 5, .op = .{ .bin = .eq } },
            .neq => .{ .bp = 5, .op = .{ .bin = .neq } },
            .lt => .{ .bp = 5, .op = .{ .bin = .lt } },
            .gt => .{ .bp = 5, .op = .{ .bin = .gt } },
            .le => .{ .bp = 5, .op = .{ .bin = .le } },
            .ge => .{ .bp = 5, .op = .{ .bin = .ge } },
            .in => .{ .bp = 5, .op = .{ .bin = .in } },
            .notin => .{ .bp = 5, .op = .{ .bin = .notin } },
            .subseteq => .{ .bp = 5, .op = .{ .bin = .subseteq } },
            .cup => .{ .bp = 8, .op = .{ .bin = .cup } },
            .cap => .{ .bp = 8, .op = .{ .bin = .cap } },
            .setminus => .{ .bp = 8, .op = .{ .bin = .setminus } },
            .dotdot => .{ .bp = 9, .op = .{ .bin = .dotdot } },
            .at_at => .{ .bp = 6, .op = .{ .bin = .fn_merge } },
            .colon_gt => .{ .bp = 7, .op = .{ .bin = .fn_single } },
            .plus => .{ .bp = 10, .op = .{ .bin = .plus } },
            .minus => .{ .bp = 10, .op = .{ .bin = .minus } },
            .times => .{ .bp = 10, .op = .cross },
            .star => .{ .bp = 13, .op = .{ .bin = .times } },
            .div => .{ .bp = 13, .op = .{ .bin = .div } },
            .percent => .{ .bp = 13, .op = .{ .bin = .mod } },
            .caret => .{ .bp = 14, .right = true, .op = .{ .bin = .pow } },
            else => null,
        };
    }

    pub fn parseExpr(p: *Parser, min_bp: u8) Error!*Node {
        var lhs = try p.parsePrefix();
        while (true) {
            const t = p.peek();
            switch (t.tag) {
                .prime => {
                    _ = p.advance();
                    lhs = try p.node(t.line, .{ .prime = lhs });
                    continue;
                },
                .lbrack => {
                    // function application binds tightest
                    _ = p.advance();
                    const saved = p.limit;
                    p.limit = 0;
                    defer p.limit = saved;
                    var args: std.ArrayList(*Node) = .empty;
                    while (true) {
                        try args.append(p.a, try p.parseExpr(0));
                        if (!p.accept(.comma)) break;
                    }
                    _ = try p.expect(.rbrack, "expected ]");
                    lhs = try p.node(t.line, .{ .apply = .{ .f = lhs, .args = try args.toOwnedSlice(p.a) } });
                    continue;
                },
                .dot => {
                    _ = p.advance();
                    const f = try p.expect(.ident, "expected field name");
                    lhs = try p.node(t.line, .{ .dot = .{ .e = lhs, .field = f.text } });
                    continue;
                },
                else => {},
            }
            if (t.tag == .infix_op) {
                // a \op b: an application of the (user-defined or standard) operator \op
                const cname = canonOp(t.text);
                const bp = userInfixBp(cname);
                if (bp < min_bp) break;
                _ = p.advance();
                const rhs = try p.parseExpr(bp + 1);
                const args = try p.a.alloc(*Node, 2);
                args[0] = lhs;
                args[1] = rhs;
                lhs = try p.node(t.line, .{ .app = .{ .name = cname, .args = args } });
                continue;
            }
            const inf = infixOf(t.tag) orelse break;
            if (inf.bp < min_bp) break;
            _ = p.advance();
            const rhs = try p.parseExpr(if (inf.right) inf.bp else inf.bp + 1);
            switch (inf.op) {
                .bin => |b| lhs = try p.node(t.line, .{ .binop = .{ .op = b, .l = lhs, .r = rhs } }),
                .cross => {
                    var items: std.ArrayList(*Node) = .empty;
                    if (lhs.data == .product and !lhs.paren) try items.appendSlice(p.a, lhs.data.product) else try items.append(p.a, lhs);
                    try items.append(p.a, rhs);
                    lhs = try p.node(t.line, .{ .product = try items.toOwnedSlice(p.a) });
                },
                .land, .lor => {
                    // flatten chains into one list
                    const is_and = inf.op == .land;
                    var items: std.ArrayList(*Node) = .empty;
                    const same = if (is_and) lhs.data == .conj else lhs.data == .disj;
                    if (same) try items.appendSlice(p.a, if (is_and) lhs.data.conj else lhs.data.disj) else try items.append(p.a, lhs);
                    try items.append(p.a, rhs);
                    const list = try items.toOwnedSlice(p.a);
                    lhs = try p.node(t.line, if (is_and) .{ .conj = list } else .{ .disj = list });
                },
            }
        }
        return lhs;
    }

    fn junctionList(p: *Parser, tag: Tag) Error!*Node {
        const first = p.peek();
        const col = first.col;
        const saved = p.limit;
        defer p.limit = saved;
        var items: std.ArrayList(*Node) = .empty;
        while (true) {
            const t = p.raw();
            if (t.tag != tag or t.col != col) break;
            _ = p.advance();
            p.limit = col;
            try items.append(p.a, try p.parseExpr(0));
            p.limit = saved;
        }
        const list = try items.toOwnedSlice(p.a);
        if (list.len == 1) return list[0];
        return p.node(first.line, if (tag == .land) .{ .conj = list } else .{ .disj = list });
    }

    fn parseBinds(p: *Parser) Error![]ast.Bind {
        var binds: std.ArrayList(ast.Bind) = .empty;
        while (true) {
            var names: std.ArrayList([]const u8) = .empty;
            var pattern: ?[]const []const u8 = null;
            if (p.peekTag() == .langle) {
                // <<x, y>> \in S: one bound tuple, taken apart (see unpack)
                _ = p.advance();
                var parts: std.ArrayList([]const u8) = .empty;
                while (true) {
                    try parts.append(p.a, (try p.expect(.ident, "expected bound variable")).text);
                    if (!p.accept(.comma)) break;
                }
                _ = try p.expect(.rangle, "expected >>");
                pattern = parts.items;
                try names.append(p.a, try p.tupleName());
            } else while (true) {
                try names.append(p.a, (try p.expect(.ident, "expected bound variable")).text);
                if (!p.accept(.comma)) break;
            }
            if (pattern == null and p.peekTag() == .colon) {
                // \A x, y : P (unbounded): evaluating it is an error, as in TLC
                try binds.append(p.a, .{ .names = try names.toOwnedSlice(p.a), .set = try p.node(p.peek().line, .{ .ident = .{ .name = unbounded_set } }) });
                break;
            }
            _ = try p.expect(.in, "expected \\in");
            const set = try p.parseExpr(0);
            try binds.append(p.a, .{ .names = try names.toOwnedSlice(p.a), .set = set, .pattern = pattern });
            if (!p.accept(.comma)) break;
        }
        return binds.toOwnedSlice(p.a);
    }

    /// The name a bound tuple <<x, y>> gets; not an identifier, so no clash.
    fn tupleName(p: *Parser) Error![]const u8 {
        p.tuples += 1;
        return std.fmt.allocPrint(p.a, "<<tuple {d}>>", .{p.tuples});
    }

    /// body under bound tuples <<x, y>> (named t): LET x == t[1] y == t[2] IN body.
    fn unpack(p: *Parser, binds: []const ast.Bind, body: *Node) Error!*Node {
        var out = body;
        for (binds) |b| if (b.pattern) |parts| {
            out = try p.unpackOne(b.names[0], parts, out);
        };
        return out;
    }

    fn unpackOne(p: *Parser, tname: []const u8, parts: []const []const u8, body: *Node) Error!*Node {
        const defs = try p.a.alloc(*ast.Def, parts.len);
        for (parts, defs, 0..) |x, *d, i| {
            const args = try p.a.alloc(*Node, 1);
            args[0] = try p.node(body.line, .{ .num = @intCast(i + 1) });
            const t = try p.node(body.line, .{ .ident = .{ .name = tname } });
            d.* = try p.a.create(ast.Def);
            d.*.* = .{ .name = x, .params = &.{}, .body = try p.node(body.line, .{ .apply = .{ .f = t, .args = args } }), .line = body.line };
        }
        return p.node(body.line, .{ .let = .{ .defs = defs, .body = body } });
    }

    fn parseOpArg(p: *Parser) Error!?*Node {
        const next = p.rawAt(1).tag;
        if (next != .comma and next != .rparen) return null;
        const t = p.peek();
        const binop: ?ast.Binop = switch (t.tag) {
            .plus => .plus,
            .minus => .minus,
            .star => .times,
            .div => .div,
            .percent => .mod,
            .caret => .pow,
            .eq => .eq,
            .neq => .neq,
            .lt => .lt,
            .gt => .gt,
            .le => .le,
            .ge => .ge,
            .cup => .cup,
            .cap => .cap,
            .setminus => .setminus,
            .subseteq => .subseteq,
            .implies => .implies,
            .equiv => .equiv,
            .at_at => .fn_merge,
            .colon_gt => .fn_single,
            else => null,
        };
        if (binop) |op| {
            _ = p.advance();
            const l = try p.node(t.line, .{ .ident = .{ .name = "_op_l" } });
            const r = try p.node(t.line, .{ .ident = .{ .name = "_op_r" } });
            const body = try p.node(t.line, .{ .binop = .{ .op = op, .l = l, .r = r } });
            const ps = try p.a.dupe([]const u8, &.{ "_op_l", "_op_r" });
            const d = try p.a.create(ast.Def);
            d.* = .{ .name = "LAMBDA", .params = ps, .body = body, .line = t.line };
            return try p.node(t.line, .{ .lambda = d });
        }
        if (t.tag == .land or t.tag == .lor) {
            _ = p.advance();
            const l = try p.node(t.line, .{ .ident = .{ .name = "_op_l" } });
            const r = try p.node(t.line, .{ .ident = .{ .name = "_op_r" } });
            const xs = try p.a.dupe(*Node, &.{ l, r });
            const body = try p.node(t.line, if (t.tag == .land) .{ .conj = xs } else .{ .disj = xs });
            const ps = try p.a.dupe([]const u8, &.{ "_op_l", "_op_r" });
            const d = try p.a.create(ast.Def);
            d.* = .{ .name = "LAMBDA", .params = ps, .body = body, .line = t.line };
            return try p.node(t.line, .{ .lambda = d });
        }
        if (t.tag == .lnot) {
            _ = p.advance();
            const e = try p.node(t.line, .{ .ident = .{ .name = "_op_x" } });
            const body = try p.node(t.line, .{ .unop = .{ .op = .lnot, .e = e } });
            const ps = try p.a.dupe([]const u8, &.{"_op_x"});
            const d = try p.a.create(ast.Def);
            d.* = .{ .name = "LAMBDA", .params = ps, .body = body, .line = t.line };
            return try p.node(t.line, .{ .lambda = d });
        }
        if (t.tag == .infix_op) {
            _ = p.advance();
            const l = try p.node(t.line, .{ .ident = .{ .name = "_op_l" } });
            const r = try p.node(t.line, .{ .ident = .{ .name = "_op_r" } });
            const args = try p.a.dupe(*Node, &.{ l, r });
            const body = try p.node(t.line, .{ .app = .{ .name = canonOp(t.text), .args = args } });
            const ps = try p.a.dupe([]const u8, &.{ "_op_l", "_op_r" });
            const d = try p.a.create(ast.Def);
            d.* = .{ .name = "LAMBDA", .params = ps, .body = body, .line = t.line };
            return try p.node(t.line, .{ .lambda = d });
        }
        return null;
    }

    fn parseArgs(p: *Parser) Error![]*Node {
        var args: std.ArrayList(*Node) = .empty;
        _ = try p.expect(.lparen, "expected (");
        const saved = p.limit;
        p.limit = 0;
        defer p.limit = saved;
        if (!p.accept(.rparen)) {
            while (true) {
                const arg = (try p.parseOpArg()) orelse try p.parseExpr(0);
                try args.append(p.a, arg);
                if (!p.accept(.comma)) break;
            }
            _ = try p.expect(.rparen, "expected )");
        }
        return args.toOwnedSlice(p.a);
    }

    fn parsePrefix(p: *Parser) Error!*Node {
        const t = p.peek();
        switch (t.tag) {
            .land, .lor => return p.junctionList(t.tag),
            .number => {
                _ = p.advance();
                const v = lx.parseNumber(i64, t.text) catch return p.fail("bad number");
                return p.node(t.line, .{ .num = v });
            },
            .string => {
                _ = p.advance();
                return p.node(t.line, .{ .str = .{ .text = try lx.unescapeString(p.a, t.text) } });
            },
            .kw_true, .kw_false => {
                _ = p.advance();
                return p.node(t.line, .{ .boolean = t.tag == .kw_true });
            },
            .kw_boolean => {
                _ = p.advance();
                return p.node(t.line, .boolean_set);
            },
            .at => {
                _ = p.advance();
                return p.node(t.line, .at);
            },
            .ident => {
                _ = p.advance();
                if (std.mem.eql(u8, t.text, "LAMBDA")) {
                    // LAMBDA x, y : e
                    var ps: std.ArrayList([]const u8) = .empty;
                    while (true) {
                        try ps.append(p.a, (try p.expect(.ident, "expected a LAMBDA parameter")).text);
                        if (!p.accept(.comma)) break;
                    }
                    _ = try p.expect(.colon, "expected :");
                    const body = try p.parseExpr(0);
                    const d = try p.a.create(ast.Def);
                    d.* = .{ .name = "LAMBDA", .params = try ps.toOwnedSlice(p.a), .body = body, .line = t.line };
                    return p.node(t.line, .{ .lambda = d });
                }
                const is_wf = std.mem.startsWith(u8, t.text, "WF_");
                const is_sf = std.mem.startsWith(u8, t.text, "SF_");
                if (is_wf or is_sf) {
                    // WF_vars(A), WF_M!vars(A), WF_r.x(A), or WF_<<x, y>>(A)
                    var sub: *Node = undefined;
                    if (t.text.len == 3) {
                        sub = try p.parseExpr(16);
                    } else {
                        var sname = t.text[3..];
                        while (p.peekTag() == .bang and (p.rawAt(1).tag == .ident or p.rawAt(1).tag == .number)) {
                            _ = p.advance();
                            sname = try std.fmt.allocPrint(p.a, "{s}!{s}", .{ sname, p.advance().text });
                        }
                        sub = try p.node(t.line, .{ .ident = .{ .name = sname } });
                        while (p.accept(.dot)) {
                            const f = try p.expect(.ident, "expected field name");
                            sub = try p.node(t.line, .{ .dot = .{ .e = sub, .field = f.text } });
                        }
                    }
                    const args = try p.parseArgs();
                    if (args.len != 1) return p.fail("WF_/SF_ takes one action");
                    return p.node(t.line, .{ .fairness = .{ .strong = is_sf, .sub = sub, .a = args[0] } });
                }
                // N!Op (an operator of the instance N): one name
                var name = t.text;
                while (p.peekTag() == .bang) {
                    const nt = p.rawAt(1).tag;
                    if (nt == .colon) {
                        // Name!: the statement Name names: Name itself
                        _ = p.advance();
                        _ = p.advance();
                        continue;
                    }
                    if (nt != .ident and nt != .number) break;
                    _ = p.advance();
                    // N!Op, or Name!2: the second conjunct of Name's definition
                    name = try std.fmt.allocPrint(p.a, "{s}!{s}", .{ name, p.advance().text });
                }
                if (name.len != t.text.len) {
                    if (p.peekTag() == .lparen) {
                        const args = try p.parseArgs();
                        return p.node(t.line, .{ .app = .{ .name = name, .args = args } });
                    }
                    return p.node(t.line, .{ .ident = .{ .name = name } });
                }
                if (p.peekTag() == .colon_colon) {
                    // a label (P0:: e) names a subexpression for proofs: e itself
                    _ = p.advance();
                    return p.parseExpr(0);
                }
                if (p.peekTag() == .lparen) {
                    const args = try p.parseArgs();
                    if (p.peekTag() == .bang and (p.rawAt(1).tag == .ident or p.rawAt(1).tag == .number)) {
                        // Parameterized instance reference: M(a, b)!Op or M(a, b)!Op(z)
                        var qname = t.text;
                        while (p.peekTag() == .bang and (p.rawAt(1).tag == .ident or p.rawAt(1).tag == .number)) {
                            _ = p.advance();
                            qname = try std.fmt.allocPrint(p.a, "{s}!{s}", .{ qname, p.advance().text });
                        }
                        var all: std.ArrayList(*Node) = .empty;
                        try all.appendSlice(p.a, args);
                        if (p.peekTag() == .lparen) try all.appendSlice(p.a, try p.parseArgs());
                        return p.node(t.line, .{ .app = .{ .name = qname, .args = try all.toOwnedSlice(p.a) } });
                    }
                    if (p.peekTag() == .colon_colon) {
                        _ = p.advance(); // a label with parameters: Lab(x):: e
                        return p.parseExpr(0);
                    }
                    return p.node(t.line, .{ .app = .{ .name = t.text, .args = args } });
                }
                return p.node(t.line, .{ .ident = .{ .name = t.text } });
            },
            .lparen => {
                _ = p.advance();
                const saved = p.limit;
                p.limit = 0; // parentheses reset junction alignment
                const e = try p.parseExpr(0);
                p.limit = saved;
                _ = try p.expect(.rparen, "expected )");
                e.paren = true;
                return e;
            },
            .lnot => {
                _ = p.advance();
                return p.node(t.line, .{ .unop = .{ .op = .lnot, .e = try p.parseExpr(4) } });
            },
            .minus => {
                _ = p.advance();
                return p.node(t.line, .{ .unop = .{ .op = .neg, .e = try p.parseExpr(12) } });
            },
            .kw_unchanged => {
                _ = p.advance();
                return p.node(t.line, .{ .unop = .{ .op = .unchanged, .e = try p.parseExpr(15) } });
            },
            .box => {
                _ = p.advance();
                return p.node(t.line, .{ .unop = .{ .op = .box, .e = try p.parseExpr(4) } });
            },
            .diamond => {
                _ = p.advance();
                return p.node(t.line, .{ .unop = .{ .op = .diamond, .e = try p.parseExpr(4) } });
            },
            .kw_enabled => {
                _ = p.advance();
                return p.node(t.line, .{ .unop = .{ .op = .enabled, .e = try p.parseExpr(4) } });
            },
            .kw_subset => {
                _ = p.advance();
                return p.node(t.line, .{ .unop = .{ .op = .subset, .e = try p.parseExpr(9) } });
            },
            .kw_union => {
                _ = p.advance();
                return p.node(t.line, .{ .unop = .{ .op = .union_, .e = try p.parseExpr(9) } });
            },
            .kw_domain => {
                _ = p.advance();
                return p.node(t.line, .{ .unop = .{ .op = .domain, .e = try p.parseExpr(10) } });
            },
            .kw_if => {
                _ = p.advance();
                const saved = p.limit;
                p.limit = 0;
                const c = try p.parseExpr(0);
                _ = try p.expect(.kw_then, "expected THEN");
                const th = try p.parseExpr(0);
                _ = try p.expect(.kw_else, "expected ELSE");
                p.limit = saved;
                const el = try p.parseExpr(0);
                return p.node(t.line, .{ .if_ = .{ .c = c, .t = th, .e = el } });
            },
            .kw_case => {
                _ = p.advance();
                var arms: std.ArrayList(ast.Arm) = .empty;
                var other: ?*Node = null;
                while (true) {
                    if (p.accept(.kw_other)) {
                        _ = try p.expect(.arrow, "expected ->");
                        other = try p.parseExpr(0);
                        break;
                    }
                    const c = try p.parseExpr(0);
                    _ = try p.expect(.arrow, "expected ->");
                    const v = try p.parseExpr(0);
                    try arms.append(p.a, .{ .cond = c, .val = v });
                    if (!p.accept(.box)) break;
                }
                return p.node(t.line, .{ .case_ = .{ .arms = try arms.toOwnedSlice(p.a), .other = other } });
            },
            .kw_let => {
                _ = p.advance();
                const saved = p.limit;
                p.limit = 0;
                var defs: std.ArrayList(*ast.Def) = .empty;
                while (p.peekTag() == .ident) {
                    if (std.mem.eql(u8, p.peek().text, "RECURSIVE")) {
                        try p.skipRecursive();
                        continue;
                    }
                    try defs.append(p.a, try p.parseDef());
                }
                _ = try p.expect(.kw_in, "expected IN");
                p.limit = saved;
                const body = try p.parseExpr(0);
                return p.node(t.line, .{ .let = .{ .defs = try defs.toOwnedSlice(p.a), .body = body } });
            },
            .kw_choose => {
                _ = p.advance();
                const name = (try p.expect(.ident, "expected bound variable")).text;
                if (p.peekTag() == .colon) {
                    // CHOOSE x : x \notin S, the one unbounded CHOOSE TLC evaluates
                    _ = p.advance();
                    const body = try p.parseExpr(0);
                    if (body.data == .binop and body.data.binop.op == .notin and body.data.binop.l.data == .ident and std.mem.eql(u8, body.data.binop.l.data.ident.name, name)) {
                        const args = try p.a.alloc(*Node, 1);
                        args[0] = body.data.binop.r;
                        return p.node(t.line, .{ .app = .{ .name = "CHOOSE x : x \\notin", .args = args } });
                    }
                    return p.fail("unbounded CHOOSE is supported only as CHOOSE x : x \\notin S");
                }
                _ = try p.expect(.in, "expected \\in (unbounded CHOOSE is not supported)");
                const set = try p.parseExpr(0);
                _ = try p.expect(.colon, "expected :");
                const body = try p.parseExpr(0);
                return p.node(t.line, .{ .choose = .{ .name = name, .set = set, .body = body } });
            },
            .exists, .forall => {
                _ = p.advance();
                const binds = try p.parseBinds();
                _ = try p.expect(.colon, "expected :");
                const body = try p.unpack(binds, try p.parseExpr(0));
                return p.node(t.line, if (t.tag == .exists) .{ .exists = .{ .binds = binds, .body = body } } else .{ .forall = .{ .binds = binds, .body = body } });
            },
            .lbrace => return p.parseSet(),
            .lbrack => return p.parseBracket(),
            .langle => {
                _ = p.advance();
                const saved = p.limit;
                p.limit = 0;
                var items: std.ArrayList(*Node) = .empty;
                if (p.peekTag() != .rangle) {
                    while (true) {
                        try items.append(p.a, try p.parseExpr(0));
                        if (!p.accept(.comma)) break;
                    }
                }
                _ = try p.expect(.rangle, "expected >>");
                p.limit = saved;
                const tup = try p.node(t.line, .{ .tuple = try items.toOwnedSlice(p.a) });
                if (p.peekTag() == .underscore) {
                    _ = p.advance();
                    const sub = try p.parseExpr(16);
                    if (tup.data.tuple.len != 1) return p.fail("<<A>>_v needs one action");
                    return p.node(t.line, .{ .action_angle = .{ .a = tup.data.tuple[0], .sub = sub } });
                }
                return tup;
            },
            else => return p.fail("expected an expression"),
        }
    }

    fn parseSet(p: *Parser) Error!*Node {
        const t = p.advance(); // {
        const saved = p.limit;
        p.limit = 0;
        defer p.limit = saved;
        if (p.accept(.rbrace)) return p.node(t.line, .{ .set_enum = &.{} });
        const first = try p.parseExpr(0);
        if (p.accept(.colon)) {
            // {x \in S : P} or {e : x \in S}
            if (!first.paren and first.data == .binop and first.data.binop.op == .in and first.data.binop.l.data == .ident) {
                // Could still be a map whose element is a membership test; the
                // filter reading is what TLA+ specs mean in practice.
                const pred = try p.parseExpr(0);
                _ = try p.expect(.rbrace, "expected }");
                return p.node(t.line, .{ .set_filter = .{ .name = first.data.binop.l.data.ident.name, .set = first.data.binop.r, .pred = pred } });
            }
            if (!first.paren and first.data == .binop and first.data.binop.op == .in and first.data.binop.l.data == .tuple and first.data.binop.l.data.tuple.len > 0) {
                // {<<x, y>> \in S : P}
                const tup = first.data.binop.l.data.tuple;
                const parts = try p.a.alloc([]const u8, tup.len);
                const all_idents = for (tup, parts) |e, *x| {
                    if (e.data != .ident) break false;
                    x.* = e.data.ident.name;
                } else true;
                if (all_idents) {
                    const tname = try p.tupleName();
                    const pred = try p.unpackOne(tname, parts, try p.parseExpr(0));
                    _ = try p.expect(.rbrace, "expected }");
                    return p.node(t.line, .{ .set_filter = .{ .name = tname, .set = first.data.binop.r, .pred = pred } });
                }
            }
            const binds = try p.parseBinds();
            _ = try p.expect(.rbrace, "expected }");
            return p.node(t.line, .{ .set_map = .{ .e = try p.unpack(binds, first), .binds = binds } });
        }
        var items: std.ArrayList(*Node) = .empty;
        try items.append(p.a, first);
        while (p.accept(.comma)) try items.append(p.a, try p.parseExpr(0));
        _ = try p.expect(.rbrace, "expected }");
        return p.node(t.line, .{ .set_enum = try items.toOwnedSlice(p.a) });
    }

    fn parseBracket(p: *Parser) Error!*Node {
        const t = p.advance(); // [
        const saved = p.limit;
        p.limit = 0;
        defer p.limit = saved;

        // record constructor / record set
        if (p.peekTag() == .ident and (p.rawAt(1).tag == .mapsto or p.rawAt(1).tag == .colon)) {
            const is_set = p.rawAt(1).tag == .colon;
            var fields: std.ArrayList(ast.Field) = .empty;
            while (true) {
                const name = (try p.expect(.ident, "expected field name")).text;
                _ = try p.expect(if (is_set) .colon else .mapsto, if (is_set) "expected :" else "expected |->");
                try fields.append(p.a, .{ .name = name, .e = try p.parseExpr(0) });
                if (!p.accept(.comma)) break;
            }
            _ = try p.expect(.rbrack, "expected ]");
            const fs = try fields.toOwnedSlice(p.a);
            return p.node(t.line, if (is_set) .{ .record_set = fs } else .{ .record = fs });
        }

        // function constructor [x \in S |-> e]: try binds, else backtrack
        if (p.peekTag() == .ident or p.peekTag() == .langle) {
            const save = p.pos;
            if (p.parseBinds()) |binds| {
                if (p.accept(.mapsto)) {
                    const body = try p.unpack(binds, try p.parseExpr(0));
                    _ = try p.expect(.rbrack, "expected ]");
                    return p.node(t.line, .{ .func = .{ .binds = binds, .body = body } });
                }
            } else |_| {}
            p.pos = save;
        }

        const e = try p.parseExpr(0);
        if (p.accept(.kw_except)) {
            var ups: std.ArrayList(ast.Update) = .empty;
            while (true) {
                _ = try p.expect(.bang, "expected !");
                var path: std.ArrayList(ast.PathElem) = .empty;
                while (true) {
                    if (p.accept(.dot)) {
                        try path.append(p.a, .{ .field = .{ .name = (try p.expect(.ident, "expected field")).text } });
                    } else if (p.accept(.lbrack)) {
                        var args: std.ArrayList(*Node) = .empty;
                        while (true) {
                            try args.append(p.a, try p.parseExpr(0));
                            if (!p.accept(.comma)) break;
                        }
                        _ = try p.expect(.rbrack, "expected ]");
                        try path.append(p.a, .{ .index = try args.toOwnedSlice(p.a) });
                    } else break;
                }
                if (path.items.len == 0) return p.fail("expected field or index after ! in EXCEPT");
                _ = try p.expect(.eq, "expected = in EXCEPT");
                const val = try p.parseExpr(0);
                try ups.append(p.a, .{ .path = try path.toOwnedSlice(p.a), .val = val });
                if (!p.accept(.comma)) break;
            }
            _ = try p.expect(.rbrack, "expected ]");
            return p.node(t.line, .{ .except = .{ .f = e, .updates = try ups.toOwnedSlice(p.a) } });
        }
        if (p.accept(.arrow)) {
            const rng = try p.parseExpr(0);
            _ = try p.expect(.rbrack, "expected ]");
            return p.node(t.line, .{ .func_set = .{ .dom = e, .rng = rng } });
        }
        _ = try p.expect(.rbrack, "expected ]");
        p.limit = saved;
        if (p.peekTag() == .underscore) {
            _ = p.advance();
            const sub = try p.parseExpr(16);
            return p.node(t.line, .{ .action_sq = .{ .a = e, .sub = sub } });
        }
        return p.fail("expected EXCEPT, ->, or ]_v");
    }
};

pub fn parse(a: std.mem.Allocator, src: []const u8, diag: *Diag) Error!ast.Module {
    return parseAt(a, src, 0, diag);
}

/// parse, numbering the lines from `base` (see ast.line_stride); the diag's
/// line is the one in the file.
pub fn parseAt(a: std.mem.Allocator, src: []const u8, base: u32, diag: *Diag) Error!ast.Module {
    var lex_msg: []const u8 = "";
    var lex_line: u32 = 0;
    var lex_col: u32 = 0;
    const toks = lx.tokenize(a, src, &lex_msg, &lex_line, &lex_col) catch |e| switch (e) {
        error.LexError => {
            diag.* = .{ .msg = lex_msg, .line = lex_line, .col = lex_col, .near = "" };
            return error.ParseError;
        },
        else => |x| return x,
    };
    if (base > 0) for (toks) |*t| {
        t.line += base;
    };
    var p = Parser{ .a = a, .toks = toks };
    return p.parseModule() catch |e| {
        if (e == error.ParseError) diag.* = .{ .msg = p.err_msg, .line = p.err_tok.line - base, .col = p.err_tok.col, .near = p.err_tok.text };
        return e;
    };
}

pub const Diag = struct { msg: []const u8 = "", line: u32 = 0, col: u32 = 0, near: []const u8 = "" };

test "parser: precedence of SUBSET/UNION/DOMAIN with set difference and bag ops" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var diag: Diag = .{};
    const m = try parse(a,
        \\---- MODULE P ----
        \\A == SUBSET S \ {{}}
        \\B == UNION X \ Y
        \\C == DOMAIN f \ {0}
        \\D == b1 (+) b2 (-) b3
        \\E == /\ [Next] _v
        \\     /\ <<Step>> _v
        \\====
    , &diag);
    try std.testing.expectEqualStrings("P", m.name);
    try std.testing.expectEqual(@as(usize, 5), m.defs.len);
    // SUBSET S \ {{}} parses as (SUBSET S) \ {{}}, i.e. top-level binop setminus
    try std.testing.expect(m.findDef("A").?.body.data == .binop);
    try std.testing.expectEqual(ast.Binop.setminus, m.findDef("A").?.body.data.binop.op);
    try std.testing.expectEqual(ast.Binop.setminus, m.findDef("B").?.body.data.binop.op);
    try std.testing.expectEqual(ast.Binop.setminus, m.findDef("C").?.body.data.binop.op);
}

test "parser: infix operator passed as higher-order argument" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var diag: Diag = .{};
    const m = try parse(arena.allocator(), "---- MODULE OpArg ----\nSum(f, S) == FoldFunctionOnSet(+, 0, f, S)\n====\n", &diag);
    const body = m.findDef("Sum").?.body;
    try std.testing.expect(body.data == .app);
    try std.testing.expect(body.data.app.args[0].data == .lambda);
    try std.testing.expectEqual(@as(usize, 2), body.data.app.args[0].data.lambda.params.len);
}

test "parser: reports diagnostic on syntax error" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var diag: Diag = .{};
    try std.testing.expectError(error.ParseError, parse(arena.allocator(), "---- MODULE Bad ----\nA == 1 +\n====\n", &diag));
    try std.testing.expect(diag.msg.len > 0 and diag.line >= 2);
}

test "fuzz parser never panics" {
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
        "---- MODULE M ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1\n====\n",
        "---- MODULE Bad ----\nA == /\\ 1\n /\\ 2\n====\n",
    } });
}
