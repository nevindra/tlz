//! TLA+ syntax tree. Nodes live in an arena for the whole run; the resolver
//! fills in `Ref`s so evaluation never looks names up by string.

const std = @import("std");

pub const Builtin = enum {
    nat,
    int,
    string_set, // STRING (infinite set of all strings)
    cardinality,
    len,
    append,
    head,
    tail,
    seq_set, // Seq(S)
    subseq,
    is_finite_set,
    // TLC module
    print, // Print(out, val)
    print_t, // PrintT(val)
    assert, // Assert(cond, msg)
    to_string,
    tlc_get,
    tlc_set, // TLCSet(i, v): a register
    random_element, // RandomElement(S)
    permutations,
    sort_seq,
    select_seq, // SelectSeq(s, Test)
    unbounded, // the set of \A x : P (evaluating it is an error, as in TLC)
    concat, // s \o t
    none_of, // CHOOSE x : x \notin S (unbounded): a value not in S
};

pub const Ref = union(enum) {
    unresolved,
    variable: u32,
    constant: u32,
    op: *Def, // module-level definition
    local: u32, // de Bruijn index into the environment
    builtin: Builtin,
};

pub const Bind = struct {
    names: []const []const u8,
    set: *Node,
    /// <<x, y>> \in S: the parts of the one bound tuple (names[0] names the tuple)
    pattern: ?[]const []const u8 = null,
};

/// The name the parser gives the set of an unbounded quantifier \A x : P.
pub const unbounded_set = "(unbounded)";

pub const Def = struct {
    name: []const u8,
    params: []const []const u8,
    body: *Node,
    line: u32,
    /// `LOCAL D == ...`: private to the defining module.
    local: bool = false,
    /// `f[x \in S] == body`: a (possibly recursive) function definition.
    fn_binds: ?[]Bind = null,
    /// Set by the analyser: TRUE when the body reads no variable (so a
    /// zero-arity definition can be evaluated once).
    constant_level: bool = false,
    cached: ?*anyopaque = null, // *Value once computed (zero-arity, constant level)
    /// too big to compute ahead of the search (see eval.precompute_max): computed
    /// (and cached) the first time the search needs its value
    deferred: bool = false,
    analysing: bool = false,
    analysed: bool = false,
    /// coverage label: 1 + index in the module's definitions (0: none)
    cov_id: u32 = 0,
    /// reachable from what the cfg checks (see eval.markUsed): only these are
    /// evaluated ahead of the search, as TLC evaluates definitions only when used
    used: bool = false,
    /// arity[i] > 0: parameter i is an operator P(_, ..) (a higher-order
    /// definition); empty when every parameter is an ordinary value
    arity: []const u8 = &.{},
    /// Set before the search (eval.defNoAction): .yes when the body, and what
    /// it calls, assigns nothing and reads no next state
    no_action: enum { unknown, busy, yes, no } = .unknown,

    pub fn opParam(d: *const Def, i: usize) bool {
        return d.arity.len > i and d.arity[i] > 0;
    }

    pub fn higherOrder(d: *const Def) bool {
        for (d.arity) |k| if (k > 0) return true;
        return false;
    }
};

pub const PathElem = union(enum) {
    index: []*Node,
    field: struct { name: []const u8, id: u32 = 0 },
};

pub const Update = struct {
    path: []PathElem,
    val: *Node,
};

pub const Field = struct {
    name: []const u8,
    e: *Node,
    id: u32 = 0,
};

pub const Arm = struct {
    cond: *Node,
    val: *Node,
};

pub const Unop = enum { lnot, neg, unchanged, box, diamond, enabled, subset, union_, domain };
pub const Binop = enum { implies, equiv, eq, neq, lt, gt, le, ge, in, notin, cup, cap, setminus, subseteq, dotdot, plus, minus, times, div, mod, leadsto, fn_single, fn_merge, pow };

pub const Quant = struct { binds: []Bind, body: *Node };
pub const ActionSub = struct { a: *Node, sub: *Node };

pub const Node = struct {
    line: u32,
    data: Data,
    /// Value of a closed, state-independent subexpression, computed once
    /// before the search (points at a value.Value). Used by eval only, never
    /// by action enumeration, so TLC's branching on \/ and \E is kept.
    kval: ?*const anyopaque = null,
    /// Written in parentheses (keeps (A \X B) \X C apart from A \X B \X C).
    paren: bool = false,
    /// UNCHANGED: the variable indices it covers ([]const u32), set before search.
    aux: ?*const anyopaque = null,
    /// record / record_set: the shape id of its fields, set by the resolver.
    /// dot: an inline cache, (shape << 32) | field index, updated atomically.
    cache: u64 = 0,

    pub const Data = union(enum) {
        num: i64,
        str: struct { text: []const u8, id: u32 = 0 },
        boolean: bool,
        boolean_set,
        at,
        ident: struct { name: []const u8, ref: Ref = .unresolved },
        app: struct { name: []const u8, args: []*Node, ref: Ref = .unresolved },
        prime: *Node,
        unop: struct { op: Unop, e: *Node },
        binop: struct { op: Binop, l: *Node, r: *Node },
        conj: []*Node,
        disj: []*Node,
        if_: struct { c: *Node, t: *Node, e: *Node },
        case_: struct { arms: []Arm, other: ?*Node },
        let: struct { defs: []*Def, body: *Node },
        exists: Quant,
        forall: Quant,
        choose: struct { name: []const u8, set: *Node, body: *Node },
        set_enum: []*Node,
        product: []*Node, // A \X B \X C: set of n-tuples
        set_filter: struct { name: []const u8, set: *Node, pred: *Node },
        set_map: struct { e: *Node, binds: []Bind },
        tuple: []*Node,
        record: []Field,
        record_set: []Field,
        func: struct { binds: []Bind, body: *Node },
        func_set: struct { dom: *Node, rng: *Node },
        apply: struct { f: *Node, args: []*Node },
        dot: struct { e: *Node, field: []const u8, id: u32 = 0 },
        except: struct { f: *Node, updates: []Update },
        action_sq: ActionSub,
        action_angle: ActionSub,
        fairness: struct { strong: bool, sub: *Node, a: *Node },
        /// LAMBDA x, y : e (only as an operator argument); a Def named LAMBDA
        lambda: *Def,
    };
};

/// An ASSUME statement: the expression and where it is (as TLC reports it).
pub const Assume = struct {
    node: *Node,
    name: ?[]const u8 = null,
    l1: u32,
    c1: u32,
    l2: u32,
    c2: u32,
};

/// INSTANCE M WITH p <- e, ... (named: N == INSTANCE M ...; its definitions are N!D).
pub const Instance = struct {
    name: ?[]const u8,
    params: []const []const u8 = &.{},
    module: []const u8,
    substs: []const InstSubst,
    line: u32,
    col: u32,
    local: bool = false,
};

pub const InstSubst = struct { param: []const u8, e: *Node };

pub const Module = struct {
    name: []const u8,
    assumes: []const Assume = &.{},
    instances: []const Instance = &.{},
    extends: []const []const u8,
    constants: []const []const u8,
    variables: []const []const u8,
    defs: []*Def,

    pub fn findDef(m: *const Module, name: []const u8) ?*Def {
        // Later definitions win, like SANY's last-definition-in-scope.
        var i = m.defs.len;
        while (i > 0) {
            i -= 1;
            if (std.mem.eql(u8, m.defs[i].name, name)) return m.defs[i];
        }
        return null;
    }
};

/// Modules a spec EXTENDS (other than the standard ones) are read from their
/// own files; the lines of the k-th such file are numbered from k * line_stride,
/// so a node's line also says which file it is in.
pub const line_stride: u32 = 1_000_000;

pub const SrcFile = struct { path: []const u8, module: []const u8, src: []const u8 };

/// The file a line is in, when it is not the spec's own.
pub fn fileOf(files: []const SrcFile, line: u32) ?SrcFile {
    const k = line / line_stride;
    if (k == 0 or k >= files.len) return null;
    return files[k];
}

/// File path and local 1-based line number for a tagged AST line.
pub fn fileLine(files: []const SrcFile, default_path: []const u8, line: u32) struct { file: []const u8, line: u32 } {
    if (fileOf(files, line)) |f| return .{ .file = f.path, .line = localLine(line) };
    return .{ .file = default_path, .line = line };
}

/// The line within its own file.
pub fn localLine(line: u32) u32 {
    return line % line_stride;
}
