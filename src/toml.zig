//! Minimal, anti-tamper `tlz.toml` parser and project discovery (RFC-0002 Section 3).
//!
//! Supported schema (deliberately minimal — NO keys to weaken verification):
//!
//! ```toml
//! [spec]
//! paths = ["specs/"]
//!
//! [check]
//! timeout = 60
//! max_mem = "70%"
//! max_states = 5_000_000
//! workers = "auto"
//! ```
//!
//! Any unknown section or unknown key returns `error.SetupError` with a clear
//! diagnostic so agents cannot weaken deadlock, witness, lock, strict-pack,
//! profile, or `min_check` rules via `tlz.toml`.

const std = @import("std");

pub const filename = "tlz.toml";

pub const Workers = union(enum) {
    auto,
    count: usize,
};

pub const SpecConfig = struct {
    paths: []const []const u8 = &.{},
};

pub const CheckConfig = struct {
    timeout: f64 = 60.0,
    max_mem: []const u8 = "70%",
    max_states: ?u64 = null,
    workers: Workers = .auto,
};

pub const Config = struct {
    path: ?[]const u8 = null,
    spec: SpecConfig = .{},
    check: CheckConfig = .{},
};

pub const Diag = struct {
    kind: []const u8 = "config",
    msg: []const u8 = "",
    file: []const u8 = filename,
    line: u32 = 0,
    col: u32 = 0,
    hint: ?[]const u8 = null,
};

pub const Error = error{ SetupError, OutOfMemory };

const Section = enum {
    none,
    spec,
    check,
};

/// Returns a targeted anti-tamper hint when an unknown key tries to weaken verification.
pub fn validateForbiddenKeyHint(key: []const u8) ?[]const u8 {
    const forbidden = [_]struct { name: []const u8, hint: []const u8 }{
        .{ .name = "deadlock", .hint = "tlz.toml cannot disable deadlock checking; use explicit terminal: states in LAWS.tlz" },
        .{ .name = "no_deadlock", .hint = "tlz.toml cannot disable deadlock checking; use explicit terminal: states in LAWS.tlz" },
        .{ .name = "check_deadlock", .hint = "tlz.toml cannot disable deadlock checking" },
        .{ .name = "witness", .hint = "tlz.toml cannot disable or skip witness checks" },
        .{ .name = "witnesses", .hint = "tlz.toml cannot disable or skip witness checks" },
        .{ .name = "skip_witnesses", .hint = "tlz.toml cannot disable or skip witness checks" },
        .{ .name = "lock", .hint = "tlz.toml cannot bypass or weaken .tlz.lock verification" },
        .{ .name = "require_lock", .hint = "tlz.toml cannot bypass or weaken .tlz.lock verification" },
        .{ .name = "skip_lock", .hint = "tlz.toml cannot bypass or weaken .tlz.lock verification" },
        .{ .name = "strict_pack", .hint = "tlz.toml cannot disable strict-pack checks" },
        .{ .name = "profile", .hint = "tlz.toml cannot override the active check profile" },
        .{ .name = "min_check", .hint = "tlz.toml cannot override min_check bounds declared in LAWS.tlz" },
    };
    for (forbidden) |f| {
        if (std.mem.eql(u8, key, f.name)) return f.hint;
    }
    // Also match kebab-case variants (e.g. no-deadlock, require-lock, strict-pack, min-check)
    for (forbidden) |f| {
        if (eqlIgnoringDashUnderscore(key, f.name)) return f.hint;
    }
    return null;
}

fn eqlIgnoringDashUnderscore(a: []const u8, b: []const u8) bool {
    if (a.len != b.len) return false;
    for (a, b) |ca, cb| {
        const na = if (ca == '-') '_' else ca;
        const nb = if (cb == '-') '_' else cb;
        if (na != nb) return false;
    }
    return true;
}

const Parser = struct {
    a: std.mem.Allocator,
    src: []const u8,
    file: []const u8,
    diag: *Diag,
    pos: usize = 0,
    line: u32 = 1,
    col: u32 = 1,

    fn fail(p: *Parser, line: u32, col: u32, hint: ?[]const u8, comptime fmt: []const u8, args: anytype) Error {
        p.diag.* = .{
            .kind = "config",
            .msg = try std.fmt.allocPrint(p.a, fmt, args),
            .file = p.file,
            .line = line,
            .col = col,
            .hint = hint,
        };
        return error.SetupError;
    }

    fn peek(p: *const Parser) ?u8 {
        if (p.pos >= p.src.len) return null;
        return p.src[p.pos];
    }

    fn advance(p: *Parser) ?u8 {
        if (p.pos >= p.src.len) return null;
        const ch = p.src[p.pos];
        p.pos += 1;
        if (ch == '\n') {
            p.line += 1;
            p.col = 1;
        } else {
            p.col += 1;
        }
        return ch;
    }

    fn skipInlineWs(p: *Parser) void {
        while (p.peek()) |ch| {
            if (ch == ' ' or ch == '\t' or ch == '\r') {
                _ = p.advance();
            } else break;
        }
    }

    fn skipComment(p: *Parser) void {
        if (p.peek() == '#') {
            while (p.peek()) |ch| {
                if (ch == '\n') break;
                _ = p.advance();
            }
        }
    }

    fn skipBlankAndComments(p: *Parser) void {
        while (p.peek()) |ch| {
            if (ch == ' ' or ch == '\t' or ch == '\r' or ch == '\n') {
                _ = p.advance();
            } else if (ch == '#') {
                p.skipComment();
            } else break;
        }
    }

    fn expectLineEnd(p: *Parser) Error!void {
        p.skipInlineWs();
        p.skipComment();
        if (p.peek()) |ch| {
            if (ch == '\n') {
                _ = p.advance();
                return;
            }
            return p.fail(p.line, p.col, null, "unexpected character '{c}' at end of line in {s}", .{ ch, p.file });
        }
    }

    fn isBareKeyChar(ch: u8) bool {
        return std.ascii.isAlphanumeric(ch) or ch == '_' or ch == '-';
    }

    fn parseKey(p: *Parser) Error![]const u8 {
        const start = p.pos;
        const start_line = p.line;
        const start_col = p.col;
        while (p.peek()) |ch| {
            if (isBareKeyChar(ch)) {
                _ = p.advance();
            } else break;
        }
        if (p.pos == start) {
            return p.fail(start_line, start_col, null, "expected key name in {s}", .{p.file});
        }
        return p.src[start..p.pos];
    }

    fn parseBasicString(p: *Parser) Error![]const u8 {
        const start_line = p.line;
        const start_col = p.col;
        _ = p.advance(); // consume '"'
        var buf: std.ArrayList(u8) = .empty;
        while (p.advance()) |ch| {
            switch (ch) {
                '"' => return buf.items,
                '\n' => return p.fail(start_line, start_col, null, "unterminated string in {s}", .{p.file}),
                '\\' => {
                    const esc = p.advance() orelse return p.fail(start_line, start_col, null, "unterminated escape in {s}", .{p.file});
                    switch (esc) {
                        '"' => try buf.append(p.a, '"'),
                        '\\' => try buf.append(p.a, '\\'),
                        'n' => try buf.append(p.a, '\n'),
                        'r' => try buf.append(p.a, '\r'),
                        't' => try buf.append(p.a, '\t'),
                        else => return p.fail(p.line, p.col, null, "invalid string escape '\\{c}' in {s}", .{ esc, p.file }),
                    }
                },
                else => try buf.append(p.a, ch),
            }
        }
        return p.fail(start_line, start_col, null, "unterminated string in {s}", .{p.file});
    }

    fn parseLiteralString(p: *Parser) Error![]const u8 {
        const start_line = p.line;
        const start_col = p.col;
        _ = p.advance(); // consume '\''
        const start = p.pos;
        while (p.peek()) |ch| {
            if (ch == '\'') {
                const s = p.src[start..p.pos];
                _ = p.advance();
                return s;
            }
            if (ch == '\n') return p.fail(start_line, start_col, null, "unterminated literal string in {s}", .{p.file});
            _ = p.advance();
        }
        return p.fail(start_line, start_col, null, "unterminated literal string in {s}", .{p.file});
    }

    fn parseString(p: *Parser) Error![]const u8 {
        const ch = p.peek() orelse return p.fail(p.line, p.col, null, "expected string in {s}", .{p.file});
        return switch (ch) {
            '"' => p.parseBasicString(),
            '\'' => p.parseLiteralString(),
            else => p.fail(p.line, p.col, "wrap string values in double or single quotes", "expected string in {s}", .{p.file}),
        };
    }

    fn parseStringArray(p: *Parser) Error![]const []const u8 {
        const start_line = p.line;
        const start_col = p.col;
        if (p.peek() != '[') {
            return p.fail(start_line, start_col, "example: paths = [\"specs/\"]", "expected array of strings in {s}", .{p.file});
        }
        _ = p.advance(); // consume '['
        var items: std.ArrayList([]const u8) = .empty;
        while (true) {
            p.skipBlankAndComments();
            const ch = p.peek() orelse return p.fail(start_line, start_col, null, "unterminated array in {s}", .{p.file});
            if (ch == ']') {
                _ = p.advance();
                return items.items;
            }
            const s = try p.parseString();
            try items.append(p.a, s);
            p.skipBlankAndComments();
            const next = p.peek() orelse return p.fail(start_line, start_col, null, "unterminated array in {s}", .{p.file});
            if (next == ',') {
                _ = p.advance();
                continue;
            }
            if (next == ']') {
                _ = p.advance();
                return items.items;
            }
            return p.fail(p.line, p.col, null, "expected ',' or ']' in array in {s}", .{p.file});
        }
    }

    fn parseRawNumber(p: *Parser) Error!struct { clean: []const u8, has_dot_or_exp: bool, line: u32, col: u32 } {
        const start_line = p.line;
        const start_col = p.col;
        var buf: std.ArrayList(u8) = .empty;
        var has_dot_or_exp = false;
        var prev_underscore = false;
        var saw_digit = false;
        while (p.peek()) |ch| {
            if (std.ascii.isDigit(ch)) {
                try buf.append(p.a, ch);
                saw_digit = true;
                prev_underscore = false;
                _ = p.advance();
            } else if (ch == '_') {
                if (!saw_digit or prev_underscore) {
                    return p.fail(p.line, p.col, null, "invalid '_' placement in number in {s}", .{p.file});
                }
                prev_underscore = true;
                _ = p.advance();
            } else if (ch == '.') {
                if (has_dot_or_exp or !saw_digit or prev_underscore) {
                    return p.fail(p.line, p.col, null, "invalid number literal in {s}", .{p.file});
                }
                has_dot_or_exp = true;
                saw_digit = false;
                try buf.append(p.a, ch);
                _ = p.advance();
            } else if (ch == 'e' or ch == 'E') {
                if (!saw_digit or prev_underscore) {
                    return p.fail(p.line, p.col, null, "invalid exponent in number in {s}", .{p.file});
                }
                has_dot_or_exp = true;
                saw_digit = false;
                try buf.append(p.a, ch);
                _ = p.advance();
                if (p.peek()) |sign| {
                    if (sign == '+' or sign == '-') {
                        try buf.append(p.a, sign);
                        _ = p.advance();
                    }
                }
            } else if (ch == '-' and buf.items.len == 0) {
                try buf.append(p.a, ch);
                _ = p.advance();
            } else break;
        }
        if (!saw_digit or prev_underscore) {
            return p.fail(start_line, start_col, null, "expected number in {s}", .{p.file});
        }
        return .{ .clean = buf.items, .has_dot_or_exp = has_dot_or_exp, .line = start_line, .col = start_col };
    }

    fn parseSectionHeader(p: *Parser) Error!struct { name: []const u8, line: u32, col: u32 } {
        const start_line = p.line;
        const start_col = p.col;
        _ = p.advance(); // consume '['
        p.skipInlineWs();
        const name = try p.parseKey();
        p.skipInlineWs();
        if (p.peek() != ']') {
            return p.fail(p.line, p.col, null, "expected ']' closing section header in {s}", .{p.file});
        }
        _ = p.advance();
        try p.expectLineEnd();
        return .{ .name = name, .line = start_line, .col = start_col };
    }
};

/// Parses `src` as a strict anti-tamper `tlz.toml`.
pub fn parse(a: std.mem.Allocator, src: []const u8, file_path: []const u8, diag: *Diag) Error!Config {
    var p = Parser{
        .a = a,
        .src = src,
        .file = file_path,
        .diag = diag,
    };
    var cfg = Config{ .path = file_path };
    var section: Section = .none;

    var seen_spec_section = false;
    var seen_check_section = false;
    var seen_paths = false;
    var seen_timeout = false;
    var seen_max_mem = false;
    var seen_max_states = false;
    var seen_workers = false;

    while (true) {
        p.skipBlankAndComments();
        const ch = p.peek() orelse break;

        if (ch == '[') {
            const hdr = try p.parseSectionHeader();
            if (std.mem.eql(u8, hdr.name, "spec")) {
                if (seen_spec_section) {
                    return p.fail(hdr.line, hdr.col, null, "duplicate section '[spec]' in {s}", .{file_path});
                }
                seen_spec_section = true;
                section = .spec;
            } else if (std.mem.eql(u8, hdr.name, "check")) {
                if (seen_check_section) {
                    return p.fail(hdr.line, hdr.col, null, "duplicate section '[check]' in {s}", .{file_path});
                }
                seen_check_section = true;
                section = .check;
            } else {
                const hint = validateForbiddenKeyHint(hdr.name) orelse "allowed sections in tlz.toml are [spec] and [check]";
                return p.fail(hdr.line, hdr.col, hint, "unknown section '[{s}]' in {s}", .{ hdr.name, file_path });
            }
            continue;
        }

        const key_line = p.line;
        const key_col = p.col;
        const key = try p.parseKey();
        p.skipInlineWs();
        if (p.peek() != '=') {
            return p.fail(p.line, p.col, null, "expected '=' after key '{s}' in {s}", .{ key, file_path });
        }
        _ = p.advance(); // consume '='
        p.skipInlineWs();

        switch (section) {
            .none => {
                const hint = validateForbiddenKeyHint(key) orelse "place keys under [spec] or [check] in tlz.toml";
                return p.fail(key_line, key_col, hint, "unknown key '{s}' in {s}", .{ key, file_path });
            },
            .spec => {
                if (std.mem.eql(u8, key, "paths")) {
                    if (seen_paths) return p.fail(key_line, key_col, null, "duplicate key 'paths' in {s}", .{file_path});
                    seen_paths = true;
                    cfg.spec.paths = try p.parseStringArray();
                    try p.expectLineEnd();
                } else {
                    const hint = validateForbiddenKeyHint(key) orelse "allowed key in [spec]: paths";
                    return p.fail(key_line, key_col, hint, "unknown key '{s}' in {s}", .{ key, file_path });
                }
            },
            .check => {
                if (std.mem.eql(u8, key, "timeout")) {
                    if (seen_timeout) return p.fail(key_line, key_col, null, "duplicate key 'timeout' in {s}", .{file_path});
                    seen_timeout = true;
                    const num = try p.parseRawNumber();
                    const val = std.fmt.parseFloat(f64, num.clean) catch {
                        return p.fail(num.line, num.col, "timeout must be a positive number of seconds", "invalid timeout '{s}' in {s}", .{ num.clean, file_path });
                    };
                    if (!std.math.isFinite(val) or val <= 0) {
                        return p.fail(num.line, num.col, "timeout must be a positive finite number of seconds", "invalid timeout '{s}' in {s}", .{ num.clean, file_path });
                    }
                    cfg.check.timeout = val;
                    try p.expectLineEnd();
                } else if (std.mem.eql(u8, key, "max_mem")) {
                    if (seen_max_mem) return p.fail(key_line, key_col, null, "duplicate key 'max_mem' in {s}", .{file_path});
                    seen_max_mem = true;
                    const s = try p.parseString();
                    if (s.len == 0) {
                        return p.fail(key_line, key_col, "example: max_mem = \"70%\" or \"4G\"", "empty max_mem value in {s}", .{file_path});
                    }
                    cfg.check.max_mem = s;
                    try p.expectLineEnd();
                } else if (std.mem.eql(u8, key, "max_states")) {
                    if (seen_max_states) return p.fail(key_line, key_col, null, "duplicate key 'max_states' in {s}", .{file_path});
                    seen_max_states = true;
                    const num = try p.parseRawNumber();
                    if (num.has_dot_or_exp) {
                        return p.fail(num.line, num.col, "max_states must be a positive integer", "invalid max_states '{s}' in {s}", .{ num.clean, file_path });
                    }
                    const val = std.fmt.parseInt(u64, num.clean, 10) catch {
                        return p.fail(num.line, num.col, "max_states must be a positive integer", "invalid max_states '{s}' in {s}", .{ num.clean, file_path });
                    };
                    if (val == 0) {
                        return p.fail(num.line, num.col, "max_states must be >= 1", "invalid max_states '0' in {s}", .{file_path});
                    }
                    cfg.check.max_states = val;
                    try p.expectLineEnd();
                } else if (std.mem.eql(u8, key, "workers")) {
                    if (seen_workers) return p.fail(key_line, key_col, null, "duplicate key 'workers' in {s}", .{file_path});
                    seen_workers = true;
                    const vch = p.peek() orelse return p.fail(p.line, p.col, null, "expected workers value in {s}", .{file_path});
                    if (vch == '"' or vch == '\'') {
                        const s = try p.parseString();
                        if (!std.mem.eql(u8, s, "auto")) {
                            return p.fail(key_line, key_col, "use \"auto\" or a positive integer (e.g. 4)", "invalid workers value '{s}' in {s}", .{ s, file_path });
                        }
                        cfg.check.workers = .auto;
                    } else {
                        const num = try p.parseRawNumber();
                        if (num.has_dot_or_exp) {
                            return p.fail(num.line, num.col, "use \"auto\" or a positive integer", "invalid workers value '{s}' in {s}", .{ num.clean, file_path });
                        }
                        const val = std.fmt.parseInt(usize, num.clean, 10) catch {
                            return p.fail(num.line, num.col, "use \"auto\" or a positive integer", "invalid workers value '{s}' in {s}", .{ num.clean, file_path });
                        };
                        if (val == 0) {
                            return p.fail(num.line, num.col, "workers must be >= 1 or \"auto\"", "invalid workers value '0' in {s}", .{file_path});
                        }
                        cfg.check.workers = .{ .count = val };
                    }
                    try p.expectLineEnd();
                } else {
                    const hint = validateForbiddenKeyHint(key) orelse "allowed keys in [check]: timeout, max_mem, max_states, workers";
                    return p.fail(key_line, key_col, hint, "unknown key '{s}' in {s}", .{ key, file_path });
                }
            },
        }
    }

    return cfg;
}

fn pathExists(io: std.Io, path: []const u8) bool {
    _ = std.Io.Dir.cwd().statFile(io, path, .{}) catch return false;
    return true;
}

/// Auto-discovers the nearest `tlz.toml` walking up from `start_dir` to the
/// nearest Git root (stops after checking a directory containing `.git` or at
/// the filesystem root).
pub fn discover(a: std.mem.Allocator, io: std.Io, start_dir: []const u8) !?[]const u8 {
    var dir = if (start_dir.len == 0) "." else start_dir;
    // Strip trailing slashes except root "/"
    while (dir.len > 1 and dir[dir.len - 1] == '/') dir = dir[0 .. dir.len - 1];

    var depth: usize = 0;
    while (depth < 128) : (depth += 1) {
        const cand = if (std.mem.eql(u8, dir, "/"))
            try std.fmt.allocPrint(a, "/{s}", .{filename})
        else if (std.mem.eql(u8, dir, "."))
            try a.dupe(u8, filename)
        else
            try std.fmt.allocPrint(a, "{s}/{s}", .{ dir, filename });
        if (pathExists(io, cand)) return cand;

        const git_cand = if (std.mem.eql(u8, dir, "/"))
            try a.dupe(u8, "/.git")
        else if (std.mem.eql(u8, dir, "."))
            try a.dupe(u8, ".git")
        else
            try std.fmt.allocPrint(a, "{s}/.git", .{dir});
        if (pathExists(io, git_cand)) return null;

        if (std.mem.eql(u8, dir, "/") or std.mem.eql(u8, dir, ".")) return null;
        dir = std.fs.path.dirname(dir) orelse if (!std.mem.startsWith(u8, dir, "/")) "." else return null;
    }
    return null;
}

/// Discovers and parses the nearest `tlz.toml`, or returns safe defaults if none exists.
pub fn load(a: std.mem.Allocator, io: std.Io, start_dir: []const u8, diag: *Diag) Error!Config {
    const found = (try discover(a, io, start_dir)) orelse return Config{};
    const src = std.Io.Dir.cwd().readFileAlloc(io, found, a, .limited(1 << 20)) catch |e| {
        diag.* = .{
            .kind = "config",
            .msg = try std.fmt.allocPrint(a, "cannot read '{s}': {s}", .{ found, @errorName(e) }),
            .file = found,
        };
        return error.SetupError;
    };
    return parse(a, src, found, diag);
}

// ------------------------------------------------------------------- Unit tests

test "parse valid full tlz.toml" {
    var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const src =
        \\# project config
        \\[spec]
        \\paths = [
        \\  "specs/",
        \\  'models/escrow.tlz',
        \\]
        \\
        \\[check]
        \\timeout = 120.5 # seconds
        \\max_mem = "4G"
        \\max_states = 5_000_000
        \\workers = 4
    ;
    var diag = Diag{};
    const cfg = try parse(a, src, "tlz.toml", &diag);
    try std.testing.expectEqual(@as(usize, 2), cfg.spec.paths.len);
    try std.testing.expectEqualStrings("specs/", cfg.spec.paths[0]);
    try std.testing.expectEqualStrings("models/escrow.tlz", cfg.spec.paths[1]);
    try std.testing.expectApproxEqAbs(@as(f64, 120.5), cfg.check.timeout, 0.001);
    try std.testing.expectEqualStrings("4G", cfg.check.max_mem);
    try std.testing.expectEqual(@as(?u64, 5_000_000), cfg.check.max_states);
    try std.testing.expectEqual(Workers{ .count = 4 }, cfg.check.workers);
}

test "parse defaults and workers auto" {
    var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var diag = Diag{};
    const cfg = try parse(a, "[check]\nworkers = \"auto\"\n", "tlz.toml", &diag);
    try std.testing.expectEqual(@as(usize, 0), cfg.spec.paths.len);
    try std.testing.expectApproxEqAbs(@as(f64, 60.0), cfg.check.timeout, 0.001);
    try std.testing.expectEqualStrings("70%", cfg.check.max_mem);
    try std.testing.expectEqual(@as(?u64, null), cfg.check.max_states);
    try std.testing.expectEqual(Workers.auto, cfg.check.workers);
}

test "anti-tamper rejects forbidden keys and unknown sections" {
    var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const cases = [_]struct { src: []const u8, needle: []const u8 }{
        .{ .src = "[check]\nno_deadlock = true\n", .needle = "unknown key 'no_deadlock'" },
        .{ .src = "[check]\ndeadlock = false\n", .needle = "unknown key 'deadlock'" },
        .{ .src = "[check]\nskip_witnesses = true\n", .needle = "unknown key 'skip_witnesses'" },
        .{ .src = "[check]\nrequire_lock = false\n", .needle = "unknown key 'require_lock'" },
        .{ .src = "[check]\nstrict_pack = false\n", .needle = "unknown key 'strict_pack'" },
        .{ .src = "[check]\nprofile = \"tiny\"\n", .needle = "unknown key 'profile'" },
        .{ .src = "[check]\nmin_check = false\n", .needle = "unknown key 'min_check'" },
        .{ .src = "[security]\nlock = false\n", .needle = "unknown section '[security]'" },
        .{ .src = "timeout = 10\n", .needle = "unknown key 'timeout'" },
    };
    for (cases) |tc| {
        var diag = Diag{};
        try std.testing.expectError(error.SetupError, parse(a, tc.src, "tlz.toml", &diag));
        try std.testing.expect(std.mem.indexOf(u8, diag.msg, tc.needle) != null);
        try std.testing.expect(diag.hint != null);
    }
}

test "rejects duplicate keys and invalid values" {
    var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const bad = [_][]const u8{
        "[check]\ntimeout = 0\n",
        "[check]\ntimeout = -5\n",
        "[check]\ntimeout = 10\ntimeout = 20\n",
        "[check]\nmax_states = 0\n",
        "[check]\nmax_states = 1.5\n",
        "[check]\nworkers = 0\n",
        "[check]\nworkers = \"many\"\n",
        "[check]\nmax_mem = \"\"\n",
        "[spec]\npaths = \"not-an-array\"\n",
        "[spec]\n[spec]\n",
    };
    for (bad) |src| {
        var diag = Diag{};
        try std.testing.expectError(error.SetupError, parse(a, src, "tlz.toml", &diag));
        try std.testing.expect(diag.msg.len > 0);
    }
}

test "discover finds nearest tlz.toml and stops at .git boundary" {
    var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const io = std.testing.io;

    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();

    // Layout:
    //   <tmp>/tlz.toml              (outside repo - must NOT be found from repo/sub!)
    //   <tmp>/repo/.git
    //   <tmp>/repo/sub/deep
    try tmp.dir.writeFile(io, .{ .sub_path = "tlz.toml", .data = "[check]\ntimeout = 10\n" });
    try tmp.dir.createDirPath(io, "repo/.git");
    try tmp.dir.createDirPath(io, "repo/sub/deep");

    const base = try tmp.dir.realPathFileAlloc(io, ".", a);
    const deep = try std.fmt.allocPrint(a, "{s}/repo/sub/deep", .{base});
    const repo_dir = try std.fmt.allocPrint(a, "{s}/repo", .{base});

    // Stops at .git without leaking to parent tlz.toml
    try std.testing.expectEqual(@as(?[]const u8, null), try discover(a, io, deep));

    // Once repo/tlz.toml exists, finds it from deep
    try tmp.dir.writeFile(io, .{ .sub_path = "repo/tlz.toml", .data = "[check]\ntimeout = 30\n" });
    const found = (try discover(a, io, deep)) orelse return error.ExpectedConfigFound;
    const expected = try std.fmt.allocPrint(a, "{s}/tlz.toml", .{repo_dir});
    try std.testing.expectEqualStrings(expected, found);

    // Load reads and parses it
    var diag = Diag{};
    const cfg = try load(a, io, deep, &diag);
    try std.testing.expectApproxEqAbs(@as(f64, 30.0), cfg.check.timeout, 0.001);
}
