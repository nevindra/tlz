#!/usr/bin/env bash
# Standalone golden test suite for `tlz conform` (no external `everystate` required).
# Verifies exit code, schema 2 fields, status, and counts against golden.tsv for all 54 cases.
set -euo pipefail
D="$(cd "$(dirname "$0")" && pwd)"
T="${1:-${TLZ:-$D/../../zig-out/bin/tlz}}"
cd "$D"

python3 - "$T" "$D/golden.tsv" <<'PY'
import sys, os, json, subprocess

tlz, golden = sys.argv[1], sys.argv[2]
fail = 0
total = 0

with open(golden) as f:
    for line in f:
        line = line.rstrip("\n")
        if not line or line.startswith("#"):
            continue
        spec, cfg, log, flags_s, want_rc, want_status, want_obs, want_ign, want_mat, want_cand = line.split("\t")
        flags = flags_s.split() if flags_s else []
        lf = os.path.join("logs", log)
        if not os.path.exists(lf):
            lf = os.path.join("logs", log + ".jsonl")

        cmd = [tlz, "conform", "-json"] + flags + ["-config", cfg + ".cfg", "-trace", lf, spec + ".tla"]
        p = subprocess.run(cmd, capture_output=True, text=True)
        total += 1
        try:
            j = json.loads(p.stdout.strip().splitlines()[-1])
        except Exception as e:
            print(f"FAIL  {spec} {log} {flags_s}: invalid JSON ({e}) out={p.stdout[:120]!r}")
            fail += 1
            continue

        got = (
            str(p.returncode),
            str(j.get("status", "")),
            str(j.get("observations", -1)),
            str(j.get("ignored", -1)),
            str(j.get("matched", -1)),
            str(j.get("candidates", -1)),
        )
        want = (want_rc, want_status, want_obs, want_ign, want_mat, want_cand)
        if got != want or j.get("schema") != 2 or "version" not in j:
            print(f"FAIL  {spec} {log} {flags_s}: got={got} want={want} schema={j.get('schema')}")
            fail += 1
            continue

        # Also check text mode exits with the exact same return code
        tcmd = [tlz, "conform"] + flags + ["-config", cfg + ".cfg", "-trace", lf, spec + ".tla"]
        tp = subprocess.run(tcmd, capture_output=True, text=True)
        if str(tp.returncode) != want_rc:
            print(f"FAIL  {spec} {log} {flags_s} text: rc={tp.returncode} want={want_rc}")
            fail += 1
            continue

        print(f"ok    {spec} {log} {flags_s} status={want_status} exit={want_rc}")

# --- Streaming stdin (`-trace -`) tests (#50)
def check_stream(name, spec, cfg, flags, stdin_text, want_rc, want_status):
    global total, fail
    total += 1
    cmd = [tlz, "conform", "-json"] + flags + ["-config", cfg + ".cfg", "-trace", "-", spec + ".tla"]
    p = subprocess.run(cmd, input=stdin_text, capture_output=True, text=True)
    try:
        j = json.loads(p.stdout.strip().splitlines()[-1])
    except Exception as e:
        print(f"FAIL  stream:{name}: invalid JSON ({e}) out={p.stdout[:120]!r}")
        fail += 1
        return
    if p.returncode != want_rc or j.get("status") != want_status or j.get("schema") != 2:
        print(f"FAIL  stream:{name}: rc={p.returncode} want={want_rc} status={j.get('status')} want={want_status}")
        fail += 1
        return
    print(f"ok    stream:{name} status={want_status} exit={want_rc}")

check_stream(
    "conforms-jsonl", "Q", "Q", [],
    '{"state":{"queue":[],"count":0}}\n{"action":"Send","params":["m1"],"state":{"queue":["m1"]}}\n{"action":"Handle","state":{"queue":[],"count":1}}\n',
    0, "conforms",
)
check_stream(
    "conforms-hidden", "Q", "Q", ["-hidden", "1"],
    '{"state":{"queue":[],"count":0}}\n{"action":"Handle","state":{"queue":[],"count":1}}\n',
    0, "conforms",
)
check_stream(
    "conforms-array", "Q", "Q", [],
    '[{"state":{"queue":[],"count":0}},{"action":"Send","params":["m1"],"state":{"queue":["m1"]}}]\n',
    0, "conforms",
)
check_stream(
    "empty-stdin", "Q", "Q", [],
    "",
    21, "trace-error",
)

# True fail-fast test (mismatch): keep stdin pipe open after sending a bad line;
# tlz conform -trace - MUST exit with code 20 without waiting for EOF!
total += 1
proc = subprocess.Popen(
    [tlz, "conform", "-json", "-config", "Q.cfg", "-trace", "-", "Q.tla"],
    stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
)
try:
    proc.stdin.write('{"state":{"queue":[],"count":0}}\n')
    proc.stdin.write('{"action":"Handle","state":{"queue":[],"count":1}}\n')  # impossible on empty queue!
    proc.stdin.flush()
    # Do NOT close proc.stdin yet — verify fail-fast before EOF!
    rc = proc.wait(timeout=5)
    out = proc.stdout.read()
    j = json.loads(out.strip().splitlines()[-1])
    if rc != 20 or j.get("status") != "mismatch":
        print(f"FAIL  stream:fail-fast-mismatch: rc={rc} status={j.get('status')}")
        fail += 1
    else:
        print("ok    stream:fail-fast-mismatch status=mismatch exit=20")
except subprocess.TimeoutExpired:
    proc.kill()
    print("FAIL  stream:fail-fast-mismatch: hung waiting for EOF!")
    fail += 1
finally:
    if proc.stdin:
        try:
            proc.stdin.close()
        except Exception:
            pass

# True fail-fast test (invariant): keep stdin pipe open after sending invariant violation;
# tlz conform -trace - MUST exit with code 12 without waiting for EOF!
total += 1
proc2 = subprocess.Popen(
    [tlz, "conform", "-json", "-config", "Q.cfg", "-trace", "-", "Q.tla"],
    stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
)
try:
    with open("logs/invariant.jsonl") as invf:
        proc2.stdin.write(invf.read())
    proc2.stdin.flush()
    rc = proc2.wait(timeout=5)
    out = proc2.stdout.read()
    j = json.loads(out.strip().splitlines()[-1])
    if rc != 12 or j.get("status") != "invariant":
        print(f"FAIL  stream:fail-fast-invariant: rc={rc} status={j.get('status')}")
        fail += 1
    else:
        print("ok    stream:fail-fast-invariant status=invariant exit=12")
except subprocess.TimeoutExpired:
    proc2.kill()
    print("FAIL  stream:fail-fast-invariant: hung waiting for EOF!")
    fail += 1
finally:
    if proc2.stdin:
        try:
            proc2.stdin.close()
        except Exception:
            pass

if fail:
    print(f"{fail}/{total} FAILED")
    sys.exit(1)
print(f"ALL {total} CONFORM CASES OK")
PY
