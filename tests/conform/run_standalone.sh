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

if fail:
    print(f"{fail}/{total} FAILED")
    sys.exit(1)
print(f"ALL {total} CONFORM CASES OK")
PY
