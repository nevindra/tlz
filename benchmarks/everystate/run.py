#!/usr/bin/env python3
"""tlz against everystate, on the models everystate's README benchmarks.

  run.py fetch            clone the model repos (pinned) into benchmarks/everystate/.cache
  run.py corpus [TOOL..]  the 122 tlaplus/Examples models everystate counts (exhaustive
                          search, at most 5 s in TLC), one worker each; per model the
                          result, whether it is correct (verdict, and the distinct count
                          of a passing model, as the manifest says) and the wall time
  run.py speed            Commit, Philosophers and Queue (tla-ts's benchmarks) and the
                          Examples models both can run that take longest, with 1 and 4
                          workers: median wall time of 3 runs
TOOL: es (everystate), tlz (hybrid), tlz-interp. Results go to .cache/*.json.
Set TLZ to the tlz binary (default: zig-out/bin/tlz) and TLZ_CACHE as usual.
"""
import json, os, statistics, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
WORK = os.path.join(HERE, ".cache")
EX = os.path.join(WORK, "Examples")
TS = os.path.join(WORK, "tla-ts", "packages", "tla-ts", "benchmarks")
TLZ = os.environ.get("TLZ", os.path.join(HERE, "..", "..", "zig-out", "bin", "tlz"))
LIMIT = 60
REPOS = [
    ("https://github.com/tlaplus/Examples.git", "Examples", "efba04f0a2b0bafea3959d7564c0a3d4019b1cea"),
    ("https://github.com/aidenybai/tla-ts.git", "tla-ts", "134dbf1431bdfe970fa9e7cb1cc07bedc8b3ac28"),
]
EXPECT = {"success": {0}, "safety failure": {11, 12}, "liveness failure": {13}}


def fetch():
    os.makedirs(WORK, exist_ok=True)
    for url, name, rev in REPOS:
        d = os.path.join(WORK, name)
        if not os.path.isdir(d):
            subprocess.run(["git", "clone", "-q", url, d], check=True)
        subprocess.run(["git", "-C", d, "checkout", "-q", rev], check=True)


def secs(t):
    try:
        h, m, s = map(int, t.split(":"))
        return h * 3600 + m * 60 + s
    except Exception:
        return None


def corpus_models():
    import glob
    out = []
    for f in sorted(glob.glob(os.path.join(EX, "specifications", "*", "manifest.json"))):
        for mod in json.load(open(f))["modules"]:
            for md in mod.get("models", []):
                s = secs(md.get("runtime", ""))
                if md.get("mode") == "exhaustive search" and s is not None and s <= 5:
                    out.append(dict(tla=mod["path"], cfg=md["path"], res=md["result"], distinct=md.get("distinctStates")))
    return out


def cmd(tool, workers, cfg, tla):
    base = ["-workers", str(workers), "-json"] + (["-config", cfg] if cfg else []) + [tla]
    if tool == "es":
        return ["everystate"] + base
    if tool == "tlz":
        return [TLZ, "-timeout", str(LIMIT)] + base
    if tool == "tlz-interp":
        return [TLZ, "-interp", "-budget", str(LIMIT)] + base
    if tool == "tlz-compiled":
        return [TLZ, "-compiled"] + base
    raise SystemExit("unknown tool " + tool)


def run(c, cwd, timeout=LIMIT + 15):
    t0 = time.monotonic()
    try:
        p = subprocess.run(c, cwd=cwd, capture_output=True, text=True, timeout=timeout)
        code, out = p.returncode, p.stdout
    except subprocess.TimeoutExpired:
        code, out = -1, ""
    wall = time.monotonic() - t0
    last = out.strip().splitlines()[-1] if out.strip() else "{}"
    try:
        j = json.loads(last)
    except Exception:
        j = {}
    return code, wall, j


def corpus(tools):
    res = []
    for i, m in enumerate(corpus_models()):
        d = os.path.join(EX, os.path.dirname(m["cfg"]))
        tla = os.path.relpath(os.path.join(EX, m["tla"]), d)
        row = {"cfg": m["cfg"], "expect": m["res"], "expectDistinct": m["distinct"]}
        for t in tools:
            code, wall, j = run(cmd(t, 1, os.path.basename(m["cfg"]), tla), d)
            correct = code in EXPECT.get(m["res"], set()) and (m["res"] != "success" or m["distinct"] in (None, j.get("distinct")))
            row[t] = {"exit": code, "wall": round(wall, 3), "status": j.get("status"), "kind": j.get("kind"),
                      "distinct": j.get("distinct"), "path": j.get("path"), "msg": (j.get("message") or "")[:200], "correct": correct}
        res.append(row)
        print(i + 1, m["cfg"], {t: (row[t]["wall"], row[t]["correct"]) for t in tools}, flush=True)
    json.dump(res, open(os.path.join(WORK, "corpus.json"), "w"), indent=1)
    for t in tools:
        ok = [r for r in res if r[t]["correct"]]
        print(f"{t}: {len(ok)} of {len(res)} correct, {sum(r[t]['wall'] for r in res):.1f} s in all")


SPEED = [
    (os.path.join(TS, "commit"), "Commit.tla", None),
    (os.path.join(TS, "philosophers"), "Philosophers.tla", None),
    (os.path.join(TS, "queue"), "Queue.tla", None),
    (os.path.join(EX, "specifications", "Bakery-Boulangerie"), "MCBakery.tla", None),
    (os.path.join(EX, "specifications", "lamport_mutex"), "MCLamportMutex.tla", None),
]


def speed():
    res = []
    for d, tla, cfg in SPEED:
        for w in (1, 4):
            for t in ("es", "tlz-interp", "tlz-compiled"):
                c = cmd(t, w, cfg, tla)
                if t == "tlz-compiled":
                    run(c, d, 600)  # build the binary first: times are for a warm cache
                ts, j = [], {}
                for _ in range(3):
                    _, wall, j = run(c, d, 600)
                    ts.append(wall)
                r = dict(model=tla[:-4], workers=w, tool=t, median=round(statistics.median(ts), 3),
                         status=j.get("status"), distinct=j.get("distinct"))
                print(r, flush=True)
                res.append(r)
    json.dump(res, open(os.path.join(WORK, "speed.json"), "w"), indent=1)


if __name__ == "__main__":
    what = sys.argv[1] if len(sys.argv) > 1 else ""
    if what == "fetch":
        fetch()
    elif what == "corpus":
        corpus(sys.argv[2:] or ["es", "tlz"])
    elif what == "speed":
        speed()
    else:
        print(__doc__)
        sys.exit(2)
