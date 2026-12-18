# tlz guide --mbt — Conformance & Active MBT Protocol

## Streaming Passive Conformance (Available Now)
Pipe JSON Lines observations from a real service into `tlz conform`:
```sh
./my-app | tlz conform -json -trace - Spec.tlz
```
Each line is an observation (`action` omitted on the initial state):
```json
{"state":{"balance":{"alice":50,"bob":50},"committed":[]}}
{"action":"request","state":{"balance":{"alice":40,"bob":50},"committed":[]}}
{"action":"settle","state":{"balance":{"alice":40,"bob":60},"committed":[1]}}
```
Options: `-hidden N` (unlogged steps), `-stutter`, `-behavior`, `-limit N`, `-noconstraints`.
Exit codes: `0` conforms · `12` invariant violated · `20` non-conforming · `21` malformed · `22` limit · `23` eval error.

## Active MBT Adapter Protocol (`tlz mbt`, RFC-0001 Phase 2 / v0.8.0)
A ~40-line test harness reads NDJSON commands on `stdin` and writes observable state on `stdout`:
```json
// tlz mbt -> app
{"op":"reset","seed":482910}
// app -> tlz mbt
{"ok":true,"state":{"wallet":{"b1":30,"b2":30},"orders":{}}}

// tlz mbt -> app
{"op":"action","name":"checkout","args":{"id":1,"b":"b1","qty":1}}
// app -> tlz mbt
{"ok":true,"state":{"wallet":{"b1":20,"b2":30},"orders":{"1":{"status":"reserved"}}}}
```
Keep the harness file under `CODEOWNERS` / human review alongside `.tlz.lock`.
