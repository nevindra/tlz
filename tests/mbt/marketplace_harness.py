#!/usr/bin/env python3
"""
Real-service Marketplace harness for `tlz mbt` (supports both NDJSON stdio and HTTP POST).
Implements the business service specified by tests/tlz/market/LAWS.tlz + model.tlz.

Optional planted bugs (via --bug NAME) demonstrate `tlz mbt` live dual-check:
  - over_refund : refund forgets to debit escrow / lets refund exceed paid -> breaks LAWS (exit 12)
  - wrong_fee   : fulfill charges 20% fee instead of 10% (money_conservation still holds!) -> non-conforming (exit 20)
  - flaky       : triggers bug only on the very first run, never on replay -> detected as flaky=true
"""
import argparse
import http.server
import json
import sys


class MarketplaceService:
    def __init__(self, bug=None):
        self.bug = bug
        self.flaky_fired = False
        self.reset(0)

    def reset(self, seed):
        self.seed = seed
        self.unit_price = 10
        self.fee_pct = 10
        self.wallet = {"b1": 20, "b2": 20}
        self.merchant = {"m1": 0, "m2": 0}
        self.platform = 0
        self.escrow = 0
        self.stock = {"item_a": 2}
        self.orders = {}
        self.order_ttl = {}
        self.voucher_used = {"b1": 0, "b2": 0}

    def observable_state(self):
        return {
            "wallet": dict(self.wallet),
            "merchant": dict(self.merchant),
            "platform": self.platform,
            "escrow": self.escrow,
            "stock": dict(self.stock),
            "orders": {str(k): dict(v) for k, v in self.orders.items()},
        }

    def handle(self, req):
        op = req.get("op")
        if op == "reset":
            self.reset(req.get("seed", 0))
            return {"ok": True, "state": self.observable_state()}
        if op != "action":
            return {"ok": False, "error": f"unknown op: {op}"}

        name = req.get("name")
        args = req.get("args") or {}

        if name == "checkout":
            oid = str(args["id"])
            b = args["b"]
            m = args["m"]
            s = args["s"]
            qty = int(args["qty"])
            use_v = bool(args["use_voucher"])
            if oid in self.orders:
                return {"ok": False, "rejected": True}
            if self.stock[s] < qty:
                return {"ok": False, "rejected": True}
            if use_v and self.voucher_used[b] != 0:
                return {"ok": False, "rejected": True}
            gross = qty * self.unit_price
            discount = min(5, gross) if use_v else 0
            payable = gross - discount
            if self.wallet[b] < payable:
                return {"ok": False, "rejected": True}
            self.stock[s] -= qty
            self.wallet[b] -= payable
            self.escrow += payable
            if use_v:
                self.voucher_used[b] = 1
            self.order_ttl[oid] = 1
            self.orders[oid] = {
                "buyer": b,
                "merchant": m,
                "sku": s,
                "qty": qty,
                "paid": payable,
                "refunded": 0,
                "status": "reserved",
            }
            return {"ok": True, "state": self.observable_state()}

        if name == "expire_order":
            oid = str(args["id"])
            if oid not in self.orders or self.orders[oid]["status"] != "reserved":
                return {"ok": False, "rejected": True}
            if self.order_ttl.get(oid, 0) > 0:
                self.order_ttl[oid] -= 1
            else:
                o = self.orders[oid]
                self.stock[o["sku"]] += o["qty"]
                self.escrow -= o["paid"]
                self.wallet[o["buyer"]] += o["paid"]
                o["status"] = "expired"
                o["paid"] = 0
            return {"ok": True, "state": self.observable_state()}

        if name == "payment_webhook":
            oid = str(args["id"])
            if oid not in self.orders:
                return {"ok": False, "rejected": True}
            st = self.orders[oid]["status"]
            if st == "reserved":
                self.orders[oid]["status"] = "paid"
                return {"ok": True, "state": self.observable_state()}
            if st == "expired":
                return {"ok": True, "state": self.observable_state()}
            return {"ok": False, "rejected": True}

        if name == "fulfill":
            oid = str(args["id"])
            actor = args["actor"]
            if oid not in self.orders:
                return {"ok": False, "rejected": True}
            o = self.orders[oid]
            if actor != o["merchant"] or o["status"] != "paid":
                return {"ok": False, "rejected": True}
            remaining = o["paid"] - o["refunded"]
            if self.bug == "wrong_fee" and remaining >= 10:
                fee = (remaining * 20) // 100  # Bug: 20% fee instead of 10%!
            else:
                fee = (remaining * self.fee_pct) // 100
            net = remaining - fee
            self.escrow -= remaining
            self.platform += fee
            self.merchant[actor] += net
            o["status"] = "fulfilled"
            return {"ok": True, "state": self.observable_state()}

        if name == "partial_refund":
            oid = str(args["id"])
            actor = args["actor"]
            amt = int(args["amt"])
            if oid not in self.orders:
                return {"ok": False, "rejected": True}
            o = self.orders[oid]
            if actor != o["merchant"] or o["status"] != "paid":
                return {"ok": False, "rejected": True}
            if o["refunded"] + amt > o["paid"]:
                return {"ok": False, "rejected": True}
            if self.bug == "over_refund":
                # Planted bug: credits buyer twice without updating escrow properly -> breaks money_conservation
                self.escrow -= amt
                self.wallet[o["buyer"]] += amt + 5
                o["refunded"] += amt
                return {"ok": True, "state": self.observable_state()}
            if self.bug == "flaky" and not self.flaky_fired:
                self.flaky_fired = True
                self.wallet[o["buyer"]] += 5
                return {"ok": True, "state": self.observable_state()}
            self.escrow -= amt
            self.wallet[o["buyer"]] += amt
            o["refunded"] += amt
            if o["refunded"] == o["paid"]:
                self.stock[o["sku"]] += o["qty"]
                o["status"] = "refunded"
            return {"ok": True, "state": self.observable_state()}

        if name == "duplicate_webhook":
            oid = str(args["id"])
            if oid not in self.orders or self.orders[oid]["status"] not in ("paid", "fulfilled", "expired"):
                return {"ok": False, "rejected": True}
            return {"ok": True, "state": self.observable_state()}

        return {"ok": False, "error": f"unknown action: {name}"}


def run_stdio(svc):
    for raw in sys.stdin:
        line = raw.strip()
        if not line:
            continue
        req = json.loads(line)
        resp = svc.handle(req)
        sys.stdout.write(json.dumps(resp) + "\n")
        sys.stdout.flush()


def run_http(svc, port):
    class Handler(http.server.BaseHTTPRequestHandler):
        def do_POST(self):
            length = int(self.headers.get("Content-Length", "0"))
            body = self.rfile.read(length)
            req = json.loads(body.decode("utf-8"))
            resp = svc.handle(req)
            out = json.dumps(resp).encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(out)))
            self.end_headers()
            self.wfile.write(out)

        def log_message(self, format, *args):
            pass

    srv = http.server.HTTPServer(("127.0.0.1", port), Handler)
    srv.serve_forever()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--bug", default=None)
    ap.add_argument("--http", type=int, default=0)
    args = ap.parse_args()
    svc = MarketplaceService(bug=args.bug)
    if args.http > 0:
        run_http(svc, args.http)
    else:
        run_stdio(svc)


if __name__ == "__main__":
    main()
