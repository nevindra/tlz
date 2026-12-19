# tlz guide --patterns — Business Process & Distributed System Blueprints

Copy-ready `.tlz` v0.1 idioms that stay on `tlz`'s packed fast path (`--strict-pack`).

## 1. Ledger / Escrow Conservation (`LAWS.tlz` + `model.tlz`)
Use `Table[K, V]` for sparse entities, `sum(...)` over `.values` for conservation laws, and `always_step` for monotonic state transitions:
```ruby
laws EscrowLaws:
  symmetric Buyer
  symmetric Seller
  const MaxId   = 2
  const InitBal = 10

  type OrderId = 1..MaxId
  type Status  = :held | :released | :refunded
  type Order   = { buyer: Buyer, seller: Seller, amount: 0..InitBal, status: Status }

  observable:
    wallet : Map[Buyer, 0..InitBal]
    payout : Map[Seller, 0..(InitBal * 2)]
    escrow : 0..(InitBal * 2)
    orders : Table[OrderId, Order]

  min_check: Buyer.len >= 2

  law money_conservation:
    sum(wallet.values) + sum(payout.values) + escrow == Buyer.len * InitBal

  law no_resurrection:
    always_step: all id in orders.keys:
      orders[id].status in {:released, :refunded} implies
        id in orders'.keys and orders'[id].status == orders[id].status

  witness can_release:
    any o in orders.values: o.status == :released
```
Keep `LAWS.tlz` human-reviewed and lock it with `tlz lock LAWS.tlz`. Any sibling `model.tlz` in the same directory MUST declare `follows EscrowLaws` (exit `14` otherwise), and CI enforces the full gate with `tlz check --verdict --summary-md - model.tlz`.

## 2. Multi-Actor RBAC & Separation of Duties
Model roles, thresholds, and non-self-approval directly as `law`s (with `require ... else :err_code` for Gate 2 MBT error checking):
```ruby
spec Approval:
  symmetric User
  const MaxReq = 2
  type ReqId  = 1..MaxReq
  type Status = :pending | :approved | :rejected
  type Req    = { author: User, status: Status }

  state:
    reqs      : Table[ReqId, Req]      = {=>}
    approvers : Map[ReqId, Set[User]]  = { id => {} for id in ReqId }

  fair weak all id in ReqId, u in User: approve(id, u)

  on submit(id in ReqId, u in User):
    require id not in reqs else :duplicate_request
    reqs[id] = { author: u, status: :pending }

  on approve(id in ReqId, u in User):
    require id in reqs else :not_found
    with reqs[id] as r:
      require r.status == :pending else :already_decided
      require u != r.author else :self_approval
      r.status = :approved
      approvers[id] << u

  witness reached_approved:
    any r in reqs.values: r.status == :approved

  law separation_of_duties:
    all id in reqs.keys:
      reqs[id].status == :approved implies
        reqs[id].author not in approvers[id] and approvers[id] != {}

  check small: User = {:u1, :u2}
```

## 3. Idempotent Webhook & Transactional Outbox (`fault` + `eventually`)
Model at-least-once delivery, duplicate webhooks, and retries with `fault` so `tlz test --cmd` actively injects duplicates against your real API:
```ruby
spec Outbox:
  const MaxEv = 2
  type EvId   = 1..MaxEv

  state:
    outbox    : Set[EvId]        = {}
    processed : Set[EvId]        = {}
    applied   : Map[EvId, 0..2]  = { e => 0 for e in EvId }

  fair weak all e in EvId: deliver(e)

  on enqueue(e in EvId):
    when e not in outbox and e not in processed
    outbox << e

  on deliver(e in EvId):
    when e in outbox
    if e not in processed:
      processed << e
      applied[e] += 1
      outbox.delete(e)
    else:
      outbox.delete(e)

  fault duplicate_webhook(e in EvId):
    when e in processed
    outbox << e

  witness can_process: processed != {}
  law applied_at_most_once: all e in EvId: applied[e] <= 1
  law eventually_delivered: all e in EvId: e in outbox ~> e in processed

  check small: MaxEv = 2
```

## 4. Saga & Compensating Rollback
Use explicit lifecycle phases so partial failures must either finish or fully compensate:
```ruby
spec BookingSaga:
  type StepState = :idle | :reserved | :confirmed | :compensated
  state:
    flight : StepState = :idle
    hotel  : StepState = :idle
    failed : Bool      = false

  on reserve_flight:
    when flight == :idle and not failed
    flight = :reserved

  on reserve_hotel:
    when flight == :reserved and hotel == :idle and not failed
    hotel = :reserved

  fault hotel_unavailable:
    when flight == :reserved and hotel == :idle and not failed
    failed = true

  on confirm_all:
    when flight == :reserved and hotel == :reserved and not failed
    flight = :confirmed
    hotel = :confirmed

  on compensate_flight:
    when failed and flight == :reserved
    flight = :compensated

  witness can_confirm: flight == :confirmed and hotel == :confirmed
  witness can_compensate: flight == :compensated and hotel == :idle
  law no_orphan_confirm: (hotel == :confirmed) == (flight == :confirmed)
  law no_confirm_after_fail: failed implies flight != :confirmed and hotel != :confirmed
```

## 5. Split-Action Concurrency for Active MBT (`start_*` / `finish_*`)
To test race conditions (double-spend, concurrent checkout) in real Go/TS/Rust/Python code with `tlz test --cmd`, split long operations into `start_*` (acquire/submit) and `finish_*` (commit/observe) so interleavings are explored explicitly:
- `on start_withdraw(req in ReqId, amt in 1..MaxAmt):` records an in-flight request in `inflight : Table[ReqId, ...]`.
- `on finish_withdraw(req in ReqId):` commits or rejects based on current balance, removing `req` from `inflight`.
- In your MBT harness (generated via `tlz build --lang ts|py` + `tlz test --init-harness ts|py`), `start_withdraw` spawns a goroutine / Promise / task paused at a barrier, and `finish_withdraw` releases it and returns the real DB/service observable state.

## Verification Checklist
1. `tlz check --static model.tlz` — instant static lint (symmetry, literal-leak, tautologies).
2. `tlz check -json=agent --mutate model.tlz` — 1-turn batched verdict + surviving mutants.
3. `tlz check --propose-law "law ..." model.tlz` — verified read-only `git diff LAWS.tlz` if a law is missing.
4. `tlz lock LAWS.tlz` — human locks contract into `.tlz.lock`.
5. `tlz check --verdict --summary-md - model.tlz` — strict CI gate + single-pass PR summary.
6. `tlz build --lang ts|py model.tlz && tlz test --cmd "./harness" --shrink --probe-disabled 2 --export-repro pytest --require-lock model.tlz` — verify real service code.
