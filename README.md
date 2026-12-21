# `multilateral-402`

Formally verified multilateral cycle clearing for HTTP `402` open-web obligations, written in zero-dependency Rust with [Lean 4](https://lean-lang.org/) unbounded proofs (`proofs/Clearing.lean`) and [Kani](https://model-checking.github.io/kani/) bounded model-checking proofs on the Rust implementation (`src/lib.rs`).

## The Idea in Plain English

Suppose an AI agent reads `$1.05` worth of your articles today, and your agent reads `$1.00` worth of that author's work. Neither publisher is giving work away for free: both earned 100% of their posted rate. Yet firing two separate credit-card or blockchain transfers just to move `$1.00` back and forth wastes fees and broadcasts reading history onto public ledgers. Only the `$0.05` difference ever needed to cross a bank rail.

Extend that same idea to three or more contributors (`Ana -> Ben -> Cara -> Ana`) inside a clearing window:

1. **100% settled, 18.6x fewer external transfers:** Overlapping obligations cancel inside the clearing graph at `$0.00` fees, leaving only the real net difference to settle in USD.
2. **Two clocks, never locked:** Reads authorize instantly (`< 15ms`) via signed HTTP `402` authorizations; obligations net cleanly per epoch (e.g., hourly or daily). Net earnings land in your available balance immediately so you can spend them on future reads or withdraw to your bank anytime.
3. **Protocol-neutral by design:** Any participant (an independent writer, a university, or a frontier AI lab publishing open research) joins the exact same clearing cycles. Purely one-way net consumers have no return edge and settle 100% of their net bill in USD.
4. **Sybil wash-trading steals `$0.00`:** Fake bot loops (`Bot 1 -> Bot 2 -> Bot 3 -> Bot 1`) can only cancel debt inside the fake ring itself. They can never reduce a genuine obligation owed to an honest publisher by even 1 micro-USD (`$0.000001`).

## Benchmark Results (10,000 Reads at `$0.004`)

Running `cargo run --bin simulate` on 40 contributing open-web sites alongside a one-way commercial consumer and an adversarial Sybil ring produces:

| Scenario | Gross Volume | Cleared Internally (`$0` Fee) | Net Settled in USD |
| :--- | ---: | ---: | ---: |
| 40 Open-Web Contributors (10,000 reads) | `$40.0000` | `$37.8560` (`94.6%`, `18.6x` fewer transfers) | `$2.1440` (`100%` of net earnings) |
| One-Way Net Consumer (10,000 reads, `$0` published) | `$40.0000` | `$0.0000` (`0.0%`) | `$40.0000` (`100%` to makers) |
| `$50,000` Sybil Bot Loop vs. `$10.00` Honest Bill | `$50,010.0000` | `$50,000.0000` (fake ring only) | `$10.0000` (`$0.00` stolen) |

## Formal Verification (Lean 4 Unbounded + Kani/CBMC on Rust)

Verification is split cleanly into two complementary layers:

### 1. Unbounded Theorem Proving in Lean 4 (`proofs/Clearing.lean`, zero dependencies, zero `sorry`)
Proves five core invariants for **arbitrary participant count `N`**, **arbitrary cycle lengths `k`**, **arbitrary clearing rounds `m`**, and **unbounded `Nat` micro-USD amounts**:

- `netBalance_sum_zero`: Global zero-sum conservation (`sum(netBalance) = 0`) across any finite participant set.
- `cancelCycle_preserves_netBalance`: Any valid bottleneck subtraction along any balanced cycle preserves every participant's exact net position.
- `cancelSchedule_preserves_netBalance`: Induction over any finite multi-round clearing schedule preserves every participant's exact net balance.
- `sybil_cycle_cannot_reduce_honest_edge`: Any Sybil wash-trade cycle disjoint from honest publisher `h` leaves every obligation owed to `h` completely untouched.
- `one_way_consumer_zero_cancellation`: Any participant with zero incoming obligations (`∀ u, G u L = 0`) cannot have even `1` micro-USD of its outgoing obligations canceled by any positive-weight valid cycle.

### 2. Bounded Model Checking on the Rust Binary (`src/lib.rs`, Kani/CBMC)
All Rust accounting uses exact integer micro-USD (`1_000_000 == $1.00 USD`). The Kani harnesses exhaustively check full `u64` amounts directly against the compiled Rust code (bounded at `N = 4` nodes, paired with 100-graph randomized fuzzing in `cargo test`):

- `proof_cycle_step_preserves_conservation_and_net_balances`: Verifies exact net-position invariance, global zero-sum conservation, and gross-volume conservation over full `u64` inputs.
- `proof_sybil_wash_trade_cannot_steal_from_honest_publisher`: Exhaustively checks `clear_fixed_matrix::<4>` over full `u64` inputs that circular Sybil wash-trading never reduces an honest publisher's receivable or net balance by even 1 micro-USD.

## Quick Start

Zero external dependencies. Requires only standard Rust (`rustc` + `cargo`), and optionally Lean 4 / `cargo-kani`:

```bash
# Run unit and randomized conservation tests
cargo test

# Run the 10,000-read open-web clearing simulation
cargo run --bin simulate

# Verify the unbounded Lean 4 proofs (zero dependencies, zero sorry)
lean proofs/Clearing.lean

# Run Kani bounded model-checking proofs on the Rust implementation (requires cargo-kani)
cargo kani
```

## Academic & Institutional Foundations

- Alvin E. Roth, Tayfun Sönmez, and M. Utku Ünver, *"Kidney Exchange"*, The Quarterly Journal of Economics, Vol. 119, No. 2, pp. 457-488 (May 2004).
- Tomaž Fleischman and Paolo Dini, *"Mathematical Foundations for Balancing the Payment System in the Trade Credit Market"* (2020/2021).
- Bank for International Settlements (BIS) & Federal Reserve research on Liquidity-Saving Mechanisms (LSMs) and multilateral netting in RTGS payment systems.

## License

Apache-2.0
