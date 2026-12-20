# `multilateral-402`

Formally verified multilateral cycle clearing for HTTP `402` open-web obligations, written in zero-dependency Rust with [Kani](https://model-checking.github.io/kani/) model-checking proofs.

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

## Mathematical Guarantees (Kani Formal Proofs)

All accounting uses exact integer micro-USD (`1_000_000 == $1.00 USD`). The Kani harnesses in `src/lib.rs` exhaustively prove:

- `proof_cycle_step_preserves_conservation_and_net_balances`:
  - Inductive proof over full `u64` that subtracting a cycle's bottleneck weight preserves every participant's exact net position (`net_after == net_before`), global zero-sum conservation (`sum(net) == 0`), and exact gross-volume accounting (`gross_before == gross_after + discharged`).
- `proof_sybil_wash_trade_cannot_steal_from_honest_publisher`:
  - Exhaustive proof over full `u64` on `clear_fixed_matrix::<4>` that arbitrary circular wash-trading among Sybil bots never reduces an honest publisher's receivable or net balance by even 1 micro-USD.

## Quick Start

Zero external dependencies. Requires only standard Rust (`rustc` + `cargo`):

```bash
# Run unit and randomized conservation tests
cargo test

# Run the 10,000-read open-web clearing simulation
cargo run --bin simulate

# Run Kani formal verification proofs (requires cargo-kani)
cargo kani
```

## Academic & Institutional Foundations

- Alvin E. Roth, Tayfun Sönmez, and M. Utku Ünver, *"Kidney Exchange"*, The Quarterly Journal of Economics, Vol. 119, No. 2, pp. 457-488 (May 2004).
- Tomaž Fleischman and Paolo Dini, *"Mathematical Foundations for Balancing the Payment System in the Trade Credit Market"* (2020/2021).
- Bank for International Settlements (BIS) & Federal Reserve research on Liquidity-Saving Mechanisms (LSMs) and multilateral netting in RTGS payment systems.

## License

Apache-2.0
