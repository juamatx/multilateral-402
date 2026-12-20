# `multilateral-402`

Formally verified multilateral cycle clearing for HTTP `402` open-web obligations, written in zero-dependency Rust with [Kani](https://model-checking.github.io/kani/) model-checking proofs.

## Why This Exists

Today's HTTP `402` / `x402` payment prototypes treat every machine read as an isolated bilateral cash transfer (`Reader -> Middleman -> Publisher`). That works for large commercial scrapers, but it creates unnecessary fee and wallet friction for ordinary writers, engineers, researchers, and universities who both publish to and read from the open web.

`multilateral-402` applies directed-graph cycle cancellation (inspired by Roth, Sönmez, and Ünver's kidney exchange clearinghouses and Fleischman & Dini's multilateral trade-credit netting) to HTTP `402` obligations:

1. **100% settled, 94.6% fewer external transfers:** When contributors read each other across overlapping loops (`Ana -> Ben -> Cara -> Ana`), the overlapping obligations cancel inside the graph at `$0.00` fees, leaving only the real net difference to settle in USD.
2. **Protocol-neutral by design:** Any participant (independent writer, university, or frontier AI lab) that publishes openly joins the exact same clearing loops; purely net-extractive consumers settle 100% of their residual net balance in USD.
3. **Sybil wash-trading steals `$0.00`:** Fake bot loops (`Bot 1 -> Bot 2 -> Bot 3 -> Bot 1`) can only cancel debt inside the fake ring itself. They can never reduce a real obligation owed to an honest publisher by even 1 micro-USD.

## Mathematical Guarantees (Kani Formal Proofs)

All accounting uses exact integer micro-USD (`1_000_000 == $1.00 USD`). The Kani harnesses in `src/lib.rs` exhaustively prove:

- `proof_arbitrary_3_node_graph_invariants`:
  - Per-node net position invariance (`net_after == net_before` for every participant)
  - Global zero-sum conservation (`sum(net) == 0`)
  - Exact gross-volume accounting (`before == after + discharged`)
  - Strict residual acyclicity (`!has_cycle()`)
- `proof_sybil_wash_trade_cannot_steal_from_honest_publisher`:
  - Arbitrary wash-trade amounts inside a Sybil ring never reduce an honest publisher's receivable by even 1 micro-USD.

## Quick Start

```bash
# Run unit tests
cargo test

# Run the 10,000-fetch open-web clearing simulation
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
