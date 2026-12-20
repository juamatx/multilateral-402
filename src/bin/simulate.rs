use multilateral_402::{ClearingGraph, MICRO_USD_PER_USD};

/// Simple deterministic xorshift64 PRNG (zero external dependencies).
struct Rng(u64);

impl Rng {
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    fn range(&mut self, max_exclusive: usize) -> usize {
        (self.next_u64() as usize) % max_exclusive
    }
}

fn fmt_usd(micro_usd: u128) -> String {
    let whole = micro_usd / (MICRO_USD_PER_USD as u128);
    let frac = (micro_usd % (MICRO_USD_PER_USD as u128)) / 100; // 4 decimal places
    format!("${whole}.{frac:04}")
}

fn main() {
    println!("=========================================================================");
    println!("  multilateral-402: Open-Web HTTP 402 Multilateral Cycle Clearing Benchmark");
    println!("=========================================================================\n");

    // -------------------------------------------------------------------------
    // Scenario 1: Open-Web Peer Commons (10,000 fetches across 40 independent sites)
    // Every site publishes original work AND uses a personal AI agent that reads other sites.
    // -------------------------------------------------------------------------
    let peer_count = 40usize;
    let peer_fetches = 10_000usize;
    let price_per_fetch: u64 = 4_000; // $0.004 USD
    let mut rng = Rng(0xC402_2026_1220_0001);

    let mut peer_graph = ClearingGraph::new(peer_count);
    for _ in 0..peer_fetches {
        let reader = rng.range(peer_count);
        let mut publisher = rng.range(peer_count - 1);
        if publisher >= reader {
            publisher += 1;
        }
        peer_graph
            .add_obligation(reader, publisher, price_per_fetch)
            .unwrap();
    }

    let peer_net_before = peer_graph.net_positions();
    let peer_report = peer_graph.clear_cycles();
    assert_eq!(peer_graph.net_positions(), peer_net_before);
    assert!(!peer_graph.has_cycle());

    let peer_eff_pct = peer_report.netting_efficiency_ratio() * 100.0;
    let reduction_x = (peer_report.gross_volume_before as f64)
        / (peer_report.gross_volume_after.max(1) as f64);
    println!("[1] Open-Web Contributors (40 sites, 10,000 reads @ $0.004)");
    println!(
        "    Gross obligation volume (100% settled)  : {}",
        fmt_usd(peer_report.gross_volume_before)
    );
    println!(
        "    Cleared internally at $0.00 fees        : {} ({:.1}%, {:.1}x fewer transfers)",
        fmt_usd(peer_report.total_discharged_volume),
        peer_eff_pct,
        reduction_x
    );
    println!(
        "    True net earnings settled in USD        : {} ({:.1}%)",
        fmt_usd(peer_report.gross_volume_after),
        100.0 - peer_eff_pct
    );
    println!(
        "    Cycles canceled (bilateral / multi-hop) : {} / {}\n",
        peer_report.bilateral_cycles_canceled, peer_report.multilateral_cycles_canceled
    );

    // -------------------------------------------------------------------------
    // Scenario 2: Mixed Open Web + Net-Extractive Mega AI Lab
    // Same 40 independent sites + 1 Mega AI Lab that scrapes 10,000 reads ($40.00)
    // and publishes $0 back to the open web.
    // -------------------------------------------------------------------------
    let lab_id = peer_count;
    let mut mixed_graph = ClearingGraph::new(peer_count + 1);
    let mut rng2 = Rng(0xC402_2026_1220_0001);

    // Add identical 10,000 peer reads
    for _ in 0..peer_fetches {
        let reader = rng2.range(peer_count);
        let mut publisher = rng2.range(peer_count - 1);
        if publisher >= reader {
            publisher += 1;
        }
        mixed_graph
            .add_obligation(reader, publisher, price_per_fetch)
            .unwrap();
    }
    // Add 10,000 one-way scrapes from Mega AI Lab
    let lab_scrapes = 10_000usize;
    for i in 0..lab_scrapes {
        let publisher = i % peer_count;
        mixed_graph
            .add_obligation(lab_id, publisher, price_per_fetch)
            .unwrap();
    }

    let mixed_net_before = mixed_graph.net_positions();
    let mixed_report = mixed_graph.clear_cycles();
    assert_eq!(mixed_graph.net_positions(), mixed_net_before);
    assert!(!mixed_graph.has_cycle());

    let lab_owed_after: u128 = (0..peer_count)
        .map(|p| mixed_graph.edge_amount(lab_id, p) as u128)
        .sum();
    let lab_gross = (lab_scrapes as u128) * (price_per_fetch as u128);

    println!("[2] Mixed Economy: 40 Independent Sites + 1 Net-Extractive AI Lab");
    println!(
        "    Total gross volume (peers + AI lab)     : {}",
        fmt_usd(mixed_report.gross_volume_before)
    );
    println!(
        "    Peer-to-peer volume cleared for $0      : {}",
        fmt_usd(mixed_report.total_discharged_volume)
    );
    println!(
        "    AI Lab scraped volume                   : {}",
        fmt_usd(lab_gross)
    );
    println!(
        "    AI Lab remaining USD bill after netting : {} (0.0% canceled)\n",
        fmt_usd(lab_owed_after)
    );

    // -------------------------------------------------------------------------
    // Scenario 3: Adversarial Sybil Wash-Trading Attack
    // 5 bot blogs wash-trade $50,000 in circles while owing honest sites $10.00.
    // -------------------------------------------------------------------------
    let honest_site = 0usize;
    let mut sybil_graph = ClearingGraph::new(6);
    let wash_amt = 10_000 * MICRO_USD_PER_USD;
    for b in 1..=5 {
        let next = if b == 5 { 1 } else { b + 1 };
        sybil_graph.add_obligation(b, next, wash_amt).unwrap();
    }
    let honest_bill = 10 * MICRO_USD_PER_USD;
    sybil_graph
        .add_obligation(1, honest_site, honest_bill)
        .unwrap();

    let _sybil_report = sybil_graph.clear_cycles();
    let honest_receivable_after = sybil_graph.edge_amount(1, honest_site) as u128;

    println!("[3] Adversarial Sybil Wash-Trading Check ($50,000 fake loop vs $10.00 honest bill)");
    println!(
        "    Honest publisher receivable before      : {}",
        fmt_usd(honest_bill as u128)
    );
    println!(
        "    Honest publisher receivable after       : {}",
        fmt_usd(honest_receivable_after)
    );
    println!(
        "    Stolen via fake bot loop                : {} (mathematically impossible)",
        fmt_usd((honest_bill as u128) - honest_receivable_after)
    );
}
