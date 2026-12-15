# Claims Ledger — `CompositeExchange`

- **Author:** Alexander Stephen Donahue (`ORCID: 0009-0006-8168-9648`), Independent Researcher, Spokane, Washington, USA
- **Status:** Preprint (not peer reviewed). Erdős Problem #142 remains **OPEN**.
- **Scope:** Anomalies #04 and #24 (High-Strangeness Frontier of Erdős Problem #142)

| ID | Claim | Verification Source | Status |
|---|---|---|---|
| C1 | Exact Primality Dichotomy for all k >= 2: S_k = {x in [1, k(k-1)] : k not| x} of size (k-1)^2 is k-AP-free iff k is prime | Lean 4.35.0 kernel (`CompositeExchange.modAvoidSet_card`, `prime_iff_modAvoidSet_kAPFree`) | Kernel-proved (zero Classical.choice) |
| C2 | Universal N = 2k - 1 Parity Fracture: r_k(2k-1) = 2k-2 (unique maximizer) for all odd k >= 3, vs r_k(2k-1) = 2k-3 for all even k >= 4 | Lean 4.35.0 kernel (`odd_2k_sub_1_lower`, `odd_2k_sub_1_upper_unique`, `even_2k_sub_1_exact`) | Kernel-proved |
| C3 | Bidirectional composite fracture witnesses: upward r_4(15) >= 10 > 9 and composite witnesses for k = 6, 8, 9, 10 | Lean 4.35.0 kernel (`composite_k4_N15_beats_plateau`, `composite_witnesses_k6_k8`, `composite_witnesses_k9_k10`) | Kernel-proved (zero Classical.choice) |
| C4 | Exact anti-monotone 3-AP exchange pairs: n=8 baseline (125 vs 124), n=9 swap (227 vs 213, 8.1x), and n=12 record (e=23>22, I_3=935>867 [+7.84%, 9.7x], 9 vs 2 maximizers) | Lean 4.35.0 kernel (`stats_baseline_n8`, `stats_record_swap_n9`, `stats_record_n12`, `record_beats_baseline`) | Kernel-proved (zero axioms []) |
| C5 | Universal stride-29 zero-cross-block separation and exponential amplification 935^d > 867^d, 9^d > 2^d for all d >= 1 | Lean 4.35.0 kernel (`stride29_no_cross_block_3AP`, `stride29_3APFree_iff_slices`, `exponential_amplification_all_d`) | Kernel-proved (zero Classical.choice) |
| C6 | All 14 exact values r_k(k^2 - k + {2,3}) for k = 4..10 externally certified via CaDiCaL UNSAT + drat-trim s VERIFIED | Independent Python + CaDiCaL + drat-trim oracle (`scripts/verify_composite_exchange_oracle.py`) | Computationally certified (14/14 s VERIFIED) |
