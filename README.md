# Composite sqrt(N) Threshold Fracture & 9.7x Exchange Amplification

**Author:** Alexander Stephen Donahue (`0_0@0thernes.art`) — Independent Researcher, Spokane, Washington, USA  
**ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · **Repository:** [https://github.com/0thernes/erdos142-composite-sqrt-exchange](https://github.com/0thernes/erdos142-composite-sqrt-exchange)  
**Status:** Preprint (not peer reviewed). Erdős Problem #142 remains **OPEN**.  
**Toolchain:** Standalone, zero-Mathlib **Lean 4.35.0** (`leanprover/lean4:v4.35.0`).  
**Scope:** Anomalies #04 and #24 (High-Strangeness Frontier of Erdős Problem #142).

---

## 5-Second Axiom & Verification Audit

Run:
```bash
lake build && lake env lean -DwarningAsError=true CompositeExchange/VerifyAxioms.lean && lake env lean -DwarningAsError=true lean/Solution.lean && lake env leanchecker --fresh CompositeExchange
```

Verbatim `#print axioms` output (`CompositeExchange/VerifyAxioms.lean`):
```text
'CompositeExchange.modAvoidSet_card' depends on axioms: [propext, Quot.sound]
'CompositeExchange.prime_modAvoidSet_kAPFree' depends on axioms: [propext, Quot.sound]
'CompositeExchange.composite_modAvoidSet_has_kAP' depends on axioms: [propext, Quot.sound]
'CompositeExchange.prime_iff_modAvoidSet_kAPFree' depends on axioms: [propext, Quot.sound]
'CompositeExchange.odd_2k_sub_1_lower' depends on axioms: [propext, Quot.sound]
'CompositeExchange.odd_2k_sub_1_upper_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'CompositeExchange.even_2k_sub_1_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'CompositeExchange.composite_k4_N15_beats_plateau' depends on axioms: [propext, Quot.sound]
'CompositeExchange.composite_witnesses_k6_k8' depends on axioms: [propext, Quot.sound]
'CompositeExchange.composite_witnesses_k9_k10' depends on axioms: [propext, Quot.sound]
'CompositeExchange.stats_baseline_n8' does not depend on any axioms
'CompositeExchange.stats_record_swap_n9' does not depend on any axioms
'CompositeExchange.stats_record_n12' does not depend on any axioms
'CompositeExchange.record_beats_baseline' does not depend on any axioms
'CompositeExchange.stride29_no_cross_block_3AP' depends on axioms: [propext, Quot.sound]
'CompositeExchange.stride29_3APFree_iff_slices' depends on axioms: [propext, Quot.sound]
'CompositeExchange.exponential_amplification_all_d' depends on axioms: [propext, Quot.sound]
```

See `VERIFICATION_RECEIPT.txt` for verbatim multi-kernel (`lean`, `leanchecker --fresh`, `nanoda_bin` Rust kernel, and live negative tamper test) logs.

---

## Package Contents

- **Lean 4.35.0 Library:** `CompositeExchange.lean` and `CompositeExchange/*.lean` (zero `sorry`, zero `native_decide`, zero custom axioms)
- **Palomar v0.4 Targets:** `lean/Challenge.lean`, `lean/Solution.lean`, `formalization.yaml`, `comparator.json`, `STATEMENT_FIDELITY.md`
- **White Paper:** `paper/main.tex` · Frozen PDF: `dist/Donahue_2026_composite_sqrt_exchange.pdf` · arXiv Tarball: `dist/arxiv_submission.tar.gz`
- **Build Standard v1.2.0 Metadata:** `CLAIMS.md`, `LIMITATIONS.md`, `REPLICATION.md`, `CITATION.cff`, `LICENSE` (Apache-2.0), `LICENSE-DOCS` (CC-BY-4.0), `VERSION`, `CHANGELOG.md`, `CHECKSUMS.sha256`

## Licensing
- Lean 4 code and scripts: **Apache-2.0** (`LICENSE`), Copyright 2026 Alexander Stephen Donahue.
- Papers and documentation: **CC-BY-4.0** (`LICENSE-DOCS`), Copyright 2026 Alexander Stephen Donahue.
