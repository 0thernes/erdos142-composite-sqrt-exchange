# Changelog

### Verification update · 20 December 2026

Check the quantified challenge types and reject unexpected dependencies in continuous integration. Keep the last archived release identifiable.

## Working correction · 20 December 2026

- Corrected the zero-endpoint case in the Lean counting code and added two checked regressions.
- Distinguished relative excess from log-rate ratios and placed the product proof in the paper.
- Added a core CI replay and required checked SAT and DRAT results in the full mode.

## [1.0.1] - 2026-12-15

The release aligned the license text with the standard Apache 2.0 license.
The proofs, computational checks and manuscript are unchanged from version 1.0.0.
The Lake package retains its original version, 1.0.0.

Cite [the archived software](https://doi.org/10.5281/zenodo.25241429) at commit
[`9dfdda5490ed`](https://github.com/0thernes/erdos142-composite-sqrt-exchange/tree/9dfdda5490ed0730e9a545b1b144ced474ed72ad).
The archive retains the 1.0.0 labels in `CITATION.cff` and `VERSION`.
The main branch corrects both labels to match the tag and deposit.

## [1.0.0] - 2026-12-15
### Added
- Complete zero-Mathlib Lean 4.35.0 formalization (`CompositeExchange`) resolving Anomalies #04 and #24 (High-Strangeness Frontier of Erdős Problem #142).
- Multi-kernel verification (`lean`, `leanchecker --fresh`, `leanexport` + `nanoda_bin` Rust kernel) and live negative tamper test.
- Independent non-Lean verification oracle (`python3 scripts/verify_composite_exchange_oracle.py`).
- Publication-grade AMS-LaTeX preprint (`paper/main.tex`), frozen PDF (`dist/Donahue_2026_composite_sqrt_exchange.pdf`), and clean arXiv tarball (`dist/arxiv_submission.tar.gz`).
- Palomar v0.4 bundle (`lean/Challenge.lean`, `lean/Solution.lean`, `formalization.yaml`, `comparator.json`, `STATEMENT_FIDELITY.md`) and Build Standard v1.2.0 metadata.
