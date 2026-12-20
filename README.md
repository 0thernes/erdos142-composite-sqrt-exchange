# Modular avoidance, parity at 2k−1 and exchange pairs for arithmetic progressions

Alexander Stephen Donahue · [ORCID](https://orcid.org/0009-0006-8168-9648) · Unrefereed working correction, 20 December 2026

[Working paper](paper/main.pdf) · [LaTeX](paper/main.tex) · [Claims](CLAIMS.md) · [Reproduction](REPLICATION.md) · [Limits](LIMITATIONS.md) · [History](CHANGELOG.md)

The modular construction on [1,k(k−1)] is progression-free exactly when k is prime. This is a statement about one construction. The extremal value at 2k−1 is 2k−2 for odd k ≥ 3 and 2k−3 for even k ≥ 4.

The exchange example compares 935 and 867 independent subsets. Its **9.7** factor compares one-block relative excesses. The ratio of logarithmic growth rates is about **9.40**. The corrected counter now includes zero endpoints. The list [0,1,2] has seven independent subsets, three of maximum size two.

## Verification

The [library reports](CompositeExchange/VerifyAxioms.lean) cover 19 named declarations. The [comparator solution](lean/Solution.lean) has a separate [statement guide](STATEMENT_FIDELITY.md). Use the [reproduction guide](REPLICATION.md) to check the code and the manuscript. Erdős problem #142 remains open.

## Version and attribution

The [archival release 1.0.1](https://github.com/0thernes/erdos142-composite-sqrt-exchange/tree/9dfdda5490ed0730e9a545b1b144ced474ed72ad) corrected licensing. The Lake package retains version 1.0.0. The citation identifies the archived edition. For these unreleased corrections also record the exact working commit. The PDF and submission package in [dist](dist/) and the historical verification receipt belong to earlier sources.

[Apache 2.0 code license](LICENSE) · [CC BY 4.0 documentation license](LICENSE-DOCS)
