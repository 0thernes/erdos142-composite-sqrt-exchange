# Comparator scope

[The solution](lean/Solution.lean) uses the CompositeExchangeSolution namespace for the four targets declared under CompositeExchangeChallenge. These cover the modular criterion, even parity result, two numerical evaluations at size twelve and the slice criterion. The targets omit the SAT table and the combinatorial product equalities. The working library separately includes two checks on zero endpoints and the relative-excess comparison.

The [challenge](lean/Challenge.lean) contains intentional proof placeholders. The [library evidence](CLAIMS.md) and the [working paper](paper/main.pdf) describe the wider scope of the study.
