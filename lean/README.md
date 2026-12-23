# Lean 4 formalization: One Local Qubit Forces Universal Additivity and Single-Letter Classical Capacities

This folder proves Theorems 1.1 to 1.6 and 1.8 of the paper in finite dimension, with Propositions 3.4 and 4.1.

- **Hypotheses from the literature:** `VuongTwoRowCompression` for all results on qubits, and for Theorem 1.4 also `BeigiSuperadditivity` and `MosonyiOgawaRadius`. Proposition 3.4 and Theorem 1.8 need none.
- **Regularized formulas:** capacity, cost and exponents are defined by limits over many copies, not by codes and protocols.
- **Not formalized:** Theorem 1.7 and Appendix D.1 of the paper, the cited theorems on the optimal rates and exponents of codes and protocols, and some remarks that [WHAT_TO_READ.md](WHAT_TO_READ.md) lists.

All proofs use only Lean's three standard axioms. The one file with open proofs is `RegistryChallenge.lean`. It states the twelve compared theorems for an independent check with `lake comparator`. Start with [WHAT_TO_READ.md](WHAT_TO_READ.md). The scope of each statement is in `CLAIM_MAP.tsv` and [AUDIT_NOTES.md](AUDIT_NOTES.md).

## How to check it

Install Lean 4 with `elan` and run, in this folder:

```bash
./scripts/check.sh
```

The script scans the sources, builds the library and `RegistrySolution`, and compares the axiom reports of the declarations in `CLAIM_MAP.tsv` with `AUDIT.md`. It does not build `RegistryChallenge`. The comparator checks that file separately.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
