<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-24-000042](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000042&version=1).**

All main theorems of the paper are proved, given cited theorems from the literature (listed below; zero custom Lean axioms).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 24, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_qubit-qudit-eof-additivity/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization: One Local Qubit Forces Universal Additivity and Single-Letter Classical Capacities

Given six cited results, which are named below, this folder proves Theorems 1.1 to 1.8 of the paper and the coding theorem of Appendix D.1.

- **Codes and protocols:** capacities, entanglement costs and exponents are defined by codes and by protocols of local operations and classical communication, not by regularized formulas.
- **Hypotheses from the literature:** `VuongTwoRowCompression` for Theorems 1.1 to 1.7, except for the parts that the guide names as free of hypotheses. Theorem 1.4 uses three more cited theorems, Theorem 1.6 uses one, and the entanglement cost in Theorems 1.1 (3) and 1.7 (2) uses one. Theorem 1.8 and the coding theorem for every channel need none.
- **Not formalized:** three remarks of the paper and some side steps and numbers that [WHAT_TO_READ.md](WHAT_TO_READ.md) lists.

All proofs use only Lean's three standard axioms. The one file with open proofs is `RegistryChallenge.lean`. It states the thirteen compared theorems for an independent check with `lake comparator`. Start with [WHAT_TO_READ.md](WHAT_TO_READ.md). The scope of each statement is in `CLAIM_MAP.tsv` and [AUDIT_NOTES.md](AUDIT_NOTES.md).

## How to check it

Install Lean 4 with `elan` and run, in this folder:

```bash
./scripts/check.sh
```

The script scans the sources, builds the library and `RegistrySolution`, and compares the axiom reports of the declarations in `CLAIM_MAP.tsv` with `AUDIT.md`. It does not build `RegistryChallenge`. The comparator checks that file separately.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
