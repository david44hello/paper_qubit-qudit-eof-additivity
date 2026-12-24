# One Local Qubit Forces Universal Additivity and Single-Letter Classical Capacities

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v6` (2026-12-24)  
**Permanent record:** https://mathpreprints.org/ANECV.DWSAJ  
**Preprint (Zenodo, v6):** https://doi.org/10.5281/zenodo.25610827  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25243259  
**Hexagon Math:** https://hexagonmath.org/2612.02400

## Abstract

High-dimensional quantum states and channels violate additivity of entanglement of formation and output Schatten norm multiplicativity, so outside two-qubit or special channel regimes we generally know asymptotic entanglement costs and classical capacities only as infinite-copy regularizations. When we restrict one local Hilbert space to dimension at most two, these regularizations collapse to exact single-letter formulas for arbitrary partner dimensions. For states, we prove strong superadditivity of entanglement of formation, equality with entanglement cost, concave-roof norm and separable-fidelity multiplicativity, dilution strong-converse exponents, and separable infinite-dimensional extensions (with finite partner marginal entropy for entanglement cost). We establish all-order Schatten r-norm multiplicativity (1 <= r <= infinity) for arbitrary (even non-trace-preserving) completely positive maps, and unconstrained, energy-constrained, and strong-converse classical capacities plus parallel simulation cost for quantum channels. At dimension three, the Werner-Holevo channel and 3 x 3 antisymmetric state break multiplicativity for r >= 5.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_qubit-qudit-eof-additivity/tree/main/lean (the main theorems are checked with lake comparator using nanoda 0.4.32). 1 of 13 checked statements (Theorem 1.8) is proved unconditionally, and 12 (Theorems 1.1–1.7, with Lemma 6.1 and the coding theorem of Appendix D.1) are proved from theorems of other authors passed as theorem inputs (not formalized in Lean, and not custom Lean axioms): all 12 from Vuong's two-row compression inequality (T. D. Vuong, 2026, a preprint), Theorems 1.1(3) and 1.7(2) also from the formula for the entanglement cost (Yamasaki, Kuroiwa, Hayden and Lami, 2025), Theorem 1.4 also from the superadditivity of χ*_α (Beigi, 2013), its formula as a divergence radius (Mosonyi and Ogawa, 2017) and, for the exponent, the regularized formula of Cheng and Tomamichel (2026, a preprint), and Theorem 1.6 also from the formula for the parallel simulation cost (Berta, Brandão, Christandl and Wehner, 2013). In Lean, "Kraus rank at most two" means that the environment of a Stinespring operator has dimension at most two. Not formalized, besides smaller remarks: the remark after Theorem 1.7 on countable ensembles, the remark in Section 6.2 on the rates with exponent zero, Remark A.2, and the numbers in the captions of Figures 1 and 4.

Theorem numbers as in version 6 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000042&version=1

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_qubit-qudit-eof-additivity/

## Contents

- `paper/goel_qubit_additivity_v6.pdf`: the paper (v6, 33 pages).
- `paper/goel_qubit_additivity_v6.tex`: its LaTeX source.
- `paper/fig1_qubit_additivity_landscape.pdf, paper/fig2_channel_phase_diagram.pdf, paper/fig3_single_letter_exponents.pdf, paper/fig4_werner_holevo_sharpness.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- To check the Lean files: install Lean with [`elan`](https://github.com/leanprover/elan), then `cd lean && bash scripts/check.sh`.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, and for the files of other public libraries in `lean/` their authors, see `NOTICE`. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_qubit-qudit-eof-additivity/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_qubit-qudit-eof-additivity/blob/main/timestamps/v4/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 05:15:29 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981282** (`2026-12-23 07:00:14 UTC`)
- **`v5`** — [`timestamps/v5/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_qubit-qudit-eof-additivity/blob/main/timestamps/v5/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v5/SHA256SUMS.txt`](https://github.com/david44hello/paper_qubit-qudit-eof-additivity/blob/main/timestamps/v5/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 03:12:27 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981385** (`2026-12-24 03:40:08 UTC`)
- **`v6`** — [`timestamps/v6/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_qubit-qudit-eof-additivity/blob/main/timestamps/v6/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v6/SHA256SUMS.txt`](https://github.com/david44hello/paper_qubit-qudit-eof-additivity/blob/main/timestamps/v6/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 19:20:24 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981470** (`2026-12-24 20:16:43 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
