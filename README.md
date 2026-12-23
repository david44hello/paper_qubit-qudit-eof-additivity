# One Local Qubit Forces Universal Additivity and Single-Letter Classical Capacities

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v4` (2026-12-23)  
**Permanent record:** https://mathpreprints.org/ANECV.DWSAJ  
**Preprint (Zenodo, v4):** https://doi.org/10.5281/zenodo.25552633  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25243259  
**Hexagon Math:** https://hexagonmath.org/2612.02400

## Abstract

High-dimensional quantum states and channels violate additivity of entanglement of formation and output Schatten norm multiplicativity, so outside two-qubit or special channel regimes we generally know asymptotic entanglement costs and classical capacities only as infinite-copy regularizations. When we restrict one local Hilbert space to dimension at most two, these regularizations collapse to exact single-letter formulas for arbitrary partner dimensions. For states, we prove strong superadditivity of entanglement of formation, equality with entanglement cost, concave-roof norm and separable-fidelity multiplicativity, dilution strong-converse exponents, and separable infinite-dimensional extensions (with finite partner marginal entropy for entanglement cost). We establish all-order Schatten r-norm multiplicativity (1 <= r <= infinity) for arbitrary (even non-trace-preserving) completely positive maps, and unconstrained, energy-constrained, and strong-converse classical capacities plus parallel simulation cost for quantum channels. At dimension three, the Werner-Holevo channel and 3 x 3 antisymmetric state break multiplicativity for r >= 5.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_qubit-qudit-eof-additivity/tree/v2/lean (checked with lake comparator using nanoda 0.4.32). 4 of 10 checked statements are proved unconditionally (the matching results of Section 3, the two-row estimates of Lemma 5.1, Lemma A.1, and Theorem 1.8), and 6 (Theorems 1.1–1.7) are proved from Vuong's two-row compression inequality, cited formulas for the operational costs, capacities, and exponents, the coding steps of Appendix D.1, the full-rank formula of Section 6.2, the subadditivity of the parallel simulation cost in Appendix A.2, and, for Theorem 1.7, only an abstract model of the infinite-dimensional states that assumes the finite-rank cases, the convergence under truncation, and bounds of Appendix B, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Theorem 1.7 is not formalized as stated.

## Contents

- `paper/goel_qubit_additivity_v4.pdf`: the paper (v4, 33 pages).
- `paper/goel_qubit_additivity_v4.tex`: its LaTeX source.
- `paper/fig1_qubit_additivity_landscape.pdf, paper/fig2_channel_phase_diagram.pdf, paper/fig3_single_letter_exponents.pdf, paper/fig4_werner_holevo_sharpness.pdf`: the figures.
- `lean/` and `comparator/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](timestamps/v4/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 05:15:29 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981282** (`2026-12-23 07:00:14 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
