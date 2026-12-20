# One Local Qubit Forces Universal Additivity and Single-Letter Classical Capacities

Preprint manuscript (`v3`) and companion Lean 4 (`v4.35.0`) + Mathlib (`v4.35.0`) formalization for:

> **Dave Goel** (ORCID [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943)), *One Local Qubit Forces Universal Additivity and Single-Letter Classical Capacities* (First version: December 14, 2026; This version: December 20, 2026).  
> **Preprint:** [Zenodo (`v3`): 10.5281/zenodo.25465668](https://doi.org/10.5281/zenodo.25465668) · [Zenodo (`v2`): 10.5281/zenodo.25385478](https://doi.org/10.5281/zenodo.25385478) · [Zenodo (latest version): 10.5281/zenodo.25243259](https://doi.org/10.5281/zenodo.25243259) · [Hexagon: 2612.02400](https://hexagonmath.org/2612.02400)  
> **Lean 4 formalization (`v2`, unchanged):** https://github.com/david44hello/paper_qubit-qudit-eof-additivity/tree/v2/lean  
> **Cryptographic Timestamps:** https://github.com/david44hello/paper_qubit-qudit-eof-additivity/tree/main/timestamps

---

## Preprint (`paper/`)

- [`paper/goel_qubit_additivity_v3_a88a4da8.pdf`](paper/goel_qubit_additivity_v3_a88a4da8.pdf) — Preprint PDF (`v3`, `33` pages).
- [`paper/goel_qubit_additivity_v3.tex`](paper/goel_qubit_additivity_v3.tex) — Public LaTeX source (compiles directly with the four figure PDFs in `paper/`).
- [`paper/fig1_qubit_additivity_landscape.pdf`](paper/fig1_qubit_additivity_landscape.pdf), [`paper/fig2_channel_phase_diagram.pdf`](paper/fig2_channel_phase_diagram.pdf), [`paper/fig3_single_letter_exponents.pdf`](paper/fig3_single_letter_exponents.pdf), [`paper/fig4_werner_holevo_sharpness.pdf`](paper/fig4_werner_holevo_sharpness.pdf) — Figures 1–4.

---

## Lean 4 Formalization (`lean/` & `comparator/`)

The library (`QubitAdditivity`, package `qubit_qudit_eof_additivity`) verifies **10 checked top-level declarations** covering Theorems 1.1–1.8, Lemmas 3.1–3.3, Proposition 3.4, Proposition 4.1, Lemma 5.1, Lemma 6.1 (the channel identity `outputEntropyRoof`), Lemma A.1, and Remark A.2 with:

- **Zero `sorry`** in the entire proof library `QubitAdditivity` (the only 10 `sorry` placeholders in the repository are the intentional challenge declarations in `comparator/Challenge.lean`);
- **Zero custom axioms** — every top-level theorem depends solely on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`);
- **Explicit hypothesis accounting** across the 10 checked declarations:
  - **Unconditional:** Targets 1–4 (`sec3_fuchs_caves_and_polar_matching`, `sec4_sec5_two_row_monotonicity_and_derivative`, `sec7_concave_roof_duality_and_fidelity`, `thm8_werner_holevo_sharpness`) plus the Remark A.2 qutrit-to-qutrit witness inside Target 9.
  - **From `VuongTwoRowCompression` alone (Vuong 2026, Theorem 1.1, upper branch $`p = 2r \ge 2`$):** concrete finite-dimensional matrix proofs of Proposition 4.1 and Theorem 1.1(1)–(2), Theorem 1.2(1)–(2), Lemma 6.1 (the channel identity `outputEntropyRoof V ρ = entanglementOfFormation (V * ρ * Vᴴ)`, without a separate equality for the complementary channel), Theorem 1.3(1) and unconstrained / budget-splitting Holevo additivity, and Theorem 1.5(1)–(2).
  - **Combined with cited operational interfaces (five typed `structure` records, not Lean axioms):** Theorem 1.1(3) (`EntanglementCostRegularization`), operational capacities in Theorem 1.3(2)–(3) (`HolevoCodingInterface`), **both** one-shot sandwiched Rényi additivity and the strong-converse exponent in Theorem 1.4 (`VuongTwoRowCompression` + `SandwichedRenyiInterface`), Theorem 1.5(3) (`DilutionExponentInterface`), and Theorem 1.6 (`ParallelSimCostInterface`).
  - **Abstract infinite-dimensional deduction (one typed `structure` record):** Theorem 1.7 (`thm7_separable_hilbert_extension`) is an abstract deduction from `SeparableHilbertSystem` (paired with an unconditional `Nonempty SeparableHilbertSystem` consistency witness); full trace-norm continuity on concrete infinite-dimensional state spaces is outside the formalization.

> **Historical numbering note (`v2` vs. preserved Lean archive):** The Lean files under `lean/` and `comparator/` are preserved byte-for-byte from `v1.10` as verified against an earlier section layout. In `v2` and `v3`, **Appendix A** (Lemma A.1, Remark A.2), **Appendix B**, and **Appendix C** correspond respectively to `sec7_*` / Lemma 7.1 / Remark 7.2, Section 8, and Section 9 in the preserved Lean identifiers and documentation under `lean/`.

---

## How to Verify

From the repository root, run:

```bash
sha256sum -c SHA256SUMS && sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS && (cd lean && lake build QubitAdditivity && lake env lean PrintAxioms.lean && lake env leanchecker --verbose QubitAdditivity)
```

**Expected output:**
1. All checksums in `SHA256SUMS` and all `6/6` lines in `lean/FROZEN_STATEMENTS_SHA256SUMS` print `OK`.
2. `lake build QubitAdditivity` prints `Build completed successfully` with `0` errors and `0` warnings.
3. `lake env lean PrintAxioms.lean` prints only `[propext, Classical.choice, Quot.sound]` for all 10 declarations.
4. `lake env leanchecker --verbose QubitAdditivity` replays all `12/12` modules (`QubitAdditivity.Core`, the 10 proof modules, and `QubitAdditivity`) and exits `0`.

For a guided walkthrough of the definitions, theorems, and typed interface boundaries, see the documentation inside [`lean/`](lean/). To run the staged Lake Comparator check against `comparator/Challenge.lean` (including external `nanoda 0.4.32`), follow [comparator/README.md](comparator/README.md).

---

## Repository Layout

| Path | Role |
|---|---|
| `paper/` | Preprint PDF (`v3`), LaTeX source, and Figures 1–4 |
| `lean/` | Lean 4.35.0 + Mathlib `v4.35.0` package (`QubitAdditivity`) |
| `lean/QubitAdditivity/Core.lean` | Concrete matrix definitions and typed interfaces |
| `lean/QubitAdditivity/*.lean` | 10 zero-`sorry` proof modules (one per top-level target) |
| `lean/QubitAdditivity.lean` | Root umbrella module importing `Core` and all 10 proof modules |
| `lean/PrintAxioms.lean` | Standalone `#print axioms` audit script for all 10 top-level theorems |
| `lean/CLAIM_MAP.tsv` | 1-to-1 map from manuscript statements to Lean declarations |
| `lean/FROZEN_STATEMENTS_SHA256SUMS` | SHA-256 manifest of the 6 checked specification files |
| `lean/README.md`, `lean/AUDIT.md`, `lean/AUDIT_NOTES.md` | Build commands, scope notes, and verification record |
| `comparator/` | Lake Comparator challenge (`Challenge.lean`, `comparator.json`, `lakefile.toml`, `README.md`) |
| `SHA256SUMS` | Root SHA-256 manifest for preprint files, metadata, and `lean/FROZEN_STATEMENTS_SHA256SUMS` |
| `CITATION.cff` | Citation metadata (`v3`) |
| `timestamps/` | RFC 3161 and OpenTimestamps cryptographic proof receipts |
| `LICENSE` | Dual-scope license (`All rights reserved` for `paper/`; Apache License 2.0 for `lean/` and `comparator/`, full text in `lean/LICENSE`) |

---

## Top-Level Theorem Map (10 / 10)

| # | Manuscript Target (`v2`) | Lean Declaration (`QubitAdditivity.*`) | Module | Hypothesis Scope |
|---:|---|---|---|---|
| 1 | Sec. 3 / Lems. 3.1–3.3, Prop. 3.4 | `sec3_fuchs_caves_and_polar_matching` | `Matching.lean` | **Unconditional** |
| 2 | Sec. 4–5 / Lem. 5.1, Eqs. (4.7)–(4.9) | `sec4_sec5_two_row_monotonicity_and_derivative` | `TwoRowAnalysis.lean` | **Unconditional** |
| 3 | App. A / Lem. A.1 (preserved as `sec7_*` / Lem. 7.1) | `sec7_concave_roof_duality_and_fidelity` | `ConcaveRoofDuality.lean` | **Unconditional** |
| 4 | Thm. 1.8 / App. C (preserved as Sec. 9) | `thm8_werner_holevo_sharpness` | `WernerHolevoSharpness.lean` | **Unconditional** |
| 5 | Thm. 1.1(1)–(3) / Prop. 4.1, Sec. 4 | `thm1_strong_superadditivity_and_cost` | `EntanglementOfFormation.lean` | `VuongTwoRowCompression` (+ `EntanglementCostRegularization` for (3)) |
| 6 | Thm. 1.2(1)–(2) / Sec. 5 | `thm2_all_order_schatten_multiplicativity` | `SchattenMultiplicativity.lean` | `VuongTwoRowCompression` only |
| 7 | Thm. 1.3(1)–(3) / Lem. 6.1 (channel identity), Sec. 6.1 | `thm3_holevo_and_classical_capacity` | `HolevoClassicalCapacity.lean` | `VuongTwoRowCompression` (+ `HolevoCodingInterface` for operational $`C`$, $`C(\cdot; H, E)`$) |
| 8 | Thm. 1.4 / Sec. 6.2 | `thm4_sandwiched_renyi_and_strong_converse` | `SandwichedRenyi.lean` | `VuongTwoRowCompression` + `SandwichedRenyiInterface` (for both one-shot additivity and strong converse) |
| 9 | Thms. 1.5–1.6, Rem. A.2 / App. A (preserved as Rem. 7.2 / Sec. 7) | `thm5_thm6_concave_roof_and_sim_cost` | `ConcaveRoofAndSimCost.lean` | `VuongTwoRowCompression` (+ `DilutionExponentInterface` for 1.5(3), `ParallelSimCostInterface` for 1.6); Rem. A.2 unconditional |
| 10 | Thm. 1.7(1)–(3) / App. B (preserved as Sec. 8, abstract deduction) | `thm7_separable_hilbert_extension` | `InfiniteDimExtension.lean` | `SeparableHilbertSystem` (+ `Nonempty SeparableHilbertSystem` consistency witness; general continuity outside scope) |

---

## License

- **Preprint manuscript and figures (`paper/`):** All rights reserved. Copyright © 2026 Dave Goel.
- **Lean 4 formalization and Lake Comparator files (`lean/`, `comparator/`):** Copyright © Dave Goel 2026. Licensed under the Apache License, Version 2.0; see [lean/LICENSE](lean/LICENSE).
