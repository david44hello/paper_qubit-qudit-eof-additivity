# `lean/` — `QubitAdditivity` Lean 4.35.0 Package

This directory contains the Lean 4 (`leanprover/lean4:v4.35.0`) formalization of Dave Goel, *One Qubit Breaks the Infinite-Copy Bottleneck in Quantum Information* (December 14, 2026).

- **Package name:** `qubit_qudit_eof_additivity`
- **Library root:** `QubitAdditivity` (`QubitAdditivity.lean`)
- **Toolchain:** `leanprover/lean4:v4.35.0` (`lean-toolchain`)
- **Dependency:** `mathlib4` pinned at `v4.35.0` (`lakefile.toml`, `lake-manifest.json`)
- **Strict options:** `autoImplicit = false`, `relaxedAutoImplicit = false`

---

## Module Architecture

| Module | Role |
|---|---|
| `QubitAdditivity/Core.lean` | Frozen concrete `Matrix (Fin d) (Fin d) ℂ` definitions (density matrices, partial traces, bipartite tensor products/powers, functional-calculus `psdPower`, Schatten `p`-norms `1 ≤ p ≤ ∞`, `vnEntropy`, `renyiEntropy`, `minRenyiEntropy`, `entanglementOfFormation`, `concaveRoofL`, `concaveRoofLInfty`, `sepFidelity`, `logGeomEntanglement`, `geomEntanglement`, Stinespring CP maps, `nuR`, `nuInfty`, `minOutputEntropy`, `minOutputRenyi`, `minOutputRenyiInfty`, `outputEntropyRoof`, Holevo quantities, Werner–Holevo `W_3` and `ρ_as`, Remark 7.2 qutrit channel) + `VuongTwoRowCompression` + five operational records + one abstract record |
| `QubitAdditivity/Matching.lean` | Section 3 matching engine (`sec3_fuchs_caves_and_polar_matching`): trace-norm identity, singular-marginal Fuchs–Caves orthonormal basis, polar-unitary purifier ensemble, Proposition 3.4 entropy & Schatten-norm bounds |
| `QubitAdditivity/TwoRowAnalysis.lean` | Sections 4–5 matrix & scalar analysis (`sec4_sec5_two_row_monotonicity_and_derivative`): entrywise monotonicity of `2 × N` nonnegative Schatten `2r`-norms, uniform Taylor remainder bound `(2/e^2)(r - 1)`, eigenvalue-free `2 × 2` PSD and single-branch right-derivative limits at `r → 1⁺` |
| `QubitAdditivity/ConcaveRoofDuality.lean` | Section 7 duality & fidelity (`sec7_concave_roof_duality_and_fidelity`): Hahn–Banach dual witness representation of `L_r` (`1 ≤ r ≤ ∞`), `PosDef` feasibility equivalence `ν_r(Φ_H) ≤ 1`, `F_sep = L_∞`, binary-simplex upper bound & right-derivative threshold at `E_F` |
| `QubitAdditivity/WernerHolevoSharpness.lean` | Theorem 1.8 sharpness (`thm8_werner_holevo_sharpness`): explicit `3 × 3` Werner–Holevo channel `W_3` and antisymmetric state `ρ_as` with `9`-element Weyl ensemble proving strict non-multiplicativity for all `5 ≤ r ≤ ∞` |
| `QubitAdditivity/EntanglementOfFormation.lean` | Theorem 1.1(1)–(3) & Proposition 4.1 (`thm1_strong_superadditivity_and_cost`) |
| `QubitAdditivity/SchattenMultiplicativity.lean` | Theorem 1.2(1)–(2) (`thm2_all_order_schatten_multiplicativity`) |
| `QubitAdditivity/HolevoClassicalCapacity.lean` | Theorem 1.3(1)–(3) & Lemma 6.1 channel identity (`thm3_holevo_and_classical_capacity`) |
| `QubitAdditivity/SandwichedRenyi.lean` | Theorem 1.4 (`thm4_sandwiched_renyi_and_strong_converse`) |
| `QubitAdditivity/ConcaveRoofAndSimCost.lean` | Theorems 1.5–1.6 & Remark 7.2 (`thm5_thm6_concave_roof_and_sim_cost`) |
| `QubitAdditivity/InfiniteDimExtension.lean` | Theorem 1.7(1)–(3) abstract deduction (`thm7_separable_hilbert_extension`) + `Nonempty SeparableHilbertSystem` witness |
| `QubitAdditivity.lean` | Root umbrella module re-exporting `Core` and all 10 proof modules |
| `PrintAxioms.lean` | Axiom-audit script printing axioms of all 10 headline declarations |

---

## Building and Checking

### 1. Check the Statement Lock

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
```

All 6 locked files (`Core.lean`, `Challenge.lean`, `comparator.json`, `CLAIM_MAP.tsv`, `lean/lakefile.toml`, `comparator/lakefile.toml`) must report `OK`.

### 2. Fetch Mathlib Cache (if starting from a fresh checkout) and Build

```bash
cd lean
lake exe cache get   # optional: downloads prebuilt Mathlib v4.35.0 oleans
lake build QubitAdditivity
```

Expected result: clean build with `0` errors and `0` warnings.

### 3. Axiom Audit (`PrintAxioms.lean`)

```bash
lake env lean PrintAxioms.lean
```

Expected output: every one of the 10 headline theorems prints only a subset of `[propext, Classical.choice, Quot.sound]`, with no `sorryAx` and no custom axioms.

### 4. External Kernel Replay (`leanchecker`)

```bash
lake env leanchecker --verbose QubitAdditivity
```

Expected result: all 12 library modules (`QubitAdditivity.Core`, the 10 proof modules, and `QubitAdditivity`) pass external kernel replay with exit code `0`.

### 5. Source `sorry` / `axiom` Hygiene Check

```bash
grep -rn "\bsorry\b\|\baxiom\b" QubitAdditivity.lean QubitAdditivity/ PrintAxioms.lean
```

Expected result: zero code occurrences (only documentation comments, if any).
