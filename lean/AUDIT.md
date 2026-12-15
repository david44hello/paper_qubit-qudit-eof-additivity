# Formalization Audit — `QubitAdditivity`

Machine-verified audit of the **10 statement-locked headline declarations** accompanying Dave Goel, *One Qubit Breaks the Infinite-Copy Bottleneck in Quantum Information* (December 14, 2026), in Lean 4 (`leanprover/lean4:v4.35.0`, Mathlib `v4.35.0`, `module` mode).

## Verification Summary

- **Library build (`lake build QubitAdditivity`):** `9059/9059` jobs passed; **0 errors**, **0 warnings**, **0 `sorry`**, **0 `admit`**, **0 `native_decide`**, **0 custom axioms**, **0 `set_option`**, **0 custom `instance`**.
- **Axiom check (`lake env lean PrintAxioms.lean`):** All **10/10** headline declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
- **Kernel replay (`lake env leanchecker --verbose QubitAdditivity`):** All **12/12** library modules (`QubitAdditivity`, `QubitAdditivity.Core`, and all 10 proof modules) replayed and accepted.
- **Statement comparator (`lake --no-cache comparator --config=comparator.json`):** `Lean default kernel accepts the solution` — `Your solution is okay!` across all **10/10** declarations in `comparator/Challenge.lean`.
- **Frozen statement manifest (`sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS`):** `6/6 OK` (manifest SHA-256 `317f1edcd432e25ba400cc23b3137d00ecc23bdb0bfbfa8b59cd6d590df2ee8e`).

## Headline Declarations (10/10 Verified)

| # | Paper Target | Lean Declaration | Module | Lines | Status | Axioms |
|---:|---|---|---|---:|---|---|
| 1 | Sec. 3 / Lems. 3.1–3.3, Prop. 3.4 | `QubitAdditivity.sec3_fuchs_caves_and_polar_matching` | `lean/QubitAdditivity/Matching.lean` | 1,954 | `PROVED` (unconditional) | `[propext, Classical.choice, Quot.sound]` |
| 2 | Sec. 4–5 / Lem. 5.1, Eqs. (4.7)–(4.9) | `QubitAdditivity.sec4_sec5_two_row_monotonicity_and_derivative` | `lean/QubitAdditivity/TwoRowAnalysis.lean` | 852 | `PROVED` (unconditional) | `[propext, Classical.choice, Quot.sound]` |
| 3 | Sec. 7 / Lem. 7.1, Eqs. (7.7), (7.11), (8.11) | `QubitAdditivity.sec7_concave_roof_duality_and_fidelity` | `lean/QubitAdditivity/ConcaveRoofDuality.lean` | 3,705 | `PROVED` (unconditional) | `[propext, Classical.choice, Quot.sound]` |
| 4 | Thm. 1.8 / Sec. 9 | `QubitAdditivity.thm8_werner_holevo_sharpness` | `lean/QubitAdditivity/WernerHolevoSharpness.lean` | 1,690 | `PROVED` (unconditional) | `[propext, Classical.choice, Quot.sound]` |
| 5 | Thm. 1.1(1)–(3) / Prop. 4.1, Sec. 4 | `QubitAdditivity.thm1_strong_superadditivity_and_cost` | `lean/QubitAdditivity/EntanglementOfFormation.lean` | 2,096 | `PROVED GIVEN` `VuongTwoRowCompression` (+ `EntanglementCostRegularization` for (3)) | `[propext, Classical.choice, Quot.sound]` |
| 6 | Thm. 1.2(1)–(2) / Sec. 5 | `QubitAdditivity.thm2_all_order_schatten_multiplicativity` | `lean/QubitAdditivity/SchattenMultiplicativity.lean` | 2,052 | `PROVED GIVEN` `VuongTwoRowCompression` | `[propext, Classical.choice, Quot.sound]` |
| 7 | Thm. 1.3(1)–(3) / Lem. 6.1 (channel identity), Sec. 6.1 | `QubitAdditivity.thm3_holevo_and_classical_capacity` | `lean/QubitAdditivity/HolevoClassicalCapacity.lean` | 1,646 | `PROVED GIVEN` `VuongTwoRowCompression` (+ `HolevoCodingInterface` for operational `C`, `C(·; H, E)`) | `[propext, Classical.choice, Quot.sound]` |
| 8 | Thm. 1.4 / Sec. 6.2 | `QubitAdditivity.thm4_sandwiched_renyi_and_strong_converse` | `lean/QubitAdditivity/SandwichedRenyi.lean` | 1,263 | `PROVED GIVEN` `VuongTwoRowCompression` + `SandwichedRenyiInterface` | `[propext, Classical.choice, Quot.sound]` |
| 9 | Thms. 1.5–1.6, Rem. 7.2 / Sec. 7 | `QubitAdditivity.thm5_thm6_concave_roof_and_sim_cost` | `lean/QubitAdditivity/ConcaveRoofAndSimCost.lean` | 2,046 | `PROVED GIVEN` `VuongTwoRowCompression` (+ `DilutionExponentInterface` for 1.5(3), `ParallelSimCostInterface` for 1.6); Rem. 7.2 unconditional | `[propext, Classical.choice, Quot.sound]` |
| 10 | Thm. 1.7(1)–(3) / Sec. 8 (abstract deduction) | `QubitAdditivity.thm7_separable_hilbert_extension` | `lean/QubitAdditivity/InfiniteDimExtension.lean` | 378 | `PROVED GIVEN` `SeparableHilbertSystem` (+ unconditional `Nonempty` witness; general trace-norm continuity outside scope) | `[propext, Classical.choice, Quot.sound]` |

Shared definitions, `VuongTwoRowCompression`, the five operational records, and the one abstract record live in `lean/QubitAdditivity/Core.lean` (677 lines); the root importer is `lean/QubitAdditivity.lean` (14 lines). Total solution library size: **18,373 lines** across 12 Lean files (`lean/PrintAxioms.lean`: 15 lines; `comparator/Challenge.lean`: 391 lines with exactly 10 intentional statement-template `sorry`s; total across all 14 `.lean` files: **18,779 lines**).

## Exact `#print axioms` Output

```text
'QubitAdditivity.sec3_fuchs_caves_and_polar_matching' depends on axioms: [propext, Classical.choice, Quot.sound]
'QubitAdditivity.sec4_sec5_two_row_monotonicity_and_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'QubitAdditivity.sec7_concave_roof_duality_and_fidelity' depends on axioms: [propext, Classical.choice, Quot.sound]
'QubitAdditivity.thm8_werner_holevo_sharpness' depends on axioms: [propext, Classical.choice, Quot.sound]
'QubitAdditivity.thm1_strong_superadditivity_and_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
'QubitAdditivity.thm2_all_order_schatten_multiplicativity' depends on axioms: [propext, Classical.choice, Quot.sound]
'QubitAdditivity.thm3_holevo_and_classical_capacity' depends on axioms: [propext, Classical.choice, Quot.sound]
'QubitAdditivity.thm4_sandwiched_renyi_and_strong_converse' depends on axioms: [propext, Classical.choice, Quot.sound]
'QubitAdditivity.thm5_thm6_concave_roof_and_sim_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
'QubitAdditivity.thm7_separable_hilbert_extension' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Exact `leanchecker --verbose QubitAdditivity` Output

```text
replaying QubitAdditivity.TwoRowAnalysis
replaying QubitAdditivity.Matching
replaying QubitAdditivity.SchattenMultiplicativity
replaying QubitAdditivity.HolevoClassicalCapacity
replaying QubitAdditivity.EntanglementOfFormation
replaying QubitAdditivity.Core
replaying QubitAdditivity.WernerHolevoSharpness
replaying QubitAdditivity.SandwichedRenyi
replaying QubitAdditivity.ConcaveRoofDuality
replaying QubitAdditivity.InfiniteDimExtension
replaying QubitAdditivity.ConcaveRoofAndSimCost
replaying QubitAdditivity
```

## Exact Lake Comparator Verdict

```text
Running Lean default kernel on solution
Lean default kernel accepts the solution
Your solution is okay!
```

## Frozen Statement SHA-256 Digests (`lean/FROZEN_STATEMENTS_SHA256SUMS`)

```text
b7723cfffda2d7048f5bcfe08a227ac5da0752dec8111dcbee3f00f8428b119c  lean/QubitAdditivity/Core.lean
44f05b98baa82c790edbd25ff7c59baa7b62e5d8150cfeafeb84ef0b0b81fd51  comparator/Challenge.lean
2fb56cdd4e2ceed71e77c4092177ab95213e6de6f4f04dcdff0e80877ae1e098  comparator/comparator.json
b0d91b2500e52550b97ba524706315a26c23c94f10d57bd9d0c1e8068c6c2766  lean/CLAIM_MAP.tsv
6d88647bc0cfb71b6007a57a2fd8aa9282c339722c36e0ca7b9c9c58703fb818  lean/lakefile.toml
1b64e6d3195a6188fa947beb82f64dcb503f463366ab6008a6eb6ac51e4b2390  comparator/lakefile.toml
```

For detailed assumption accounting and scope boundaries, see `WHAT_TO_READ.md`, `CLAIM_MAP.tsv`, and `AUDIT_NOTES.md`.
