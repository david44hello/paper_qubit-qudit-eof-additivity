# Comparator Verification — `QubitAdditivity`

This directory contains the frozen theorem-statement challenge file (`Challenge.lean`), comparator specification (`comparator.json`), and comparator Lakefile (`lakefile.toml`) for `QubitAdditivity`.

## Contents

- `Challenge.lean` — Exact frozen statements of all 10 headline declarations (`QubitAdditivity.*`), importing `QubitAdditivity.Core`.
- `comparator.json` — Lists all 10 verified theorem names and restricts permitted axioms to `["propext", "Classical.choice", "Quot.sound"]`.
- `lakefile.toml` — Builds both `QubitAdditivity` and `Challenge` under package name `qubit_qudit_eof_additivity` against Mathlib `v4.35.0`.

All three files are covered by `lean/FROZEN_STATEMENTS_SHA256SUMS`.

## Intentional `Challenge.lean` Placeholders

`Challenge.lean` contains exactly **10 intentional `sorry` placeholders** — one for each frozen theorem statement checked by `comparator.json`:

1. `QubitAdditivity.sec3_fuchs_caves_and_polar_matching`
2. `QubitAdditivity.sec4_sec5_two_row_monotonicity_and_derivative`
3. `QubitAdditivity.sec7_concave_roof_duality_and_fidelity`
4. `QubitAdditivity.thm8_werner_holevo_sharpness`
5. `QubitAdditivity.thm1_strong_superadditivity_and_cost`
6. `QubitAdditivity.thm2_all_order_schatten_multiplicativity`
7. `QubitAdditivity.thm3_holevo_and_classical_capacity`
8. `QubitAdditivity.thm4_sandwiched_renyi_and_strong_converse`
9. `QubitAdditivity.thm5_thm6_concave_roof_and_sim_cost`
10. `QubitAdditivity.thm7_separable_hilbert_extension`

These placeholders exist solely in `Challenge.lean` as frozen statement templates. The solution library (`lean/QubitAdditivity/**`) contains zero `sorry`s. Lake Comparator checks that each solution proves the corresponding Challenge statement with a definitionally equal type and only the permitted standard axioms.

## Running Comparator (Clean Staged Workspace)

Run the following commands from the repository root to stage a clean combined workspace in a temporary directory (copying only the `lean/` sources without `.lake`, then overlaying `comparator/`), leaving the repository checkout untouched:

```bash
STAGE="$(mktemp -d)"
cp -a lean/QubitAdditivity lean/QubitAdditivity.lean lean/lean-toolchain lean/lake-manifest.json "$STAGE/"
cp -a comparator/Challenge.lean comparator/comparator.json comparator/lakefile.toml "$STAGE/"
(
  cd "$STAGE"
  lake build Challenge QubitAdditivity
  lake --no-cache comparator --config=comparator.json
)
```

All 10 headline theorems must pass with zero custom axioms.
