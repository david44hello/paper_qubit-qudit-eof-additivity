# Kernel axiom audit

Lean reported dependencies for 16 distinct declarations in 16 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 5.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `QubitAdditivity.holevoCapConstrained_pow` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `QubitAdditivity.maxChannelEoF_subadd` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `QubitAdditivity.proposition_3_4` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `QubitAdditivity.proposition_4_1` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `QubitAdditivity.sec4_sec5_two_row_monotonicity_and_derivative` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `QubitAdditivity.sec7_concave_roof_duality_and_fidelity` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `QubitAdditivity.theorem_1_1` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `QubitAdditivity.theorem_1_2` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `QubitAdditivity.theorem_1_3_energy_constrained` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `QubitAdditivity.theorem_1_3_holevo_additivity_and_regularized_capacity` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `QubitAdditivity.theorem_1_3_superadditivity` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `QubitAdditivity.theorem_1_4` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `QubitAdditivity.theorem_1_5_dilution` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `QubitAdditivity.theorem_1_5_multiplicativity` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `QubitAdditivity.theorem_1_6` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `QubitAdditivity.theorem_1_8` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
