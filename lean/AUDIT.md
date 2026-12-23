# Kernel axiom audit

Lean reported dependencies for 21 distinct declarations in 21 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 4.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `QubitAdditivity.eventually_eof_lt` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `QubitAdditivity.maxChannelEoF_subadd` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `QubitAdditivity.neg_log_separableFidelity_tensor` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `QubitAdditivity.proposition_3_4` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `QubitAdditivity.proposition_4_1` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `QubitAdditivity.sandwichedRadius_eq_fullRankRadius` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `QubitAdditivity.sec4_sec5_two_row_monotonicity_and_derivative` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `QubitAdditivity.sec7_concave_roof_duality_and_fidelity` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `QubitAdditivity.theorem_1_1` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `QubitAdditivity.theorem_1_2` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `QubitAdditivity.theorem_1_3_capacity` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `QubitAdditivity.theorem_1_3_energy_constrained` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `QubitAdditivity.theorem_1_3_superadditivity` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `QubitAdditivity.theorem_1_4` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `QubitAdditivity.theorem_1_5_dilution` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `QubitAdditivity.theorem_1_5_multiplicativity` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `QubitAdditivity.theorem_1_6` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `QubitAdditivity.theorem_1_7_cost` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `QubitAdditivity.theorem_1_7_norm_roof` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `QubitAdditivity.theorem_1_7_superadditivity` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `QubitAdditivity.theorem_1_8` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
