# Notes on scope

## Assumptions

No file declares an axiom. Three results of others are hypotheses of the theorems that use them. They are definitions of type `Prop` in `Core.lean`:

- `VuongTwoRowCompression` in `proposition_4_1`, `theorem_1_1`, `theorem_1_2`, `theorem_1_3_energy_constrained`, `theorem_1_4`, `theorem_1_5_dilution`, and in the second parts of `theorem_1_3_superadditivity`, `theorem_1_3_holevo_additivity_and_regularized_capacity`, `theorem_1_5_multiplicativity` and `theorem_1_6`.
- `BeigiSuperadditivity` and `MosonyiOgawaRadius` in `theorem_1_4` only.

`proposition_3_4` and `theorem_1_8` have no hypothesis from the literature.

**Is a step of the paper hidden in a hypothesis?** One short step, in Theorem 1.4. The definitions take the infimum over full-rank states σ, the cited theorems of Beigi and of Mosonyi and Ogawa take it over all states. That both infima are equal is formula (6.16) of the paper, and it is not formalized. There is no other such step. Vuong's inequality is about matrices with two block rows and compares one norm with another. The other two statements are about arbitrary channels. The step from there to additivity for qubits is proved here.

## Formulas in place of protocols

The paper defines or uses quantities that are optimal over codes or protocols. Here they are given by formulas:

| Lean | Formula | The cited theorem that identifies it, not formalized |
| --- | --- | --- |
| `entanglementCost` | limit of $n^{-1}E_F(\omega^{\otimes n})$ | Hayden, Horodecki and Terhal 2001, Theorem 1 |
| `classicalCapacity` | limit of $n^{-1}\chi(\mathcal N^{\otimes n})$ | Holevo 1998 |
| the limit in `theorem_1_3_energy_constrained` | limit of $n^{-1}\chi(\mathcal N^{\otimes n};H^{(n)},nE)$ | Appendix D.1 of the paper |
| `strongConverseExponentFormula` | supremum over α > 1 of $\frac{\alpha-1}{\alpha}(R-C_\alpha)$ | Cheng and Tomamichel 2026, Theorem 5, a preprint |
| `dilutionExponentFormula` | supremum over $0\le t\le1$ of $a(t)-tR$ | Gao and Adesso 2026, Eq. (3), a preprint |
| `parallelCostFormula` | limit of $n^{-1}\max_\psi E_F((\mathcal N^{\otimes n}\otimes I)(\psi))$ | Berta, Brandão, Christandl and Wehner 2013, Theorem 12 |

## Conventions

- **Dimensions.** All systems are finite, `Fin d` with its standard basis. States and unit vectors exist only in dimension at least 1. For maps the input dimension is assumed to be positive where a supremum over inputs occurs.
- **Entanglement of formation of a channel output.** In `maxChannelEoF` the reference system has the dimension of the input. A larger reference gives the same maximum.
- **The case t = 0.** $L_1(\rho)=1$, so the exponent at t = 0 is 0. For t = 1 the order $1/(1-t)$ is read as ∞.

## Printed remarks that the statements leave out

- **Theorem 1.2.** The norms $\nu_r$ are suprema over pure inputs. That the supremum over all input states is the same is not stated.
- **Theorem 1.8.** That the channel has Kraus rank 3 is not stated.

## Default values

Lean gives a value to every expression, for example 0 to $x/0$ and to the supremum of the empty set. The statements avoid these cases:

- **Limits.** `limUnder` has an arbitrary value if there is no limit. The compared theorems state that each limit exists, for every state and every channel, for `regularizedRoofExponent` for states with dim A ≤ 2, which is the case in which it is used.
- **Suprema and infima.** The sets are not empty and bounded: decompositions of a state exist, inputs exist in positive dimension, and the budgets E and E' are at least the least eigenvalues.
- **Logarithms.** They are taken of positive numbers: norms of states, fidelities with separable states, and norms of filtered outputs with a full-rank σ.
- **Quotients.** $1/(1-t)$ occurs for t < 1 only, $(\alpha-1)/\alpha$ and $1/(1-r)$ for α > 1 and r > 1.
- **Eigenvalues.** `hermEigenvalues` is 0 for a matrix that is not Hermitian. It is applied to Hermitian matrices only.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
