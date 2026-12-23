# Notes on scope

## Assumptions

No file declares an axiom. Six results of others are hypotheses of the theorems that use them. They are definitions of type `Prop` in `Core.lean`:

- `VuongTwoRowCompression` in all compared theorems but `theorem_1_8`. Seven of these theorems have parts without it, which stand before `VuongTwoRowCompression →`: `theorem_1_2`, `theorem_1_3_superadditivity`, `theorem_1_3_capacity`, `theorem_1_5_multiplicativity`, `theorem_1_5_dilution`, `theorem_1_6` and `theorem_1_7_norm_roof`.
- `BeigiSuperadditivity`, `MosonyiOgawaRadius` and, for the exponent, `StrongConverseExponentTheorem` in `theorem_1_4` only.
- `DilutionCostTheorem` in the third part of `theorem_1_1` and in `theorem_1_7_cost`.
- `ParallelCostTheorem` in `theorem_1_6` only.

**Is a step of the paper hidden in a hypothesis?** No. Vuong's inequality is about matrices with two block rows and compares one norm with another. The other five statements are about arbitrary states or channels and are stated as in their sources. The steps from there to a qubit system are proved here, also the reduction to full-rank states σ, formula (6.16), in `FullRank.lean`.

**Results that the paper cites and that are proved here:** the coding theorem of Holevo, Schumacher and Westmoreland for every channel, the semicontinuity of the measure convex roof and the continuity of the norm roof (Shirokov), and the exponent of dilution for a state with a local qubit without the general theorem of Gao and Adesso.

## Codes and protocols

- **Codes.** For each message a state of all n inputs, which may be entangled, and one measurement of all n outputs. The error is the mean over equiprobable messages.
- **Protocols for states.** The classes follow Section 2.2 of arXiv:2401.09554: one-way in both directions, and any finite number of rounds. The source also allows limits of such protocols and says in Lemma 6 that the cost is the same.
- **Simulations of channels.** They follow Definitions 5, 10 and 11 of arXiv:1108.5357. The number of rounds is any finite one. The source says that its Theorem 12 also holds for one-way protocols.

## Conventions

- **Dimensions.** In Theorems 1.1 to 1.6 and 1.8 all systems are finite, `Fin d` with its standard basis. States and unit vectors exist only in dimension at least 1. For maps the input dimension is assumed to be positive where a supremum over inputs occurs.
- **Units.** All logarithms are natural. Sources that count in bits are rescaled.
- **Entanglement of formation of a channel output.** In `maxChannelEoF` the reference system has the dimension of the input. A larger reference gives the same maximum.
- **The cases t = 0 and t = 1.** $L_1(\rho)=1$, so the exponent at t = 0 is 0. For t = 1 the order $1/(1-t)$ is ∞, in `roofExponent` and in `dilutionOrder`.
- **Continuity in Theorem 1.7 (3).** It is stated for sequences of states whose matrix entries converge. Convergence in trace norm implies this.
- **Measures on pure states.** The paper takes measures on projectors, and `Represents` takes measures on unit vectors ψ. A projector P has the unit vector $Pe_i/\sqrt{P_{ii}}$, where i is the first index with $P_{ii}\ne0$. This is a Borel function of P, so the infima and suprema agree.

## Printed remarks

- **Theorem 1.2.** The norms $\nu_r$ are defined with pure inputs. The first part of the theorem says that the supremum over all input states is the same.
- **Theorem 1.8.** Kraus rank 3 is stated as: every Stinespring operator of the channel has an environment of dimension at least 3. The operator `wernerHolevoV` has dimension 3. The number $r_0\approx4.78$ and the exact two-copy norm in the captions of Figures 1 and 4 are not stated.
- **Maxima.** $L_r$, $F_{\mathrm{sep}}$ and $\max_\psi E_F$ are defined as suprema. Theorems 1.5 and 1.6 say that they are attained.
## Default values

Lean gives a value to every expression, for example 0 to $x/0$ and to the supremum of the empty set. The statements avoid these cases:

- **Limits.** Every limit in a compared theorem is stated with `Tendsto`, so it exists.
- **Suprema and infima of real numbers.** The sets are not empty and bounded: decompositions of a state exist, inputs exist in positive dimension, and the budgets E and E' are at least the least eigenvalues. For the achievable rates this is part of the theorems (`IsLUB`).
- **Values in [0, ∞].** The costs, the roofs on separable spaces and the diamond norm have values in $[0,\infty]$, so an infimum over the empty set is ∞.
- **Logarithms.** They are taken of positive numbers: norms of states, fidelities, success probabilities, and norms of filtered outputs.
- **Quotients.** $1/(1-t)$ occurs for t < 1 only, $(\alpha-1)/\alpha$ and $1/(1-r)$ for α > 1 and r > 1. The first terms of sequences that are divided by n do not change a limit.
- **Eigenvalues.** `hermEigenvalues` is 0 for a matrix that is not Hermitian. It is applied to Hermitian matrices only.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
