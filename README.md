# One Local Qubit Forces Universal Additivity and Single-Letter Classical Capacities

Lean 4 formalization of the finite-dimensional theorems of the paper with this title by Dave Goel ([doi:10.5281/zenodo.25243259](https://doi.org/10.5281/zenodo.25243259)).

How much entanglement does it cost to prepare many copies of a quantum state, and how much information can a quantum channel transmit? In general the answers are limits over many copies. The paper shows that one copy is enough as soon as one party of the state, or the output or the environment of the channel, is a qubit, whatever its partner is.

## What is compared

[`lean/RegistryChallenge.lean`](lean/RegistryChallenge.lean) has the definitions and twelve theorems. It imports Mathlib only. The library in `lean/QubitAdditivity/` proves them, and [`lean/RegistrySolution.lean`](lean/RegistrySolution.lean) collects them.

Every row except the first and the last needs a small factor: dim A ≤ 2 for states, output or environment dimension of $`\mathcal N`$ at most 2 in Theorems 1.2 to 1.4, input or output dimension of $`\mathcal N`$ at most 2 in Theorem 1.6. The partner is arbitrary.

| Paper | Lean | Result | Given |
| --- | --- | --- | --- |
| Lemmas 3.1 to 3.3, Prop. 3.4 | `proposition_3_4` | a decomposition of the reduced state that is controlled by a 2 × 2 matrix | nothing |
| Prop. 4.1 | `proposition_4_1` | strong superadditivity of the entanglement of formation $`E_F`$ for pure states | V |
| Theorem 1.1 | `theorem_1_1` | strong superadditivity and additivity of $`E_F`$ for a qubit $`A`$, and $`E_C=E_F`$ | V |
| Theorem 1.2 | `theorem_1_2` | $`\nu_r(\mathcal N\otimes\mathcal M)=\nu_r(\mathcal N)\,\nu_r(\mathcal M)`$ for all $`1\le r\le\infty`$ | V |
| Lemma 6.1, Theorem 1.3 (1) | `theorem_1_3_superadditivity` | superadditivity of the convex closure of the output entropy | V |
| Theorem 1.3 (2) | `theorem_1_3_holevo_additivity_and_regularized_capacity` | $`\chi`$ is additive, and the limit $`C`$ of $`\chi(\mathcal N^{\otimes n})/n`$ is $`\chi(\mathcal N)`$ | V |
| Theorem 1.3 (3) | `theorem_1_3_energy_constrained` | with an energy constraint, $`\chi`$ of $`\mathcal N\otimes\mathcal M`$ is the best split of the budget, and for n copies with budget nE it is n times the one-copy value | V |
| Theorem 1.4 | `theorem_1_4` | additivity of the sandwiched Rényi quantity $`\chi^*_\alpha`$ for $`\alpha>1`$ | V, B, M |
| Theorem 1.5 (1), (2) | `theorem_1_5_multiplicativity` | multiplicativity of the concave roof $`L_r`$ and of the separable fidelity | V |
| Theorem 1.5 (3) | `theorem_1_5_dilution` | the one-copy form of the formula for the dilution exponent | V |
| Theorem 1.6 | `theorem_1_6` | the one-copy form of the formula for the parallel simulation cost | V |
| Theorem 1.8 | `theorem_1_8` | in dimension 3 multiplicativity fails for all $`5\le r\le\infty`$ | nothing |

**What is assumed.** Three results of others stand in the statement file as named hypotheses:

- **V**, `VuongTwoRowCompression`: Vuong's Schatten norm inequality for matrices with two block rows, $`p\ge2`$. This is a preprint of 2026 ([doi:10.5281/zenodo.25179211](https://doi.org/10.5281/zenodo.25179211), Theorem 1.1).
- **B**, `BeigiSuperadditivity`: $`\chi^*_\alpha(\mathcal N)+\chi^*_\alpha(\mathcal M)\le\chi^*_\alpha(\mathcal N\otimes\mathcal M)`$ for any two channels (Beigi 2013, Theorem 12).
- **M**, `MosonyiOgawaRadius`: $`\chi^*_\alpha`$ is a divergence radius (Mosonyi and Ogawa 2017, Proposition IV.2).

**What is not included.**

- Theorem 1.7, the extension to infinite-dimensional partner systems.
- Codes and protocols. The capacity, the cost and the exponents are defined by their formulas with a limit over many copies. That these formulas are the optimal rates and exponents is the content of theorems that the paper cites, and for the energy-constrained capacity of its Appendix D.1. The formalization does not contain this step.

The guide in the folder [`lean`](lean/README.md) explains the definitions, the conditions of each theorem and how the proofs go.

## Check it

```bash
cd lean
./scripts/check.sh
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
