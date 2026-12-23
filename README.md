# One Local Qubit Forces Universal Additivity and Single-Letter Classical Capacities

Lean 4 formalization of Theorems 1.1 to 1.8 of the paper with this title by Dave Goel ([doi:10.5281/zenodo.25243259](https://doi.org/10.5281/zenodo.25243259)), given six cited results.

How much entanglement does it cost to prepare many copies of a quantum state, and how much information can a quantum channel transmit? In general the answers are limits over many copies. The paper shows that one copy is enough as soon as one party of the state, or the output or the environment of the channel, is a qubit, whatever its partner is.

## What is compared

[`lean/RegistryChallenge.lean`](lean/RegistryChallenge.lean) has the definitions and thirteen theorems. It imports Mathlib only. The library in `lean/QubitAdditivity/` proves them, and [`lean/RegistrySolution.lean`](lean/RegistrySolution.lean) collects them. Capacities, entanglement costs and exponents are defined by codes and by protocols of local operations and classical communication (LOCC).

Every row except the last needs a small factor: dim A ≤ 2 for states, output or environment dimension of $`\mathcal N`$ at most 2 in Theorems 1.2 to 1.4, input or output dimension of $`\mathcal N`$ at most 2 in Theorem 1.6. The partner is arbitrary. The orders of $`\nu_r`$ and $`L_r`$ are $`1\le r\le\infty`$, and input spaces have dimension at least 1.

| Paper | Lean | Result | Given |
| --- | --- | --- | --- |
| Theorem 1.1 | `theorem_1_1` | strong superadditivity and additivity of the entanglement of formation $`E_F`$ for a qubit $`A`$, and $`E_C=E_F`$ for the entanglement cost | V, the cost also Y |
| Theorem 1.2 | `theorem_1_2` | $`\nu_r(\mathcal N\otimes\mathcal M)=\nu_r(\mathcal N)\,\nu_r(\mathcal M)`$ for all $`1\le r\le\infty`$, and for channels additivity of the minimum output Rényi entropies | V |
| Lemma 6.1, Theorem 1.3 (1) | `theorem_1_3_superadditivity` | superadditivity of the convex closure of the output entropy | V |
| Theorem 1.3 (2) | `theorem_1_3_capacity` | $`\chi`$ is additive, and the classical capacity by codes is $`C(\mathcal N)=\chi(\mathcal N)`$. For every channel $`C`$ is the limit of $`\chi(\mathcal N^{\otimes n})/n`$ | V, the last sentence nothing |
| Theorem 1.3 (3), Appendix D.1 | `theorem_1_3_energy_constrained` | for Hermitian $`H,H'`$ and budgets $`E,E'`$ at least their least eigenvalues, $`\chi`$ of $`\mathcal N\otimes\mathcal M`$ is the best split of the budget, and the capacity by codes with a budget is $`\chi(\mathcal N;H,E)`$ | V |
| Theorem 1.4 | `theorem_1_4` | additivity of the sandwiched Rényi quantity $`\chi^*_\alpha`$ for $`\alpha>1`$, and the strong-converse exponent of codes for rates $`R\ge0`$ | V, B, M, the exponent also C |
| Theorem 1.5 (1), (2) | `theorem_1_5_multiplicativity` | multiplicativity of the concave roof $`L_r`$, $`1\le r\le\infty`$, and of the squared fidelity $`F_{\mathrm{sep}}`$ with separable states. For every state both are maxima, and $`L_\infty=F_{\mathrm{sep}}`$ | V, the last sentence nothing |
| Theorem 1.5 (3) | `theorem_1_5_dilution` | the exponent of dilution by LOCC protocols for rates $`R\ge0`$ and its threshold $`E_F(\rho)`$ | V |
| Theorem 1.6 | `theorem_1_6` | the parallel simulation cost by LOCC protocols is a one-copy maximum, and it is additive | V, S |
| Theorem 1.7 (1) | `theorem_1_7_superadditivity` | Theorem 1.1 (1), (2) for the measure convex roof $`E_F^c`$ and separable partner spaces | V |
| Theorem 1.7 (2) | `theorem_1_7_cost` | the entanglement cost is $`E_F^c`$, also for one-way protocols. It is additive on $`\rho\otimes\sigma`$ if one marginal entropy of $`\sigma`$ is finite | V, Y |
| Theorem 1.7 (3) | `theorem_1_7_norm_roof` | $`L_r`$ is continuous and multiplicative for $`1\le r\le\infty`$ and separable partner spaces, and the exponent of dilution for rates $`R\ge0`$ | V, the continuity nothing |
| Theorem 1.8 | `theorem_1_8` | in dimension 3 multiplicativity fails for all $`5\le r\le\infty`$ | nothing |

**What is assumed.** Six results of others stand in the statement file as named hypotheses:

- **V**, `VuongTwoRowCompression`: Vuong's Schatten norm inequality for matrices with two block rows, $`p\ge2`$. This is a preprint of 2026 ([doi:10.5281/zenodo.25179211](https://doi.org/10.5281/zenodo.25179211), Theorem 1.1).
- **B**, `BeigiSuperadditivity`: $`\chi^*_\alpha(\mathcal N)+\chi^*_\alpha(\mathcal M)\le\chi^*_\alpha(\mathcal N\otimes\mathcal M)`$ for any two channels and $`\alpha>1`$ (Beigi 2013, Theorem 12).
- **M**, `MosonyiOgawaRadius`: $`\chi^*_\alpha`$ is a divergence radius for $`\alpha>1`$ (Mosonyi and Ogawa 2017, Proposition IV.2).
- **C**, `StrongConverseExponentTheorem`: the strong-converse exponent of every channel by limits over many copies (Cheng and Tomamichel, [arXiv:2609.08998](https://arxiv.org/abs/2609.08998), Theorem 5, a preprint).
- **S**, `ParallelCostTheorem`: the parallel simulation cost of every channel is a limit over many copies (Berta, Brandão, Christandl and Wehner 2013, Theorem 12).
- **Y**, `DilutionCostTheorem`: the entanglement cost of every state with a finite marginal entropy is a limit over many copies (Yamasaki, Kuroiwa, Hayden and Lami 2025, Theorem 7).

**What is not included:** three remarks of the paper, two short steps and some numbers in captions. The guide in the folder [`lean`](lean/README.md) lists them. It also explains the definitions, the conditions of each theorem and how the proofs go.

## Check it

```bash
cd lean
./scripts/check.sh
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`. [`NOTICE`](NOTICE) names the files that are adapted from other libraries.
