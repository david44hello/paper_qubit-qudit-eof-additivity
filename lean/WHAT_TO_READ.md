# What to read

This guide explains what the Lean files prove about *One Local Qubit Forces Universal Additivity and Single-Letter Classical Capacities* and where to look.

## The short version

1. All definitions of the compared theorems are in `QubitAdditivity/Core.lean`.
2. `RegistryChallenge.lean` has the same definitions and the twelve theorems with open proofs.
3. `QubitAdditivity/MainTheorems.lean` has these theorems with their proofs. The other files of the library have the steps.

To trust the result, read `RegistryChallenge.lean`. Lean checks the rest.

## The definitions

- **States.** `IsDensityMatrix ρ` says that ρ is positive semidefinite with trace 1. `ptraceR` and `ptraceL` are the partial traces over the right and the left factor. `marginalAB` and `marginalA'B'` are the two marginals of a state on $AA':BB'$.
- **Products.** `bipartiteTensor ρ σ` is $\rho\otimes\sigma$ across the cut $AA':BB'$. `bipartiteTensorFin` is the same with numbered indices, and `bipartiteTensorPow ρ n` is $\rho^{\otimes n}$. `cpTensor`, `cpTensorFin` and `cpTensorPow` do this for maps.
- **Norms and entropies.** `schattenNorm r` and `schattenInftyNorm` are the Schatten norms, `vnEntropy` is the von Neumann entropy, and `renyiEntropy r` and `minRenyiEntropy` are the Rényi entropies.
- **Maps.** A completely positive map is given by a matrix `V` from A to $B\otimes E$ as $X\mapsto\mathrm{Tr}_E(VXV^*)$, `cpApply V X`. It is a channel if `IsCPTP V`, that is $V^*V=1$. `complementary V` exchanges output and environment.
- **Roofs.** `entanglementOfFormation` is $E_F$, the infimum over pure-state decompositions. `concaveRoofL r` and `concaveRoofLInfty` are $L_r$ and $L_\infty$. `sepFidelity` is $F_{\mathrm{sep}}$. `outputEntropyRoof V` is $\widehat S_{\mathcal N}$, and `holevoAt`, `holevoCap` and `holevoCapConstrained` are $\chi(\mathcal N,\rho)$, $\chi(\mathcal N)$ and $\chi(\mathcal N;H,E)$.
- **Output norms.** `nuR r` and `nuInfty` are $\nu_r$ and $\nu_\infty$, the suprema over pure inputs.
- **Limits over many copies.** `entanglementCost`, `classicalCapacity`, `sandwichedCapacity`, `regularizedRoofExponent` and `parallelCostFormula` are limits of $n^{-1}$ times the quantity of n copies. The theorems state that these limits exist, for `sandwichedCapacity` given `BeigiSuperadditivity` and `MosonyiOgawaRadius`, for `regularizedRoofExponent` given Vuong's inequality and dim A ≤ 2.
- **Sandwiched quantities.** `sandwichedHolevo α` is $\chi^*_\alpha$, formula (6.13) of the paper: a supremum over finite ensembles of an infimum over states σ. `sandwichedRadius α` is the radius in (6.15).
- **Exponents.** `strongConverseExponentFormula` and `dilutionExponentFormula` are the suprema of the formulas (1.11) and (1.15) with the limits over many copies inside.

## The hypotheses

| Lean | Statement | Source | Used in |
| --- | --- | --- | --- |
| `VuongTwoRowCompression` | $\lVert T\rVert_p\le\lVert C_p(T)\rVert_p$ for $2\le p\le\infty$, where T has two block rows and $C_p(T)$ is the matrix of the norms of its blocks | T. D. Vuong, *Schatten norm compression for two block rows*, 2026, Theorem 1.1, a preprint | all results on qubits |
| `BeigiSuperadditivity` | $\chi^*_\alpha(\mathcal N)+\chi^*_\alpha(\mathcal M)\le\chi^*_\alpha(\mathcal N\otimes\mathcal M)$ for $\alpha>1$ | S. Beigi, J. Math. Phys. 54 (2013) 122202, Theorem 12 | Theorem 1.4 |
| `MosonyiOgawaRadius` | $\chi^*_\alpha(\mathcal N)$ is the infimum over σ of the supremum over ρ of the divergence of $\mathcal N(\rho)$ from σ, for $\alpha>1$ | M. Mosonyi and T. Ogawa, Comm. Math. Phys. 355 (2017) 373–426, Proposition IV.2 | Theorem 1.4 |

None of them mentions a qubit system or additivity for a qubit.

## The theorems and their conditions

| Paper | Lean | Conditions to know |
| --- | --- | --- |
| Lemmas 3.1 to 3.3, Prop. 3.4 | `proposition_3_4` | no hypothesis. The matrices $U_0,U_1$ are arbitrary |
| Prop. 4.1 | `proposition_4_1` | dim A ≤ 2, any other dimensions |
| Theorem 1.1 | `theorem_1_1` | dim A ≤ 2. $E_C$ is the limit of $n^{-1}E_F(\omega^{\otimes n})$ |
| Theorem 1.2 | `theorem_1_2` | output dimension ≤ 2 or environment dimension ≤ 2 for one factor. The maps need not preserve the trace. The part on entropies is for channels |
| Lemma 6.1, Theorem 1.3 (1) | `theorem_1_3_superadditivity` | output or environment dimension of N ≤ 2. The first part, $\widehat S_{\mathcal N}=E_F(V\rho V^*)=\widehat S_{\mathcal N^c}$, holds for every channel and has no hypothesis |
| Theorem 1.3 (2) | `theorem_1_3_holevo_additivity_and_regularized_capacity` | output or environment dimension of N ≤ 2. The existence of the limit C has no hypothesis |
| Theorem 1.3 (3) | `theorem_1_3_energy_constrained` | output or environment dimension of N ≤ 2, H and H' Hermitian, E and E' at least their least eigenvalues. The statement is about $n^{-1}\chi(\mathcal N^{\otimes n};H^{(n)},nE)$ |
| Theorem 1.4 | `theorem_1_4` | output or environment dimension of N ≤ 2, α > 1, R ≥ 0. The last part puts $C_\alpha=\chi^*_\alpha$ into the formula of Cheng and Tomamichel. It is no statement about codes |
| Theorem 1.5 (1), (2) | `theorem_1_5_multiplicativity` | dim A ≤ 2. $L_\infty=F_{\mathrm{sep}}$ holds for every state without hypothesis |
| Theorem 1.5 (3) | `theorem_1_5_dilution` | dim A ≤ 2, rates R ≥ 0. A statement about the formula of Gao and Adesso, not about protocols |
| Theorem 1.6 | `theorem_1_6` | input or output dimension ≤ 2 for one factor. The existence of the limit has no hypothesis |
| Theorem 1.8 | `theorem_1_8` | no hypothesis. $5\le r\le\infty$, for the channel and for the state |

**Kraus rank.** The Kraus rank of a map is the least environment dimension of a Stinespring operator. All quantities in the theorems depend on the map only. So "Kraus rank at most 2" in the paper is "environment dimension of V at most 2" here, for a suitable V. This step is not formalized.

**Full rank.** In the sandwiched quantities σ runs over full-rank states. The infimum over all states is the same, because a small multiple of the identity can be added to σ, formula (6.16) of the paper.

## How the proofs go

1. **Two bases that fit together (`Matching.lean`).** For a qubit A the state on $AB$ is given by two matrices $U_0,U_1$. A basis of B due to Fuchs and Caves and a unitary from a polar decomposition give a 2 × 2 matrix G that controls entropies and norms from both sides.
2. **From norms to entropies (`TwoRowAnalysis.lean`, `EntanglementOfFormation.lean`).** Vuong's inequality for exponents near 2 has a right derivative, and this derivative is Proposition 4.1. Decompositions into pure states give Theorem 1.1.
3. **All orders (`SchattenMultiplicativity.lean`).** The same two bases and Vuong's inequality for every order give Theorem 1.2, also for maps that do not preserve the trace.
4. **Channels (`HolevoClassicalCapacity.lean`, `SandwichedRenyi.lean`).** The convex closure of the output entropy is the entanglement of formation of $V\rho V^*$, which gives Theorem 1.3. The sandwiched quantities are output norms of filtered maps, which gives Theorem 1.4.
5. **Roofs (`ConcaveRoofDuality.lean`, `ConcaveRoofAndSimCost.lean`).** A dual description of $L_r$ by witnesses H turns multiplicativity of $L_r$ into Theorem 1.2 for maps that belong to H.
6. **Limits (`Regularized.lean`, `EnergyConstrained.lean`, `MaxChannelFormation.lean`).** Fekete's lemma gives the existence of the limits. For the simulation cost this needs $\max_\psi E_F((\mathcal N\otimes\mathcal M\otimes I)(\psi))\le\max_\psi E_F((\mathcal N\otimes I)(\psi))+\max_\psi E_F((\mathcal M\otimes I)(\psi))$ for any two channels, which is proved in `MaxChannelFormation.lean`.
7. **Dimension three (`WernerHolevoSharpness.lean`).** Explicit matrices.

## What is not covered

- **Theorem 1.7** and Appendix B, partner systems of infinite dimension.
- **Appendix D.1**, the coding theorem with an energy constraint, and the cited theorems that identify the formulas with optimal rates and exponents (Hayden, Horodecki and Terhal; Holevo; Cheng and Tomamichel; Gao and Adesso; Berta, Brandão, Christandl and Wehner).
- **The remark after the proof of Theorem 1.4**, that the exponent is 0 exactly for rates up to $\chi(\mathcal N)$.
- **Remark A.2**, an example with a qutrit.
- **In the library, not compared:** Lemma 5.1, the derivatives of Section 4 and Lemma A.1.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
