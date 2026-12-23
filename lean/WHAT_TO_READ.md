# What to read

This guide explains what the Lean files prove about *One Local Qubit Forces Universal Additivity and Single-Letter Classical Capacities* and where to look.

## The short version

1. All definitions of the compared theorems and all cited results that they assume are in `QubitAdditivity/Core.lean`.
2. `RegistryChallenge.lean` has the same definitions and the thirteen compared theorems with open proofs.
3. `QubitAdditivity/MainTheorems.lean` has these theorems with their proofs. The other files of the library have the steps.

To trust the result, read `RegistryChallenge.lean`. Lean checks the rest.

## The definitions

**Finite dimension**

- **States.** `IsDensityMatrix ρ` says that ρ is positive semidefinite with trace 1. `ptraceR` and `ptraceL` are the partial traces over the right and the left factor. `marginalAB` and `marginalA'B'` are the two marginals of a state on $AA':BB'$, and `bipartiteTensor ρ σ` is $\rho\otimes\sigma$ across this cut.
- **Norms and entropies.** `schattenNorm r` and `schattenInftyNorm` are the Schatten norms, `vnEntropy` is the von Neumann entropy, and `renyiEntropy r` and `minRenyiEntropy` are the Rényi entropies.
- **Maps.** A completely positive map is given by a matrix `V` from A to $B\otimes E$ as $X\mapsto\mathrm{Tr}_E(VXV^*)$, `cpApply V X`. It is a channel if `IsCPTP V`, that is $V^*V=1$. `complementary V` exchanges output and environment. `cpTensor` is the product of two maps, `cpTensorFin` the same with numbered indices, and `cpTensorPow V n` the product of n copies.
- **Roofs.** `entanglementOfFormation` is $E_F$, the infimum over pure-state decompositions. `concaveRoofL r` and `concaveRoofLInfty` are $L_r$ and $L_\infty$. `sepFidelity` is $F_{\mathrm{sep}}$. `outputEntropyRoof V` is $\widehat S_{\mathcal N}$, and `holevoAt`, `holevoCap` and `holevoCapConstrained` are $\chi(\mathcal N,\rho)$, $\chi(\mathcal N)$ and $\chi(\mathcal N;H,E)$.
- **Output norms.** `nuR r` and `nuInfty` are $\nu_r$ and $\nu_\infty$, the suprema over pure inputs. Theorem 1.2 says that the suprema over all input states are the same.
- **Sandwiched quantities.** `sandwichedHolevo α` is $\chi^*_\alpha$, formula (6.13) of the paper: a supremum over finite ensembles of input states with positive weights, of an infimum over states σ. `sandwichedRadius α` is the radius in (6.15). A divergence is ∞ if the support of the first state is not in the support of σ (`SupportLe`), so these σ are left out of the infimum.

**Codes**

- `Code V n` is a code for n uses of the channel: a state of all n inputs for each message, and one measurement of all n outputs. The inputs may be entangled. `errorProb` is the mean error over equiprobable messages.
- `MeetsBudget H E` says that every codeword has at most the energy $nE$, and `MeetsMeanBudget H E` says this for the mean over the messages.
- `IsAchievableRate V P R` says that codes with the property `P` reach the rate R with an error that tends to 0. `operationalCapacity V` is the supremum of the achievable rates of all codes.
- `bestSuccess V n R` is the best mean success probability of codes with at least $\lceil e^{nR}\rceil$ messages.

**Protocols**

- For k ≥ 1, `Prepares k ω c` says that a protocol of the class `c` makes the state ω from the maximally entangled state $\Phi_k$. The classes are one-way communication from Alice to Bob, one-way from Bob to Alice, and finitely many rounds in both directions. `dilutionCost c ρ` is the entanglement cost of ρ for the class `c`, with an error in trace norm.
- `dilutionFidelity ρ n k` is the best squared fidelity to $\rho^{\otimes n}$ of the protocols that start with $\Phi_k$.
- For k ≥ 1, `IsLoccSimulation k W` says that the channel `W` is a simulation by local operations and classical communication with the state $\Phi_k$. `parallelSimulationCost V` is the least rate of entanglement for simulations of $\mathcal N^{\otimes n}$ with an error in the diamond norm that tends to 0.
- On infinite spaces the sums in these definitions converge, for every protocol that starts with $\Phi_k$, k ≥ 1. The squared norms of the vectors of all outcomes sum to at most 1 (`Reachable.mass_le`). So the sums of a local measurement converge (`summable_apply`), the sum over the outcomes in `meanState` converges for each matrix entry (`summable_entry`), and the overlap of two purifications in `squaredFidelity` converges by Cauchy and Schwarz (`summable_mul_star`).

**Separable Hilbert spaces (Theorem 1.7)**

- A separable Hilbert space with a chosen orthonormal basis is $\ell^2$ of a countable index type, and operators are given by their matrices. `IsState ρ` says that ρ is positive semidefinite and that its diagonal sums to 1. `traceRight`, `marginalFirst` and the others are partial traces with convergent sums.
- `entropy` sums $-x\log x$ over the eigenvalues with their multiplicities, with values in $[0,\infty]$.
- `Represents μ ρ` says that μ is a Borel probability measure on unit vectors with barycenter ρ. `formationRoof` is $E_F^c$, and `normRoof r` is $L_r$ for $1\le r\le\infty$. For finite index types both agree with $E_F$ and $L_r$ above (`formationRoof_eq_ofReal`, `normRoof_eq_ofReal`).

## The hypotheses

Each is a definition of type `Prop` in `Core.lean`, and a theorem that uses it has it as a hypothesis.

| Lean | Statement | Source | Used in |
| --- | --- | --- | --- |
| `VuongTwoRowCompression` | $\lVert T\rVert_p\le\lVert C_p(T)\rVert_p$ for $2\le p\le\infty$, where T has two block rows and $C_p(T)$ is the matrix of the norms of its blocks | T. D. Vuong, *Schatten norm compression for two block rows*, 2026, Theorem 1.1, a preprint | Theorems 1.1 to 1.7, except for the parts that the next table names as free of hypotheses |
| `BeigiSuperadditivity` | $\chi^*_\alpha(\mathcal N)+\chi^*_\alpha(\mathcal M)\le\chi^*_\alpha(\mathcal N\otimes\mathcal M)$ for $\alpha>1$ | S. Beigi, J. Math. Phys. 54 (2013) 122202, Theorem 12 | Theorem 1.4 |
| `MosonyiOgawaRadius` | $\chi^*_\alpha(\mathcal N)$ is the infimum over σ of the supremum over ρ of the divergence of $\mathcal N(\rho)$ from σ, for $\alpha>1$ | M. Mosonyi and T. Ogawa, Comm. Math. Phys. 355 (2017) 373–426, Proposition IV.2 | Theorem 1.4 |
| `DilutionCostTheorem` | the entanglement cost of a state with a finite marginal entropy is the limit of $n^{-1}E_F^c(\rho^{\otimes n})$, for each class of protocols | H. Yamasaki, K. Kuroiwa, P. Hayden and L. Lami, Comm. Math. Phys. 406 (2025) 277, Theorem 7 | Theorems 1.1 (3) and 1.7 (2) |
| `StrongConverseExponentTheorem` | the strong-converse exponent of a channel is $\sup_{\alpha>1}\frac{\alpha-1}{\alpha}(R-C_\alpha)$ with the limits $C_\alpha$ of $n^{-1}\chi^*_\alpha(\mathcal N^{\otimes n})$ | H.-C. Cheng and M. Tomamichel, arXiv:2609.08998, Theorem 5, a preprint | the exponent in Theorem 1.4 |
| `ParallelCostTheorem` | the parallel simulation cost is the limit of $n^{-1}\max_\psi E_F((\mathcal N^{\otimes n}\otimes I)(\psi))$ | M. Berta, F. Brandão, M. Christandl and S. Wehner, IEEE Trans. Inform. Theory 59 (2013) 6779–6795, Theorem 12 | Theorem 1.6 |

None of them mentions a qubit system or additivity for a qubit. The numbers of Berta and others and of Yamasaki and others are those of arXiv:1108.5357v3 and arXiv:2401.09554v2.

## The theorems and their conditions

"V" means that the row is proved given `VuongTwoRowCompression`. N and M are channels, only in Theorem 1.2 any completely positive maps. The condition on a dimension is for N, and M is arbitrary. Input spaces have dimension at least 1.

| Paper | Lean | Conditions to know |
| --- | --- | --- |
| Theorem 1.1 | `theorem_1_1` | V, dim A ≤ 2. Part (3) also has `DilutionCostTheorem` and holds for each of the three classes of protocols |
| Theorem 1.2 | `theorem_1_2` | V, output dimension ≤ 2 or environment dimension ≤ 2. The maps need not preserve the trace. The part on entropies is for two channels. Without hypothesis and for every map: $\nu_r$ is also the supremum over all input states |
| Lemma 6.1, Theorem 1.3 (1) | `theorem_1_3_superadditivity` | V, output or environment dimension ≤ 2. Without hypothesis and for every channel: $\widehat S_{\mathcal N}(\rho)=E_F(V\rho V^*)=\widehat S_{\mathcal N^c}(\rho)$ |
| Theorem 1.3 (2) | `theorem_1_3_capacity` | V, output or environment dimension ≤ 2. Without hypothesis and for every channel: the coding theorem $C(\mathcal M)=\lim_n n^{-1}\chi(\mathcal M^{\otimes n})$ |
| Theorem 1.3 (3), Appendix D.1 | `theorem_1_3_energy_constrained` | V, output or environment dimension ≤ 2, H and H' Hermitian, E and E' at least their least eigenvalues. Equality is allowed |
| Theorem 1.4 | `theorem_1_4` | V, `BeigiSuperadditivity` and `MosonyiOgawaRadius`, output or environment dimension ≤ 2, α > 1. The exponent also has `StrongConverseExponentTheorem`, for rates R ≥ 0 |
| Theorem 1.5 (1), (2) | `theorem_1_5_multiplicativity` | V, dim A ≤ 2, 1 ≤ r ≤ ∞. Without hypothesis and for every state: the suprema $L_r$ and $F_{\mathrm{sep}}$ are maxima, and $L_\infty=F_{\mathrm{sep}}$ |
| Theorem 1.5 (3) | `theorem_1_5_dilution` | dim A ≤ 2. The right derivative at 0 has no hypothesis, the exponent has V and rates R ≥ 0. The general formula of Gao and Adesso is not used |
| Theorem 1.6 | `theorem_1_6` | V and `ParallelCostTheorem`, input or output dimension ≤ 2. Without hypothesis and for every channel: the supremum of $E_F((\mathcal N\otimes I)(\psi))$ is a maximum |
| Theorem 1.7 (1) | `theorem_1_7_superadditivity` | V, dim A ≤ 2, the other spaces are separable |
| Theorem 1.7 (2) | `theorem_1_7_cost` | V and `DilutionCostTheorem`, dim A ≤ 2, the other spaces are separable. For the product one marginal entropy of σ is finite |
| Theorem 1.7 (3) | `theorem_1_7_norm_roof` | dim A ≤ 2, the other spaces are separable, 1 ≤ r ≤ ∞. The continuity has no hypothesis, the product formula and the exponent for rates R ≥ 0 have V |
| Theorem 1.8 | `theorem_1_8` | no hypothesis. The inequalities hold for 5 ≤ r ≤ ∞, the values of the norms for 1 ≤ r ≤ ∞ |

**Kraus rank.** The Kraus rank of a map is the least environment dimension of a Stinespring operator. All quantities in the theorems depend on the map only. So "Kraus rank at most 2" in the paper is "environment dimension of V at most 2" here, for a suitable V. This step is not formalized.

**Maxima.** Where the paper writes a maximum over decompositions, input vectors or separable states, the definition in Lean is a supremum. Theorems 1.5 and 1.6 say that it is attained (`IsGreatest`). The proofs are in `Maxima.lean`, also that the infimum $E_F$ is attained.

## How the proofs go

1. **Two bases that fit together (`Matching.lean`).** For a qubit A the state on $AB$ is given by two matrices $U_0,U_1$. A basis of B due to Fuchs and Caves and a unitary from a polar decomposition give a 2 × 2 matrix G that controls entropies and norms from both sides. This is `proposition_3_4`.
2. **From norms to entropies (`TwoRowAnalysis.lean`, `EntanglementOfFormation.lean`).** Vuong's inequality for exponents near 2 has a right derivative, and this derivative is `proposition_4_1`. Decompositions into pure states give Theorem 1.1.
3. **All orders (`SchattenMultiplicativity.lean`).** The same two bases and Vuong's inequality for every order give Theorem 1.2, also for maps that do not preserve the trace.
4. **Channels (`HolevoClassicalCapacity.lean`, `SandwichedRenyi.lean`, `FullRank.lean`).** The convex closure of the output entropy is the entanglement of formation of $V\rho V^*$, which gives Theorem 1.3. The sandwiched quantities are output norms of filtered maps, which gives Theorem 1.4. `FullRank.lean` shows that full-rank states σ are enough, formula (6.16).
5. **Roofs (`ConcaveRoofDuality.lean`, `ConcaveRoofAndSimCost.lean`).** A dual description of $L_r$ by witnesses H turns multiplicativity of $L_r$ into Theorem 1.2 for maps that belong to H.
6. **Codes (folder `Coding`).** Achievability: random codes of product states, typical projections and a sequential decoder. The words are drawn only from those that keep the budget. So no codeword is removed afterwards, which is simpler than the paper's proof. Converse: Holevo's bound. A code for blocks of k uses gives the regularized formula for every channel.
7. **Separable spaces (folder `Separable`).** Lower semicontinuity of $E_F^c$ and continuity of $L_r$ by limits of finite ensembles, then Theorems 1.1 and 1.5 for finite blocks. The converse of the dilution exponent bounds the overlap of a protocol's output with vectors, and the achievability prepares mixtures of vectors of small Schmidt rank.
8. **Dimension three (`WernerHolevoSharpness.lean`).** Explicit matrices.

Eight files are adapted from two public libraries under the Apache License 2.0. Their headers and `../NOTICE` name the source.

## What is not covered

- **The remark after Theorem 1.7**, that $E_F^c$ is the roof over countable ensembles, a cited theorem of Ma, Shirokov and Zhang.
- **The remark after the proof of Theorem 1.4**, that the exponent is 0 exactly for rates up to $\chi(\mathcal N)$.
- **Remark A.2**, an example with a qutrit.
- **The numbers in the captions of Figures 1 and 4**, $r_0\approx4.78$ and the exact two-copy norm.
- **Steps that only the paper's own argument needs**, for example that $t\mapsto-\log L_{1/(1-t)}(\rho)$ is concave.
- **Proved in the library, not among the compared statements:** Propositions 3.4 and 4.1, Lemma 5.1, the derivatives of Section 4, Lemma A.1, formula (6.16), and the separable fidelity on separable Hilbert spaces (Appendix B.3).

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
