# What to Read — Guide to `QubitAdditivity`

This document is a concise reader's guide to the Lean 4 formalization of the 10 statement-locked headline declarations from Dave Goel, *One Qubit Breaks the Infinite-Copy Bottleneck in Quantum Information* (December 14, 2026).

---

## 1. Where to Start

1. **`lean/QubitAdditivity/Core.lean`** — Read this first. Every finite-dimensional mathematical object used in the 10 headline theorem statements is defined concretely here over complex matrices (`Matrix (Fin d) (Fin d) ℂ`), together with the single external matrix-analytic hypothesis `VuongTwoRowCompression`, **five operational records** (`EntanglementCostRegularization`, `HolevoCodingInterface`, `SandwichedRenyiInterface`, `DilutionExponentInterface`, `ParallelSimCostInterface`), and **one abstract record** (`SeparableHilbertSystem`).
2. **`comparator/Challenge.lean`** — Contains the exact, self-contained statements of all 10 headline declarations in one file (with 10 intentional `sorry` bodies, verified definitionally equal to the zero-`sorry` proofs in `QubitAdditivity` by Lake Comparator).
3. **`lean/CLAIM_MAP.tsv`** — Maps each targeted section, lemma, proposition, remark, and theorem of the paper to its Lean declaration and module.

---

## 2. Concrete Finite-Dimensional Definitions (`Core.lean`)

All finite-dimensional theorems are stated directly over concrete matrices without abstracting away the linear algebra:

- **States & tensor operations:** `pureProj`, `isUnitVec`, `IsDensityMatrix` (`ρ.PosSemidef ∧ ρ.trace = 1`), `ptraceR`, `ptraceL`, `swapBipartite`, `marginalAB`, `marginalA'B'`, `bipartiteTensor`, `bipartiteTensorFin`, `bipartiteTensorPow`.
- **Spectral calculus & Schatten norms:** `hermEigenvalues` (via Mathlib's `Matrix.IsHermitian.eigenvalues`), functional-calculus powers `psdPower s A` (supported strictly on `supp(A)` so `0^s = 0` for `s ≤ 0`), `schattenNorm p X` (`1 ≤ p < ∞`, defined via singular values `√λ_i(Xᴴ X)`), `schattenInftyNorm X` (`sup_i √λ_i(Xᴴ X)`).
- **Entropies & entanglement measures:** `vnEntropy` (`S(ρ) = -∑ λ_i log λ_i`, in nats), `renyiEntropy r ρ`, `minRenyiEntropy ρ` (`S_∞(ρ) = -log ‖ρ‖_∞`), `entanglementOfFormation` (`E_F(ρ)`, infimum over finite pure-state decompositions `IsPureDecomp`), `concaveRoofL r ρ` and `concaveRoofLInfty ρ` (`L_r(ρ)` for `1 ≤ r ≤ ∞`), `IsSeparable`, `uhlmannSqFidelity` (`‖√ρ √τ‖_1²`), `sepFidelity` (`F_sep(ρ)`), `logGeomEntanglement` (`E_G^{log}(ρ) = -log F_sep(ρ)`), `geomEntanglement` (`E_G(ρ) = 1 - F_sep(ρ)`).
- **Quantum channels (Stinespring form):** A completely positive (CP) map `N : M_{dIn} → M_{dOut}` is represented by its Stinespring operator `V : Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ`, with `cpApply V X = Tr_E(V X Vᴴ)`, complementary map `cpComp V X = Tr_Out(V X Vᴴ)`, and trace preservation `IsCPTP V ↔ Vᴴ * V = 1`. To interpret the Kraus-rank-at-most-2 branch (`dE ≤ 2`), choose a minimal Stinespring dilation where `dE = Kraus rank(N)`.
- **Channel quantities:** `nuR r V` (`ν_r(N)`), `nuInfty V` (`ν_∞(N)`), `minOutputEntropy V` (`S_{1,min}(N)`), `minOutputRenyi r V` (`S_{r,min}(N)` for `1 < r < ∞`), `minOutputRenyiInfty V` (`S_{∞,min}(N)`), `outputEntropyRoof V ρ` (`Ŝ_N(ρ)`), `holevoAt V ρ`, `holevoCap V` (`χ(N)`), `minEig H`, `additiveHam H H'` (`H ⊗ I + I ⊗ H'`), `additiveHamFin`, `additiveHamPow`, `holevoCapConstrained V H E` (`χ(N; H, E)`), `channelWithRef V ρ`, `maxChannelEoF V` (`E_F(N)`), `dualFilterStinespring H`, and `sandwichedRenyiDivFullRank α ρ σ` (`D̃_α(ρ ‖ σ)` for full-rank `σ > 0`).
- **Explicit sharpness & boundary objects:** `gramMatrixG`, `reducedRhoAB`, `eps3`, `wernerHolevoV`, `wernerHolevoChannel` (`W_3`), `antisymmetricState` (`ρ_as`), and `remark72QutritV` (qutrit channel `N(X) = ½ X + ½ U X U*` with Choi rank `2` and maximally mixed marginals `I_3 / 3`).

---

## 3. Theorem-by-Theorem Walkthrough

### Unconditional Building Blocks & Sharpness (Targets 1–4)

1. **`sec3_fuchs_caves_and_polar_matching` (`Matching.lean`) — Unconditional.**
   Proves Lemmas 3.1–3.3 and Proposition 3.4 for arbitrary `dB, dC : ℕ` and arbitrary `U0, U1 : Matrix (Fin dB) (Fin dC) ℂ` (including zero matrices and singular marginals):
   - Trace-norm identity `‖U₀ᴴ U₁‖₁ = ‖√P₀ √P₁‖₁`, `G ≥ 0`, `Tr(G) = Tr(P₀) + Tr(P₁)`;
   - Existence of a Fuchs–Caves unitary `U_B` whose nonnegative `2 × dB` matrix `X_{ij} = √⟨b_j, P_i b_j⟩` satisfies `X Xᴴ = G`;
   - Existence of a polar-unitary purifier basis `U_C` and phases `φ_k` giving unrotated vectors `z_k` with `∑ |z_k⟩⟨z_k| = ρ_{AB}` and `∑ D_k (Tr_B |z_k⟩⟨z_k|) D_kᴴ = G`;
   - Proposition 3.4: if `Tr(G) = 1`, `E_F(ρ_{AB}) ≤ S(G)`; and for all `1 ≤ r ≤ ∞`, `‖G‖_r ≤ ∑_k ‖Tr_B |z_k⟩⟨z_k|‖_r = ∑_k ‖Tr_A |z_k⟩⟨z_k|‖_r`.

2. **`sec4_sec5_two_row_monotonicity_and_derivative` (`TwoRowAnalysis.lean`) — Unconditional.**
   Proves entrywise monotonicity of `‖X‖_{2r}` and `‖X‖_∞` for nonnegative `2 × N` matrices (Lemma 5.1 / Section 4), the uniform Taylor remainder bound `|(x^r - x)/(r - 1) - x log x| ≤ (2/e^2)(r - 1)` for `x ∈ [0, 1]` and `r > 1` (Eq. (4.7)), and the eigenvalue-free right-derivative limits at `r → 1⁺` for `2 × 2` PSD matrices and single-branch Rényi entropies (Eqs. (4.8)–(4.9)).

3. **`sec7_concave_roof_duality_and_fidelity` (`ConcaveRoofDuality.lean`) — Unconditional.**
   Proves Lemma 7.1 (Hahn–Banach dual witness representation of `L_r(ρ)` for `1 ≤ r ≤ ∞` via `PosDef` Hermitian `H` with `ν_r(Φ_H) ≤ 1`), exact equality `F_sep(ρ) = L_∞(ρ)` for all finite-dimensional bipartite states (Eq. (7.7)), the binary-simplex upper bound `-log L_{1/(1-t)}(ρ) ≤ t E_F(ρ)`, and the exact right-derivative limit `lim_{t → 0⁺} (-log L_{1/(1-t)}(ρ))/t = E_F(ρ)` for `dim A ≤ 2` (Eq. (7.11) / finite-dimensional Eq. (8.11)).

4. **`thm8_werner_holevo_sharpness` (`WernerHolevoSharpness.lean`) — Unconditional.**
   Proves Theorem 1.8 (Section 9) unconditionally for the explicit `3 × 3` Werner–Holevo channel `W_3` and normalized antisymmetric state `ρ_as`: `IsCPTP wernerHolevoV`, closed form `W_3(X) = ½((Tr X) I_3 - X^T)`, `IsDensityMatrix antisymmetricState`, and strict violation of multiplicativity `ν_r(W_3 ⊗ W_3) ≥ 1/3 > ν_r(W_3)^2` and `L_r(ρ_as ⊗ ρ_as) ≥ 1/3 > L_r(ρ_as)^2` for all `5 ≤ r ≤ ∞` (via the explicit 9-element Weyl decomposition in the proof).

### Deductions from `VuongTwoRowCompression` & Typed Interface Records (Targets 5–10)

5. **`thm1_strong_superadditivity_and_cost` (`EntanglementOfFormation.lean`).**
   - *From `VuongTwoRowCompression` alone (`dA ≤ 2`):* Proposition 4.1 (pure-state strong superadditivity), Theorem 1.1(1) (mixed-state strong superadditivity `E_F(ρ_{AA'BB'}) ≥ E_F(ρ_{AB}) + E_F(ρ_{A'B'})`), and Theorem 1.1(2) (strong additivity `E_F(ρ ⊗ σ) = E_F(ρ) + E_F(σ)`).
   - *With `EntanglementCostRegularization` (`[HHT01, Thm. 1]`):* Theorem 1.1(3) (`E_C(ρ) = E_F(ρ)` and `E_C(ρ ⊗ σ) = E_F(ρ) + E_C(σ)`).

6. **`thm2_all_order_schatten_multiplicativity` (`SchattenMultiplicativity.lean`) — `VuongTwoRowCompression` alone.**
   - Theorem 1.2(1): For any (possibly non-trace-preserving, including zero) CP map `V` with `dOut ≤ 2 ∨ dE ≤ 2` and any CP map `W`, `nuR r (cpTensor V W) = nuR r V * nuR r W` (`1 ≤ r < ∞`) and `nuInfty (cpTensor V W) = nuInfty V * nuInfty W` (and likewise for `cpTensorFin`).
   - Theorem 1.2(2): For CPTP channels with `0 < dIn, dIn'`, strong additivity of `minOutputRenyi r` (`1 < r < ∞`), `minOutputEntropy` (`r = 1`), and `minOutputRenyiInfty` (`r = ∞`).

7. **`thm3_holevo_and_classical_capacity` (`HolevoClassicalCapacity.lean`).**
   - *From `VuongTwoRowCompression` alone:* Lemma 6.1 for the channel identity `outputEntropyRoof V ρ = entanglementOfFormation (V * ρ * Vᴴ)` (without a separate equality for the complementary channel); and for CPTP channels `V, W` with `dB ≤ 2 ∨ dE ≤ 2` (output or environment dimension at most `2`) and `0 < dA, dA'`: pointwise output-entropy superadditivity `outputEntropyRoof V (ptraceR ρ) + outputEntropyRoof W (ptraceL ρ) ≤ outputEntropyRoof (cpTensor V W) ρ`, fixed-barycenter Holevo subadditivity `holevoAt (cpTensor V W) ρ ≤ holevoAt V (ptraceR ρ) + holevoAt W (ptraceL ρ)`, unconstrained Holevo additivity `holevoCap (cpTensor V W) = holevoCap V + holevoCap W` (and `cpTensorFin`), and energy-constrained budget splitting for Hermitian observables `H, H'` with `minEig H ≤ E` and `minEig H' ≤ E'` under the tensor-sum Hamiltonian `additiveHam H H'` (`H ⊗ I + I ⊗ H'`):
     `holevoCapConstrained (cpTensor V W) (additiveHam H H') (E + E') = sSup { u | ∃ E1 E2, minEig H ≤ E1 ∧ minEig H' ≤ E2 ∧ E1 + E2 ≤ E + E' ∧ u = holevoCapConstrained V H E1 + holevoCapConstrained W H' E2 }` (Eq. (1.8)).
   - *With `HolevoCodingInterface` (`[Hol98]` + §6.1 operational bridge):* Theorem 1.3(2)–(3) (`hc.C V = holevoCap V`, `hc.C (cpTensorFin V W) = holevoCap V + hc.C W`, and `hc.CE V H E = holevoCapConstrained V H E` for Hermitian `H` with `minEig H ≤ E`).

8. **`thm4_sandwiched_renyi_and_strong_converse` (`SandwichedRenyi.lean`).**
   For CPTP channels `V, W` with `dB ≤ 2 ∨ dE ≤ 2` (output or environment dimension at most `2`) and `0 < dA, dA'`, combines concrete Theorem 1.2 applied to output-filtered non-TP CP maps `Φ_{σ_1}` with `SandwichedRenyiInterface` (`[MO17, Prop. IV.2 & Lem. III.26(1)]`, `[Bei13, Thms. 11–12]`, `[CT26, Thm. 5]`) to prove Theorem 1.4: one-shot strong additivity `sr.chiStar α (cpTensorFin V W) = sr.chiStar α V + sr.chiStar α W` for all `α > 1`, single-letter regularized capacity `sr.CAlpha α V = sr.chiStar α V` and `sr.CAlpha α (cpTensorFin V W) = sr.chiStar α V + sr.CAlpha α W`, and for all `R ≥ 0` the single-letter strong-converse exponent `sr.Esc R V = sSup { ((β - 1)/β)(R - sr.chiStar β V) | 1 < β }` with vanishing `sr.Esc R V = 0` for `R ≤ holevoCap V`.

9. **`thm5_thm6_concave_roof_and_sim_cost` (`ConcaveRoofAndSimCost.lean`).**
   - *From `VuongTwoRowCompression` alone (`dA ≤ 2`):* Theorem 1.5(1)–(2) (the two roofs `concaveRoofL r` and `concaveRoofLInfty` on both tensor indexings `bipartiteTensor ρ σ` and `bipartiteTensorFin ρ σ`, plus `sepFidelity`, `logGeomEntanglement`, and `geomEntanglement` on `bipartiteTensor ρ σ`) via Lemma 7.1 and Theorem 1.2.
   - *With `DilutionExponentInterface` (`[GA26]`, `dA ≤ 2`):* Theorem 1.5(3) (for all `R ≥ 0`, the single-letter LOCC dilution strong-converse exponent with sharp threshold at `entanglementOfFormation ρ` and `dil.Edil ρ 0 = logGeomEntanglement ρ`).
   - *With `ParallelSimCostInterface` (`[BBCW13, Thm. 12 & Cor. 17]` + `[HHT01]`):* Theorem 1.6 (for CPTP channels with `dA ≤ 2 ∨ dB ≤ 2` — input or output dimension at most `2` — and `0 < dA, dC`: `ps.ECpar V = maxChannelEoF V` and `ps.ECpar (cpTensorFin V W) = ps.ECpar V + ps.ECpar W`).
   - *Unconditional:* Remark 7.2 witness `remark72QutritV` (`IsCPTP`, Choi matrix has `rank = 2`, both Choi marginals equal `(1/3) I_3` of rank `3`).

10. **`thm7_separable_hilbert_extension` (`InfiniteDimExtension.lean`).**
    - *Abstract deduction from `SeparableHilbertSystem` (`[Shi10]`, `[YKHL25]`, `[GA26]`, finite-rank truncations):* Theorem 1.7(1) (strong superadditivity and strong additivity of `E_F^c` in `[0, +∞]`), Theorem 1.7(2) (`E_C = E_{C,→} = E_{C,←} = E_F^c` and product cost `E_C(ρ ⊗ σ) = E_F^c(ρ) + E_C(σ)` under `hasFiniteMarginalEntropy σ`), and Theorem 1.7(3) (`L_r` multiplicativity along the supplied truncation convergence hypotheses, single-letter dilution exponent Eq. (8.10), and sharp threshold at `E_F^c(ρ)`). Full trace-norm continuity on concrete infinite-dimensional state spaces is outside this theorem.
    - *Consistency:* Includes an explicit unconditional proof of `Nonempty SeparableHilbertSystem` witnessing that the interface fields are mutually consistent.

---

## 4. Explicit Disclosure of Typed Interface Boundaries

To keep the formalization transparent and faithful to the paper's external dependencies, we summarize what is proved from scratch in Lean vs. supplied via the `VuongTwoRowCompression` hypothesis, the **five operational records**, and the **one abstract record** in `Core.lean`:

| Hypothesis / Record | Role in Paper | What Is Supplied vs. Proved in Lean |
|---|---|---|
| `VuongTwoRowCompression` | `[Vuo26, Thm. 1.1, (1.2), §9.8]` | Single external matrix-analytic input: upper branch `p = 2r ≥ 2` (`1 ≤ r ≤ ∞`) of Vuong's two-row Schatten norm compression inequality. Every concrete finite-dimensional matrix proof in Theorems 1.1(1)–(2), 1.2, 1.3(1) + Holevo additivity/budget splitting, and 1.5(1)–(2) is proved from this single `Prop`. |
| `EntanglementCostRegularization` | `[HHT01, Thm. 1]` | Operational record supplying asymptotic regularization `E_C(ω) = lim n⁻¹ E_F(ω^{⊗ n})`. Lean deduces `E_C(ρ) = E_F(ρ)` and `E_C(ρ ⊗ σ) = E_F(ρ) + E_C(σ)` from concrete Theorem 1.1(2). |
| `HolevoCodingInterface` | `[Hol98]` + §6.1 operational bridge | Operational record supplying unconstrained HSW regularization `C(V) = lim n⁻¹ χ(V^{⊗ n})`, energy-constrained weak converse with additive block-length Hamiltonian `additiveHamPow H (n + 1)`, ground-subspace achievability (`E = minEig H`), and strict-slack achievability (`E - δ`). Lean deduces `C(V) = holevoCap V`, additivity of `C`, and `CE V H E = holevoCapConstrained V H E` via ground-state mixing and a limit of affine bounds. |
| `SandwichedRenyiInterface` | `[MO17]`, `[Bei13]`, `[CT26]` | Operational record supplying the full-rank radius representation `χ_α^*(V) = inf_{σ > 0} sup_ρ D̃_α(V(ρ) ‖ σ)` (incorporating the paper's full-rank reduction Eq. (6.16)), tensor superadditivity of `χ_α^*`, monotonicity `χ ≤ χ_α^*`, regularized capacity limit `C_α`, and Cheng–Tomamichel strong-converse formula. Lean proves subadditivity `χ_α^*(V ⊗ W) ≤ χ_α^*(V) + χ_α^*(W)` concretely via Theorem 1.2 on `Φ_{σ_1}`, combines it with the supplied superadditivity for one-shot additivity, and collapses `C_α` and `E_{sc,c}` to single-letter form. |
| `DilutionExponentInterface` | `[GA26]` | Operational record supplying the regularized intercept `a(t)` (`0 ≤ t ≤ 1`, separate `t = 1` endpoint for `concaveRoofLInfty`) and `Edil ρ R = sup_{t ∈ [0,1]} (a(t) - t R)`. Lean proves `a(t) = -log L_{1/(1-t)}(ρ)` from concrete Theorem 1.5(1) and derives the sharp threshold at `entanglementOfFormation ρ` from concrete `sec7_concave_roof_duality_and_fidelity`. |
| `ParallelSimCostInterface` | `[BBCW13]` + `[HHT01]` | Operational record supplying regularized `ECpar`, single-copy sandwich `EC((N ⊗ id)(ψ)) ≤ ECpar(N) ≤ maxChannelEoF(N)`, and parallel subadditivity. Lean proves `ECpar(N) = maxChannelEoF(N)` and strong additivity from concrete Theorem 1.1 for channels with `dA ≤ 2 ∨ dB ≤ 2`. |
| `SeparableHilbertSystem` | `[Shi10]`, `[YKHL25]`, `[GA26]` | Abstract record packaging finite-rank local truncation inequalities, lower semicontinuity of `E_F^c`, `[YKHL25]` regularization, two-sided finite multiplicativity of `L_r`, convergence along truncation sequences, binary-simplex Jensen bound and right derivative at `0`, and `[GA26]` regularized dilution intercept. Lean derives the abstract Theorem 1.7 conclusions (including the one-sided truncation trick for misaligned finite-entropy partner marginals) and proves `Nonempty SeparableHilbertSystem`. **Full trace-norm continuity and concrete infinite-dimensional state/operator spaces are explicitly outside this result.** |

The five operational records (`EntanglementCostRegularization`, `HolevoCodingInterface`, `SandwichedRenyiInterface`, `DilutionExponentInterface`, `ParallelSimCostInterface`) quantify universally over concrete finite-dimensional matrix functions in all dimensions and represent cited external operational coding/regularization theorems; they are carried as explicit theorem hypotheses rather than Lean axioms and are not claimed to be proved from scratch inside this repository.
