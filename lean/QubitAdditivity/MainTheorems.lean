/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import QubitAdditivity.Maxima
public import QubitAdditivity.Separable.FiniteDimension
public import QubitAdditivity.Separable.SeparableFidelity
public import QubitAdditivity.Coding.CodingTheorem
public import QubitAdditivity.Coding.StrongConverse
public import QubitAdditivity.Simulation

/-!
# The main theorems

The statements of Theorems 1.1 to 1.8 are those of `RegistryChallenge.lean`. Propositions 3.4 and 4.1
come first. They are not among the compared statements.
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder ENNReal Topology
open Filter

/-- **Lemmas 3.1 to 3.3 and Proposition 3.4.** For coefficient matrices `U_0, U_1` of a vector
`|0⟩ ⊗ |u_0⟩ + |1⟩ ⊗ |u_1⟩` let `P_i = U_i U_i*`, let `G` be the matrix (3.4), and let `ρ_{AB}` be
the reduced operator (3.2).
1. `‖U_0* U_1‖_1 = ‖√P_0 √P_1‖_1`, `G ≥ 0` and `Tr G = Tr P_0 + Tr P_1`.
2. There is an orthonormal basis `b_j` such that the matrix `X_{ij} = √⟨b_j, P_i b_j⟩` satisfies
   `X X* = G`.
3. There are a unitary on `C` and phases `φ_k` such that the vectors `z_k` satisfy
   `∑_k |z_k⟩⟨z_k| = ρ_{AB}` and `∑_k D_k Tr_B(|z_k⟩⟨z_k|) D_k* = G`.
4. `E_F(ρ_{AB}) ≤ S(G)` if `Tr G = 1`, and `‖G‖_r ≤ ∑_k ‖Tr_B |z_k⟩⟨z_k|‖_r` for `1 ≤ r ≤ ∞`, where
   the two reduced operators of `z_k` have the same norm. -/
theorem proposition_3_4 :
    ∀ (dB dC : ℕ) (U0 U1 : Matrix (Fin dB) (Fin dC) ℂ),
      let P0 := U0 * U0ᴴ
      let P1 := U1 * U1ᴴ
      let G := gramMatrixG U0 U1
      let ρAB := reducedRhoAB U0 U1
      -- Lemma 3.1
      schattenNorm 1 (U0ᴴ * U1) =
        schattenNorm 1 (psdPower (1 / 2) P0 * psdPower (1 / 2) P1) ∧
      G.PosSemidef ∧
      G.trace = P0.trace + P1.trace ∧
      -- Lemma 3.2
      (∃ UB : Matrix (Fin dB) (Fin dB) ℂ,
        UBᴴ * UB = 1 ∧
        let X : Matrix (Fin 2) (Fin dB) ℂ := fun i j =>
          let b : Fin dB → ℂ := fun m => UB m j
          let Pi := if i.val = 0 then P0 else P1
          (Real.sqrt (star b ⬝ᵥ (Pi *ᵥ b)).re : ℂ)
        X * Xᴴ = G) ∧
      -- Lemma 3.3 and Proposition 3.4
      (∃ (UC : Matrix (Fin dC) (Fin dC) ℂ) (φ : Fin dC → ℝ),
        UCᴴ * UC = 1 ∧
        let z : Fin dC → Fin 2 × Fin dB → ℂ := fun k p =>
          let v : Fin dC → ℂ := fun m => UC m k
          if p.1.val = 0 then (U0 *ᵥ v) p.2 else (U1 *ᵥ v) p.2
        let D : Fin dC → Matrix (Fin 2) (Fin 2) ℂ := fun k =>
          !![1, 0; 0, Complex.exp (Complex.I * (φ k : ℂ))]
        (∑ k : Fin dC, pureProj (z k) = ρAB) ∧
        (∑ k : Fin dC, D k * ptraceR (pureProj (z k)) * (D k)ᴴ = G) ∧
        (G.trace = 1 → entanglementOfFormation ρAB ≤ vnEntropy G) ∧
        (∀ r : ℝ, 1 ≤ r →
          schattenNorm r G ≤ ∑ k : Fin dC, schattenNorm r (ptraceR (pureProj (z k))) ∧
          ∀ k : Fin dC,
            schattenNorm r (ptraceR (pureProj (z k))) =
              schattenNorm r (ptraceL (pureProj (z k)))) ∧
        (schattenInftyNorm G ≤ ∑ k : Fin dC, schattenInftyNorm (ptraceR (pureProj (z k))) ∧
          ∀ k : Fin dC,
            schattenInftyNorm (ptraceR (pureProj (z k))) =
              schattenInftyNorm (ptraceL (pureProj (z k))))) := by
  exact sec3_fuchs_caves_and_polar_matching

/-- **Proposition 4.1.** Given Vuong's inequality: `E_F(A:B)_ψ + E_F(A':B')_ψ ≤ S(ψ_{AA'})` for
every pure state `ψ` on `AA' : BB'` with `dim A ≤ 2`. -/
theorem proposition_4_1 (hVuong : VuongTwoRowCompression) :
    ∀ (dA dB dA' dB' : ℕ) (ψ : (Fin dA × Fin dA') × (Fin dB × Fin dB') → ℂ),
      dA ≤ 2 → isUnitVec ψ →
      entanglementOfFormation (marginalAB (pureProj ψ)) +
        entanglementOfFormation (marginalA'B' (pureProj ψ)) ≤ vnEntropy (ptraceR (pureProj ψ)) := by
  exact (thm1_strong_superadditivity_and_cost hVuong).1

/-- **Theorem 1.1.** Given Vuong's inequality, for `dim A ≤ 2`:
1. strong superadditivity `E_F(AA':BB') ≥ E_F(A:B) + E_F(A':B')` for every state on `AA' : BB'`;
2. strong additivity `E_F(ρ ⊗ σ) = E_F(ρ) + E_F(σ)` for all states `ρ` and `σ`;
3. given also cited input 4, `E_C(ρ) = E_F(ρ)` and `E_C(ρ ⊗ σ) = E_F(ρ) + E_C(σ)` for all states `ρ`
   and `σ`, where `E_C` is the entanglement cost for each of the three classes `c` of protocols. -/
theorem theorem_1_1 (hVuong : VuongTwoRowCompression) :
    (∀ (dA dB dA' dB' : ℕ) (ρ : Matrix ((Fin dA × Fin dA') × (Fin dB × Fin dB'))
        ((Fin dA × Fin dA') × (Fin dB × Fin dB')) ℂ),
      dA ≤ 2 → IsDensityMatrix ρ →
      entanglementOfFormation (marginalAB ρ) + entanglementOfFormation (marginalA'B' ρ) ≤
        entanglementOfFormation ρ) ∧
    (∀ (dA dB dA' dB' : ℕ) (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
      (σ : Matrix (Fin dA' × Fin dB') (Fin dA' × Fin dB') ℂ),
      dA ≤ 2 → IsDensityMatrix ρ → IsDensityMatrix σ →
      entanglementOfFormation (bipartiteTensor ρ σ) =
        entanglementOfFormation ρ + entanglementOfFormation σ ∧
      (DilutionCostTheorem → ∀ c : Communication,
        dilutionCost c ρ = ENNReal.ofReal (entanglementOfFormation ρ) ∧
        dilutionCost c (bipartiteTensor ρ σ) =
          ENNReal.ofReal (entanglementOfFormation ρ) + dilutionCost c σ)) :=
  ⟨(theorem_1_1_formula hVuong).1, fun dA dB dA' dB' ρ σ hdA hρ hσ =>
    ⟨(theorem_1_1_formula hVuong).2.1 dA dB dA' dB' ρ σ hdA hρ hσ, fun hCost c =>
      ⟨dilutionCost_eq_entanglementOfFormation hVuong hCost hdA hρ c,
        dilutionCost_tensor_finite hVuong hCost hdA hρ hσ c⟩⟩⟩

/-- **Theorem 1.2.** For every completely positive map `N`, `ν_r(N)` is also the supremum of
`‖N(ρ)‖_r` over all states `ρ`, `1 ≤ r ≤ ∞`. Given Vuong's inequality, let `V` represent a
completely positive map `N` with output dimension at most `2` or environment dimension at most `2`
(a map of Kraus rank at most `2` has such a `V`), and let `W` represent any completely positive map
`M`. Then `ν_r(N ⊗ M) = ν_r(N) ν_r(M)` for all `1 ≤ r ≤ ∞`, and if `N` and `M` are channels, the
minimum output Rényi entropies of all orders `1 ≤ r ≤ ∞` are additive. Input dimensions are at least
`1`. -/
theorem theorem_1_2 :
    (∀ (dIn dOut dE : ℕ) (V : Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ), 0 < dIn →
      (∀ r : ℝ, 1 ≤ r →
        IsLUB { u : ℝ | ∃ ρ, IsDensityMatrix ρ ∧ u = schattenNorm r (cpApply V ρ) } (nuR r V)) ∧
      IsLUB { u : ℝ | ∃ ρ, IsDensityMatrix ρ ∧ u = schattenInftyNorm (cpApply V ρ) } (nuInfty V)) ∧
    (VuongTwoRowCompression →
      ∀ (dIn dOut dE dIn' dOut' dE' : ℕ) (V : Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ)
        (W : Matrix (Fin dOut' × Fin dE') (Fin dIn') ℂ),
        (dOut ≤ 2 ∨ dE ≤ 2) → 0 < dIn → 0 < dIn' →
        (∀ r : ℝ, 1 ≤ r → nuR r (cpTensor V W) = nuR r V * nuR r W) ∧
        nuInfty (cpTensor V W) = nuInfty V * nuInfty W ∧
        (IsCPTP V → IsCPTP W →
          (∀ r : ℝ, 1 < r →
            minOutputRenyi r (cpTensor V W) = minOutputRenyi r V + minOutputRenyi r W) ∧
          minOutputEntropy (cpTensor V W) = minOutputEntropy V + minOutputEntropy W ∧
          minOutputRenyiInfty (cpTensor V W) = minOutputRenyiInfty V + minOutputRenyiInfty W)) := by
  refine ⟨fun dIn dOut dE V hdIn => ⟨fun r hr => isLUB_nuR V hdIn hr, isLUB_nuInfty V hdIn⟩, ?_⟩
  intro hVuong dIn dOut dE dIn' dOut' dE' V W hdim hdIn hdIn'
  have h := thm2_all_order_schatten_multiplicativity hVuong dIn dOut dE dIn' dOut' dE' V W hdim
  exact ⟨fun r hr => (h.1 r hr).1, h.2.1.1, fun hV hW => h.2.2 hV hW hdIn hdIn'⟩

/-- **Lemma 6.1 and Theorem 1.3 (1).** For a channel `N` with Stinespring isometry `V` the convex
closure `Ŝ_N(ρ)` of the output entropy is `E_F(V ρ V*)`, and the complementary channel has the same
one. Given Vuong's inequality, for channels `N`, `M` and output or environment dimension of `N` at
most `2`: `Ŝ_{N⊗M}(ρ) ≥ Ŝ_N(ρ_A) + Ŝ_M(ρ_{A'})` and `χ(N ⊗ M, ρ) ≤ χ(N, ρ_A) + χ(M, ρ_{A'})` for
every input state, with equality in the second one for product states. -/
theorem theorem_1_3_superadditivity :
    (∀ (dA dB dE : ℕ) (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ) (ρ : Matrix (Fin dA) (Fin dA) ℂ),
      IsCPTP V → IsDensityMatrix ρ →
      outputEntropyRoof V ρ = entanglementOfFormation (V * ρ * Vᴴ) ∧
      outputEntropyRoof (complementary V) ρ = entanglementOfFormation (V * ρ * Vᴴ)) ∧
    (VuongTwoRowCompression →
      ∀ (dA dB dE dA' dB' dE' : ℕ) (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ)
        (W : Matrix (Fin dB' × Fin dE') (Fin dA') ℂ),
        IsCPTP V → IsCPTP W → (dB ≤ 2 ∨ dE ≤ 2) →
        (∀ ρ : Matrix (Fin dA × Fin dA') (Fin dA × Fin dA') ℂ, IsDensityMatrix ρ →
          outputEntropyRoof V (ptraceR ρ) + outputEntropyRoof W (ptraceL ρ) ≤
            outputEntropyRoof (cpTensor V W) ρ ∧
          holevoAt (cpTensor V W) ρ ≤ holevoAt V (ptraceR ρ) + holevoAt W (ptraceL ρ)) ∧
        (∀ (ρ : Matrix (Fin dA) (Fin dA) ℂ) (σ : Matrix (Fin dA') (Fin dA') ℂ),
          IsDensityMatrix ρ → IsDensityMatrix σ →
          holevoAt (cpTensor V W) (Matrix.kronecker ρ σ) = holevoAt V ρ + holevoAt W σ)) := by
  refine ⟨fun dA dB dE V ρ hV hρ => ?_, fun hVuong dA dB dE dA' dB' dE' V W hV hW hdim => ?_⟩
  · have h1 := outputEntropyRoof_eq_eof_stinespring V ρ hV hρ
    refine ⟨h1, ?_⟩
    rw [← h1]
    have hcomp : ∀ ψ : Fin dA → ℂ,
        vnEntropy (cpApply (complementary V) (pureProj ψ)) =
          vnEntropy (cpApply V (pureProj ψ)) := by
      intro ψ
      have hswap : cpApply (complementary V) (pureProj ψ) = ptraceL (pureProj (V *ᵥ ψ)) := by
        rw [cpApply_pureProj]; rfl
      rw [hswap, cpApply_pureProj, vnEntropy_ptraceR_eq_ptraceL]
    unfold outputEntropyRoof
    simp only [hcomp]
  · refine ⟨fun ρ hρ => holevoAt_subadd hVuong hV hW hdim ρ hρ, fun ρ σ hρ hσ => ?_⟩
    have hkr : IsDensityMatrix (Matrix.kronecker ρ σ) := by
      refine ⟨kronecker_posSemidef hρ.1 hσ.1, ?_⟩
      rw [sr_trace_kronecker, hρ.2, hσ.2, mul_one]
    have hR : ptraceR (Matrix.kronecker ρ σ) = ρ := by
      ext a1 a2
      simp only [ptraceR, Matrix.kronecker, Matrix.kroneckerMap_apply, ← Finset.mul_sum]
      change ρ a1 a2 * σ.trace = ρ a1 a2
      rw [hσ.2, mul_one]
    have hL : ptraceL (Matrix.kronecker ρ σ) = σ := by
      ext a1 a2
      simp only [ptraceL, Matrix.kronecker, Matrix.kroneckerMap_apply, ← Finset.sum_mul]
      change ρ.trace * σ a1 a2 = σ a1 a2
      rw [hρ.2, one_mul]
    have hle := (holevoAt_subadd hVuong hV hW hdim _ hkr).2
    rw [hR, hL] at hle
    exact le_antisymm hle (holevoAt_kronecker hV hW hρ hσ)

/-- **Theorem 1.3 (2) and the coding theorem.** For every channel `M` the capacity `C(M)` by codes
is the least upper bound of the achievable rates, and it is `lim_n n⁻¹ χ(M^{⊗n})`. Given Vuong's
inequality and output or environment dimension of `N` at most `2`: `χ(N ⊗ M) = χ(N) + χ(M)`,
`C(N) = χ(N)` and `C(N ⊗ M) = χ(N) + C(M)`. -/
theorem theorem_1_3_capacity :
    (∀ (dA dB dE : ℕ) (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ), IsCPTP V → 0 < dA →
      IsLUB { R : ℝ | IsAchievableRate V (fun _ _ => True) R } (operationalCapacity V) ∧
      Tendsto (fun n : ℕ => ((n + 1 : ℝ)⁻¹) * holevoCap (cpTensorPow V (n + 1))) atTop
        (𝓝 (operationalCapacity V))) ∧
    (VuongTwoRowCompression →
      ∀ (dA dB dE dA' dB' dE' : ℕ) (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ)
        (W : Matrix (Fin dB' × Fin dE') (Fin dA') ℂ),
        IsCPTP V → IsCPTP W → (dB ≤ 2 ∨ dE ≤ 2) → 0 < dA → 0 < dA' →
        holevoCap (cpTensor V W) = holevoCap V + holevoCap W ∧
        operationalCapacity V = holevoCap V ∧
        operationalCapacity (cpTensorFin V W) = holevoCap V + operationalCapacity W) := by
  refine ⟨fun dA dB dE V hV hdA => ?_, fun hVuong dA dB dE dA' dB' dE' V W hV hW hdim hdA hdA' => ?_⟩
  · rw [operationalCapacity_eq hV hdA]
    exact ⟨isLUB_achievableRates hV hdA, classicalCapacity_tendsto V hV hdA⟩
  · exact ⟨(theorem_1_3_capacity_formula.2 hVuong dA dB dE dA' dB' dE' V W hV hW hdim hdA hdA').1,
      operationalCapacity_additive hVuong hV hW hdim hdA hdA'⟩

/-- **Theorem 1.3 (3).** Given Vuong's inequality and output or environment dimension of `N` at most
`2`, for Hermitian `H, H'` and budgets `E ≥ λ_min(H)`, `E' ≥ λ_min(H')`: the energy-constrained
Holevo quantity of `N ⊗ M` is the best split of the budget, and `χ(N; H, E)` is the capacity
`C(N; H, E)`, the least upper bound of the rates of codes in which every codeword has at most the
energy `n E`, and the same for codes in which the mean over the messages has at most this energy. -/
theorem theorem_1_3_energy_constrained (hVuong : VuongTwoRowCompression) :
    ∀ (dA dB dE dA' dB' dE' : ℕ) (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ)
      (W : Matrix (Fin dB' × Fin dE') (Fin dA') ℂ)
      (H : Matrix (Fin dA) (Fin dA) ℂ) (H' : Matrix (Fin dA') (Fin dA') ℂ) (E E' : ℝ),
      IsCPTP V → IsCPTP W → (dB ≤ 2 ∨ dE ≤ 2) → 0 < dA → 0 < dA' →
      H.IsHermitian → H'.IsHermitian → minEig H ≤ E → minEig H' ≤ E' →
      holevoCapConstrained (cpTensor V W) (additiveHam H H') (E + E') =
        sSup { u : ℝ | ∃ E1 E2 : ℝ,
          minEig H ≤ E1 ∧ minEig H' ≤ E2 ∧ E1 + E2 ≤ E + E' ∧
          u = holevoCapConstrained V H E1 + holevoCapConstrained W H' E2 } ∧
      IsLUB { R : ℝ | IsAchievableRate V (fun _ C => C.MeetsBudget H E) R }
        (holevoCapConstrained V H E) ∧
      IsLUB { R : ℝ | IsAchievableRate V (fun _ C => C.MeetsMeanBudget H E) R }
        (holevoCapConstrained V H E) := by
  intro dA dB dE dA' dB' dE' V W H H' E E' hV hW hdim hdA hdA' hH hH' hE hE'
  refine ⟨(theorem_1_3_energy_formula hVuong dA dB dE dA' dB' dE' V W H H' E E' hV hW hdim hdA hdA'
    hH hH' hE hE').1, ?_, ?_⟩
  · exact (codingCapacity_eq_of_between hVuong hV hdim hdA hH hE (fun _ _ h => h)
      fun _ _ h => h.mean).1
  · exact (codingCapacity_eq_of_between hVuong hV hdim hdA hH hE (fun _ _ h => h.mean)
      fun _ _ h => h).1

/-- **Theorem 1.4.** Given Vuong's inequality and cited inputs 2 and 3, for channels `N`, `M` and
output or environment dimension of `N` at most `2`: `χ_α^*(N ⊗ M) = χ_α^*(N) + χ_α^*(M)` for
`α > 1`. Given all of this and cited input 5, for every rate `R ≥ 0` the best success probability of
codes for `N` with at least `⌈e ^ (n R)⌉` messages decays with the exponent
`sup_{α > 1} ((α - 1)/α)(R - χ_α^*(N))`. -/
theorem theorem_1_4 (hVuong : VuongTwoRowCompression) (hBeigi : BeigiSuperadditivity)
    (hRadius : MosonyiOgawaRadius) :
    ∀ (dA dB dE dA' dB' dE' : ℕ) (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ)
      (W : Matrix (Fin dB' × Fin dE') (Fin dA') ℂ),
      IsCPTP V → IsCPTP W → (dB ≤ 2 ∨ dE ≤ 2) → 0 < dA → 0 < dA' →
      (∀ α : ℝ, 1 < α →
        sandwichedHolevo α (cpTensorFin V W) = sandwichedHolevo α V + sandwichedHolevo α W) ∧
      (StrongConverseExponentTheorem → ∀ R : ℝ, 0 ≤ R →
        Tendsto (fun n : ℕ => -Real.log (bestSuccess V n R) / n) atTop
          (𝓝 (sSup { u : ℝ | ∃ α : ℝ, 1 < α ∧
            u = ((α - 1) / α) * (R - sandwichedHolevo α V) }))) :=
  fun dA dB dE dA' dB' dE' V W hV hW hdim hdA hdA' =>
    ⟨fun α hα => (((theorem_1_4_formula hVuong hBeigi hRadius.fullRank).2 dA dB dE dA' dB' dE' V W hV hW hdim
      hdA hdA').1 α hα).1, fun hExponent _ hR =>
      tendsto_bestSuccess hVuong hBeigi hRadius hExponent hV hdim hdA hR⟩

/-- **Theorem 1.5 (1) and (2).** For every state `ω` the suprema `L_r(ω)`, `1 ≤ r ≤ ∞`, and
`F_sep(ω)` are maxima, and `L_∞(ω) = F_sep(ω)`. Given Vuong's inequality, for all states `ρ` with
`dim A ≤ 2` and all states `σ`: `L_r(ρ ⊗ σ) = L_r(ρ) L_r(σ)` for `1 ≤ r ≤ ∞`, the maximal separable
fidelity is multiplicative, the logarithmic geometric measure is additive, and
`E_G(ρ ⊗ σ) = E_G(ρ) + E_G(σ) - E_G(ρ) E_G(σ)`. -/
theorem theorem_1_5_multiplicativity :
    (∀ (dA dB : ℕ) (ω : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ), IsDensityMatrix ω →
      (∀ r : ℝ, 1 ≤ r → IsGreatest { v : ℝ | ∃ k t ψ, IsPureDecomp ω k t ψ ∧
        v = ∑ j, t j * schattenNorm r (ptraceR (pureProj (ψ j))) } (concaveRoofL r ω)) ∧
      IsGreatest { v : ℝ | ∃ k t ψ, IsPureDecomp ω k t ψ ∧
        v = ∑ j, t j * schattenInftyNorm (ptraceR (pureProj (ψ j))) } (concaveRoofLInfty ω) ∧
      IsGreatest { u : ℝ | ∃ τ, IsSeparable τ ∧ u = uhlmannSqFidelity ω τ } (sepFidelity ω) ∧
      concaveRoofLInfty ω = sepFidelity ω) ∧
    (VuongTwoRowCompression →
      ∀ (dA dB dA' dB' : ℕ) (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
        (σ : Matrix (Fin dA' × Fin dB') (Fin dA' × Fin dB') ℂ),
        dA ≤ 2 → IsDensityMatrix ρ → IsDensityMatrix σ →
        (∀ r : ℝ, 1 ≤ r →
          concaveRoofL r (bipartiteTensor ρ σ) = concaveRoofL r ρ * concaveRoofL r σ) ∧
        concaveRoofLInfty (bipartiteTensor ρ σ) = concaveRoofLInfty ρ * concaveRoofLInfty σ ∧
        sepFidelity (bipartiteTensor ρ σ) = sepFidelity ρ * sepFidelity σ ∧
        logGeomEntanglement (bipartiteTensor ρ σ) = logGeomEntanglement ρ + logGeomEntanglement σ ∧
        geomEntanglement (bipartiteTensor ρ σ) =
          geomEntanglement ρ + geomEntanglement σ - geomEntanglement ρ * geomEntanglement σ) := by
  refine ⟨fun dA dB ω hω => ⟨fun r hr => isGreatest_concaveRoofL hr hω,
    isGreatest_concaveRoofLInfty hω, isGreatest_sepFidelity hω,
    (sec7_concave_roof_duality_and_fidelity.2.2.1 dA dB ω hω).symm⟩, ?_⟩
  intro hVuong dA dB dA' dB' ρ σ hdA hρ hσ
  obtain ⟨h1, h2, _, h3, h4, h5⟩ :=
    (thm5_thm6_concave_roof_and_sim_cost hVuong).1 dA dB dA' dB' ρ σ hdA hρ hσ
  exact ⟨fun r hr => (h1 r hr).1, h2, h3, h4, h5⟩

/-- **Theorem 1.5 (3).** For a state `ρ` with `dim A ≤ 2` the function `-log L_{1/(1-t)}(ρ)` is `0`
at `t = 0`, and its right derivative there is `E_F(ρ)`. Given Vuong's inequality, for every rate
`R ≥ 0` the best squared fidelity to `ρ^{⊗n}` of LOCC protocols that start with a maximally
entangled state of Schmidt rank `⌊e ^ (n R)⌋` decays with the exponent
`e = sup_{0 ≤ t ≤ 1} (-log L_{1/(1-t)}(ρ) - t R)`, which is positive if and only if `R < E_F(ρ)`. -/
theorem theorem_1_5_dilution :
    ∀ (dA dB : ℕ) (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ),
      dA ≤ 2 → IsDensityMatrix ρ →
      roofExponent ρ 0 = 0 ∧
      Tendsto (fun t : ℝ => roofExponent ρ t / t) (𝓝[>] 0) (𝓝 (entanglementOfFormation ρ)) ∧
      (VuongTwoRowCompression → ∀ R : ℝ, 0 ≤ R → ∃ e : ℝ,
        Tendsto (fun n : ℕ => -Real.log (dilutionFidelity ρ n ⌊Real.exp (n * R)⌋₊).toReal / n) atTop
          (𝓝 e) ∧
        e = sSup { u : ℝ | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ u = roofExponent ρ t - t * R } ∧
        (0 < e ↔ R < entanglementOfFormation ρ)) := by
  intro dA dB ρ hdA hρ
  have hα : Fintype.card (Fin dA) ≤ 2 := by simpa using hdA
  have hρ' := isState_of_isDensityMatrix hρ
  have hval : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      -Real.log (normRoof (dilutionOrder t) ρ).toReal = roofExponent ρ t := by
    intro t h0 h1
    rw [normRoof_eq_ofReal (one_le_dilutionOrder h0) hρ,
      ENNReal.toReal_ofReal (finiteNormRoof_nonneg (one_le_dilutionOrder h0) ρ), finiteNormRoof,
      roofExponent]
    by_cases ht : t = 1
    · rw [if_pos ht, if_pos (by rw [ht, dilutionOrder_one])]
    · have h2 : 0 < 1 - t := lt_of_le_of_ne (by linarith) fun h => ht (by linarith)
      have h3 : dilutionOrder t ≠ ⊤ := by
        rw [dilutionOrder, ENNReal.inv_ne_top]
        exact (ENNReal.ofReal_pos.mpr h2).ne'
      rw [if_neg ht, if_neg h3, dilutionOrder, ENNReal.toReal_inv, ENNReal.toReal_ofReal h2.le,
        one_div]
  refine ⟨?_, ?_, fun hVuong R hR => ⟨_, tendsto_dilutionFidelity hVuong hα hρ' hR, ?_,
    dilutionExponent_pos_iff hdA hρ R⟩⟩
  · rw [← hval 0 le_rfl zero_le_one, normRoof_one hρ', ENNReal.toReal_one, Real.log_one, neg_zero]
  · have h1 := tendsto_neg_log_normRoof_div hα hρ'
    rw [formationRoof_eq_ofReal hρ, ENNReal.toReal_ofReal (entanglementOfFormation_nonneg' hρ)] at h1
    refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    rw [hval t ht.1.le ht.2.le]
  rw [iSup]
  congr 1
  ext u
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, t.2.1, t.2.2, by dsimp only; rw [hval t t.2.1 t.2.2]⟩
  · rintro ⟨t, h0, h1, rfl⟩
    exact ⟨⟨t, h0, h1⟩, by simp only [hval t h0 h1]⟩

/-- **Theorem 1.6.** For every channel `N` the supremum of `E_F((N ⊗ I)(ψ))` over the unit vectors
`ψ` is a maximum. Given Vuong's inequality and cited input 6, for a channel `N` with input or output
dimension at most `2`: the parallel simulation cost by LOCC protocols is `max_ψ E_F((N ⊗ I)(ψ))`,
and it is additive on `N ⊗ M` for every channel `M`. -/
theorem theorem_1_6 :
    (∀ (dA dB dE : ℕ) (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ), IsCPTP V → 0 < dA →
      IsGreatest { u : ℝ | ∃ ψ : Fin dA × Fin dA → ℂ, isUnitVec ψ ∧
        u = entanglementOfFormation (channelWithRef V (pureProj ψ)) } (maxChannelEoF V)) ∧
    (VuongTwoRowCompression → ParallelCostTheorem →
      ∀ (dA dB dE dA' dB' dE' : ℕ) (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ)
        (W : Matrix (Fin dB' × Fin dE') (Fin dA') ℂ),
        IsCPTP V → IsCPTP W → (dA ≤ 2 ∨ dB ≤ 2) → 0 < dA → 0 < dA' →
        parallelSimulationCost V = ENNReal.ofReal (maxChannelEoF V) ∧
        parallelSimulationCost (cpTensorFin V W) =
          parallelSimulationCost V + parallelSimulationCost W) :=
  ⟨fun _ _ _ _ hV hdA => isGreatest_maxChannelEoF hV hdA,
    fun hVuong hCost _ _ _ _ _ _ _ _ hV hW hdim hdA hdA' =>
      parallelSimulationCost_eq hVuong hCost hV hW hdim hdA hdA'⟩

/-- **Theorem 1.7 (1).** Given Vuong's inequality, for a system `A` of dimension at most `2` and
arbitrary separable spaces `A'`, `B`, `B'`: the measure convex roof `E_F^c` with values in `[0, ∞]`
is strongly superadditive, and additive on products. -/
theorem theorem_1_7_superadditivity (hVuong : VuongTwoRowCompression) {α α' β β' : Type}
    [Fintype α] [Countable α'] [Countable β] [Countable β'] (hα : Fintype.card α ≤ 2) :
    (∀ ω : Matrix ((α × α') × (β × β')) ((α × α') × (β × β')) ℂ, IsState ω →
      formationRoof (marginalFirst ω) + formationRoof (marginalSecond ω) ≤ formationRoof ω) ∧
    (∀ (ρ : Matrix (α × β) (α × β) ℂ) (σ : Matrix (α' × β') (α' × β') ℂ), IsState ρ → IsState σ →
      formationRoof (bipartiteTensor ρ σ) = formationRoof ρ + formationRoof σ) :=
  ⟨fun ω _ => formationRoof_superadditive hVuong hα ω,
    fun _ _ hρ hσ => formationRoof_tensor hVuong hα hρ hσ⟩

/-- **Theorem 1.7 (2).** Given Vuong's inequality and cited input 4, for `dim A ≤ 2` and separable
spaces: the entanglement costs by LOCC and by one-way LOCC in both directions are all `E_F^c(ρ)`. If
one of the two marginal entropies of `σ` is finite, then `E_C(ρ ⊗ σ) = E_F^c(ρ) + E_C(σ)`. -/
theorem theorem_1_7_cost (hVuong : VuongTwoRowCompression) (hCost : DilutionCostTheorem)
    {α α' β β' : Type} [Fintype α] [Countable α'] [Countable β] [Countable β']
    (hα : Fintype.card α ≤ 2) {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsState ρ) (c : Communication) :
    dilutionCost c ρ = formationRoof ρ ∧
    ∀ σ : Matrix (α' × β') (α' × β') ℂ, IsState σ →
      entropy (traceRight σ) ≠ ⊤ ∨ entropy (traceLeft σ) ≠ ⊤ →
      dilutionCost c (bipartiteTensor ρ σ) = formationRoof ρ + dilutionCost c σ :=
  ⟨dilutionCost_eq hVuong hCost hα hρ c, fun _ hσ h => dilutionCost_tensor hVuong hCost hα hρ hσ h c⟩

/-- **Theorem 1.7 (3).** For `dim A ≤ 2`, separable spaces and `1 ≤ r ≤ ∞`: the norm roof `L_r` is
continuous on the states, already for convergence of all matrix entries, so also in trace norm.
Given Vuong's inequality, `L_r(ρ ⊗ σ) = L_r(ρ) L_r(σ)` for all states `ρ` and `σ`, and for every
rate `R ≥ 0` the exponent of dilution as in Theorem 1.5 (3) is
`e = sup_{0 ≤ t ≤ 1} (-log L_{1/(1-t)}(ρ) - t R)`. It is positive if and only if `R < E_F^c(ρ)`. -/
theorem theorem_1_7_norm_roof {α α' β β' : Type}
    [Fintype α] [Countable α'] [Countable β] [Countable β'] (hα : Fintype.card α ≤ 2)
    {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsState ρ) :
    (∀ r : ℝ≥0∞, 1 ≤ r → ∀ ρn : ℕ → Matrix (α × β) (α × β) ℂ, (∀ n, IsState (ρn n)) →
      (∀ p q, Tendsto (fun n => ρn n p q) atTop (𝓝 (ρ p q))) →
      Tendsto (fun n => normRoof r (ρn n)) atTop (𝓝 (normRoof r ρ))) ∧
    (VuongTwoRowCompression →
      (∀ r : ℝ≥0∞, 1 ≤ r → ∀ σ : Matrix (α' × β') (α' × β') ℂ, IsState σ →
        normRoof r (bipartiteTensor ρ σ) = normRoof r ρ * normRoof r σ) ∧
      ∀ R : ℝ, 0 ≤ R → ∃ e : ℝ,
        Tendsto (fun n : ℕ => -Real.log (dilutionFidelity ρ n ⌊Real.exp (n * R)⌋₊).toReal / n) atTop
          (𝓝 e) ∧
        e = sSup { u : ℝ | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
          u = -Real.log (normRoof (dilutionOrder t) ρ).toReal - t * R } ∧
        (0 < e ↔ ENNReal.ofReal R < formationRoof ρ)) := by
  refine ⟨fun r hr ρn hρn hlim => tendsto_normRoof hr hρn hρ hlim, fun hVuong =>
    ⟨fun r hr σ hσ => normRoof_tensor hVuong hα hr hρ hσ,
      fun R hR => ⟨_, tendsto_dilutionFidelity hVuong hα hρ hR, ?_, ?_⟩⟩⟩
  · rw [iSup]
    congr 1
    ext u
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t, t.2.1, t.2.2, rfl⟩
    · rintro ⟨t, h0, h1, rfl⟩
      exact ⟨⟨t, h0, h1⟩, rfl⟩
  · change 0 < dilutionExponent ρ R ↔ _
    rw [← ENNReal.ofReal_toReal (formationRoof_ne_top hα hρ),
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg hR]
    refine ⟨fun h => ?_, dilutionExponent_pos hα hρ⟩
    by_contra hle
    exact h.ne' (dilutionExponent_eq_zero hα hρ (not_lt.mp hle))

/-- **Theorem 1.8.** The Werner-Holevo channel `W_3` has Stinespring isometry `wernerHolevoV` and
Kraus rank `3`, that is, no Stinespring operator with an environment of dimension less than `3`. The
normalized projection `ρ_as` onto the antisymmetric subspace is a state.
`ν_r(W_3) = L_r(ρ_as) = 2^{1/r - 1}` for all `1 ≤ r ≤ ∞`, and `ν_r(W_3 ⊗ W_3) > ν_r(W_3)²` and
`L_r(ρ_as ⊗ ρ_as) > L_r(ρ_as)²` for all `5 ≤ r ≤ ∞`. -/
theorem theorem_1_8 :
    IsCPTP wernerHolevoV ∧
    (∀ X : Matrix (Fin 3) (Fin 3) ℂ, cpApply wernerHolevoV X = wernerHolevoChannel X) ∧
    (∀ (dE : ℕ) (V : Matrix (Fin 3 × Fin dE) (Fin 3) ℂ),
      (∀ X, cpApply V X = wernerHolevoChannel X) → 3 ≤ dE) ∧
    IsDensityMatrix antisymmetricState ∧
    (∀ r : ℝ, 1 ≤ r →
      nuR r wernerHolevoV = (2 : ℝ) ^ (1 / r - 1) ∧
      concaveRoofL r antisymmetricState = (2 : ℝ) ^ (1 / r - 1)) ∧
    nuInfty wernerHolevoV = 1 / 2 ∧
    concaveRoofLInfty antisymmetricState = 1 / 2 ∧
    (∀ r : ℝ, 5 ≤ r →
      (nuR r wernerHolevoV) ^ 2 < nuR r (cpTensor wernerHolevoV wernerHolevoV) ∧
      (concaveRoofL r antisymmetricState) ^ 2 <
        concaveRoofL r (bipartiteTensor antisymmetricState antisymmetricState)) ∧
    (nuInfty wernerHolevoV) ^ 2 < nuInfty (cpTensor wernerHolevoV wernerHolevoV) ∧
    (concaveRoofLInfty antisymmetricState) ^ 2 <
      concaveRoofLInfty (bipartiteTensor antisymmetricState antisymmetricState) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := thm8_werner_holevo_sharpness
  have hfin : bipartiteTensorFin antisymmetricState antisymmetricState =
      Matrix.reindex (finProdFinEquiv.prodCongr finProdFinEquiv)
        (finProdFinEquiv.prodCongr finProdFinEquiv)
        (bipartiteTensor antisymmetricState antisymmetricState) := by
    ext p q
    rfl
  refine ⟨h1, h2, fun _ V hV => three_le_of_eq_wernerHolevoChannel V hV, h3, h4, h5, h6,
    fun r hr => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [← nuR_cpTensorFin_eq_cpTensor r (by linarith)]
    exact (h7 r hr).2.1
  · rw [← cr_concaveRoofL_reindex finProdFinEquiv finProdFinEquiv (by linarith), ← hfin]
    exact (h7 r hr).2.2.2
  · rw [← nuInfty_cpTensorFin_eq_cpTensor]
    exact h8.2.1
  · rw [← cr_concaveRoofLInfty_reindex finProdFinEquiv finProdFinEquiv, ← hfin]
    exact h8.2.2.2

end QubitAdditivity
