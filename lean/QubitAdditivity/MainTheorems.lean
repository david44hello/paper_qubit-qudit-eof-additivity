/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import QubitAdditivity.EnergyConstrained
public import QubitAdditivity.WernerHolevoSharpness

/-!
# The main theorems

The statements are those of `RegistryChallenge.lean`.
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder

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
1. strong superadditivity `E_F(AA':BB') ≥ E_F(A:B) + E_F(A':B')` for every state;
2. strong additivity `E_F(ρ ⊗ σ) = E_F(ρ) + E_F(σ)` for every state `σ`;
3. `E_C(ρ) = E_F(ρ)` and `E_C(ρ ⊗ σ) = E_F(ρ) + E_C(σ)`, where `E_C(ω)` is the limit of
   `n⁻¹ E_F(ω^{⊗n})`, and this limit exists for every state `ω`. -/
theorem theorem_1_1 (hVuong : VuongTwoRowCompression) :
    (∀ (dA dB dA' dB' : ℕ)
      (ρ : Matrix ((Fin dA × Fin dA') × (Fin dB × Fin dB'))
        ((Fin dA × Fin dA') × (Fin dB × Fin dB')) ℂ),
      dA ≤ 2 → IsDensityMatrix ρ →
      entanglementOfFormation (marginalAB ρ) + entanglementOfFormation (marginalA'B' ρ) ≤
        entanglementOfFormation ρ) ∧
    (∀ (dA dB dA' dB' : ℕ) (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
      (σ : Matrix (Fin dA' × Fin dB') (Fin dA' × Fin dB') ℂ),
      dA ≤ 2 → IsDensityMatrix ρ → IsDensityMatrix σ →
      entanglementOfFormation (bipartiteTensor ρ σ) =
        entanglementOfFormation ρ + entanglementOfFormation σ) ∧
    (∀ (dA dB : ℕ) (ω : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ), IsDensityMatrix ω →
      Filter.Tendsto
        (fun n : ℕ => ((n + 1 : ℝ)⁻¹) * entanglementOfFormation (bipartiteTensorPow ω (n + 1)))
        Filter.atTop (nhds (entanglementCost ω))) ∧
    (∀ (dA dB dA' dB' : ℕ) (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
      (σ : Matrix (Fin dA' × Fin dB') (Fin dA' × Fin dB') ℂ),
      dA ≤ 2 → IsDensityMatrix ρ → IsDensityMatrix σ →
      entanglementCost ρ = entanglementOfFormation ρ ∧
      entanglementCost (bipartiteTensorFin ρ σ) =
        entanglementOfFormation ρ + entanglementCost σ) := by
  obtain ⟨_, h1, h2, h3⟩ := thm1_strong_superadditivity_and_cost hVuong
  exact ⟨h1, h2, fun _ _ ω hω => entanglementCost_tendsto ω hω, h3 costLaws⟩

/-- **Theorem 1.2.** Given Vuong's inequality, let `V` represent a completely positive map `N` with
output dimension at most `2` or with environment dimension at most `2` (a map of Kraus rank at most
`2` has such a `V`), and let `W` represent any completely positive map `M`. Then `ν_r(N ⊗ M) =
ν_r(N) ν_r(M)` for all `1 ≤ r ≤ ∞`, and for channels all minimum output Rényi entropies of order `1
≤ r ≤ ∞` are additive. -/
theorem theorem_1_2 (hVuong : VuongTwoRowCompression) :
    ∀ (dIn dOut dE dIn' dOut' dE' : ℕ)
      (V : Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ)
      (W : Matrix (Fin dOut' × Fin dE') (Fin dIn') ℂ),
      (dOut ≤ 2 ∨ dE ≤ 2) → 0 < dIn → 0 < dIn' →
      (∀ r : ℝ, 1 ≤ r → nuR r (cpTensor V W) = nuR r V * nuR r W) ∧
      nuInfty (cpTensor V W) = nuInfty V * nuInfty W ∧
      (IsCPTP V → IsCPTP W →
        (∀ r : ℝ, 1 < r →
          minOutputRenyi r (cpTensor V W) = minOutputRenyi r V + minOutputRenyi r W) ∧
        minOutputEntropy (cpTensor V W) = minOutputEntropy V + minOutputEntropy W ∧
        minOutputRenyiInfty (cpTensor V W) =
          minOutputRenyiInfty V + minOutputRenyiInfty W) := by
  intro dIn dOut dE dIn' dOut' dE' V W hdim hdIn hdIn'
  have h := thm2_all_order_schatten_multiplicativity hVuong dIn dOut dE dIn' dOut' dE' V W hdim
  exact ⟨fun r hr => (h.1 r hr).1, h.2.1.1, fun hV hW => h.2.2 hV hW hdIn hdIn'⟩

/-- **Lemma 6.1 and Theorem 1.3 (1).** For a channel `N` with Stinespring isometry `V` the convex
closure `Ŝ_N(ρ)` of the output entropy is `E_F(V ρ V*)`, and the complementary channel has the same
one. Given Vuong's inequality and output or environment dimension at most `2`:
`Ŝ_{N⊗M}(ρ) ≥ Ŝ_N(ρ_A) + Ŝ_M(ρ_{A'})` and `χ(N ⊗ M, ρ) ≤ χ(N, ρ_A) + χ(M, ρ_{A'})` for every input
state, with equality in the second one for product states. -/
theorem theorem_1_3_superadditivity :
    (∀ (dA dB dE : ℕ) (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ) (ρ : Matrix (Fin dA) (Fin dA) ℂ),
      IsCPTP V → IsDensityMatrix ρ →
      outputEntropyRoof V ρ = entanglementOfFormation (V * ρ * Vᴴ) ∧
      outputEntropyRoof (complementary V) ρ = entanglementOfFormation (V * ρ * Vᴴ)) ∧
    (VuongTwoRowCompression →
      ∀ (dA dB dE dA' dB' dE' : ℕ)
        (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ)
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

/-- **Theorem 1.3 (2).** The limit `C(M) = lim_n n⁻¹ χ(M^{⊗n})` exists for every channel `M`. Given
Vuong's inequality and output or environment dimension of `N` at most `2`:
`χ(N ⊗ M) = χ(N) + χ(M)`, `C(N) = χ(N)` and `C(N ⊗ M) = χ(N) + C(M)`. -/
theorem theorem_1_3_holevo_additivity_and_regularized_capacity :
    (∀ (dA dB dE : ℕ) (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ), IsCPTP V → 0 < dA →
      Filter.Tendsto (fun n : ℕ => ((n + 1 : ℝ)⁻¹) * holevoCap (cpTensorPow V (n + 1)))
        Filter.atTop (nhds (classicalCapacity V))) ∧
    (VuongTwoRowCompression →
      ∀ (dA dB dE dA' dB' dE' : ℕ)
        (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ)
        (W : Matrix (Fin dB' × Fin dE') (Fin dA') ℂ),
        IsCPTP V → IsCPTP W → (dB ≤ 2 ∨ dE ≤ 2) → 0 < dA → 0 < dA' →
        holevoCap (cpTensor V W) = holevoCap V + holevoCap W ∧
        classicalCapacity V = holevoCap V ∧
        classicalCapacity (cpTensorFin V W) = holevoCap V + classicalCapacity W) := by
  refine ⟨fun dA dB dE V hV hdA => classicalCapacity_tendsto V hV hdA, ?_⟩
  intro hVuong dA dB dE dA' dB' dE' V W hV hW hdim hdA hdA'
  obtain ⟨_, h1, _, _, h2⟩ :=
    (thm3_holevo_and_classical_capacity hVuong).2 dA dB dE dA' dB' dE' V W hV hW hdim hdA hdA'
  exact ⟨h1, h2 capacityLaws⟩

/-- **Theorem 1.3 (3), the formula.** Given Vuong's inequality and output or environment dimension
of `N` at most `2`, for Hermitian `H, H'` and `E ≥ λ_min(H)`, `E' ≥ λ_min(H')`: the
energy-constrained Holevo quantity of `N ⊗ M` is the best split of the budget, and `n⁻¹ χ(N^{⊗n};
H^{(n)}, n E)` tends to `χ(N; H, E)`, it is equal to it for every `n`. That this limit is the
energy-constrained capacity is shown in Appendix D.1 of the paper and is not formalized. -/
theorem theorem_1_3_energy_constrained (hVuong : VuongTwoRowCompression) :
    ∀ (dA dB dE dA' dB' dE' : ℕ)
      (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ)
      (W : Matrix (Fin dB' × Fin dE') (Fin dA') ℂ)
      (H : Matrix (Fin dA) (Fin dA) ℂ) (H' : Matrix (Fin dA') (Fin dA') ℂ) (E E' : ℝ),
      IsCPTP V → IsCPTP W → (dB ≤ 2 ∨ dE ≤ 2) → 0 < dA → 0 < dA' →
      H.IsHermitian → H'.IsHermitian → minEig H ≤ E → minEig H' ≤ E' →
      holevoCapConstrained (cpTensor V W) (additiveHam H H') (E + E') =
        sSup { u : ℝ | ∃ E1 E2 : ℝ,
          minEig H ≤ E1 ∧ minEig H' ≤ E2 ∧ E1 + E2 ≤ E + E' ∧
          u = holevoCapConstrained V H E1 + holevoCapConstrained W H' E2 } ∧
      (∀ n : ℕ, ((n + 1 : ℝ)⁻¹) * holevoCapConstrained (cpTensorPow V (n + 1))
        (additiveHamPow H (n + 1)) ((n + 1 : ℝ) * E) = holevoCapConstrained V H E) ∧
      Filter.Tendsto (fun n : ℕ => ((n + 1 : ℝ)⁻¹) * holevoCapConstrained (cpTensorPow V (n + 1))
        (additiveHamPow H (n + 1)) ((n + 1 : ℝ) * E))
        Filter.atTop (nhds (holevoCapConstrained V H E)) := by
  intro dA dB dE dA' dB' dE' V W H H' E E' hV hW hdim hdA hdA' hH hH' hE hE'
  have hsplit := ((thm3_holevo_and_classical_capacity hVuong).2 dA dB dE dA' dB' dE' V W hV hW hdim
    hdA hdA').2.2.2.1 H H' E E' hH hH' hE hE'
  have hpow : ∀ n : ℕ, ((n + 1 : ℝ)⁻¹) * holevoCapConstrained (cpTensorPow V (n + 1))
      (additiveHamPow H (n + 1)) ((n + 1 : ℝ) * E) = holevoCapConstrained V H E := by
    intro n
    rw [holevoCapConstrained_pow hVuong hV hdim hdA hH hE n, inv_mul_cancel_left₀ (by positivity)]
  refine ⟨hsplit, hpow, ?_⟩
  simp only [hpow]
  exact tendsto_const_nhds

/-- **Theorem 1.4.** Given Vuong's inequality, Beigi's superadditivity and the radius formula of
Mosonyi and Ogawa, for output or environment dimension of `N` at most `2` and `α > 1`:
`χ_α^*(N ⊗ M) = χ_α^*(N) + χ_α^*(M)`. The limit `C_α(M)` exists for every channel,
`C_α(N) = χ_α^*(N)` and `C_α(N ⊗ M) = χ_α^*(N) + C_α(M)`. So the formula for the strong-converse
exponent takes the form `sup_{α > 1} ((α - 1)/α)(R - χ_α^*(N))`. This last part puts
`C_α = χ_α^*` into the formula of Cheng and Tomamichel, it is no statement about codes. -/
theorem theorem_1_4 (hVuong : VuongTwoRowCompression) (hBeigi : BeigiSuperadditivity)
    (hRadius : MosonyiOgawaRadius) :
    (∀ (α : ℝ), 1 < α → ∀ (dA dB dE : ℕ) (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ),
      IsCPTP V → 0 < dA →
      Filter.Tendsto (fun n : ℕ => ((n + 1 : ℝ)⁻¹) * sandwichedHolevo α (cpTensorPow V (n + 1)))
        Filter.atTop (nhds (sandwichedCapacity α V))) ∧
    (∀ (dA dB dE dA' dB' dE' : ℕ)
      (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ)
      (W : Matrix (Fin dB' × Fin dE') (Fin dA') ℂ),
      IsCPTP V → IsCPTP W → (dB ≤ 2 ∨ dE ≤ 2) → 0 < dA → 0 < dA' →
      (∀ α : ℝ, 1 < α →
        sandwichedHolevo α (cpTensorFin V W) = sandwichedHolevo α V + sandwichedHolevo α W ∧
        sandwichedCapacity α V = sandwichedHolevo α V ∧
        sandwichedCapacity α (cpTensorFin V W) =
          sandwichedHolevo α V + sandwichedCapacity α W) ∧
      ∀ R : ℝ, 0 ≤ R →
        strongConverseExponentFormula R V =
          sSup { u : ℝ | ∃ α : ℝ, 1 < α ∧ u = ((α - 1) / α) * (R - sandwichedHolevo α V) }) := by
  refine ⟨fun α hα dA dB dE V hV hdA =>
    sandwichedCapacity_tendsto hBeigi hRadius α hα V hV hdA, ?_⟩
  intro dA dB dE dA' dB' dE' V W hV hW hdim hdA hdA'
  have h := fun (α : ℝ) (hα : 1 < α) => thm4_sandwiched_renyi_and_strong_converse hVuong
    (sandwichedLaws hBeigi hRadius) α hα dA dB dE dA' dB' dE' V W hV hW hdim hdA hdA'
  exact ⟨fun α hα => ⟨(h α hα).1, (h α hα).2.1, (h α hα).2.2.1⟩,
    fun R hR => (h 2 one_lt_two).2.2.2 R hR⟩

/-- **Theorem 1.5 (1) and (2).** `L_∞(ω) = F_sep(ω)` for every state `ω`. Given Vuong's inequality
and `dim A ≤ 2`: `L_r(ρ ⊗ σ) = L_r(ρ) L_r(σ)` for all `1 ≤ r ≤ ∞` and every state `σ`, the maximal
separable fidelity is multiplicative, the logarithmic geometric measure is additive, and `E_G(ρ ⊗ σ)
= E_G(ρ) + E_G(σ) - E_G(ρ) E_G(σ)`. -/
theorem theorem_1_5_multiplicativity :
    (∀ (dA dB : ℕ) (ω : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ), IsDensityMatrix ω →
      concaveRoofLInfty ω = sepFidelity ω) ∧
    (VuongTwoRowCompression →
      ∀ (dA dB dA' dB' : ℕ) (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
        (σ : Matrix (Fin dA' × Fin dB') (Fin dA' × Fin dB') ℂ),
        dA ≤ 2 → IsDensityMatrix ρ → IsDensityMatrix σ →
        (∀ r : ℝ, 1 ≤ r →
          concaveRoofL r (bipartiteTensor ρ σ) = concaveRoofL r ρ * concaveRoofL r σ) ∧
        concaveRoofLInfty (bipartiteTensor ρ σ) = concaveRoofLInfty ρ * concaveRoofLInfty σ ∧
        sepFidelity (bipartiteTensor ρ σ) = sepFidelity ρ * sepFidelity σ ∧
        logGeomEntanglement (bipartiteTensor ρ σ) =
          logGeomEntanglement ρ + logGeomEntanglement σ ∧
        geomEntanglement (bipartiteTensor ρ σ) =
          geomEntanglement ρ + geomEntanglement σ -
            geomEntanglement ρ * geomEntanglement σ) := by
  refine ⟨fun dA dB ω hω =>
    (sec7_concave_roof_duality_and_fidelity.2.2.1 dA dB ω hω).symm, ?_⟩
  intro hVuong dA dB dA' dB' ρ σ hdA hρ hσ
  obtain ⟨h1, h2, _, h3, h4, h5⟩ :=
    (thm5_thm6_concave_roof_and_sim_cost hVuong).1 dA dB dA' dB' ρ σ hdA hρ hσ
  exact ⟨fun r hr => (h1 r hr).1, h2, h3, h4, h5⟩

/-- **Theorem 1.5 (3), the formula.** Given Vuong's inequality, for a state with `dim A ≤ 2`: the
limit `a(t) = lim_n -n⁻¹ log L_{1/(1-t)}(ρ^{⊗n})` exists and is `-log L_{1/(1-t)}(ρ)` for `0 ≤ t ≤
1`. So the formula of Gao and Adesso for the dilution exponent is `sup_{0 ≤ t ≤ 1} (-log
L_{1/(1-t)}(ρ) - t R)`. The right derivative of `-log L_{1/(1-t)}(ρ)` at `t = 0` is `E_F(ρ)`. The
exponent is positive for `R < E_F(ρ)`, it is `0` for `R ≥ E_F(ρ)`, and at `R = 0` it is the
logarithmic geometric measure. -/
theorem theorem_1_5_dilution (hVuong : VuongTwoRowCompression) :
    ∀ (dA dB : ℕ) (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ),
      dA ≤ 2 → IsDensityMatrix ρ →
      (∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        Filter.Tendsto
          (fun n : ℕ => ((n + 1 : ℝ)⁻¹) * roofExponent (bipartiteTensorPow ρ (n + 1)) t)
          Filter.atTop (nhds (regularizedRoofExponent ρ t)) ∧
        regularizedRoofExponent ρ t = roofExponent ρ t) ∧
      Filter.Tendsto (fun t : ℝ => roofExponent ρ t / t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (entanglementOfFormation ρ)) ∧
      ∀ R : ℝ, 0 ≤ R →
        dilutionExponentFormula ρ R =
          sSup { u : ℝ | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ u = roofExponent ρ t - t * R } ∧
        (R < entanglementOfFormation ρ → 0 < dilutionExponentFormula ρ R) ∧
        (entanglementOfFormation ρ ≤ R → dilutionExponentFormula ρ R = 0) ∧
        dilutionExponentFormula ρ 0 = logGeomEntanglement ρ := by
  intro dA dB ρ hdA hρ
  have hreg := fun (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) =>
    regularizedRoofExponent_eq hVuong hdA hρ h0 h1
  have hsec := (sec7_concave_roof_duality_and_fidelity.2.2.2 dA dB ρ hdA hρ).2.2
  refine ⟨fun t h0 h1 => ⟨?_, hreg t h0 h1⟩, ?_, fun R hR => ?_⟩
  · rw [hreg t h0 h1]
    simp only [roofExponent_pow hVuong hdA hρ h0 h1]
    exact tendsto_const_nhds
  · refine hsec.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht
    simp only [roofExponent, ne_of_lt (Set.mem_Iio.mp ht), if_false]
  · have h := (thm5_thm6_concave_roof_and_sim_cost hVuong).2.1 dA dB ρ
      (dilutionLaws hVuong ρ hdA hρ) R hdA hρ hR
    refine ⟨?_, h.2.1, h.2.2.1, h.2.2.2⟩
    change sSup _ = sSup _
    congr 1
    ext u
    constructor
    · rintro ⟨t, h0, h1, rfl⟩; exact ⟨t, h0, h1, by rw [hreg t h0 h1]⟩
    · rintro ⟨t, h0, h1, rfl⟩; exact ⟨t, h0, h1, by rw [hreg t h0 h1]⟩

/-- **Theorem 1.6, the formula.** The limit `lim_n n⁻¹ max_ψ E_F((M^{⊗n} ⊗ I)(ψ))` exists for every
channel `M`. Given Vuong's inequality and input or output dimension of `N` at most `2`, it is
`max_ψ E_F((N ⊗ I)(ψ))` for `N`, and it is additive on `N ⊗ M`. -/
theorem theorem_1_6 :
    (∀ (dA dB dE : ℕ) (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ), IsCPTP V → 0 < dA →
      Filter.Tendsto (fun n : ℕ => ((n + 1 : ℝ)⁻¹) * maxChannelEoF (cpTensorPow V (n + 1)))
        Filter.atTop (nhds (parallelCostFormula V))) ∧
    (VuongTwoRowCompression →
      ∀ (dA dB dE dA' dB' dE' : ℕ)
        (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ)
        (W : Matrix (Fin dB' × Fin dE') (Fin dA') ℂ),
        IsCPTP V → IsCPTP W → (dA ≤ 2 ∨ dB ≤ 2) → 0 < dA → 0 < dA' →
        parallelCostFormula V = maxChannelEoF V ∧
        parallelCostFormula (cpTensorFin V W) =
          parallelCostFormula V + parallelCostFormula W) := by
  refine ⟨fun dA dB dE V hV hdA => parallelCostFormula_tendsto V hV hdA, ?_⟩
  intro hVuong dA dB dE dA' dB' dE' V W hV hW hdim hdA hdA'
  exact (thm5_thm6_concave_roof_and_sim_cost hVuong).2.2 simulationLaws dA dB dE dA' dB' dE' V W
    hV hW hdim hdA hdA'

/-- **Theorem 1.8.** The Werner-Holevo channel `W_3` has Stinespring isometry `wernerHolevoV`, and
the antisymmetric state `ρ_as` is a state. With `ν_r(W_3) = L_r(ρ_as) = 2^{1/r - 1}`, for all `5 ≤ r
≤ ∞`: `ν_r(W_3 ⊗ W_3) > ν_r(W_3)²` and `L_r(ρ_as ⊗ ρ_as) > L_r(ρ_as)²`. -/
theorem theorem_1_8 :
    IsCPTP wernerHolevoV ∧
    (∀ X : Matrix (Fin 3) (Fin 3) ℂ, cpApply wernerHolevoV X = wernerHolevoChannel X) ∧
    IsDensityMatrix antisymmetricState ∧
    (∀ r : ℝ, 1 ≤ r →
      nuR r wernerHolevoV = (2 : ℝ) ^ (1 / r - 1) ∧
      concaveRoofL r antisymmetricState = (2 : ℝ) ^ (1 / r - 1)) ∧
    nuInfty wernerHolevoV = 1 / 2 ∧
    concaveRoofLInfty antisymmetricState = 1 / 2 ∧
    (∀ r : ℝ, 5 ≤ r →
      (nuR r wernerHolevoV) ^ 2 < nuR r (cpTensorFin wernerHolevoV wernerHolevoV) ∧
      (concaveRoofL r antisymmetricState) ^ 2 <
        concaveRoofL r (bipartiteTensorFin antisymmetricState antisymmetricState)) ∧
    (nuInfty wernerHolevoV) ^ 2 < nuInfty (cpTensorFin wernerHolevoV wernerHolevoV) ∧
    (concaveRoofLInfty antisymmetricState) ^ 2 <
      concaveRoofLInfty (bipartiteTensorFin antisymmetricState antisymmetricState) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := thm8_werner_holevo_sharpness
  exact ⟨h1, h2, h3, h4, h5, h6, fun r hr => ⟨(h7 r hr).2.1, (h7 r hr).2.2.2⟩, h8.2.1, h8.2.2.2⟩

end QubitAdditivity
