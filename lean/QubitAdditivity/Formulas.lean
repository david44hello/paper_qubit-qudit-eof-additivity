/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import QubitAdditivity.EnergyConstrained

/-!
# The regularized forms

Theorems 1.1, 1.3, 1.4, 1.5 and 1.6 for limits over many copies, given by formulas. `MainTheorems.lean`
has them for codes and protocols.
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder

/-- **Theorem 1.1.** Given Vuong's inequality, for `dim A ≤ 2`:
1. strong superadditivity `E_F(AA':BB') ≥ E_F(A:B) + E_F(A':B')` for every state;
2. strong additivity `E_F(ρ ⊗ σ) = E_F(ρ) + E_F(σ)` for every state `σ`;
3. `E_C(ρ) = E_F(ρ)` and `E_C(ρ ⊗ σ) = E_F(ρ) + E_C(σ)`, where `E_C(ω)` is the limit of
   `n⁻¹ E_F(ω^{⊗n})`, and this limit exists for every state `ω`. -/
theorem theorem_1_1_formula (hVuong : VuongTwoRowCompression) :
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

/-- **Theorem 1.3 (2).** The limit `C(M) = lim_n n⁻¹ χ(M^{⊗n})` exists for every channel `M`. Given
Vuong's inequality and output or environment dimension of `N` at most `2`:
`χ(N ⊗ M) = χ(N) + χ(M)`, `C(N) = χ(N)` and `C(N ⊗ M) = χ(N) + C(M)`. -/
theorem theorem_1_3_capacity_formula :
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
energy-constrained capacity is shown in `Coding/EnergyCapacity.lean`. -/
theorem theorem_1_3_energy_formula (hVuong : VuongTwoRowCompression) :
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
`C_α = χ_α^*` into the formula of Cheng and Tomamichel. For codes see `Coding/StrongConverse.lean`. -/
theorem theorem_1_4_formula (hVuong : VuongTwoRowCompression) (hBeigi : BeigiSuperadditivity)
    (hRadius : FullRankRadiusFormula) :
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

/-- **Theorem 1.5 (3), the formula.** Given Vuong's inequality, for a state with `dim A ≤ 2`: the
limit `a(t) = lim_n -n⁻¹ log L_{1/(1-t)}(ρ^{⊗n})` exists and is `-log L_{1/(1-t)}(ρ)` for `0 ≤ t ≤
1`. So the formula of Gao and Adesso for the dilution exponent is `sup_{0 ≤ t ≤ 1} (-log
L_{1/(1-t)}(ρ) - t R)`. The right derivative of `-log L_{1/(1-t)}(ρ)` at `t = 0` is `E_F(ρ)`. The
exponent is positive for `R < E_F(ρ)`, it is `0` for `R ≥ E_F(ρ)`, and at `R = 0` it is the
logarithmic geometric measure. -/
theorem theorem_1_5_dilution_formula (hVuong : VuongTwoRowCompression) :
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
theorem theorem_1_6_formula :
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

end QubitAdditivity
