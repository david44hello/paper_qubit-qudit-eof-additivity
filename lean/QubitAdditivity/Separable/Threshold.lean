/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import QubitAdditivity.Separable.Exponent
public import QubitAdditivity.Separable.FiniteState

/-!
# The threshold of the exponent of dilution

For a state `ρ` with a local qubit the right derivative of `-log L_{1 / (1 - t)}(ρ)` at `t = 0` is
`E_F^c(ρ)`. So the exponent of dilution is positive for rates below `E_F^c(ρ)` and `0` from there on
(Appendix B.3).
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder ENNReal Topology
open MeasureTheory Filter

variable {α β : Type} [Countable α] [Countable β]

section Pointwise

variable [Fintype α]

omit [Countable α] in
lemma isDensityMatrix_traceRight [DecidableEq α] {ψ : α × β → ℂ}
    (hψ : HasSum (fun p => ‖ψ p‖ ^ 2) 1) : IsDensityMatrix (traceRight (pureProj ψ)) := by
  have h1 : IsState (traceRight (pureProj ψ)) := (represents_dirac hψ).isState.traceRight
  exact ⟨h1.1, (hasSum_fintype _).unique h1.2⟩

omit [Countable α] in
/-- The norm of the reduced state is at least a line in its entropy. -/
lemma line_le_stateNorm (hα : Fintype.card α ≤ 2) {ψ : α × β → ℂ}
    (hψ : HasSum (fun p => ‖ψ p‖ ^ 2) 1) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) {m : ℝ} (hm : 0 ≤ m) :
    ENNReal.ofReal (Real.exp (-(t * m))) + ENNReal.ofReal (Real.exp (-(t * m)) * (t * m)) ≤
      stateNorm (dilutionOrder t) (traceRight (pureProj ψ)) +
        ENNReal.ofReal (Real.exp (-(t * m)) * t) * entropy (traceRight (pureProj ψ)) := by
  classical
  have hA := isDensityMatrix_traceRight hψ
  have hs := vnEntropy_nonneg_of_isDensityMatrix hA
  rw [stateNorm_eq_ofReal (one_le_dilutionOrder ht0.le) hA, entropy_eq_ofReal hA,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (matNorm_nonneg hA.1 (one_le_dilutionOrder ht0.le)) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := exp_entropy_le_matNorm hα hA ht0 ht1
  set s := vnEntropy (traceRight (pureProj ψ))
  have h2 : Real.exp (-(t * s)) = Real.exp (-(t * m)) * Real.exp (t * m - t * s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h3 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t * m - t * s))
    (Real.exp_pos (-(t * m))).le
  rw [← h2] at h3
  linarith

omit [Countable α] in
/-- The norm of the reduced state is at most a line in its entropy, for small `t`. -/
lemma stateNorm_add_le (hα : Fintype.card α ≤ 2) {ψ : α × β → ℂ}
    (hψ : HasSum (fun p => ‖ψ p‖ ^ 2) 1) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 4) :
    stateNorm (dilutionOrder t) (traceRight (pureProj ψ)) +
      ENNReal.ofReal t * entropy (traceRight (pureProj ψ)) ≤ ENNReal.ofReal (1 + 30 * t ^ 2) := by
  classical
  have hA := isDensityMatrix_traceRight hψ
  have hs := vnEntropy_nonneg_of_isDensityMatrix hA
  rw [stateNorm_eq_ofReal (one_le_dilutionOrder ht0.le) hA, entropy_eq_ofReal hA,
    ← ENNReal.ofReal_mul ht0.le,
    ← ENNReal.ofReal_add (matNorm_nonneg hA.1 (one_le_dilutionOrder ht0.le)) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := matNorm_le_entropy hα hA ht0 ht1
  linarith

end Pointwise

section Roofs

variable [Fintype α] {ρ : Matrix (α × β) (α × β) ℂ}

omit [Countable α] in
/-- The mean entropy of every measure is finite. -/
lemma lintegral_entropy_ne_top [Countable α] (hα : Fintype.card α ≤ 2) {μ : Measure (α × β → ℂ)}
    (hμ : Represents μ ρ) : ∫⁻ ψ, entropy (traceRight (pureProj ψ)) ∂μ ≠ ⊤ := by
  have := hμ.prob
  have h1 : ∫⁻ ψ, ENNReal.ofReal (1 / 4) * entropy (traceRight (pureProj ψ)) ∂μ ≤
      ENNReal.ofReal (1 + 30 * (1 / 4) ^ 2) := by
    refine (lintegral_mono_ae (hμ.unit.mono fun ψ hψ => le_trans le_add_self
      (stateNorm_add_le hα hψ (by norm_num) le_rfl))).trans (le_of_eq ?_)
    simp
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h1
  intro h
  rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by norm_num)).ne'] at h1
  exact absurd h1 (not_le.mpr ENNReal.ofReal_lt_top)

lemma formationRoof_ne_top (hα : Fintype.card α ≤ 2) (hρ : IsState ρ) : formationRoof ρ ≠ ⊤ := by
  obtain ⟨μ, hμ⟩ := exists_represents hρ
  exact ne_top_of_le_ne_top (lintegral_entropy_ne_top hα hμ) (formationRoof_le hμ)

/-- `e ^ (-t m) ≤ L_{1 / (1 - t)}(ρ)` for the mean entropy `m` of every measure (Jensen). -/
lemma exp_le_normRoof (hα : Fintype.card α ≤ 2) {μ : Measure (α × β → ℂ)} (hμ : Represents μ ρ)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ENNReal.ofReal (Real.exp (-(t * (∫⁻ ψ, entropy (traceRight (pureProj ψ)) ∂μ).toReal))) ≤
      normRoof (dilutionOrder t) ρ := by
  have := hμ.prob
  have hr := one_le_dilutionOrder ht0.le
  have hfin := lintegral_entropy_ne_top hα hμ
  set m := (∫⁻ ψ, entropy (traceRight (pureProj ψ)) ∂μ).toReal
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  have h1 := lintegral_mono_ae (hμ.unit.mono fun ψ hψ => line_le_stateNorm hα hψ ht0 ht1 hm)
  rw [lintegral_const, measure_univ, mul_one, lintegral_add_left' (hμ.aemeasurable_stateNorm hr),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← ENNReal.ofReal_toReal hfin,
    ← ENNReal.ofReal_mul (by positivity), mul_assoc] at h1
  exact ((ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h1).trans (le_normRoof hμ)

/-- **`-log L_{1 / (1 - t)}(ρ) ≤ t E_F^c(ρ)`** for `0 < t ≤ 1`. -/
theorem neg_log_normRoof_le (hα : Fintype.card α ≤ 2) (hρ : IsState ρ) {t : ℝ} (ht0 : 0 < t)
    (ht1 : t ≤ 1) :
    -Real.log (normRoof (dilutionOrder t) ρ).toReal ≤ t * (formationRoof ρ).toReal := by
  have hL := roofValue_pos hρ ht0.le ht1
  have h1 : ENNReal.ofReal (-Real.log (normRoof (dilutionOrder t) ρ).toReal / t) ≤
      formationRoof ρ := by
    refine le_iInf₂ fun μ hμ => ?_
    have h2 := (ENNReal.ofReal_le_iff_le_toReal
      (normRoof_ne_top (one_le_dilutionOrder ht0.le) ρ)).mp (exp_le_normRoof hα hμ ht0 ht1)
    have h3 := Real.log_le_log (Real.exp_pos _) h2
    rw [Real.log_exp] at h3
    rw [ENNReal.ofReal_le_iff_le_toReal (lintegral_entropy_ne_top hα hμ), div_le_iff₀ ht0]
    linarith
  rw [ENNReal.ofReal_le_iff_le_toReal (formationRoof_ne_top hα hρ), div_le_iff₀ ht0] at h1
  linarith

/-- **`L_{1 / (1 - t)}(ρ) ≤ 1 - t E_F^c(ρ) + 30 t ^ 2`** for `0 < t ≤ 1 / 4`. -/
theorem normRoof_le_line (hα : Fintype.card α ≤ 2) (hρ : IsState ρ) {t : ℝ} (ht0 : 0 < t)
    (ht1 : t ≤ 1 / 4) :
    (normRoof (dilutionOrder t) ρ).toReal ≤ 1 - t * (formationRoof ρ).toReal + 30 * t ^ 2 := by
  have hr := one_le_dilutionOrder ht0.le
  have hE := formationRoof_ne_top hα hρ
  have h1 : normRoof (dilutionOrder t) ρ ≤
      ENNReal.ofReal (1 + 30 * t ^ 2 - t * (formationRoof ρ).toReal) := by
    refine iSup₂_le fun μ hμ => ?_
    have := hμ.prob
    have h2 := lintegral_mono_ae (hμ.unit.mono fun ψ hψ => stateNorm_add_le hα hψ ht0 ht1)
    rw [lintegral_const, measure_univ, mul_one, lintegral_add_left' (hμ.aemeasurable_stateNorm hr),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h2
    rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_mul ht0.le, ENNReal.ofReal_toReal hE]
    refine ENNReal.le_sub_of_add_le_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE) ?_
    exact (add_le_add_right (mul_le_mul_right (formationRoof_le hμ) _) _).trans h2
  have h3 : 0 ≤ 1 + 30 * t ^ 2 - t * (formationRoof ρ).toReal := by
    by_contra h
    rw [ENNReal.ofReal_of_nonpos (not_le.mp h).le] at h1
    exact absurd (normRoof_dilutionOrder_pos hρ ht0.le (by linarith)) (not_lt.mpr h1)
  have h4 := ENNReal.toReal_le_of_le_ofReal h3 h1
  linarith

/-- **The right derivative at `t = 0`:** `-log L_{1 / (1 - t)}(ρ) / t → E_F^c(ρ)` for `t ↓ 0`. -/
theorem tendsto_neg_log_normRoof_div (hα : Fintype.card α ≤ 2) (hρ : IsState ρ) :
    Tendsto (fun t : ℝ => -Real.log (normRoof (dilutionOrder t) ρ).toReal / t) (𝓝[>] 0)
      (𝓝 (formationRoof ρ).toReal) := by
  have h1 : Tendsto (fun t : ℝ => (formationRoof ρ).toReal - 30 * t) (𝓝[>] 0)
      (𝓝 (formationRoof ρ).toReal) := by
    have h2 : Continuous fun t : ℝ => (formationRoof ρ).toReal - 30 * t := by fun_prop
    have h3 := (h2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using h3
  have h4 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t ≤ 1 / 4 :=
    (eventually_mem_nhdsWithin).and (eventually_nhdsWithin_of_eventually_nhds
      (eventually_le_nhds (by norm_num)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds
    (h4.mono fun t ht => ?_) (h4.mono fun t ht => ?_)
  · have h5 := normRoof_le_line hα hρ ht.1 ht.2
    have h6 := Real.log_le_sub_one_of_pos (roofValue_pos hρ ht.1.le (by linarith [ht.2]))
    rw [roofValue] at h6
    rw [le_div_iff₀ ht.1]
    nlinarith
  · rw [div_le_iff₀ ht.1, mul_comm]
    exact neg_log_normRoof_le hα hρ ht.1 (by linarith [ht.2])

lemma normRoof_one (hρ : IsState ρ) : normRoof (dilutionOrder 0) ρ = 1 := by
  classical
  refine le_antisymm (normRoof_le_one (one_le_dilutionOrder le_rfl) ρ) ?_
  obtain ⟨μ, hμ⟩ := exists_represents hρ
  have := hμ.prob
  refine le_trans (le_of_eq ?_) (le_normRoof hμ)
  have h1 : ∫⁻ ψ, stateNorm (dilutionOrder 0) (traceRight (pureProj ψ)) ∂μ = ∫⁻ _, 1 ∂μ := by
    refine lintegral_congr_ae (hμ.unit.mono fun ψ hψ => ?_)
    have hA := isDensityMatrix_traceRight hψ
    simp only
    rw [stateNorm_eq_ofReal (one_le_dilutionOrder le_rfl) hA,
      show dilutionOrder 0 = 1 by simp [dilutionOrder], matNorm_one_eq hA, ENNReal.ofReal_one]
  rw [h1, lintegral_const, measure_univ, mul_one]

/-- The exponent of dilution, the right side of `tendsto_dilutionFidelity`. -/
noncomputable def dilutionExponent (ρ : Matrix (α × β) (α × β) ℂ) (R : ℝ) : ℝ :=
  ⨆ t : Set.Icc (0 : ℝ) 1, (-Real.log (normRoof (dilutionOrder t) ρ).toReal - t * R)

lemma line_le (hα : Fintype.card α ≤ 2) (hρ : IsState ρ) {R : ℝ} (t : Set.Icc (0 : ℝ) 1) :
    -Real.log (normRoof (dilutionOrder t) ρ).toReal - t * R ≤
      t * ((formationRoof ρ).toReal - R) := by
  rcases t.2.1.eq_or_lt with h | h
  · rw [← h, normRoof_one hρ]
    simp
  · have h1 := neg_log_normRoof_le hα hρ h t.2.2
    linarith

lemma bddAbove_lines (hα : Fintype.card α ≤ 2) (hρ : IsState ρ) (R : ℝ) :
    BddAbove (Set.range fun t : Set.Icc (0 : ℝ) 1 =>
      -Real.log (normRoof (dilutionOrder t) ρ).toReal - t * R) := by
  refine ⟨|(formationRoof ρ).toReal - R|, ?_⟩
  rintro _ ⟨t, rfl⟩
  refine (line_le hα hρ t).trans ((mul_le_mul_of_nonneg_left (le_abs_self _) t.2.1).trans ?_)
  exact mul_le_of_le_one_left (abs_nonneg _) t.2.2

/-- **The exponent is positive for every rate below `E_F^c(ρ)`.** -/
theorem dilutionExponent_pos (hα : Fintype.card α ≤ 2) (hρ : IsState ρ) {R : ℝ}
    (hR : R < (formationRoof ρ).toReal) : 0 < dilutionExponent ρ R := by
  set E := (formationRoof ρ).toReal
  let t := min (1 / 4) ((E - R) / 60)
  have ht0 : 0 < t := lt_min (by norm_num) (by linarith)
  have ht1 : t ≤ 1 / 4 := min_le_left _ _
  have ht2 : t ≤ (E - R) / 60 := min_le_right _ _
  have h1 := normRoof_le_line hα hρ ht0 ht1
  have h2 := Real.log_le_sub_one_of_pos (roofValue_pos hρ ht0.le (by linarith))
  rw [roofValue] at h2
  refine lt_of_lt_of_le ?_ (le_ciSup (bddAbove_lines hα hρ R) ⟨t, ht0.le, by linarith⟩)
  have h3 : 0 < t * (E - R - 30 * t) := mul_pos ht0 (by linarith)
  have h4 : t * (E - R - 30 * t) = t * E - 30 * t ^ 2 - t * R := by ring
  change 0 < -Real.log (normRoof (dilutionOrder t) ρ).toReal - t * R
  linarith

/-- **The exponent is `0` for every rate from `E_F^c(ρ)` on.** -/
theorem dilutionExponent_eq_zero (hα : Fintype.card α ≤ 2) (hρ : IsState ρ) {R : ℝ}
    (hR : (formationRoof ρ).toReal ≤ R) : dilutionExponent ρ R = 0 := by
  haveI : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, by simp⟩⟩
  refine le_antisymm (ciSup_le fun t => (line_le hα hρ t).trans
    (mul_nonpos_of_nonneg_of_nonpos t.2.1 (by linarith))) ?_
  refine le_trans (le_of_eq ?_) (le_ciSup (bddAbove_lines hα hρ R) ⟨0, by simp⟩)
  simp [normRoof_one hρ]

/-- At rate `0` the exponent is `-log L_∞(ρ)`. -/
theorem dilutionExponent_zero (hVuong : VuongTwoRowCompression) (hα : Fintype.card α ≤ 2)
    (hρ : IsState ρ) : dilutionExponent ρ 0 = -Real.log (normRoof ⊤ ρ).toReal := by
  have h := rateArray_dilution hVuong hα hρ
  refine le_antisymm ?_ ?_
  · refine (le_of_eq (h.rate_eq (R := 0) le_rfl).symm).trans (h.rate_zero_le.trans (le_of_eq ?_))
    rw [roofValue, dilutionOrder_one]
  · refine le_trans (le_of_eq ?_) (le_ciSup (bddAbove_lines hα hρ 0) ⟨1, by simp⟩)
    simp [dilutionOrder_one]

end Roofs

end QubitAdditivity
