/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import QubitAdditivity.Separable.Exists

/-!
# Mixtures of measures, and measures that contain a given finite ensemble

If finitely many vectors `w_j` satisfy `∑ |w_j⟩⟨w_j| ≤ ρ` for a state `ρ`, then `ρ` has a
representing measure that contains the vectors `w_j` with their weights.
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder ENNReal Topology
open MeasureTheory Filter

section General

variable {ι : Type*} [Countable ι]

lemma represents_dirac {ψ : ι → ℂ} (hψ : HasSum (fun i => ‖ψ i‖ ^ 2) 1) :
    Represents (Measure.dirac ψ) (pureProj ψ) := by
  refine ⟨inferInstance, ?_, fun i j => ?_⟩
  · rw [ae_dirac_eq]; exact hψ
  · rw [integral_dirac]; rfl

/-- A mixture of representing measures represents the mixture of the states. -/
theorem represents_mixture {L : Type*} [Fintype L] {c : L → ℝ} (hc : ∀ l, 0 ≤ c l)
    (hsum : ∑ l, c l = 1) {μ : L → Measure (ι → ℂ)} {ρ : L → Matrix ι ι ℂ}
    (h : ∀ l, Represents (μ l) (ρ l)) :
    Represents (∑ l, ENNReal.ofReal (c l) • μ l) (fun p q => ∑ l, (c l : ℂ) * ρ l p q) := by
  have hp := fun l => (h l).prob
  refine ⟨⟨?_⟩, ?_, fun i j => ?_⟩
  · simp only [Measure.coe_finset_sum, Finset.sum_apply, Measure.smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun l _ => hc l, hsum, ENNReal.ofReal_one]
  · rw [ae_finsetSum_measure_iff]
    exact fun l _ => Measure.ae_smul_measure (h l).unit _
  · rw [integral_finset_sum_measure fun l _ =>
      ((h l).integrable (by fun_prop)).smul_measure ENNReal.ofReal_ne_top]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_smul_measure, (h l).barycenter, ENNReal.toReal_ofReal (hc l), Complex.real_smul]

omit [Countable ι] in
/-- A matrix is positive if its finite blocks are positive. -/
lemma posSemidef_of_finite {D : Matrix ι ι ℂ}
    (h : ∀ S : Finset ι, (D.submatrix (Subtype.val : S → ι) Subtype.val).PosSemidef) :
    D.PosSemidef := by
  classical
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    have h1 := congrFun (congrFun (h {i, j}).isHermitian.eq ⟨i, by simp⟩) ⟨j, by simp⟩
    simpa [Matrix.conjTranspose_apply] using h1
  · have h1 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (h x.support)).2 fun i => x i
    refine h1.trans_eq ?_
    simp only [dotProduct, Matrix.mulVec, Finsupp.sum, Pi.star_apply, Matrix.submatrix_apply,
      Finset.mul_sum]
    rw [Finset.sum_coe_sort x.support fun i => ∑ j : x.support, star (x i) * (D i j * x j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_coe_sort x.support fun j => star (x i) * (D i j * x j)]
    exact Finset.sum_congr rfl fun j _ => by ring

omit [Countable ι] in
/-- A positive matrix with zero diagonal is zero. -/
lemma eq_zero_of_diag {D : Matrix ι ι ℂ} (hD : D.PosSemidef) (h : ∀ i, D i i = 0) : D = 0 := by
  classical
  ext i j
  have h1 : (D.submatrix ![i, j] ![i, j]).PosSemidef := hD.submatrix _
  have h2 := eq_zero_of_trace_re h1 (by
    rw [Matrix.trace_fin_two, Matrix.submatrix_apply, Matrix.submatrix_apply]
    simp [h])
  exact congrFun (congrFun h2 0) 1

end General

section Containing

variable {α β : Type*} [Countable α] [Countable β]

omit [Countable α] [Countable β] in
/-- A positive matrix with trace `d` is `d` times a state, if there is a state at all. -/
lemma exists_state_smul {D ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsState ρ) (hD : D.PosSemidef)
    {d : ℝ} (hd : HasSum (fun p => (D p p).re) d) :
    0 ≤ d ∧ ∃ σ, IsState σ ∧ ∀ p q, D p q = (d : ℂ) * σ p q := by
  have hreal : ∀ p, D p p = (((D p p).re : ℝ) : ℂ) := fun p =>
    Complex.ext (by simp) (by simpa using (Complex.le_def.mp (hD.diag_nonneg (i := p))).2.symm)
  have hnn : ∀ p, 0 ≤ (D p p).re := fun p => (Complex.le_def.mp (hD.diag_nonneg (i := p))).1
  have hd0 : 0 ≤ d := hd.nonneg hnn
  refine ⟨hd0, ?_⟩
  rcases hd0.eq_or_lt with h | h
  · subst h
    have h1 : D = 0 := eq_zero_of_diag hD fun p => by
      have h2 : (D p p).re = 0 := congrFun ((hasSum_zero_iff_of_nonneg hnn).mp hd) p
      rw [hreal p, h2, Complex.ofReal_zero]
    exact ⟨ρ, hρ, fun p q => by simp [h1]⟩
  · have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast h.ne'
    refine ⟨((d⁻¹ : ℝ) : ℂ) • D, ⟨hD.smul (Complex.le_def.mpr
      ⟨by simpa using inv_nonneg.mpr hd0, by simp⟩), ?_⟩, fun p q => ?_⟩
    · have h1 := (Complex.hasSum_ofReal.mpr hd).mul_left ((d⁻¹ : ℝ) : ℂ)
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ h.ne', Complex.ofReal_one] at h1
      refine h1.congr_fun fun p => ?_
      rw [Matrix.smul_apply, smul_eq_mul, ← hreal p]
    · rw [Matrix.smul_apply, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul,
        mul_inv_cancel₀ h.ne', Complex.ofReal_one, one_mul]

omit [Countable α] [Countable β] in
/-- Every square-summable vector is a multiple of a unit vector. -/
lemma exists_unit_smul {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsState ρ) {w : α × β → ℂ}
    (hw : Summable fun p => ‖w p‖ ^ 2) :
    ∃ ψ : α × β → ℂ, HasSum (fun p => ‖ψ p‖ ^ 2) 1 ∧
      w = ((Real.sqrt (∑' p, ‖w p‖ ^ 2) : ℝ) : ℂ) • ψ := by
  classical
  set n := ∑' p, ‖w p‖ ^ 2
  have hn : 0 ≤ n := tsum_nonneg fun p => by positivity
  rcases hn.eq_or_lt with h | h
  · obtain ⟨p0⟩ : Nonempty (α × β) := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      exact zero_ne_one (hasSum_empty.unique hρ.2)
    have hz : ∀ p, w p = 0 := fun p => by
      have h1 := (hasSum_zero_iff_of_nonneg (fun p => by positivity)).mp (h ▸ hw.hasSum :
        HasSum (fun p => ‖w p‖ ^ 2) 0)
      simpa using congrFun h1 p
    refine ⟨Pi.single p0 1, ?_, ?_⟩
    · convert hasSum_ite_eq p0 (1 : ℝ) using 1
      funext p
      by_cases hp : p = p0
      · subst hp; simp
      · simp [hp]
    · funext p; simp [hz p, ← h]
  · refine ⟨((Real.sqrt n : ℝ) : ℂ)⁻¹ • w, ?_, ?_⟩
    · have h1 := hw.hasSum.mul_left n⁻¹
      rw [inv_mul_cancel₀ h.ne'] at h1
      refine h1.congr_fun fun p => ?_
      rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt hn]
    · rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast (Real.sqrt_pos.mpr h).ne'), one_smul]

/-- **A measure that contains a given ensemble.** If `∑ |w_j⟩⟨w_j| ≤ ρ`, there is a measure with
barycenter `ρ` such that `∑ Φ(w_j) ≤ ∫ Φ dμ` for every function `Φ ≥ 0` of degree two. -/
theorem exists_represents_containing {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsState ρ) {k : ℕ}
    (w : Fin k → α × β → ℂ) (hdom : (ρ - ∑ j, pureProj (w j)).PosSemidef) :
    ∃ μ, Represents μ ρ ∧ ∀ Φ : (α × β → ℂ) → ℝ≥0∞,
      (∀ (a : ℝ) (v : α × β → ℂ), 0 ≤ a →
        Φ (((Real.sqrt a : ℝ) : ℂ) • v) = ENNReal.ofReal a * Φ v) →
      ∑ j, Φ (w j) ≤ ∫⁻ ψ, Φ ψ ∂μ := by
  classical
  set D := ρ - ∑ j, pureProj (w j)
  have hDre : ∀ p, (D p p).re = (ρ p p).re - ∑ j, ‖w j p‖ ^ 2 := by
    intro p
    simp only [D, Matrix.sub_apply, Matrix.sum_apply, Complex.sub_re, Complex.re_sum, pureProj,
      mul_star_re, Complex.ofReal_re]
  have hle : ∀ j p, ‖w j p‖ ^ 2 ≤ (ρ p p).re := by
    intro j p
    have h1 : 0 ≤ (D p p).re := (Complex.le_def.mp (hdom.diag_nonneg (i := p))).1
    rw [hDre] at h1
    exact (Finset.single_le_sum (f := fun j => ‖w j p‖ ^ 2) (fun i _ => by positivity)
      (Finset.mem_univ j)).trans (sub_nonneg.mp h1)
  have hρre : HasSum (fun p => (ρ p p).re) 1 := by simpa using Complex.hasSum_re hρ.2
  have hws : ∀ j, Summable fun p => ‖w j p‖ ^ 2 := fun j =>
    Summable.of_nonneg_of_le (fun p => by positivity) (hle j) hρre.summable
  let n : Fin k → ℝ := fun j => ∑' p, ‖w j p‖ ^ 2
  have hn : ∀ j, 0 ≤ n j := fun j => tsum_nonneg fun p => by positivity
  have hDsum : HasSum (fun p => (D p p).re) (1 - ∑ j, n j) := by
    simp only [hDre]
    exact hρre.sub (hasSum_sum fun j _ => (hws j).hasSum)
  obtain ⟨hd, σ, hσ, hDσ⟩ := exists_state_smul hρ hdom hDsum
  obtain ⟨μ₀, hμ₀⟩ := exists_represents hσ
  choose ψ hψ hwψ using fun j => exists_unit_smul hρ (hws j)
  let c : Option (Fin k) → ℝ := fun l => l.elim (1 - ∑ j, n j) n
  let m : Option (Fin k) → Measure (α × β → ℂ) := fun l => l.elim μ₀ fun j => Measure.dirac (ψ j)
  let R : Option (Fin k) → Matrix (α × β) (α × β) ℂ := fun l => l.elim σ fun j => pureProj (ψ j)
  have hmix := represents_mixture (c := c) (μ := m) (ρ := R)
    (by rintro (_ | j); exacts [hd, hn j]) (by rw [Fintype.sum_option]; exact sub_add_cancel _ _)
    (by rintro (_ | j); exacts [hμ₀, represents_dirac (hψ j)])
  have hpure : ∀ j p q, (n j : ℂ) * pureProj (ψ j) p q = pureProj (w j) p q := by
    intro j p q
    conv_rhs => rw [hwψ j, pureProj_smul, Complex.norm_real, Real.norm_of_nonneg
      (Real.sqrt_nonneg _), Real.sq_sqrt (hn j)]
    rfl
  have hbary : (fun p q => ∑ l, (c l : ℂ) * R l p q) = ρ := by
    ext p q
    rw [Fintype.sum_option]
    change ((1 - ∑ j, n j : ℝ) : ℂ) * σ p q + ∑ j, (n j : ℂ) * pureProj (ψ j) p q = ρ p q
    rw [← hDσ, Finset.sum_congr rfl fun j _ => hpure j p q]
    simp [D, Matrix.sum_apply]
  rw [hbary] at hmix
  refine ⟨_, hmix, fun Φ hΦ => ?_⟩
  rw [lintegral_finset_sum_measure, Fintype.sum_option]
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) le_add_self
  rw [lintegral_smul_measure]
  change Φ (w j) ≤ ENNReal.ofReal (n j) • ∫⁻ ψ, Φ ψ ∂(Measure.dirac (ψ j))
  rw [lintegral_dirac, smul_eq_mul, ← hΦ (n j) (ψ j) (hn j)]
  exact (congrArg Φ (hwψ j)).le

end Containing

end QubitAdditivity
