/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import QubitAdditivity.Separable.FidelityTensor
public import QubitAdditivity.Separable.RateAnalysis

/-!
# Theorem 1.7 (3): the strong-converse exponent of dilution

For a state `ρ` with a local qubit and `R ≥ 0`,
`lim -(1 / n) log F_ρ^*(n, ⌊e ^ (n R)⌋) = sup_{0 ≤ t ≤ 1} (-log L_{1 / (1 - t)}(ρ) - t R)`.
The protocols are the real ones, with finitely many rounds in both directions, and the general
formula of Gao and Adesso is not an assumption: the proof is complete.
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder ENNReal Topology
open Filter

variable {α β : Type} [Countable α] [Countable β]

/-- The norm roofs of a state are positive: a diagonal entry `ρ_pp > 0` is a lower bound. -/
lemma normRoof_dilutionOrder_pos {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsState ρ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 < normRoof (dilutionOrder t) ρ := by
  obtain ⟨p, hp⟩ : ∃ p, ρ p p ≠ 0 := by
    by_contra h
    push Not at h
    have h1 := hρ.2
    simp only [h] at h1
    exact zero_ne_one (hasSum_zero.unique h1)
  have hp0 : 0 ≤ (ρ p p).re := (Complex.le_def.mp (hρ.1.diag_nonneg (i := p))).1
  have hpp : ρ p p = (((ρ p p).re : ℝ) : ℂ) :=
    Complex.ext rfl (by simpa using (Complex.le_def.mp (hρ.1.diag_nonneg (i := p))).2.symm)
  have hpos : 0 < (ρ p p).re := hp0.lt_of_ne' fun h => hp (by rw [hpp, h, Complex.ofReal_zero])
  let v : Unit × Unit → ℂ := fun _ => ((Real.sqrt (ρ p p).re : ℝ) : ℂ)
  have hvv : ((Real.sqrt (ρ p p).re : ℝ) : ℂ) * star ((Real.sqrt (ρ p p).re : ℝ) : ℂ) = ρ p p := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hp0]
    exact hpp.symm
  have h1 := ofReal_sum_pureNorm_le (one_le_dilutionOrder ht0) hρ (σ := Unit) (κ := Unit)
    (i := fun _ => p.1) (j := fun _ => p.2) (Function.injective_of_subsingleton _)
    (Function.injective_of_subsingleton _) (k := 1) (fun _ => v) (fun _ _ => by
      rw [Fin.sum_univ_one]; exact hvv)
  have h2 := overlap_sq_le v v (k := 1) (fun _ _ => ((Real.sqrt (ρ p p).re : ℝ) : ℂ)) (fun _ _ => 1)
    (fun _ => by simp [v]) ht0 ht1
  have h3 : ∑ q, ‖v q‖ ^ 2 = (ρ p p).re := by
    simp only [v, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hp0]
    simp
  have h4 : ∑ q, star (v q) * v q = (((ρ p p).re : ℝ) : ℂ) := by
    rw [← h3, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [mul_comm]
    exact mul_star_re (v q)
  rw [h3, h4, Complex.norm_real, Real.norm_of_nonneg hp0, Nat.cast_one, Real.one_rpow, one_mul] at h2
  have h5 : 0 < pureNorm (dilutionOrder t) v := by
    by_contra h
    push Not at h
    nlinarith [mul_nonneg_of_nonpos_of_nonpos h (neg_nonpos.mpr hp0), sq_pos_of_pos hpos]
  refine lt_of_lt_of_le (ENNReal.ofReal_pos.mpr ?_) h1
  simpa using h5

/-- `L_{1 / (1 - t)}(ρ)` as a real number. -/
noncomputable def roofValue (ρ : Matrix (α × β) (α × β) ℂ) (t : ℝ) : ℝ :=
  (normRoof (dilutionOrder t) ρ).toReal

lemma normRoof_ne_top {r : ℝ≥0∞} (hr : 1 ≤ r) (ρ : Matrix (α × β) (α × β) ℂ) :
    normRoof r ρ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (normRoof_le_one hr ρ)

lemma roofValue_pos {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsState ρ) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : 0 < roofValue ρ t :=
  ENNReal.toReal_pos (normRoof_dilutionOrder_pos hρ ht0 ht1).ne'
    (normRoof_ne_top (one_le_dilutionOrder ht0) ρ)

lemma dilutionFidelity_le_one {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsState ρ) (n k : ℕ) :
    dilutionFidelity ρ n k ≤ 1 := by
  refine (dilutionFidelity_le hρ n k le_rfl zero_le_one).trans ?_
  rw [Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  exact normRoof_le_one (one_le_dilutionOrder le_rfl) _

lemma dilutionFidelity_ne_top {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsState ρ) (n k : ℕ) :
    dilutionFidelity ρ n k ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (dilutionFidelity_le_one hρ n k)

/-- Every resource `Φ_k` with `k ≥ 1` gives a positive fidelity. -/
lemma dilutionFidelity_pos {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsState ρ) (n : ℕ) {k : ℕ}
    (hk : 0 < k) : 0 < dilutionFidelity ρ n k := by
  have h1 := normRoof_dilutionOrder_pos (hρ.tensorPower n) zero_le_one le_rfl
  rw [dilutionOrder_one] at h1
  exact h1.trans_le ((normRoof_top_le hρ n).trans (dilutionFidelity_mono hρ n hk))

variable [Fintype α]

/-- The fidelities of dilution satisfy the assumptions of `RateArray`. -/
theorem rateArray_dilution (hVuong : VuongTwoRowCompression) (hα : Fintype.card α ≤ 2)
    {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsState ρ) :
    RateArray (fun n k => (dilutionFidelity ρ n k).toReal) fun t => -Real.log (roofValue ρ t) := by
  have hexp : ∀ (n : ℕ) (t : ℝ), 0 ≤ t → t ≤ 1 → Real.exp (-(n * -Real.log (roofValue ρ t))) =
      (normRoof (dilutionOrder t) (tensorPower ρ n)).toReal := by
    intro n t ht0 ht1
    rw [normRoof_tensorPower hVuong hα (one_le_dilutionOrder ht0) hρ, ENNReal.toReal_pow,
      mul_neg, neg_neg, Real.exp_nat_mul, Real.exp_log (roofValue_pos hρ ht0 ht1)]
    rfl
  have htop := dilutionFidelity_ne_top hρ
  refine ⟨fun n k hk => ENNReal.toReal_pos (dilutionFidelity_pos hρ n hk).ne' (htop n k),
    fun n k => ?_, fun n k k' hk => ENNReal.toReal_mono (htop n k') (dilutionFidelity_mono hρ n hk),
    fun n m k l => ?_, fun n k t ht0 ht1 => ?_, fun n t ht0 ht1 => ?_, fun n => ?_⟩
  · exact ENNReal.toReal_mono ENNReal.one_ne_top (dilutionFidelity_le_one hρ n k)
  · rw [← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (htop _ _) (dilutionFidelity_mul_le ρ n m k l)
  · have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (normRoof_ne_top (one_le_dilutionOrder ht0) _)) (dilutionFidelity_le hρ n k ht0 ht1)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← hexp n t ht0 ht1] at h1
  · have h1 := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun i _ =>
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (htop n (2 ^ i)))
      (normRoof_tensorPower_le_sum hα hρ n ht0 ht1)
    rw [ENNReal.toReal_sum fun i _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (htop n (2 ^ i)),
      ← hexp n t ht0 ht1] at h1
    refine h1.trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  · have h1 := ENNReal.toReal_mono (htop n 1) (normRoof_top_le hρ n)
    rwa [← dilutionOrder_one, ← hexp n 1 zero_le_one le_rfl] at h1

/-- **Theorem 1.7 (3), Eq. (B.10): the strong-converse exponent of dilution.** For a state `ρ` with a
local qubit and `R ≥ 0`, the exponent of the best squared fidelity to `ρ^{⊗n}` from a maximally
entangled state of Schmidt rank `⌊e ^ (n R)⌋` is
`sup_{0 ≤ t ≤ 1} (-log L_{1 / (1 - t)}(ρ) - t R)`. -/
theorem tendsto_dilutionFidelity (hVuong : VuongTwoRowCompression) (hα : Fintype.card α ≤ 2)
    {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsState ρ) {R : ℝ} (hR : 0 ≤ R) :
    Tendsto (fun n : ℕ => -Real.log (dilutionFidelity ρ n ⌊Real.exp (n * R)⌋₊).toReal / n) atTop
      (𝓝 (⨆ t : Set.Icc (0 : ℝ) 1,
        (-Real.log (normRoof (dilutionOrder t) ρ).toReal - t * R))) :=
  (rateArray_dilution hVuong hα hρ).tendsto_exponent hR

end QubitAdditivity
