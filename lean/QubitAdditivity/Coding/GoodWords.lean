/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import QubitAdditivity.Coding.Words

/-!
# Random codes from good words, and conditional typicality

1. If the good letters have a weight of at least `1/2`, a random code can be drawn from them alone, and
   the bound of its error at most doubles. So no codeword has to be removed afterwards.
2. For a word `x` of letters and states with the eigenvalues `lam x`, the typical words of outputs
   given `x` come from the independent pairs of a letter and an output.
-/

@[expose] public section

namespace QubitAdditivity.Packing

noncomputable section

open scoped BigOperators ComplexOrder MatrixOrder
open Matrix

/-! ### Good letters only -/

section Good

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

theorem sum_good {M : Type*} [AddCommMonoid M] (good : α → Prop) [DecidablePred good] (f : α → M) :
    ∑ x : {x // good x}, f x = ∑ x, if good x then f x else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter good) (by simp) f).symm

theorem projection_prob_le_one {A P : Matrix ι ι ℂ} (hA : IsDensityMatrix A) (hP : IsProjection P) :
    0 ≤ 1 - (P * A).trace.re := by
  have h := trace_product_nonneg hP.complement.posSemidef hA.1
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hA.2, Complex.sub_re, Complex.one_re] at h
  exact h

theorem good_sum_le (q : α → ℝ) (hq : ∀ a, 0 ≤ q a) (good : α → Prop) [DecidablePred good]
    {G : ℝ} (hG : 0 < G) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) {a : ℝ} (ha : ∑ x, q x * f x ≤ a) :
    ∑ x : {x // good x}, q x / G * f x ≤ a / G := by
  have h : ∑ x : {x // good x}, q x / G * f x = (∑ x, if good x then q x * f x else 0) / G := by
    rw [← sum_good good (fun x => q x * f x), Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [h]
  refine div_le_div_of_nonneg_right (le_trans (Finset.sum_le_sum fun x _ => ?_) ha) hG.le
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (hq x) (hf x)

theorem good_compress (q : α → ℝ) (hq : ∀ a, 0 ≤ q a) (good : α → Prop) [DecidablePred good]
    {G : ℝ} (hG : 0 < G) (A : α → Matrix ι ι ℂ) (hA : ∀ a, IsDensityMatrix (A a))
    {P : Matrix ι ι ℂ} (hP : IsProjection P) {c : ℝ}
    (hcp : (c • P - P * (∑ x, q x • A x) * P).PosSemidef) :
    ((c / G) • P - P * (∑ x : {x // good x}, (q x / G) • A x) * P).PosSemidef := by
  set B : Matrix ι ι ℂ := ∑ x, if good x then 0 else q x • A x with hB
  have hBpos : B.PosSemidef := Matrix.posSemidef_sum _ fun x _ => by
    split_ifs
    · exact Matrix.PosSemidef.zero
    · exact (hA x).1.smul (hq x)
  have h1 : ∑ x : {x // good x}, (q x / G) • A x = G⁻¹ • ((∑ x, q x • A x) - B) := by
    have h2 : (∑ x, q x • A x) - B = ∑ x, if good x then q x • A x else 0 := by
      rw [hB, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
    rw [h2, ← sum_good good (fun x => q x • A x), Finset.smul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [smul_smul, div_eq_inv_mul]
  have h3 : (c / G) • P - P * (∑ x : {x // good x}, (q x / G) • A x) * P =
      G⁻¹ • ((c • P - P * (∑ x, q x • A x) * P) + Pᴴ * B * P) := by
    rw [h1, hP.1.eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, smul_add,
      smul_sub, smul_sub, smul_smul, div_eq_inv_mul]
    abel
  rw [h3]
  exact (hcp.add (hBpos.conjTranspose_mul_mul_same P)).smul (inv_nonneg.mpr hG.le)

/-- `exists_packed_measurement` with all codewords from the good letters. -/
theorem exists_good_packed_measurement (q : α → ℝ) (hq : ∀ a, 0 ≤ q a)
    (A Q : α → Matrix ι ι ℂ) (hA : ∀ a, IsDensityMatrix (A a)) (hQ : ∀ a, IsProjection (Q a))
    (P : Matrix ι ι ℂ) (hP : IsProjection P) {a b c r : ℝ} (hc : 0 ≤ c) (hr0 : 0 ≤ r)
    (hga : (∑ x, q x * (1 - (P * A x).trace.re)) ≤ a)
    (hcb : (∑ x, q x * (1 - (Q x * A x).trace.re)) ≤ b)
    (hr : ∀ x, (Q x).trace.re ≤ r)
    (hcp : (c • P - P * (∑ x, q x • A x) * P).PosSemidef)
    (good : α → Prop) [DecidablePred good] (hgood : 1 / 2 ≤ ∑ x, if good x then q x else 0)
    (M : ℕ) (hM : 0 < M) :
    ∃ (x : Fin M → α) (D : Fin M → Matrix ι ι ℂ), (∀ m, good (x m)) ∧
      (∀ m, (D m).PosSemidef) ∧ (∑ m, D m = 1) ∧
      1 - (∑ m, (D m * A (x m)).trace.re) / (M : ℝ) ≤ 2 * (9 * a + 8 * b + 4 * (M : ℝ) * c * r) := by
  set G : ℝ := ∑ x, if good x then q x else 0 with hGdef
  have hG : 0 < G := by linarith
  have hsum : ∑ x : {x // good x}, q x / G = 1 := by
    rw [← Finset.sum_div, sum_good good q, div_self hG.ne']
  obtain ⟨x, D, hD, hDs, herr⟩ := exists_packed_measurement (α := {x // good x}) (fun x => q x / G)
    (fun x => div_nonneg (hq x) hG.le) hsum (fun x => A x) (fun x => Q x) (fun x => hA x)
    (fun x => hQ x) P hP (div_nonneg hc hG.le) hr0
    (good_sum_le q hq good hG _ (fun x => projection_prob_le_one (hA x) hP) hga)
    (good_sum_le q hq good hG _ (fun x => projection_prob_le_one (hA x) (hQ x)) hcb)
    (fun x => hr x) (good_compress q hq good hG A hA hP hcp) M hM
  refine ⟨fun m => x m, D, fun m => (x m).2, hD, hDs, herr.trans ?_⟩
  have ha : 0 ≤ a := le_trans (Finset.sum_nonneg fun x _ =>
    mul_nonneg (hq x) (projection_prob_le_one (hA x) hP)) hga
  have hb : 0 ≤ b := le_trans (Finset.sum_nonneg fun x _ =>
    mul_nonneg (hq x) (projection_prob_le_one (hA x) (hQ x))) hcb
  have hT : 0 ≤ 9 * a + 8 * b + 4 * (M : ℝ) * c * r := by positivity
  have hGinv : G⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hG two_pos]
    linarith
  calc 9 * (a / G) + 8 * (b / G) + 4 * (M : ℝ) * (c / G) * r
      = G⁻¹ * (9 * a + 8 * b + 4 * (M : ℝ) * c * r) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hGinv hT

end Good

/-! ### Conditional typicality -/

section Conditional

variable {X ι : Type*} [Fintype X] [Fintype ι]

/-- The weight of a letter together with an output. -/
def pairWeight (p : X → ℝ) (lam : X → ι → ℝ) (z : X × ι) : ℝ := p z.1 * lam z.1 z.2

/-- The mean entropy of the outputs. -/
def meanEntropy (p : X → ℝ) (lam : X → ι → ℝ) : ℝ := ∑ x, p x * classicalEntropy (lam x)

/-- `-log lam_x(i)`, centred by the mean entropy. -/
def pairLog (p : X → ℝ) (lam : X → ι → ℝ) (z : X × ι) : ℝ :=
  -Real.log (lam z.1 z.2) - meanEntropy p lam

/-- The variance of `pairLog`. -/
def pairVariance (p : X → ℝ) (lam : X → ι → ℝ) : ℝ :=
  ∑ z, pairWeight p lam z * pairLog p lam z ^ 2

/-- The output word `i` is typical for the word `x` of letters. -/
def IsCondTypical (p : X → ℝ) (lam : X → ι → ℝ) (δ : ℝ) {n : ℕ} (x : Fin n → X) (i : Fin n → ι) :
    Prop :=
  0 < ∏ k, lam (x k) (i k) ∧ |∑ k, pairLog p lam (x k, i k)| ≤ n * δ

variable {p : X → ℝ} {lam : X → ι → ℝ}

theorem pairWeight_nonneg (hp : ∀ x, 0 ≤ p x) (hlam : ∀ x i, 0 ≤ lam x i) (z : X × ι) :
    0 ≤ pairWeight p lam z := mul_nonneg (hp _) (hlam _ _)

theorem pairWeight_sum (hps : ∑ x, p x = 1) (hlams : ∀ x, ∑ i, lam x i = 1) :
    ∑ z, pairWeight p lam z = 1 := by
  simp only [pairWeight, Fintype.sum_prod_type, ← Finset.mul_sum, hlams, mul_one, hps]

theorem pairLog_mean (hps : ∑ x, p x = 1) (hlams : ∀ x, ∑ i, lam x i = 1) :
    ∑ z, pairWeight p lam z * pairLog p lam z = 0 := by
  simp only [pairLog, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, pairWeight_sum hps hlams,
    one_mul]
  simp only [pairWeight, Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum, meanEntropy,
    classicalEntropy, Real.negMulLog]
  rw [sub_eq_zero]
  exact Finset.sum_congr rfl fun x _ => congrArg _ (Finset.sum_congr rfl fun i _ => by ring)

/-- The typical outputs of a word are at most `e ^ (n (S + δ))` many. -/
theorem condTypical_card (hlam : ∀ x i, 0 ≤ lam x i) (hlams : ∀ x, ∑ i, lam x i = 1) (δ : ℝ) {n : ℕ}
    (x : Fin n → X) (s : Finset (Fin n → ι)) (hs : ∀ i ∈ s, IsCondTypical p lam δ x i) :
    (s.card : ℝ) ≤ Real.exp (n * (meanEntropy p lam + δ)) := by
  have hlow : ∀ i ∈ s, Real.exp (-(n * (meanEntropy p lam + δ))) ≤ ∏ k, lam (x k) (i k) := by
    intro i hi
    obtain ⟨h1, h2⟩ := hs i hi
    rw [← Real.exp_log h1]
    refine Real.exp_le_exp.mpr ?_
    have h3 := (abs_le.mp h2).2
    simp only [pairLog, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
    rw [Real.log_prod fun k _ => (Finset.prod_ne_zero_iff.mp h1.ne') k (Finset.mem_univ k)]
    linarith
  have hsum : (s.card : ℝ) * Real.exp (-(n * (meanEntropy p lam + δ))) ≤ 1 := by
    calc _ = ∑ i ∈ s, Real.exp (-(n * (meanEntropy p lam + δ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ s, ∏ k, lam (x k) (i k) := Finset.sum_le_sum hlow
      _ ≤ ∑ i : Fin n → ι, ∏ k, lam (x k) (i k) := Finset.sum_le_univ_sum_of_nonneg
          fun i => Finset.prod_nonneg fun k _ => hlam _ _
      _ = 1 := by
          rw [← Fintype.prod_sum fun k i => lam (x k) i]
          simp only [hlams, Finset.prod_const_one]
  rwa [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at hsum

open scoped Classical in
/-- On average over the words the atypical outputs have a small weight. -/
theorem condTypical_tail (hp : ∀ x, 0 ≤ p x) (hps : ∑ x, p x = 1) (hlam : ∀ x i, 0 ≤ lam x i)
    (hlams : ∀ x, ∑ i, lam x i = 1) {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 0 < n) :
    ∑ x : Fin n → X, iidWeight p n x *
      (∑ i, if IsCondTypical p lam δ x i then 0 else ∏ k, lam (x k) (i k)) ≤
        pairVariance p lam / (n * δ ^ 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := iid_chebyshev (pairWeight p lam) (pairLog p lam) (pairWeight_nonneg hp hlam)
    (pairWeight_sum hps hlams) (pairLog_mean hps hlams) n (mul_pos hn' hδ)
  have he : (n : ℝ) * (∑ z, pairWeight p lam z * pairLog p lam z ^ 2) / (n * δ) ^ 2 =
      pairVariance p lam / (n * δ ^ 2) := by
    rw [← pairVariance]
    field_simp
  rw [he] at h
  have hsplit : ∑ x : Fin n → X, iidWeight p n x *
      (∑ i, if IsCondTypical p lam δ x i then 0 else ∏ k, lam (x k) (i k)) =
      ∑ z : Fin n → X × ι, if IsCondTypical p lam δ (fun k => (z k).1) (fun k => (z k).2) then 0
        else iidWeight (pairWeight p lam) n z := by
    simp only [Finset.mul_sum]
    rw [← Fintype.sum_prod_type',
      ← (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => X) (fun _ => ι)).sum_comp]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [Equiv.arrowProdEquivProdArrow_apply, mul_ite, mul_zero, iidWeight, pairWeight,
      Finset.prod_mul_distrib]
  rw [hsplit]
  refine le_trans (Finset.sum_le_sum fun z _ => ?_) h
  by_cases h1 : 0 < ∏ k, lam (z k).1 (z k).2
  · by_cases h2 : |iidSum (pairLog p lam) n z| ≤ n * δ
    · rw [if_pos ⟨h1, h2⟩]
      split_ifs
      · exact iidWeight_nonneg _ (pairWeight_nonneg hp hlam) _ _
      · exact le_rfl
    · rw [if_neg fun h3 => h2 h3.2, if_pos (not_le.mp h2)]
  · have h3 : ∏ k, lam (z k).1 (z k).2 = 0 :=
      le_antisymm (not_lt.mp h1) (Finset.prod_nonneg fun k _ => hlam _ _)
    have h4 : iidWeight (pairWeight p lam) n z = 0 := by
      simp only [iidWeight, pairWeight, Finset.prod_mul_distrib, h3, mul_zero]
    simp [h4]

end Conditional

end

end QubitAdditivity.Packing
