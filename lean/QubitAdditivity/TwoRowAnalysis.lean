/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib
public import QubitAdditivity.Core

/-!
# Entrywise Monotonicity for Nonnegative Two-Row Matrices & Section 4 Derivative Engine

Unconditional proofs of:
- Shared finite-dimensional spectral and Schmidt-eigenvalue identities (`Matrix.charpoly_mul_comm'`
  nonzero eigenvalue bijection for `A * B` vs `B * A`, explicit `2 × 2` PSD eigenvalue formulas);
- Lemma 5.1: entrywise monotonicity `0 ≤ A ≤ B → ‖A‖_{2r} ≤ ‖B‖_{2r}` for nonnegative `2 × N`
  real matrices and all `1 ≤ r ≤ ∞`;
- Section 4 Eqs. (4.7)--(4.9): uniform Taylor remainder bound `|(x^r - x)/(r - 1) - x log x|
  ≤ (2 / e²) (r - 1)` on `[0, 1]`, eigenvalue-free `2 × 2` PSD right derivative at `r ↓ 1`,
  and single-branch Rényi right derivative at `r ↓ 1`.
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder
open Filter Polynomial

section SharedSpectralHelpers

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

lemma init_le_fold_max {ι : Type*} (s : Finset ι) (b : ℝ) (f : ι → ℝ) :
    b ≤ s.fold max b f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.fold_insert ha]
    exact le_trans ih (le_max_right _ _)

lemma le_fold_max_of_mem {ι : Type*} {s : Finset ι} {b : ℝ} {f : ι → ℝ} {a : ι}
    (ha : a ∈ s) : f a ≤ s.fold max b f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at ha
  | @insert x t hx ih =>
    rw [Finset.fold_insert hx]
    rcases Finset.mem_insert.mp ha with rfl | ht
    · exact le_max_left _ _
    · exact le_trans (ih ht) (le_max_right _ _)

lemma hermEigenvalues_eq_eigenvalues {A : Matrix α α ℂ} (hA : A.IsHermitian) :
    hermEigenvalues A = hA.eigenvalues := by
  simp [hermEigenvalues, hA]

lemma hermEigenvalues_nonneg {A : Matrix α α ℂ} (hA : A.PosSemidef) (i : α) :
    0 ≤ hermEigenvalues A i := by
  rw [hermEigenvalues_eq_eigenvalues hA.isHermitian]
  exact hA.eigenvalues_nonneg i

lemma max_zero_hermEigenvalues {A : Matrix α α ℂ} (hA : A.PosSemidef) (i : α) :
    max 0 (hermEigenvalues A i) = hermEigenvalues A i :=
  max_eq_right (hermEigenvalues_nonneg hA i)

lemma trace_eq_sum_hermEigenvalues {A : Matrix α α ℂ} (hA : A.IsHermitian) :
    A.trace = ∑ i : α, (hermEigenvalues A i : ℂ) := by
  rw [hermEigenvalues_eq_eigenvalues hA]
  simpa using hA.trace_eq_sum_eigenvalues

lemma trace_re_eq_sum_hermEigenvalues {A : Matrix α α ℂ} (hA : A.IsHermitian) :
    A.trace.re = ∑ i : α, hermEigenvalues A i := by
  rw [trace_eq_sum_hermEigenvalues hA]
  simp

lemma hermEigenvalues_le_trace_re {A : Matrix α α ℂ} (hA : A.PosSemidef) (i : α) :
    hermEigenvalues A i ≤ A.trace.re := by
  rw [trace_re_eq_sum_hermEigenvalues hA.isHermitian]
  exact Finset.single_le_sum (fun j _ => hermEigenvalues_nonneg hA j) (Finset.mem_univ i)

/-- If two Hermitian matrices have the same characteristic polynomial up to a factor of `X^k`,
their nonzero eigenvalue multisets are identical, so any sum `∑ f (λ_i)` with `f 0 = 0` agrees. -/
lemma sum_hermEigenvalues_eq_of_charpoly_mul_X {A : Matrix α α ℂ} {B : Matrix β β ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hchar : (X : ℂ[X]) ^ Fintype.card β * A.charpoly =
             (X : ℂ[X]) ^ Fintype.card α * B.charpoly)
    (f : ℝ → ℝ) (hf0 : f 0 = 0) :
    ∑ i : α, f (hermEigenvalues A i) = ∑ j : β, f (hermEigenvalues B j) := by
  have h1 : ((X : ℂ[X]) ^ Fintype.card β * A.charpoly).roots =
      ((X : ℂ[X]) ^ Fintype.card α * B.charpoly).roots := congrArg Polynomial.roots hchar
  have hneA : (X : ℂ[X]) ^ Fintype.card β * A.charpoly ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) A.charpoly_monic.ne_zero
  have hneB : (X : ℂ[X]) ^ Fintype.card α * B.charpoly ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) B.charpoly_monic.ne_zero
  rw [Polynomial.roots_mul hneA, Polynomial.roots_mul hneB,
      Polynomial.roots_X_pow, Polynomial.roots_X_pow,
      hA.roots_charpoly_eq_eigenvalues, hB.roots_charpoly_eq_eigenvalues] at h1
  let g : ℂ → ℝ := fun z => f z.re
  have hg0 : g 0 = 0 := by simp [g, hf0]
  have hsum := congrArg (fun s : Multiset ℂ => (s.map g).sum) h1
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul, Multiset.map_singleton,
    hg0, Multiset.sum_nsmul, Multiset.sum_singleton, smul_zero, zero_add,
    Multiset.map_map] at hsum
  have hfnA : (g ∘ (RCLike.ofReal ∘ hA.eigenvalues)) = fun i : α => f (hA.eigenvalues i) := by
    ext i; simp [g]
  have hfnB : (g ∘ (RCLike.ofReal ∘ hB.eigenvalues)) = fun j : β => f (hB.eigenvalues j) := by
    ext j; simp [g]
  rw [hfnA, hfnB] at hsum
  rw [hermEigenvalues_eq_eigenvalues hA, hermEigenvalues_eq_eigenvalues hB]
  exact hsum

/-- Nonzero eigenvalue sum equality for `A * B` and `B * A` when both are Hermitian. -/
lemma sum_hermEigenvalues_mul_comm {A : Matrix α β ℂ} {B : Matrix β α ℂ}
    (hAB : (A * B).IsHermitian) (hBA : (B * A).IsHermitian)
    (f : ℝ → ℝ) (hf0 : f 0 = 0) :
    ∑ i : α, f (hermEigenvalues (A * B) i) = ∑ j : β, f (hermEigenvalues (B * A) j) :=
  sum_hermEigenvalues_eq_of_charpoly_mul_X hAB hBA (Matrix.charpoly_mul_comm' A B) f hf0

/-- Maximum nonnegative eigenvalue equality for `A * B` and `B * A` when both are PSD. -/
lemma fold_max_hermEigenvalues_mul_comm {A : Matrix α β ℂ} {B : Matrix β α ℂ}
    (hAB : (A * B).PosSemidef) (hBA : (B * A).PosSemidef) :
    Finset.univ.fold max 0 (fun i : α => max 0 (hermEigenvalues (A * B) i)) =
      Finset.univ.fold max 0 (fun j : β => max 0 (hermEigenvalues (B * A) j)) := by
  have hchar := Matrix.charpoly_mul_comm' A B
  have h1 : ((X : ℂ[X]) ^ Fintype.card β * (A * B).charpoly).roots =
      ((X : ℂ[X]) ^ Fintype.card α * (B * A).charpoly).roots := congrArg Polynomial.roots hchar
  have hneA : (X : ℂ[X]) ^ Fintype.card β * (A * B).charpoly ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (A * B).charpoly_monic.ne_zero
  have hneB : (X : ℂ[X]) ^ Fintype.card α * (B * A).charpoly ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (B * A).charpoly_monic.ne_zero
  rw [Polynomial.roots_mul hneA, Polynomial.roots_mul hneB,
      Polynomial.roots_X_pow, Polynomial.roots_X_pow,
      hAB.isHermitian.roots_charpoly_eq_eigenvalues,
      hBA.isHermitian.roots_charpoly_eq_eigenvalues] at h1
  have hmem_iff : ∀ x : ℝ, 0 < x →
      ((∃ i : α, hermEigenvalues (A * B) i = x) ↔ (∃ j : β, hermEigenvalues (B * A) j = x)) := by
    intro x hx
    have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
    have hmem : (x : ℂ) ∈ Fintype.card β • {(0 : ℂ)} +
          Multiset.map (RCLike.ofReal ∘ hAB.isHermitian.eigenvalues) Finset.univ.val ↔
        (x : ℂ) ∈ Fintype.card α • {(0 : ℂ)} +
          Multiset.map (RCLike.ofReal ∘ hBA.isHermitian.eigenvalues) Finset.univ.val := by
      rw [h1]
    have hnot_nsmul : ∀ n : ℕ, (x : ℂ) ∉ n • ({(0 : ℂ)} : Multiset ℂ) := by
      intro n h
      have := Multiset.mem_of_mem_nsmul h
      exact hxC (Multiset.mem_singleton.mp this)
    simp only [Multiset.mem_add, hnot_nsmul, false_or, Multiset.mem_map, Function.comp_apply,
      Finset.mem_val, Finset.mem_univ, true_and] at hmem
    rw [hermEigenvalues_eq_eigenvalues hAB.isHermitian,
        hermEigenvalues_eq_eigenvalues hBA.isHermitian]
    simpa [Complex.ofReal_inj] using hmem
  apply le_antisymm
  · rw [Finset.fold_max_le]
    refine ⟨init_le_fold_max _ _ _, fun i _ => ?_⟩
    rw [max_zero_hermEigenvalues hAB]
    by_cases hi : hermEigenvalues (A * B) i = 0
    · rw [hi]; exact init_le_fold_max _ _ _
    · have hpos : 0 < hermEigenvalues (A * B) i :=
        lt_of_le_of_ne (hermEigenvalues_nonneg hAB i) (Ne.symm hi)
      obtain ⟨j, hj⟩ := (hmem_iff _ hpos).mp ⟨i, rfl⟩
      rw [← hj, ← max_zero_hermEigenvalues hBA j]
      exact le_fold_max_of_mem (f := fun j : β => max 0 (hermEigenvalues (B * A) j)) (Finset.mem_univ j)
  · rw [Finset.fold_max_le]
    refine ⟨init_le_fold_max _ _ _, fun j _ => ?_⟩
    rw [max_zero_hermEigenvalues hBA]
    by_cases hj : hermEigenvalues (B * A) j = 0
    · rw [hj]; exact init_le_fold_max _ _ _
    · have hpos : 0 < hermEigenvalues (B * A) j :=
        lt_of_le_of_ne (hermEigenvalues_nonneg hBA j) (Ne.symm hj)
      obtain ⟨i, hi⟩ := (hmem_iff _ hpos).mpr ⟨j, rfl⟩
      rw [← hi, ← max_zero_hermEigenvalues hAB i]
      exact le_fold_max_of_mem (f := fun i : α => max 0 (hermEigenvalues (A * B) i)) (Finset.mem_univ i)

/-- `‖X‖_{2r}² = ‖X X*‖_r` for every matrix `X : Matrix α β ℂ` and `1 ≤ r`. -/
lemma schattenNorm_two_mul_sq (X : Matrix α β ℂ) {r : ℝ} (hr : 1 ≤ r) :
    (schattenNorm (2 * r) X) ^ 2 = (∑ i : α, (hermEigenvalues (X * Xᴴ) i) ^ r) ^ (1 / r) := by
  have hrpos : 0 < r := by linarith
  have h1 : (Xᴴ * X).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self X
  have h2 : (X * Xᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose X
  have hsum_eq :
      ∑ j : β, (max 0 (hermEigenvalues (Xᴴ * X) j)) ^ ((2 * r) / 2) =
      ∑ i : α, (hermEigenvalues (X * Xᴴ) i) ^ r := by
    have hdiv : (2 * r) / 2 = r := by ring
    rw [hdiv]
    have hA : ∑ j : β, (max 0 (hermEigenvalues (Xᴴ * X) j)) ^ r =
        ∑ j : β, (hermEigenvalues (Xᴴ * X) j) ^ r :=
      Finset.sum_congr rfl fun j _ => by rw [max_zero_hermEigenvalues h1]
    rw [hA]
    exact sum_hermEigenvalues_mul_comm h1.isHermitian h2.isHermitian
      (fun x => x ^ r) (Real.zero_rpow (ne_of_gt hrpos))
  unfold schattenNorm
  rw [hsum_eq]
  have hnonneg : 0 ≤ ∑ i : α, (hermEigenvalues (X * Xᴴ) i) ^ r :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hermEigenvalues_nonneg h2 i) r
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg]
  congr 1
  push_cast
  field_simp

/-- `‖X‖_∞² = max_i λ_i(X X*)` for every matrix `X : Matrix α β ℂ`. -/
lemma schattenInftyNorm_sq_mul_conjTranspose (X : Matrix α β ℂ) :
    (schattenInftyNorm X) ^ 2 =
      Finset.univ.fold max 0 (fun i : α => hermEigenvalues (X * Xᴴ) i) := by
  have h1 : (Xᴴ * X).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self X
  have h2 : (X * Xᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose X
  unfold schattenInftyNorm
  rw [Real.sq_sqrt (init_le_fold_max _ _ _)]
  rw [fold_max_hermEigenvalues_mul_comm h1 h2]
  congr 1
  ext i
  exact max_zero_hermEigenvalues h2 i

/-- Explicit quadratic eigenvalues of any `2 × 2` Hermitian matrix `M`. -/
lemma herm2x2_eigenvalues_pair {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.IsHermitian) :
    let a := (M 0 0).re
    let b := (M 1 1).re
    let d := Real.sqrt ((a - b) ^ 2 + 4 * ‖M 0 1‖ ^ 2)
    let lPlus := (a + b + d) / 2
    let lMinus := (a + b - d) / 2
    (hermEigenvalues M 0 = lPlus ∧ hermEigenvalues M 1 = lMinus) ∨
    (hermEigenvalues M 0 = lMinus ∧ hermEigenvalues M 1 = lPlus) := by
  dsimp only
  set a := (M 0 0).re
  set b := (M 1 1).re
  set d := Real.sqrt ((a - b) ^ 2 + 4 * ‖M 0 1‖ ^ 2)
  have h00 : M 0 0 = (a : ℂ) := by
    have h := congrFun (congrFun hM 0) 0
    simp only [Matrix.conjTranspose_apply, Complex.star_def] at h
    exact Complex.ext rfl (by
      have hi := congrArg Complex.im h
      simp only [Complex.conj_im, Complex.ofReal_im] at hi ⊢
      linarith)
  have h11 : M 1 1 = (b : ℂ) := by
    have h := congrFun (congrFun hM 1) 1
    simp only [Matrix.conjTranspose_apply, Complex.star_def] at h
    exact Complex.ext rfl (by
      have hi := congrArg Complex.im h
      simp only [Complex.conj_im, Complex.ofReal_im] at hi ⊢
      linarith)
  have h10 : M 1 0 = star (M 0 1) := by
    have h := congrFun (congrFun hM 1) 0
    simpa [Matrix.conjTranspose_apply] using h.symm
  have htr : hermEigenvalues M 0 + hermEigenvalues M 1 = a + b := by
    have ht := trace_re_eq_sum_hermEigenvalues hM
    simp only [Fin.sum_univ_two, Matrix.trace, Matrix.diag_apply, Complex.add_re] at ht
    linarith
  have hdet : hermEigenvalues M 0 * hermEigenvalues M 1 = a * b - ‖M 0 1‖ ^ 2 := by
    have hd := hM.det_eq_prod_eigenvalues
    rw [Matrix.det_fin_two, Fin.prod_univ_two, h00, h11, h10] at hd
    have hmul : M 0 1 * star (M 0 1) = ((‖M 0 1‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hmul] at hd
    have hre := congrArg Complex.re hd
    simp only [RCLike.ofReal_eq_complex_ofReal, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
    rw [hermEigenvalues_eq_eigenvalues hM]
    linarith
  have hsq : (hermEigenvalues M 0 - hermEigenvalues M 1) ^ 2 = d ^ 2 := by
    have hd_sq : d ^ 2 = (a - b) ^ 2 + 4 * ‖M 0 1‖ ^ 2 :=
      Real.sq_sqrt (by positivity)
    rw [hd_sq]
    have hdiff_sq : (hermEigenvalues M 0 - hermEigenvalues M 1) ^ 2 =
        (hermEigenvalues M 0 + hermEigenvalues M 1) ^ 2 -
        4 * (hermEigenvalues M 0 * hermEigenvalues M 1) := by ring
    rw [hdiff_sq, htr, hdet]
    ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
  · left; constructor <;> linarith
  · right; constructor <;> linarith

lemma herm2x2_sum_eq {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.IsHermitian) (f : ℝ → ℝ) :
    let a := (M 0 0).re
    let b := (M 1 1).re
    let d := Real.sqrt ((a - b) ^ 2 + 4 * ‖M 0 1‖ ^ 2)
    ∑ i : Fin 2, f (hermEigenvalues M i) = f ((a + b + d) / 2) + f ((a + b - d) / 2) := by
  dsimp only
  rw [Fin.sum_univ_two]
  rcases herm2x2_eigenvalues_pair hM with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [h0, h1]
  · rw [h0, h1, add_comm]

lemma herm2x2_max_eq {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.PosSemidef) :
    let a := (M 0 0).re
    let b := (M 1 1).re
    let d := Real.sqrt ((a - b) ^ 2 + 4 * ‖M 0 1‖ ^ 2)
    Finset.univ.fold max 0 (fun i : Fin 2 => hermEigenvalues M i) = (a + b + d) / 2 := by
  dsimp only
  set a := (M 0 0).re
  set b := (M 1 1).re
  set d := Real.sqrt ((a - b) ^ 2 + 4 * ‖M 0 1‖ ^ 2)
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hfold : Finset.univ.fold max 0 (fun i : Fin 2 => hermEigenvalues M i) =
      max 0 (max (hermEigenvalues M 0) (hermEigenvalues M 1)) := by
    change Finset.fold max 0 (fun i : Fin 2 => hermEigenvalues M i) ({0, 1} : Finset (Fin 2)) = _
    rw [Finset.fold_insert (by decide), Finset.fold_singleton]
    ac_rfl
  rw [hfold]
  have h0nn : 0 ≤ hermEigenvalues M 0 := hermEigenvalues_nonneg hM 0
  have h1nn : 0 ≤ hermEigenvalues M 1 := hermEigenvalues_nonneg hM 1
  rcases herm2x2_eigenvalues_pair hM.isHermitian with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · change hermEigenvalues M 0 = (a + b + d) / 2 at h0
    change hermEigenvalues M 1 = (a + b - d) / 2 at h1
    rw [h0] at h0nn ⊢
    rw [h1] at h1nn ⊢
    have hge : (a + b - d) / 2 ≤ (a + b + d) / 2 := by linarith
    rw [max_eq_left hge, max_eq_right h0nn]
  · change hermEigenvalues M 0 = (a + b - d) / 2 at h0
    change hermEigenvalues M 1 = (a + b + d) / 2 at h1
    rw [h0] at h0nn ⊢
    rw [h1] at h1nn ⊢
    have hge : (a + b - d) / 2 ≤ (a + b + d) / 2 := by linarith
    rw [max_eq_right hge, max_eq_right h1nn]

end SharedSpectralHelpers

section Lemma51

/-- Elementary 2D reverse-triangle inequality: `|√(u² + w) - √(v² + w)| ≤ |u - v|` for `w ≥ 0`. -/
private lemma abs_sqrt_sq_add_sub_le (u v w : ℝ) (hw : 0 ≤ w) :
    |Real.sqrt (u ^ 2 + w) - Real.sqrt (v ^ 2 + w)| ≤ |u - v| := by
  have h1 : 0 ≤ Real.sqrt (u ^ 2 + w) := Real.sqrt_nonneg _
  have h2 : 0 ≤ Real.sqrt (v ^ 2 + w) := Real.sqrt_nonneg _
  have hsq : (Real.sqrt (u ^ 2 + w) - Real.sqrt (v ^ 2 + w)) ^ 2 ≤ (u - v) ^ 2 := by
    have hmul : u * v + w ≤ Real.sqrt (u ^ 2 + w) * Real.sqrt (v ^ 2 + w) := by
      by_cases huv : u * v + w ≤ 0
      · exact le_trans huv (mul_nonneg h1 h2)
      · push Not at huv
        rw [← Real.sqrt_mul (by positivity)]
        refine Real.le_sqrt_of_sq_le ?_
        nlinarith [sq_nonneg (u - v), hw]
    have hs1 : Real.sqrt (u ^ 2 + w) ^ 2 = u ^ 2 + w := Real.sq_sqrt (by positivity)
    have hs2 : Real.sqrt (v ^ 2 + w) ^ 2 = v ^ 2 + w := Real.sq_sqrt (by positivity)
    nlinarith [hs1, hs2, hmul]
  exact sq_le_sq.mp hsq

/-- Two-variable majorization for convex `x ↦ x^r` (`r ≥ 1`): if `0 ≤ y₂ ≤ x₂ ≤ x₁ ≤ y₁` and
`x₁ + x₂ = y₁ + y₂`, then `x₁^r + x₂^r ≤ y₁^r + y₂^r`. -/
private lemma rpow_add_le_of_majorizes {x1 x2 y1 y2 r : ℝ} (hr : 1 ≤ r)
    (hy2_nn : 0 ≤ y2) (hle1 : y2 ≤ x2) (hle2 : x2 ≤ x1) (hle3 : x1 ≤ y1)
    (hsum : x1 + x2 = y1 + y2) :
    x1 ^ r + x2 ^ r ≤ y1 ^ r + y2 ^ r := by
  by_cases hdeg : y1 = y2
  · have hx1 : x1 = y1 := by linarith
    have hx2 : x2 = y2 := by linarith
    rw [hx1, hx2]
  · have hpos : 0 < y1 - y2 := lt_of_le_of_ne (by linarith) (sub_ne_zero.mpr hdeg).symm
    set θ : ℝ := (x1 - y2) / (y1 - y2)
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (le_of_lt hpos)
    have hθ1 : θ ≤ 1 := (div_le_one hpos).mpr (by linarith)
    have h1mθ0 : 0 ≤ 1 - θ := by linarith
    have hx1_eq : θ * y1 + (1 - θ) * y2 = x1 := by
      simp only [θ]; field_simp; ring
    have hx2_eq : (1 - θ) * y1 + θ * y2 = x2 := by
      have hne : y1 - y2 ≠ 0 := ne_of_gt hpos
      simp only [θ]
      field_simp [hne]
      nlinarith [hsum]
    have hconv := convexOn_rpow hr
    have h1 := hconv.2 (Set.mem_Ici.mpr (by linarith : 0 ≤ y1)) (Set.mem_Ici.mpr hy2_nn)
      hθ0 h1mθ0 (by ring : θ + (1 - θ) = 1)
    have h2 := hconv.2 (Set.mem_Ici.mpr (by linarith : 0 ≤ y1)) (Set.mem_Ici.mpr hy2_nn)
      h1mθ0 hθ0 (by ring : (1 - θ) + θ = 1)
    simp only [smul_eq_mul] at h1 h2
    rw [hx1_eq] at h1
    rw [hx2_eq] at h2
    linarith

/-- **Lemma 5.1:** Entrywise monotonicity of Schatten `2r`-norms (`1 ≤ r ≤ ∞`) for
nonnegative `2 × N` real matrices. -/
theorem lemma51_two_row_monotonicity (N : ℕ) (A B : Matrix (Fin 2) (Fin N) ℝ)
    (hAB : ∀ i j, 0 ≤ A i j ∧ A i j ≤ B i j) :
    (∀ r : ℝ, 1 ≤ r →
      schattenNorm (2 * r) (A.map (fun x => (x : ℂ))) ≤
        schattenNorm (2 * r) (B.map (fun x => (x : ℂ)))) ∧
    schattenInftyNorm (A.map (fun x => (x : ℂ))) ≤
      schattenInftyNorm (B.map (fun x => (x : ℂ))) := by
  set AC : Matrix (Fin 2) (Fin N) ℂ := A.map (fun x => (x : ℂ))
  set BC : Matrix (Fin 2) (Fin N) ℂ := B.map (fun x => (x : ℂ))
  set GA := AC * ACᴴ
  set GB := BC * BCᴴ
  have hGA_psd : GA.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose AC
  have hGB_psd : GB.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose BC
  set α0 : ℝ := ∑ j : Fin N, A 0 j ^ 2
  set α1 : ℝ := ∑ j : Fin N, A 1 j ^ 2
  set γA : ℝ := ∑ j : Fin N, A 0 j * A 1 j
  set β0 : ℝ := ∑ j : Fin N, B 0 j ^ 2
  set β1 : ℝ := ∑ j : Fin N, B 1 j ^ 2
  set γB : ℝ := ∑ j : Fin N, B 0 j * B 1 j
  have hGA00 : (GA 0 0).re = α0 := by
    simp [GA, AC, α0, Matrix.mul_apply, sq]
  have hGA11 : (GA 1 1).re = α1 := by
    simp [GA, AC, α1, Matrix.mul_apply, sq]
  have hGA01_norm : ‖GA 0 1‖ = γA := by
    have hval : GA 0 1 = (γA : ℂ) := by
      simp [GA, AC, γA, Matrix.mul_apply]
    have hnn : 0 ≤ γA := Finset.sum_nonneg fun j _ =>
      mul_nonneg (hAB 0 j).1 (hAB 1 j).1
    rw [hval, Complex.norm_real, Real.norm_of_nonneg hnn]
  have hGB00 : (GB 0 0).re = β0 := by
    simp [GB, BC, β0, Matrix.mul_apply, sq]
  have hGB11 : (GB 1 1).re = β1 := by
    simp [GB, BC, β1, Matrix.mul_apply, sq]
  have hGB01_norm : ‖GB 0 1‖ = γB := by
    have hval : GB 0 1 = (γB : ℂ) := by
      simp [GB, BC, γB, Matrix.mul_apply]
    have hnn : 0 ≤ γB := Finset.sum_nonneg fun j _ =>
      mul_nonneg (le_trans (hAB 0 j).1 (hAB 0 j).2) (le_trans (hAB 1 j).1 (hAB 1 j).2)
    rw [hval, Complex.norm_real, Real.norm_of_nonneg hnn]
  have hα0_le : α0 ≤ β0 := Finset.sum_le_sum fun j _ =>
    pow_le_pow_left₀ (hAB 0 j).1 (hAB 0 j).2 2
  have hα1_le : α1 ≤ β1 := Finset.sum_le_sum fun j _ =>
    pow_le_pow_left₀ (hAB 1 j).1 (hAB 1 j).2 2
  have hγ_le : γA ≤ γB := Finset.sum_le_sum fun j _ =>
    mul_le_mul (hAB 0 j).2 (hAB 1 j).2 (hAB 1 j).1 (le_trans (hAB 0 j).1 (hAB 0 j).2)
  have hγA_nn : 0 ≤ γA := Finset.sum_nonneg fun j _ =>
    mul_nonneg (hAB 0 j).1 (hAB 1 j).1
  have hγB_nn : 0 ≤ γB := le_trans hγA_nn hγ_le
  set dA := Real.sqrt ((α0 - α1) ^ 2 + 4 * γA ^ 2)
  set dM := Real.sqrt ((β0 - β1) ^ 2 + 4 * γA ^ 2)
  set dB := Real.sqrt ((β0 - β1) ^ 2 + 4 * γB ^ 2)
  set lA1 := (α0 + α1 + dA) / 2
  set lA2 := (α0 + α1 - dA) / 2
  set lM1 := (β0 + β1 + dM) / 2
  set lM2 := (β0 + β1 - dM) / 2
  set lB1 := (β0 + β1 + dB) / 2
  set lB2 := (β0 + β1 - dB) / 2
  have hCS_A : γA ^ 2 ≤ α0 * α1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A 0) (A 1)
  have hCS_B : γB ^ 2 ≤ β0 * β1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (B 0) (B 1)
  have hα0_nn : 0 ≤ α0 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hα1_nn : 0 ≤ α1 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hβ0_nn : 0 ≤ β0 := le_trans hα0_nn hα0_le
  have hβ1_nn : 0 ≤ β1 := le_trans hα1_nn hα1_le
  have hdA_le : dA ≤ α0 + α1 := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hdB_le : dB ≤ β0 + β1 := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hdM_le_dB : dM ≤ dB := Real.sqrt_le_sqrt (by nlinarith)
  have hdA_nn : 0 ≤ dA := Real.sqrt_nonneg _
  have hdM_nn : 0 ≤ dM := Real.sqrt_nonneg _
  have hdiff : |dM - dA| ≤ (β0 + β1) - (α0 + α1) := by
    have h1 := abs_sqrt_sq_add_sub_le (β0 - β1) (α0 - α1) (4 * γA ^ 2) (by positivity)
    have h2 : |(β0 - β1) - (α0 - α1)| ≤ (β0 - α0) + (β1 - α1) := by
      have heq : (β0 - β1) - (α0 - α1) = (β0 - α0) - (β1 - α1) := by ring
      rw [heq, abs_le]
      constructor <;> linarith
    linarith
  have hlA1_le_lM1 : lA1 ≤ lM1 := by
    have := (abs_le.mp hdiff).1
    dsimp only [lA1, lM1]; linarith
  have hlA2_le_lM2 : lA2 ≤ lM2 := by
    have := (abs_le.mp hdiff).2
    dsimp only [lA2, lM2]; linarith
  have hlA2_nn : 0 ≤ lA2 := by dsimp only [lA2]; linarith
  have hlA1_nn : 0 ≤ lA1 := by dsimp only [lA1]; linarith
  have hlB2_nn : 0 ≤ lB2 := by dsimp only [lB2]; linarith
  constructor
  · intro r hr
    have hrpos : 0 < r := by linarith
    have h1 : lA1 ^ r + lA2 ^ r ≤ lM1 ^ r + lM2 ^ r :=
      add_le_add (Real.rpow_le_rpow hlA1_nn hlA1_le_lM1 (le_of_lt hrpos))
        (Real.rpow_le_rpow hlA2_nn hlA2_le_lM2 (le_of_lt hrpos))
    have h2 : lM1 ^ r + lM2 ^ r ≤ lB1 ^ r + lB2 ^ r :=
      rpow_add_le_of_majorizes hr hlB2_nn
        (by dsimp only [lB2, lM2]; linarith)
        (by dsimp only [lM2, lM1]; linarith)
        (by dsimp only [lM1, lB1]; linarith)
        (by dsimp only [lM1, lM2, lB1, lB2]; ring)
    have hsumA : ∑ i : Fin 2, (hermEigenvalues GA i) ^ r = lA1 ^ r + lA2 ^ r := by
      have h := herm2x2_sum_eq hGA_psd.isHermitian (fun x => x ^ r)
      simpa [hGA00, hGA11, hGA01_norm, dA, lA1, lA2] using h
    have hsumB : ∑ i : Fin 2, (hermEigenvalues GB i) ^ r = lB1 ^ r + lB2 ^ r := by
      have h := herm2x2_sum_eq hGB_psd.isHermitian (fun x => x ^ r)
      simpa [hGB00, hGB11, hGB01_norm, dB, lB1, lB2] using h
    have hsq_le : (schattenNorm (2 * r) AC) ^ 2 ≤ (schattenNorm (2 * r) BC) ^ 2 := by
      rw [schattenNorm_two_mul_sq AC hr, schattenNorm_two_mul_sq BC hr, hsumA, hsumB]
      exact Real.rpow_le_rpow (by positivity) (le_trans h1 h2) (by positivity)
    have hnnA : 0 ≤ schattenNorm (2 * r) AC := by
      unfold schattenNorm
      exact Real.rpow_nonneg (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (le_max_left _ _) _) _
    have hnnB : 0 ≤ schattenNorm (2 * r) BC := by
      unfold schattenNorm
      exact Real.rpow_nonneg (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (le_max_left _ _) _) _
    nlinarith [sq_nonneg (schattenNorm (2 * r) AC - schattenNorm (2 * r) BC)]
  · have hsq_le : (schattenInftyNorm AC) ^ 2 ≤ (schattenInftyNorm BC) ^ 2 := by
      rw [schattenInftyNorm_sq_mul_conjTranspose AC, schattenInftyNorm_sq_mul_conjTranspose BC]
      have hAmax := herm2x2_max_eq hGA_psd
      have hBmax := herm2x2_max_eq hGB_psd
      simp only [hGA00, hGA11, hGA01_norm, hGB00, hGB11, hGB01_norm] at hAmax hBmax
      rw [hAmax, hBmax]
      dsimp only [lA1, lM1, lB1] at hlA1_le_lM1
      linarith
    have hnnA : 0 ≤ schattenInftyNorm AC := Real.sqrt_nonneg _
    have hnnB : 0 ≤ schattenInftyNorm BC := Real.sqrt_nonneg _
    nlinarith [sq_nonneg (schattenInftyNorm AC - schattenInftyNorm BC)]

end Lemma51

section Section4Derivatives

/-- Derivative of `t ↦ x ^ t` for `x > 0`. -/
private lemma hasDerivAt_const_rpow_pos {x : ℝ} (hx : 0 < x) (s : ℝ) :
    HasDerivAt (fun t : ℝ => x ^ t) (x ^ s * Real.log x) s := by
  have heq : (fun t : ℝ => x ^ t) = fun t => Real.exp (t * Real.log x) := by
    ext t
    rw [Real.rpow_def_of_pos hx, mul_comm]
  rw [heq]
  have h : HasDerivAt (fun t : ℝ => Real.exp (t * Real.log x))
      (Real.exp (s * Real.log x) * (1 * Real.log x)) s :=
    ((hasDerivAt_id s).mul_const (Real.log x)).exp
  convert h using 1
  rw [Real.rpow_def_of_pos hx, mul_comm (Real.log x) s, one_mul]

/-- Elementary bound `x (log x)² ≤ 4 / e²` for `x ∈ (0, 1]`. -/
private lemma mul_log_sq_le_four_div_exp_sq {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    x * (Real.log x) ^ 2 ≤ 4 / (Real.exp 1) ^ 2 := by
  set u : ℝ := -(Real.log x) / 2
  have hu_nn : 0 ≤ u := by
    have : Real.log x ≤ 0 := Real.log_nonpos (le_of_lt hx0) hx1
    dsimp only [u]; linarith
  have h1 : u ≤ Real.exp (u - 1) := by
    have := Real.add_one_le_exp (u - 1)
    linarith
  have h2 : u * Real.exp (-u) ≤ (Real.exp 1)⁻¹ := by
    have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos (-u)))
    rw [← Real.exp_add] at hmul
    have hexp : u - 1 + -u = -(1 : ℝ) := by ring
    rw [hexp, Real.exp_neg 1] at hmul
    exact hmul
  have h3 : (u * Real.exp (-u)) ^ 2 ≤ ((Real.exp 1)⁻¹) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hu_nn (le_of_lt (Real.exp_pos (-u)))) h2 2
  have h4 : Real.exp (-u) ^ 2 = x := by
    rw [← Real.exp_nat_mul]
    have : (2 : ℕ) * (-u) = Real.log x := by simp [u]; ring
    rw [this, Real.exp_log hx0]
  have h5 : 4 * (u * Real.exp (-u)) ^ 2 = x * (Real.log x) ^ 2 := by
    rw [mul_pow, h4]
    simp only [u]
    ring
  rw [← h5, div_eq_mul_inv, ← inv_pow]
  linarith

/-- **Eq. (4.7):** Uniform Taylor remainder bound on `[0, 1]` for `r > 1`. -/
theorem eq47_uniform_taylor_bound (x r : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hr : 1 < r) :
    |(if x = 0 then 0 else (x ^ r - x) / (r - 1)) - xLogx x| ≤
      (2 / (Real.exp 1) ^ 2) * (r - 1) := by
  by_cases hx : x = 0
  · simp only [hx, ↓reduceIte, xLogx, le_refl, sub_self, abs_zero]
    positivity
  · have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx)
    simp only [hx, ↓reduceIte, xLogx, not_le.mpr hxpos]
    let g : ℝ → ℝ := fun s => x ^ s - x - (s - 1) * (x * Real.log x)
    let g' : ℝ → ℝ := fun s => x ^ s * Real.log x - x * Real.log x
    let g'' : ℝ → ℝ := fun s => x ^ s * (Real.log x) ^ 2
    let q : ℝ → ℝ := fun s => (s - 1) ^ 2
    let q' : ℝ → ℝ := fun s => 2 * (s - 1)
    have hg_deriv : ∀ s : ℝ, HasDerivAt g (g' s) s := by
      intro s
      have h1 := hasDerivAt_const_rpow_pos hxpos s
      have h2 : HasDerivAt (fun t : ℝ => (t - 1) * (x * Real.log x)) (1 * (x * Real.log x)) s :=
        ((hasDerivAt_id s).sub_const 1).mul_const _
      have h3 := (h1.sub_const x).sub h2
      convert h3 using 1
      simp only [g']
      ring
    have hg'_deriv : ∀ s : ℝ, HasDerivAt g' (g'' s) s := by
      intro s
      have h1 := hasDerivAt_const_rpow_pos hxpos s
      have h2 := (h1.mul_const (Real.log x)).sub_const (x * Real.log x)
      convert h2 using 1
      simp only [g'']
      ring
    have hq_deriv : ∀ s : ℝ, HasDerivAt q (q' s) s := by
      intro s
      have h1 : HasDerivAt (fun t : ℝ => (t - 1) ^ 2) ((2 : ℕ) * (s - 1) ^ (2 - 1) * 1) s :=
        ((hasDerivAt_id s).sub_const 1).pow 2
      convert h1 using 1
      simp only [q']
      norm_num
    obtain ⟨c, ⟨hc1, hcr⟩, hcmvt⟩ := exists_ratio_hasDerivAt_eq_ratio_slope g g' hr
      (fun s _ => (hg_deriv s).continuousAt.continuousWithinAt)
      (fun s _ => hg_deriv s)
      q q'
      (fun s _ => (hq_deriv s).continuousAt.continuousWithinAt)
      (fun s _ => hq_deriv s)
    obtain ⟨ξ, ⟨hξ1, hξc⟩, hmvt⟩ := exists_hasDerivAt_eq_slope g' g'' hc1
      (fun s _ => (hg'_deriv s).continuousAt.continuousWithinAt)
      (fun s _ => hg'_deriv s)
    have hg1 : g 1 = 0 := by simp [g]
    have hg'1 : g' 1 = 0 := by simp [g']
    have hq1 : q 1 = 0 := by simp [q]
    have hrm1_pos : 0 < r - 1 := by linarith
    have hcm1_pos : 0 < c - 1 := by linarith
    have hgr : g r = (r - 1) ^ 2 / 2 * g'' ξ := by
      rw [hg1, hq1, sub_zero, sub_zero] at hcmvt
      rw [hg'1, sub_zero] at hmvt
      have hg'c : g' c = (c - 1) * g'' ξ := by
        have hmul := (div_eq_iff (ne_of_gt hcm1_pos)).mp hmvt.symm
        linarith
      simp only [q, q'] at hcmvt
      rw [hg'c] at hcmvt
      have hcancel : 2 * g r = g'' ξ * (r - 1) ^ 2 := by
        nlinarith [hcm1_pos, hcmvt]
      linarith
    have hdiff_eq : (x ^ r - x) / (r - 1) - x * Real.log x = ((r - 1) / 2) * g'' ξ := by
      have h1 : (x ^ r - x) / (r - 1) - x * Real.log x = g r / (r - 1) := by
        simp only [g]
        field_simp
      rw [h1, hgr]
      field_simp
    rw [hdiff_eq]
    have hξ_bound : x ^ ξ ≤ x := by
      calc x ^ ξ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hxpos hx1 (le_of_lt hξ1)
        _ = x := Real.rpow_one x
    have hg''_nn : 0 ≤ g'' ξ := by
      simp only [g'']
      exact mul_nonneg (Real.rpow_nonneg (le_of_lt hxpos) ξ) (sq_nonneg _)
    have hg''_le : g'' ξ ≤ 4 / (Real.exp 1) ^ 2 := by
      calc g'' ξ = x ^ ξ * (Real.log x) ^ 2 := rfl
        _ ≤ x * (Real.log x) ^ 2 := mul_le_mul_of_nonneg_right hξ_bound (sq_nonneg _)
        _ ≤ 4 / (Real.exp 1) ^ 2 := mul_log_sq_le_four_div_exp_sq hxpos hx1
    rw [abs_of_nonneg (mul_nonneg (by linarith) hg''_nn)]
    have hstep := mul_le_mul_of_nonneg_left hg''_le (show 0 ≤ (r - 1) / 2 by linarith)
    calc (r - 1) / 2 * g'' ξ ≤ (r - 1) / 2 * (4 / (Real.exp 1) ^ 2) := hstep
      _ = (2 / (Real.exp 1) ^ 2) * (r - 1) := by ring

/-- **Eq. (4.8):** Eigenvalue-free `2 × 2` PSD right-derivative limit at `r ↓ 1`. -/
theorem eq48_two_by_two_right_deriv
    (M : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (G : Matrix (Fin 2) (Fin 2) ℂ)
    (hM : ∀ r : ℝ, 1 ≤ r → (M r).PosSemidef ∧ (M r).trace.re ≤ 1)
    (hG : G.PosSemidef)
    (hlim : ∀ i j : Fin 2,
      Tendsto (fun r => M r i j) (nhdsWithin 1 (Set.Ioi 1)) (nhds (G i j))) :
    Tendsto
      (fun r : ℝ =>
        ((∑ a : Fin 2, (max 0 (hermEigenvalues (M r) a)) ^ r) - (M r).trace.re) / (r - 1))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (- vnEntropy G)) := by
  let aM : ℝ → ℝ := fun r => (M r 0 0).re
  let bM : ℝ → ℝ := fun r => (M r 1 1).re
  let dM : ℝ → ℝ := fun r => Real.sqrt ((aM r - bM r) ^ 2 + 4 * ‖M r 0 1‖ ^ 2)
  let lP : ℝ → ℝ := fun r => (aM r + bM r + dM r) / 2
  let lN : ℝ → ℝ := fun r => (aM r + bM r - dM r) / 2
  let aG : ℝ := (G 0 0).re
  let bG : ℝ := (G 1 1).re
  let dG : ℝ := Real.sqrt ((aG - bG) ^ 2 + 4 * ‖G 0 1‖ ^ 2)
  let lPG : ℝ := (aG + bG + dG) / 2
  let lNG : ℝ := (aG + bG - dG) / 2
  have ha_lim : Tendsto aM (nhdsWithin 1 (Set.Ioi 1)) (nhds aG) :=
    (Complex.continuous_re.tendsto _).comp (hlim 0 0)
  have hb_lim : Tendsto bM (nhdsWithin 1 (Set.Ioi 1)) (nhds bG) :=
    (Complex.continuous_re.tendsto _).comp (hlim 1 1)
  have hc_lim : Tendsto (fun r => ‖M r 0 1‖) (nhdsWithin 1 (Set.Ioi 1)) (nhds ‖G 0 1‖) :=
    (continuous_norm.tendsto _).comp (hlim 0 1)
  have hd_lim : Tendsto dM (nhdsWithin 1 (Set.Ioi 1)) (nhds dG) :=
    (Real.continuous_sqrt.tendsto _).comp
      (((ha_lim.sub hb_lim).pow 2).add ((hc_lim.pow 2).const_mul 4))
  have hlP_lim : Tendsto lP (nhdsWithin 1 (Set.Ioi 1)) (nhds lPG) :=
    ((ha_lim.add hb_lim).add hd_lim).div_const 2
  have hlN_lim : Tendsto lN (nhdsWithin 1 (Set.Ioi 1)) (nhds lNG) :=
    ((ha_lim.add hb_lim).sub hd_lim).div_const 2
  have hxLogx_cont : Continuous xLogx := by
    have heq : xLogx = fun x => max 0 x * Real.log (max 0 x) := by
      ext x
      by_cases hx : x ≤ 0
      · simp [xLogx, hx]
      · simp [xLogx, hx, max_eq_right (le_of_lt (not_le.mp hx))]
    rw [heq]
    exact Real.continuous_mul_log.comp (continuous_const.max continuous_id)
  have htarget : - vnEntropy G = xLogx lPG + xLogx lNG := by
    unfold vnEntropy
    rw [neg_neg]
    exact herm2x2_sum_eq hG.isHermitian xLogx
  rw [htarget]
  have hsum_lim : Tendsto (fun r => xLogx (lP r) + xLogx (lN r))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (xLogx lPG + xLogx lNG)) :=
    ((hxLogx_cont.tendsto lPG).comp hlP_lim).add ((hxLogx_cont.tendsto lNG).comp hlN_lim)
  have hdiff_zero : Tendsto
      (fun r : ℝ =>
        (((∑ a : Fin 2, (max 0 (hermEigenvalues (M r) a)) ^ r) - (M r).trace.re) / (r - 1)) -
        (xLogx (lP r) + xLogx (lN r)))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
    refine squeeze_zero_norm' (a := fun r => (4 / (Real.exp 1) ^ 2) * (r - 1)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with r hr
      have hr1 : 1 < r := hr
      have hMr := hM r (le_of_lt hr1)
      have htr : (M r).trace.re = lP r + lN r := by
        simp only [lP, lN, aM, bM, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
          Complex.add_re]
        ring
      have hpow : ∑ a : Fin 2, (max 0 (hermEigenvalues (M r) a)) ^ r =
          (lP r) ^ r + (lN r) ^ r := by
        have h1 : ∑ a : Fin 2, (max 0 (hermEigenvalues (M r) a)) ^ r =
            ∑ a : Fin 2, (hermEigenvalues (M r) a) ^ r :=
          Finset.sum_congr rfl fun a _ => by rw [max_zero_hermEigenvalues hMr.1]
        rw [h1]
        exact herm2x2_sum_eq hMr.1.isHermitian (fun x => x ^ r)
      have hpair := herm2x2_eigenvalues_pair hMr.1.isHermitian
      have h0nn := hermEigenvalues_nonneg hMr.1 0
      have h0le := le_trans (hermEigenvalues_le_trace_re hMr.1 0) hMr.2
      have h1nn := hermEigenvalues_nonneg hMr.1 1
      have h1le := le_trans (hermEigenvalues_le_trace_re hMr.1 1) hMr.2
      have hlP_nn : 0 ≤ lP r ∧ lP r ≤ 1 := by
        rcases hpair with ⟨h0, _⟩ | ⟨_, h1⟩
        · change hermEigenvalues (M r) 0 = lP r at h0
          rw [← h0]; exact ⟨h0nn, h0le⟩
        · change hermEigenvalues (M r) 1 = lP r at h1
          rw [← h1]; exact ⟨h1nn, h1le⟩
      have hlN_nn : 0 ≤ lN r ∧ lN r ≤ 1 := by
        rcases hpair with ⟨_, h1⟩ | ⟨h0, _⟩
        · change hermEigenvalues (M r) 1 = lN r at h1
          rw [← h1]; exact ⟨h1nn, h1le⟩
        · change hermEigenvalues (M r) 0 = lN r at h0
          rw [← h0]; exact ⟨h0nn, h0le⟩
      have hfrP : (if lP r = 0 then 0 else ((lP r) ^ r - lP r) / (r - 1)) =
          ((lP r) ^ r - lP r) / (r - 1) := by
        split_ifs with h0
        · rw [h0, Real.zero_rpow (by linarith)]; ring
        · rfl
      have hfrN : (if lN r = 0 then 0 else ((lN r) ^ r - lN r) / (r - 1)) =
          ((lN r) ^ r - lN r) / (r - 1) := by
        split_ifs with h0
        · rw [h0, Real.zero_rpow (by linarith)]; ring
        · rfl
      have hbP := eq47_uniform_taylor_bound (lP r) r hlP_nn.1 hlP_nn.2 hr1
      have hbN := eq47_uniform_taylor_bound (lN r) r hlN_nn.1 hlN_nn.2 hr1
      rw [hfrP] at hbP
      rw [hfrN] at hbN
      rw [hpow, htr, Real.norm_eq_abs]
      have hsplit : ((lP r ^ r + lN r ^ r) - (lP r + lN r)) / (r - 1) -
          (xLogx (lP r) + xLogx (lN r)) =
          (((lP r ^ r - lP r) / (r - 1)) - xLogx (lP r)) +
          (((lN r ^ r - lN r) / (r - 1)) - xLogx (lN r)) := by ring
      rw [hsplit]
      calc |(((lP r ^ r - lP r) / (r - 1)) - xLogx (lP r)) +
            (((lN r ^ r - lN r) / (r - 1)) - xLogx (lN r))|
          ≤ |((lP r ^ r - lP r) / (r - 1)) - xLogx (lP r)| +
            |((lN r ^ r - lN r) / (r - 1)) - xLogx (lN r)| := abs_add_le _ _
        _ ≤ (2 / (Real.exp 1) ^ 2) * (r - 1) + (2 / (Real.exp 1) ^ 2) * (r - 1) :=
            add_le_add hbP hbN
        _ = (4 / (Real.exp 1) ^ 2) * (r - 1) := by ring
    · have h0 : Tendsto (fun r : ℝ => (4 / (Real.exp 1) ^ 2) * (r - 1))
          (nhdsWithin 1 (Set.Ioi 1)) (nhds ((4 / (Real.exp 1) ^ 2) * (1 - 1))) :=
        (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.sub_const 1)).const_mul _
      simpa using h0
  have hcomb := hdiff_zero.add hsum_lim
  simpa using hcomb

/-- **Eq. (4.9):** Single-branch Rényi right-derivative limit at `r ↓ 1`. -/
theorem eq49_branch_renyi_right_deriv (d : ℕ) (τ : Matrix (Fin d) (Fin d) ℂ)
    (hτ : IsDensityMatrix τ) :
    Tendsto
      (fun r : ℝ =>
        ((∑ a : Fin d, (max 0 (hermEigenvalues τ a)) ^ r) ^ (1 / r) - 1) / (r - 1))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (- vnEntropy τ)) := by
  let S : ℝ → ℝ := fun r => ∑ a : Fin d, (max 0 (hermEigenvalues τ a)) ^ r
  have hS1 : S 1 = 1 := by
    simp only [S, Real.rpow_one]
    have h1 : ∑ a : Fin d, max 0 (hermEigenvalues τ a) = ∑ a : Fin d, hermEigenvalues τ a :=
      Finset.sum_congr rfl fun a _ => max_zero_hermEigenvalues hτ.1 a
    rw [h1, ← trace_re_eq_sum_hermEigenvalues hτ.1.isHermitian, hτ.2]
    simp
  have hS_deriv : HasDerivAt S (- vnEntropy τ) 1 := by
    have hterm : ∀ a : Fin d,
        HasDerivAt (fun r : ℝ => (max 0 (hermEigenvalues τ a)) ^ r)
          (xLogx (hermEigenvalues τ a)) 1 := by
      intro a
      rw [max_zero_hermEigenvalues hτ.1 a]
      by_cases ha : hermEigenvalues τ a = 0
      · rw [ha]
        have hx0 : xLogx 0 = 0 := by simp [xLogx]
        rw [hx0]
        have hEq : (fun r : ℝ => (0 : ℝ) ^ r) =ᶠ[nhds (1 : ℝ)] (fun _ => 0) := by
          filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with r hr
          exact Real.zero_rpow (ne_of_gt hr)
        exact (hasDerivAt_const (1 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hEq
      · have hpos : 0 < hermEigenvalues τ a :=
          lt_of_le_of_ne (hermEigenvalues_nonneg hτ.1 a) (Ne.symm ha)
        have h := hasDerivAt_const_rpow_pos hpos 1
        simpa [xLogx, not_le.mpr hpos] using h
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun a _ => hterm a)
    simpa [S, vnEntropy] using hsum
  have hlog_deriv : HasDerivAt (fun r => Real.log (S r)) (- vnEntropy τ) 1 := by
    have h := hS_deriv.log (by rw [hS1]; norm_num)
    simpa [hS1] using h
  have hinv_deriv : HasDerivAt (fun r : ℝ => (1 / r) * Real.log (S r)) (- vnEntropy τ) 1 := by
    have h1 : HasDerivAt (fun r : ℝ => (1 : ℝ) / r) (-1) 1 := by
      have h := hasDerivAt_inv (by norm_num : (1 : ℝ) ≠ 0)
      convert h using 1
      · ext r; simp [one_div]
      · norm_num
    have hmul := HasDerivAt.fun_mul h1 hlog_deriv
    convert hmul using 1
    simp [hS1]
  have hexp_deriv : HasDerivAt (fun r : ℝ => Real.exp ((1 / r) * Real.log (S r)))
      (- vnEntropy τ) 1 := by
    have h := hinv_deriv.exp
    simpa [hS1] using h
  have hslope := hexp_deriv.tendsto_slope_zero_right
  have hshift : Tendsto (fun r : ℝ => ((S r) ^ (1 / r) - 1) / (r - 1))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (- vnEntropy τ)) := by
    have h1 : Tendsto (fun r : ℝ => (Real.exp ((1 / r) * Real.log (S r)) - 1) / (r - 1))
        (nhdsWithin 1 (Set.Ioi 1)) (nhds (- vnEntropy τ)) := by
      have hmap : Tendsto (fun r : ℝ => r - 1) (nhdsWithin 1 (Set.Ioi 1))
          (nhdsWithin 0 (Set.Ioi 0)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have hsub : Tendsto (fun r : ℝ => r - 1) (nhds (1 : ℝ)) (nhds (1 - 1)) :=
            tendsto_id.sub_const (1 : ℝ)
          rw [sub_self] at hsub
          exact hsub.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with r hr
          exact sub_pos.mpr hr
      have hcomp := hslope.comp hmap
      simpa [Function.comp_def, smul_eq_mul, div_eq_inv_mul, hS1] using hcomp
    refine h1.congr' ?_
    have hS_pos : ∀ᶠ r in nhdsWithin (1 : ℝ) (Set.Ioi 1), 0 < S r := by
      have hcont : Tendsto S (nhdsWithin 1 (Set.Ioi 1)) (nhds (S 1)) :=
        hS_deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      rw [hS1] at hcont
      exact hcont.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
    filter_upwards [hS_pos] with r hr
    rw [Real.rpow_def_of_pos hr, mul_comm]
  exact hshift

end Section4Derivatives

/-- **Headline Theorem 2:** Unconditional Two-Row Monotonicity (Lemma 5.1) and Section 4
Derivative Engine (Eqs. (4.7)--(4.9)). -/
theorem sec4_sec5_two_row_monotonicity_and_derivative :
    (∀ (N : ℕ) (A B : Matrix (Fin 2) (Fin N) ℝ),
      (∀ i j, 0 ≤ A i j ∧ A i j ≤ B i j) →
      (∀ r : ℝ, 1 ≤ r →
        schattenNorm (2 * r) (A.map (fun x => (x : ℂ))) ≤
          schattenNorm (2 * r) (B.map (fun x => (x : ℂ)))) ∧
      schattenInftyNorm (A.map (fun x => (x : ℂ))) ≤
        schattenInftyNorm (B.map (fun x => (x : ℂ)))) ∧
    (∀ (x r : ℝ), 0 ≤ x → x ≤ 1 → 1 < r →
      |(if x = 0 then 0 else (x ^ r - x) / (r - 1)) - xLogx x| ≤
        (2 / (Real.exp 1) ^ 2) * (r - 1)) ∧
    (∀ (M : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (G : Matrix (Fin 2) (Fin 2) ℂ),
      (∀ r : ℝ, 1 ≤ r → (M r).PosSemidef ∧ (M r).trace.re ≤ 1) →
      G.PosSemidef →
      (∀ i j : Fin 2, Filter.Tendsto (fun r => M r i j) (nhdsWithin 1 (Set.Ioi 1)) (nhds (G i j))) →
      Filter.Tendsto
        (fun r : ℝ =>
          ((∑ a : Fin 2, (max 0 (hermEigenvalues (M r) a)) ^ r) - (M r).trace.re) / (r - 1))
        (nhdsWithin 1 (Set.Ioi 1)) (nhds (- vnEntropy G))) ∧
    (∀ (d : ℕ) (τ : Matrix (Fin d) (Fin d) ℂ),
      IsDensityMatrix τ →
      Filter.Tendsto
        (fun r : ℝ =>
          ((∑ a : Fin d, (max 0 (hermEigenvalues τ a)) ^ r) ^ (1 / r) - 1) / (r - 1))
        (nhdsWithin 1 (Set.Ioi 1)) (nhds (- vnEntropy τ))) :=
  ⟨lemma51_two_row_monotonicity, eq47_uniform_taylor_bound,
   eq48_two_by_two_right_deriv, eq49_branch_renyi_right_deriv⟩

end QubitAdditivity
