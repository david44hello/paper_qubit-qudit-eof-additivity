/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import QubitAdditivity.EntanglementOfFormation
public import QubitAdditivity.ConcaveRoofDuality

/-!
# The homogeneous entropy of positive matrices

`homEntropy A = -Tr A log A + Tr A log Tr A` for finite positive matrices. It is `Tr A` times the
entropy of the normalized matrix, it is superadditive, and so it is monotone. `pureEnt v` is its
value on the reduced operator of `|v⟩⟨v|`, for vectors `v` of any length.
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

variable {α β α' β' : Type*} [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
  [DecidableEq α] [DecidableEq β] [DecidableEq α'] [DecidableEq β']

lemma xLogx_eq (x : ℝ) : xLogx x = -Real.negMulLog (max x 0) := by
  unfold xLogx
  split_ifs with h
  · simp [max_eq_right h]
  · simp [max_eq_left (not_le.mp h).le, Real.negMulLog]

lemma continuous_xLogx : Continuous xLogx := by
  have h : xLogx = fun x => -Real.negMulLog (max x 0) := funext xLogx_eq
  rw [h]
  exact (Real.continuous_negMulLog.comp (by fun_prop)).neg

lemma xLogx_of_nonneg {x : ℝ} (hx : 0 ≤ x) : xLogx x = x * Real.log x := by
  rw [xLogx_eq, max_eq_left hx, Real.negMulLog]; ring

lemma xLogx_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    xLogx (x * y) = xLogx x * y + x * xLogx y := by
  rw [xLogx_of_nonneg hx, xLogx_of_nonneg hy, xLogx_of_nonneg (mul_nonneg hx hy)]
  rcases hx.eq_or_lt with rfl | hx
  · simp
  rcases hy.eq_or_lt with rfl | hy
  · simp
  rw [Real.log_mul hx.ne' hy.ne']; ring

@[simp] lemma xLogx_zero : xLogx 0 = 0 := by simp [xLogx]

@[simp] lemma xLogx_one : xLogx 1 = 0 := by simp [xLogx]

/-- The eigenvalues read off from a diagonal form. -/
lemma sum_hermEigenvalues_spectral {A U : Matrix α α ℂ} (hA : A.IsHermitian) (hU : Uᴴ * U = 1)
    (d : α → ℝ) (h : A = U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ) (f : ℝ → ℝ) :
    ∑ i, f (hermEigenvalues A i) = ∑ i, f (d i) := by
  have hroots : A.charpoly.roots = Multiset.map (fun i : α => (d i : ℂ)) Finset.univ.val := by
    rw [h, charpoly_conj_unitary hU, Matrix.charpoly_diagonal, Polynomial.roots_prod]
    · simp only [Polynomial.roots_X_sub_C]
      exact Multiset.bind_singleton Finset.univ.val _
    · exact Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _
  rw [hA.roots_charpoly_eq_eigenvalues] at hroots
  have hsum := congrArg (fun s : Multiset ℂ => (s.map fun z => f z.re).sum) hroots
  simp only [Multiset.map_map] at hsum
  rw [hermEigenvalues_eq_eigenvalues hA]
  simpa [Function.comp_def] using hsum

lemma sum_hermEigenvalues_diagonal (d : α → ℝ) (f : ℝ → ℝ) :
    ∑ i, f (hermEigenvalues (Matrix.diagonal fun i => (d i : ℂ)) i) = ∑ i, f (d i) :=
  sum_hermEigenvalues_spectral (U := 1)
    (Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun i => by simp)) (by simp) d
    (by simp) f

/-- `Tr f(A)` is continuous in `A`. -/
lemma continuous_sum_hermEigenvalues {X : Type*} [TopologicalSpace X] {f : ℝ → ℝ}
    (hf : Continuous f) (hf0 : f 0 = 0) {A : X → Matrix α α ℂ} (hA : ∀ x, (A x).IsHermitian)
    (hc : ∀ i j, Continuous fun x => A x i j) :
    Continuous fun x => ∑ k, f (hermEigenvalues (A x) k) := by
  -- pass to the index type `Fin d`
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let B : X → Matrix (Fin (Fintype.card α)) (Fin (Fintype.card α)) ℂ :=
    fun x => Matrix.reindex e e (A x)
  have hB : ∀ x, (B x).IsHermitian := fun x => reindex_isHermitian e (hA x)
  have hBc : ∀ i j, Continuous fun x => B x i j := fun i j => hc (e.symm i) (e.symm j)
  have hAB : (fun x => ∑ k, f (hermEigenvalues (A x) k)) =
      fun x => ∑ k, f ((hB x).eigenvalues k) := by
    funext x
    rw [← sum_hermEigenvalues_reindex e (hA x) f hf0, hermEigenvalues_eq_eigenvalues (hB x)]
  rw [hAB, continuous_iff_continuousAt]
  intro x0
  obtain ⟨σ0, hσ0⟩ := exists_antitone_perm (hB x0).eigenvalues
  let F : (Fin (Fintype.card α) → ℝ) → ℝ := fun y => ∑ k, f (y k)
  have hF : Continuous F := by fun_prop
  have hfrob : Tendsto (fun x => frobNorm (B x - B x0)) (𝓝 x0) (𝓝 0) := by
    have h1 : Continuous fun x => frobNorm (B x - B x0) := by
      unfold frobNorm
      refine Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
        continuous_finsetSum _ fun j _ => ?_)
      exact ((hBc i j).sub continuous_const).norm.pow 2
    have h2 := h1.tendsto x0
    simpa [frobNorm] using h2
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨η, hη, hball⟩ := Metric.continuous_iff.mp hF ((hB x0).eigenvalues ∘ σ0) ε hε
  filter_upwards [hfrob.eventually (gt_mem_nhds hη)] with x hx
  obtain ⟨σ, hσ⟩ := exists_antitone_perm (hB x).eigenvalues
  have hdist : dist ((hB x).eigenvalues ∘ σ) ((hB x0).eigenvalues ∘ σ0) < η := by
    rw [dist_pi_lt_iff hη]
    intro k
    rw [Real.dist_eq, abs_lt]
    have h1 := weyl_sorted_eig_le (B x) (B x0) (hB x) (hB x0) σ σ0 hσ hσ0 k
    have h2 := weyl_sorted_eig_le (B x0) (B x) (hB x0) (hB x) σ0 σ hσ0 hσ k
    have hsym : frobNorm (B x0 - B x) = frobNorm (B x - B x0) := by
      unfold frobNorm
      congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.sub_apply, Matrix.sub_apply, norm_sub_rev]
    rw [hsym] at h2
    simp only [Function.comp_apply]
    constructor <;> linarith
  have h3 := hball _ hdist
  have e1 : F ((hB x).eigenvalues ∘ σ) = ∑ k, f ((hB x).eigenvalues k) :=
    Equiv.sum_comp σ fun k => f ((hB x).eigenvalues k)
  have e2 : F ((hB x0).eigenvalues ∘ σ0) = ∑ k, f ((hB x0).eigenvalues k) :=
    Equiv.sum_comp σ0 fun k => f ((hB x0).eigenvalues k)
  rwa [e1, e2] at h3

/-- The homogeneous entropy `-Tr A log A + Tr A log Tr A` of a positive matrix. -/
noncomputable def homEntropy (A : Matrix α α ℂ) : ℝ := vnEntropy A + xLogx A.trace.re

lemma homEntropy_of_trace_one {A : Matrix α α ℂ} (h : A.trace.re = 1) :
    homEntropy A = vnEntropy A := by simp [homEntropy, h]

@[simp] lemma homEntropy_zero : homEntropy (0 : Matrix α α ℂ) = 0 := by
  have h := sum_hermEigenvalues_diagonal (fun _ : α => (0 : ℝ)) xLogx
  simp only [Complex.ofReal_zero, xLogx_zero, Finset.sum_const_zero] at h
  have h0 : (Matrix.diagonal fun _ : α => (0 : ℂ)) = 0 := by ext i j; simp [Matrix.diagonal_apply]
  rw [h0] at h
  simp [homEntropy, vnEntropy, h]

lemma homEntropy_smul {A : Matrix α α ℂ} (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    homEntropy ((c : ℂ) • A) = c * homEntropy A := by
  have hcA : ((c : ℂ) • A).IsHermitian := by
    have := hA.isHermitian
    ext i j
    simpa [Matrix.conjTranspose_apply] using congrArg (fun z => (c : ℂ) * z)
      (congrFun (congrFun this.eq i) j)
  have hU := eigUnitary_star_mul_self hA.isHermitian
  have hspec : (c : ℂ) • A = (hA.isHermitian.eigenvectorUnitary : Matrix α α ℂ) *
      Matrix.diagonal (fun i => ((c * hA.isHermitian.eigenvalues i : ℝ) : ℂ)) *
      (hA.isHermitian.eigenvectorUnitary : Matrix α α ℂ)ᴴ := by
    conv_lhs => rw [spectral_eq hA.isHermitian]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have h1 := sum_hermEigenvalues_spectral hcA hU _ hspec xLogx
  have htr : ((c : ℂ) • A).trace.re = c * A.trace.re := by simp [Matrix.trace_smul]
  have hsum : A.trace.re = ∑ i, hA.isHermitian.eigenvalues i := by
    rw [trace_re_eq_sum_hermEigenvalues hA.isHermitian,
      hermEigenvalues_eq_eigenvalues hA.isHermitian]
  have hnn := hA.eigenvalues_nonneg
  have htr0 : 0 ≤ A.trace.re := by rw [hsum]; exact Finset.sum_nonneg fun i _ => hnn i
  unfold homEntropy vnEntropy
  rw [h1, htr, xLogx_mul hc htr0, hermEigenvalues_eq_eigenvalues hA.isHermitian]
  simp only [xLogx_mul hc (hnn _), Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← hsum]; ring

lemma trace_re_nonneg {A : Matrix α α ℂ} (hA : A.PosSemidef) : 0 ≤ A.trace.re := by
  rw [trace_re_eq_sum_hermEigenvalues hA.isHermitian]
  exact Finset.sum_nonneg fun i _ => hermEigenvalues_nonneg hA i

lemma trace_eq_ofReal {A : Matrix α α ℂ} (hA : A.PosSemidef) : A.trace = (A.trace.re : ℂ) := by
  have h := trace_eq_sum_hermEigenvalues hA.isHermitian
  rw [h]; simp

omit [DecidableEq α] in
lemma eq_zero_of_trace_re {A : Matrix α α ℂ} (hA : A.PosSemidef) (h : A.trace.re = 0) : A = 0 := by
  classical
  refine hA.trace_eq_zero_iff.mp ?_
  rw [trace_eq_ofReal hA, h, Complex.ofReal_zero]

omit [DecidableEq α] in
lemma posSemidef_smul_real {A : Matrix α α ℂ} (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    ((c : ℂ) • A).PosSemidef :=
  hA.smul (Complex.le_def.mpr ⟨by simpa using hc, by simp⟩)

lemma homEntropy_nonneg {A : Matrix α α ℂ} (hA : A.PosSemidef) : 0 ≤ homEntropy A := by
  rcases (trace_re_nonneg hA).eq_or_lt with h | h
  · rw [eq_zero_of_trace_re hA h.symm, homEntropy_zero]
  · have h1 : A = ((A.trace.re : ℝ) : ℂ) • (((A.trace.re)⁻¹ : ℝ) : ℂ) • A := by
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ h.ne', Complex.ofReal_one, one_smul]
    have hP := posSemidef_smul_real hA (inv_nonneg.mpr h.le)
    have ht : ((((A.trace.re)⁻¹ : ℝ) : ℂ) • A).trace.re = 1 := by
      rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, inv_mul_cancel₀ h.ne']
    rw [h1, homEntropy_smul hP h.le, homEntropy_of_trace_one ht]
    exact mul_nonneg h.le (vnEntropy_nonneg hP ht)

/-- **Superadditivity**, the concavity of the entropy in homogeneous form. -/
theorem homEntropy_add_le {A B : Matrix α α ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    homEntropy A + homEntropy B ≤ homEntropy (A + B) := by
  rcases (trace_re_nonneg hA).eq_or_lt with ha | ha
  · rw [eq_zero_of_trace_re hA ha.symm]; simp
  rcases (trace_re_nonneg hB).eq_or_lt with hb | hb
  · rw [eq_zero_of_trace_re hB hb.symm]; simp
  set a := A.trace.re
  set b := B.trace.re
  have hab : 0 < a + b := add_pos ha hb
  let C : Bool → Matrix α α ℂ := fun x => if x then ((a⁻¹ : ℝ) : ℂ) • A else ((b⁻¹ : ℝ) : ℂ) • B
  let w : Bool → ℝ := fun x => if x then a / (a + b) else b / (a + b)
  have hCA : (((a⁻¹ : ℝ) : ℂ) • A).PosSemidef := posSemidef_smul_real hA (inv_nonneg.mpr ha.le)
  have hCB : (((b⁻¹ : ℝ) : ℂ) • B).PosSemidef := posSemidef_smul_real hB (inv_nonneg.mpr hb.le)
  have htA : (((a⁻¹ : ℝ) : ℂ) • A).trace.re = 1 := by
    rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, inv_mul_cancel₀ ha.ne']
  have htB : (((b⁻¹ : ℝ) : ℂ) • B).trace.re = 1 := by
    rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, inv_mul_cancel₀ hb.ne']
  have hconc := vnEntropy_concave w C
    (by intro x; cases x <;> simp only [w] <;> positivity)
    (by simp only [Fintype.sum_bool, w, if_true, Bool.false_eq_true, if_false]; field_simp)
    (by intro x; cases x; exacts [hCB, hCA]) (by intro x; cases x; exacts [htB, htA])
  have hsum : ∑ x, (w x : ℂ) • C x = (((a + b)⁻¹ : ℝ) : ℂ) • (A + B) := by
    simp only [Fintype.sum_bool, w, C, if_true, Bool.false_eq_true, if_false, smul_smul, smul_add,
      ← Complex.ofReal_mul]
    congr 3 <;> field_simp
  rw [hsum] at hconc
  simp only [Fintype.sum_bool, w, C, if_true, Bool.false_eq_true, if_false] at hconc
  have hABt : ((((a + b)⁻¹ : ℝ) : ℂ) • (A + B)).trace.re = 1 := by
    rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, Matrix.trace_add, Complex.add_re,
      inv_mul_cancel₀ hab.ne']
  rw [← homEntropy_of_trace_one htA, ← homEntropy_of_trace_one htB, ← homEntropy_of_trace_one hABt,
    homEntropy_smul hA (inv_nonneg.mpr ha.le), homEntropy_smul hB (inv_nonneg.mpr hb.le),
    homEntropy_smul (hA.add hB) (inv_nonneg.mpr hab.le)] at hconc
  have h2 := mul_le_mul_of_nonneg_left hconc hab.le
  have e1 : (a + b) * (a / (a + b) * (a⁻¹ * homEntropy A) + b / (a + b) * (b⁻¹ * homEntropy B)) =
      homEntropy A + homEntropy B := by field_simp
  have e2 : (a + b) * ((a + b)⁻¹ * homEntropy (A + B)) = homEntropy (A + B) := by field_simp
  rwa [e1, e2] at h2

theorem homEntropy_le_add {A B : Matrix α α ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    homEntropy A ≤ homEntropy (A + B) :=
  (le_add_of_nonneg_right (homEntropy_nonneg hB)).trans (homEntropy_add_le hA hB)

lemma continuous_homEntropy {X : Type*} [TopologicalSpace X] {A : X → Matrix α α ℂ}
    (hA : ∀ x, (A x).IsHermitian) (hc : ∀ i j, Continuous fun x => A x i j) :
    Continuous fun x => homEntropy (A x) := by
  unfold homEntropy vnEntropy
  refine (continuous_sum_hermEigenvalues continuous_xLogx xLogx_zero hA hc).neg.add
    (continuous_xLogx.comp (Complex.continuous_re.comp ?_))
  simp only [Matrix.trace, Matrix.diag_apply]
  exact continuous_finsetSum _ fun i _ => hc i i

lemma homEntropy_diagonal (d : α → ℝ) :
    homEntropy (Matrix.diagonal fun i => (d i : ℂ)) = -∑ i, xLogx (d i) + xLogx (∑ i, d i) := by
  simp [homEntropy, vnEntropy, sum_hermEigenvalues_diagonal d xLogx, Matrix.trace_diagonal]

/-- The entropy of the diagonal is at least the entropy. -/
theorem homEntropy_le_diag {A : Matrix α α ℂ} (hA : A.PosSemidef) :
    homEntropy A ≤ -∑ i, xLogx (A i i).re + xLogx (∑ i, (A i i).re) := by
  have htr : A.trace.re = ∑ i, (A i i).re := by simp [Matrix.trace]
  unfold homEntropy vnEntropy
  rw [htr]
  refine add_le_add (neg_le_neg ?_) le_rfl
  -- Jensen, with the weights `|U i k|²`
  let U : Matrix α α ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix α α ℂ)
  have hU : Uᴴ * U = 1 := eigUnitary_star_mul_self hA.isHermitian
  have hU' : U * Uᴴ = 1 := eigUnitary_mul_star_self hA.isHermitian
  have hentry : ∀ i, (A i i).re = ∑ k, ‖U i k‖ ^ 2 * hermEigenvalues A k := by
    intro i
    conv_lhs => rw [spectral_eq hA.isHermitian]
    rw [Matrix.mul_apply, Complex.re_sum, hermEigenvalues_eq_eigenvalues hA.isHermitian]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, mul_right_comm, Complex.star_def,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hrow : ∀ i, ∑ k, ‖U i k‖ ^ 2 = 1 := by
    intro i
    have h1 := congrArg Complex.re (congrFun (congrFun hU' i) i)
    rw [Matrix.mul_apply, Complex.re_sum] at h1
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re, Matrix.one_apply_eq, Complex.one_re] at h1
    exact h1
  have hcol : ∀ k, ∑ i, ‖U i k‖ ^ 2 = 1 := by
    intro k
    have h1 := congrArg Complex.re (congrFun (congrFun hU k) k)
    rw [Matrix.mul_apply, Complex.re_sum] at h1
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.ofReal_re, Matrix.one_apply_eq, Complex.one_re] at h1
    exact h1
  have hev := hermEigenvalues_nonneg hA
  have hj : ∀ i, xLogx (A i i).re ≤ ∑ k, ‖U i k‖ ^ 2 * xLogx (hermEigenvalues A k) := by
    intro i
    have hconv := Real.convexOn_mul_log.map_sum_le (t := Finset.univ)
      (w := fun k => ‖U i k‖ ^ 2) (p := fun k => hermEigenvalues A k)
      (fun k _ => by positivity) (hrow i) (fun k _ => hev k)
    simp only [smul_eq_mul] at hconv
    have h0 : 0 ≤ (A i i).re := by
      rw [hentry i]; exact Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (hev k)
    rw [xLogx_of_nonneg h0, hentry i]
    refine hconv.trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
    rw [xLogx_of_nonneg (hev k)]
  calc ∑ i, xLogx (A i i).re
      ≤ ∑ i, ∑ k, ‖U i k‖ ^ 2 * xLogx (hermEigenvalues A k) := Finset.sum_le_sum fun i _ => hj i
    _ = ∑ k, xLogx (hermEigenvalues A k) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_mul, hcol k, one_mul]

/-- For `0 ≤ w ≤ p` the entropy of the weights `w`, in homogeneous form, is at most that of `p`. -/
lemma weights_mono {w p : α → ℝ} (hw : ∀ i, 0 ≤ w i) (hwp : ∀ i, w i ≤ p i) :
    -∑ i, xLogx (w i) + xLogx (∑ i, w i) ≤ -∑ i, xLogx (p i) + xLogx (∑ i, p i) := by
  have hpos : ∀ d : α → ℝ, (∀ i, 0 ≤ d i) → (Matrix.diagonal fun i => (d i : ℂ)).PosSemidef :=
    fun d hd => Matrix.PosSemidef.diagonal fun i =>
      Complex.le_def.mpr ⟨by simpa using hd i, by simp⟩
  have h := homEntropy_le_add (hpos w hw) (hpos (fun i => p i - w i) fun i => sub_nonneg.mpr (hwp i))
  have hadd : (Matrix.diagonal fun i => (w i : ℂ)) +
      (Matrix.diagonal fun i => ((p i - w i : ℝ) : ℂ)) = Matrix.diagonal fun i => (p i : ℂ) := by
    rw [Matrix.diagonal_add]; congr 1; funext i; simp
  rwa [hadd, homEntropy_diagonal, homEntropy_diagonal] at h

lemma homEntropy_kronecker {A : Matrix α α ℂ} {B : Matrix β β ℂ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) : homEntropy (Matrix.kronecker A B) =
      B.trace.re * homEntropy A + A.trace.re * homEntropy B := by
  have htA := trace_re_eq_sum_hermEigenvalues hA.isHermitian
  have htB := trace_re_eq_sum_hermEigenvalues hB.isHermitian
  have htr : (Matrix.kronecker A B).trace.re = A.trace.re * B.trace.re := by
    have h1 : (Matrix.kronecker A B).trace = A.trace * B.trace := Matrix.trace_kronecker A B
    rw [h1, trace_eq_ofReal hA, trace_eq_ofReal hB, ← Complex.ofReal_mul, Complex.ofReal_re,
      Complex.ofReal_re, Complex.ofReal_re]
  unfold homEntropy vnEntropy
  rw [sum_hermEigenvalues_kronecker hA hB xLogx, htr,
    xLogx_mul (trace_re_nonneg hA) (trace_re_nonneg hB)]
  simp only [xLogx_mul (hermEigenvalues_nonneg hA _) (hermEigenvalues_nonneg hB _),
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← htA, ← htB]
  ring

/-! ### Vectors -/

/-- The homogeneous entropy of the reduced operator of `|v⟩⟨v|`. For a unit vector this is the
entanglement entropy. -/
noncomputable def pureEnt (v : α × β → ℂ) : ℝ := homEntropy (ptraceR (pureProj v))

lemma ptraceR_pureProj_posSemidef' (v : α × β → ℂ) : (ptraceR (pureProj v)).PosSemidef :=
  ptraceR_posSemidef (pureProj_posSemidef v)

lemma pureEnt_nonneg (v : α × β → ℂ) : 0 ≤ pureEnt v :=
  homEntropy_nonneg (ptraceR_pureProj_posSemidef' v)

omit [DecidableEq α] [DecidableEq β] in
lemma trace_ptraceR_pureProj (v : α × β → ℂ) :
    (ptraceR (pureProj v)).trace.re = ∑ p, ‖v p‖ ^ 2 := by
  rw [ptraceR_trace, pureProj_trace, Complex.ofReal_re]

lemma pureEnt_of_unit {v : α × β → ℂ} (hv : isUnitVec v) :
    pureEnt v = vnEntropy (ptraceR (pureProj v)) :=
  homEntropy_of_trace_one (by rw [trace_ptraceR_pureProj]; exact hv)

lemma pureEnt_smul (c : ℂ) (v : α × β → ℂ) : pureEnt (c • v) = ‖c‖ ^ 2 * pureEnt v := by
  have h : ptraceR (pureProj (c • v)) = ((‖c‖ ^ 2 : ℝ) : ℂ) • ptraceR (pureProj v) := by
    rw [pureProj_smul]
    ext i j
    simp [ptraceR, Finset.mul_sum]
  rw [pureEnt, h, homEntropy_smul (ptraceR_pureProj_posSemidef' v) (by positivity), pureEnt]

lemma pureEnt_sqrt_smul (a : ℝ) (v : α × β → ℂ) (ha : 0 ≤ a) :
    pureEnt ((Real.sqrt a : ℂ) • v) = a * pureEnt v := by
  rw [pureEnt_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg a), Real.sq_sqrt ha]

lemma pureEnt_swap (v : α × β → ℂ) : pureEnt (fun p : β × α => v (p.2, p.1)) = pureEnt v := by
  have h : ptraceR (pureProj fun p : β × α => v (p.2, p.1)) = ptraceL (pureProj v) := rfl
  rw [pureEnt, h, pureEnt, homEntropy, homEntropy, ← vnEntropy_ptraceR_eq_ptraceL, ptraceL_trace,
    ptraceR_trace]

/-- Fewer coordinates of the second system give less entropy. -/
lemma pureEnt_comp_snd_le (v : α × β → ℂ) {f : β' → β} (hf : Function.Injective f) :
    pureEnt (fun p : α × β' => v (p.1, f p.2)) ≤ pureEnt v := by
  classical
  let w : α × β → ℂ := fun p => if p.2 ∈ Set.range f then 0 else v p
  have h : ptraceR (pureProj v) =
      ptraceR (pureProj fun p : α × β' => v (p.1, f p.2)) + ptraceR (pureProj w) := by
    ext i j
    simp only [ptraceR, pureProj, Matrix.add_apply, w]
    have h1 : ∑ k', v (i, f k') * star (v (j, f k')) =
        ∑ k ∈ Finset.univ.image f, v (i, k) * star (v (j, k)) := by
      rw [Finset.sum_image fun a _ b _ hab => hf hab]
    rw [h1, ← Finset.sum_add_sum_compl (Finset.univ.image f)
      (fun k => v (i, k) * star (v (j, k)))]
    congr 1
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)ᶜ)]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k ∉ Set.range f := by simpa using hk
      simp [hk']
    · intro k _ hk
      have hk' : k ∈ Set.range f := by simpa using hk
      simp [hk']
  rw [pureEnt, pureEnt, h]
  exact homEntropy_le_add (ptraceR_pureProj_posSemidef' _) (ptraceR_pureProj_posSemidef' _)

/-- Fewer coordinates of the first system give less entropy. -/
lemma pureEnt_comp_fst_le (v : α × β → ℂ) {f : α' → α} (hf : Function.Injective f) :
    pureEnt (fun p : α' × β => v (f p.1, p.2)) ≤ pureEnt v := by
  have h := pureEnt_comp_snd_le (fun p : β × α => v (p.2, p.1)) hf
  rw [pureEnt_swap v] at h
  rwa [pureEnt_swap (fun p : α' × β => v (f p.1, p.2))] at h

lemma pureEnt_comp_le (v : α × β → ℂ) {f : α' → α} {g : β' → β} (hf : Function.Injective f)
    (hg : Function.Injective g) : pureEnt (fun p : α' × β' => v (f p.1, g p.2)) ≤ pureEnt v :=
  (pureEnt_comp_fst_le (fun p : α × β' => v (p.1, g p.2)) hf).trans (pureEnt_comp_snd_le v hg)

lemma continuous_pureEnt : Continuous (pureEnt : (α × β → ℂ) → ℝ) :=
  continuous_homEntropy (fun v => (ptraceR_pureProj_posSemidef' v).isHermitian) fun i j => by
    unfold ptraceR pureProj
    fun_prop

/-- Product vectors: the entropies add, each with the square norm of the other vector. -/
lemma pureEnt_tensor (v : α × β → ℂ) (w : α' × β' → ℂ) :
    pureEnt (fun p : (α × α') × (β × β') => v (p.1.1, p.2.1) * w (p.1.2, p.2.2)) =
      (∑ q, ‖w q‖ ^ 2) * pureEnt v + (∑ q, ‖v q‖ ^ 2) * pureEnt w := by
  have h : ptraceR (pureProj fun p : (α × α') × (β × β') => v (p.1.1, p.2.1) * w (p.1.2, p.2.2)) =
      Matrix.kronecker (ptraceR (pureProj v)) (ptraceR (pureProj w)) := by
    ext ⟨i, i'⟩ ⟨j, j'⟩
    simp only [ptraceR, pureProj, Matrix.kronecker, Matrix.kroneckerMap_apply, Finset.sum_mul_sum,
      Fintype.sum_prod_type, star_mul']
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => by ring
  rw [pureEnt, h, homEntropy_kronecker (ptraceR_pureProj_posSemidef' v)
    (ptraceR_pureProj_posSemidef' w), trace_ptraceR_pureProj, trace_ptraceR_pureProj]
  rfl

/-- If `∑ |v_l⟩⟨v_l| = t ρ` with a state `ρ`, then `v_l = √n_l ψ_l` with unit vectors `ψ_l`, and the
weights `n_l / t` with the vectors `ψ_l` are an ensemble of `ρ`. -/
theorem exists_pureDecomp_of_sum {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsDensityMatrix ρ) {t : ℝ}
    (ht : 0 < t) {k : ℕ} (v : Fin k → α × β → ℂ)
    (hv : ∀ i j, ∑ l, v l i * star (v l j) = (t : ℂ) * ρ i j) :
    ∃ (n : Fin k → ℝ) (ψ : Fin k → α × β → ℂ), (∀ l, 0 ≤ n l) ∧
      (∀ l, v l = ((Real.sqrt (n l) : ℝ) : ℂ) • ψ l) ∧ (∀ l, isUnitVec (ψ l)) ∧
      IsPureDecomp ρ k (fun l => n l / t) ψ := by
  classical
  let n : Fin k → ℝ := fun l => ∑ p, ‖v l p‖ ^ 2
  have hn : ∀ l, 0 ≤ n l := fun l => Finset.sum_nonneg fun p _ => by positivity
  have hsum : ∑ l, n l = t := by
    have h1 : ∑ p, ∑ l, v l p * star (v l p) = (t : ℂ) := by
      simp only [hv, ← Finset.mul_sum]
      have h2 : ∑ p, ρ p p = 1 := hρ.2
      rw [h2, mul_one]
    have h3 := congrArg Complex.re h1
    simp only [Complex.re_sum, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_re] at h3
    rw [Finset.sum_comm] at h3
    exact h3
  -- some unit vector, for the terms with `v l = 0`
  obtain ⟨p0⟩ : Nonempty (α × β) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have h2 : ρ.trace = 1 := hρ.2
    simp [Matrix.trace] at h2
  let u0 : α × β → ℂ := Pi.single p0 1
  have hu0 : isUnitVec u0 := by
    unfold isUnitVec
    rw [Finset.sum_eq_single p0]
    · simp [u0]
    · intro b _ hb; simp [u0, hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  let ψ : Fin k → α × β → ℂ := fun l =>
    if n l = 0 then u0 else ((Real.sqrt (n l))⁻¹ : ℂ) • v l
  have hψ : ∀ l, v l = ((Real.sqrt (n l) : ℝ) : ℂ) • ψ l := by
    intro l
    by_cases h0 : n l = 0
    · have hz : ∀ p, v l p = 0 := fun p => by
        have := (Finset.sum_eq_zero_iff_of_nonneg fun p _ => by positivity).mp h0 p
          (Finset.mem_univ p)
        simpa using this
      funext p
      simp [ψ, h0, hz p]
    · have hs : ((Real.sqrt (n l) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (lt_of_le_of_ne (hn l) (Ne.symm h0))).ne'
      simp only [ψ, if_neg h0, smul_smul]
      rw [mul_inv_cancel₀ hs, one_smul]
  have hunit : ∀ l, isUnitVec (ψ l) := by
    intro l
    by_cases h0 : n l = 0
    · simpa [ψ, h0] using hu0
    · have hpos : 0 < n l := lt_of_le_of_ne (hn l) (Ne.symm h0)
      unfold isUnitVec
      simp only [ψ, if_neg h0, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
        Real.sq_sqrt hpos.le]
      exact inv_mul_cancel₀ hpos.ne'
  refine ⟨n, ψ, hn, hψ, hunit, ?_⟩
  · refine ⟨fun l => div_nonneg (hn l) ht.le, ?_, hunit, ?_⟩
    · rw [← Finset.sum_div, hsum, div_self ht.ne']
    · ext i j
      have h1 := hv i j
      have h2 : ∀ l, v l i * star (v l j) = (n l : ℂ) * (ψ l i * star (ψ l j)) := by
        intro l
        have h3 : ((Real.sqrt (n l) : ℝ) : ℂ) * ((Real.sqrt (n l) : ℝ) : ℂ) = (n l : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hn l)]
        conv_lhs => rw [hψ l]
        simp only [Pi.smul_apply, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal]
        rw [← h3]; ring
      simp only [h2] at h1
      have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
      rw [Matrix.sum_apply]
      simp only [Matrix.smul_apply, pureProj, smul_eq_mul, Complex.ofReal_div]
      have h4 : ∀ l, (n l : ℂ) / t * (ψ l i * star (ψ l j)) =
          (t : ℂ)⁻¹ * ((n l : ℂ) * (ψ l i * star (ψ l j))) := fun l => by ring
      rw [Finset.sum_congr rfl fun l _ => h4 l, ← Finset.mul_sum, h1, ← mul_assoc,
        inv_mul_cancel₀ ht', one_mul]

/-- **The entanglement of formation of a state with a decomposition into vectors of any length.**
If `∑ |v_l⟩⟨v_l| = t ρ` with a state `ρ`, then `t E_F(ρ) ≤ ∑ pureEnt v_l`. -/
theorem eof_le_sum_pureEnt {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsDensityMatrix ρ) {t : ℝ}
    (ht : 0 < t) {k : ℕ} (v : Fin k → α × β → ℂ)
    (hv : ∀ i j, ∑ l, v l i * star (v l j) = (t : ℂ) * ρ i j) :
    t * entanglementOfFormation ρ ≤ ∑ l, pureEnt (v l) := by
  obtain ⟨n, ψ, hn, hψ, hunit, hdec⟩ := exists_pureDecomp_of_sum hρ ht v hv
  have h5 := mul_le_mul_of_nonneg_left (entanglementOfFormation_le_of_isPureDecomp hdec) ht.le
  refine h5.trans (le_of_eq ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  conv_rhs => rw [hψ l, pureEnt_sqrt_smul _ _ (hn l), pureEnt_of_unit (hunit l)]
  field_simp

end QubitAdditivity
