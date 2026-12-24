/- Adapted from https://github.com/openai/math (commit 25d68c071b48, folder
lean/OAI/InformationTheory/AmplitudeDamping), files Model, SpectralEntropy, LogDetEntropy,
TensorEntropy, ZeroBlockEntropy, StateEntropy. Licensed under the Apache License 2.0; see LICENSE
and NOTICE. Changed: imports, namespaces, the name of the predicate for density matrices, and only
the declarations that are used are kept. -/
module

public import QubitAdditivity.Core
public import QubitAdditivity.Coding.Projections

/-!
# The entropy of Gram matrices and of mixtures
-/

@[expose] public section

namespace QubitAdditivity.Packing

noncomputable section

/-- The spectral definition of `-Tr(P log P)`. -/
def entropy {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℂ) : ℝ :=
  (Matrix.trace (cfc Real.negMulLog P)).re

section
open scoped BigOperators Matrix.Norms.Elementwise
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder
open scoped Matrix.Norms.Elementwise ComplexOrder MatrixOrder
open Matrix Set
open scoped ComplexOrder MatrixOrder

open scoped BigOperators ComplexOrder MatrixOrder
open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Trace invariance under a unitary change of basis. -/
theorem trace_unitary_conj (U : Matrix.unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    (Unitary.conjStarAlgAut ℂ _ U A).trace = A.trace := by
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle]
  simp

/-- Spectral trace for any function on the finite real spectrum. -/
theorem trace_cfc_eq {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).trace = ∑ i, (f (hA.eigenvalues i) : ℂ) := by
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc, trace_unitary_conj]
  simp [Matrix.trace_diagonal, Function.comp_def]

theorem entropy_eq_sum {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    entropy A = ∑ i, Real.negMulLog (hA.eigenvalues i) := by
  simp [entropy, trace_cfc_eq hA]

theorem entropy_nonneg {A : Matrix ι ι ℂ} (hA : IsDensityMatrix A) : 0 ≤ entropy A := by
  rw [entropy_eq_sum hA.1.isHermitian]
  have hs : ∑ i, hA.1.isHermitian.eigenvalues i = 1 := by
    simpa using congrArg Complex.re
      (hA.1.isHermitian.trace_eq_sum_eigenvalues.symm.trans hA.2)
  apply Finset.sum_nonneg
  intro i _
  apply Real.negMulLog_nonneg (hA.1.eigenvalues_nonneg i)
  rw [← hs]
  exact Finset.single_le_sum (fun j _ ↦ hA.1.eigenvalues_nonneg j) (Finset.mem_univ i)

/-- The square-moduli in each row of a unitary matrix sum to one. -/
theorem unitary_row_sq_sum (U : Matrix.unitaryGroup ι ℂ) (i : ι) :
    ∑ j, Complex.normSq (U i j) = 1 := by
  have h := congrArg (fun A : Matrix ι ι ℂ ↦ (A i i).re) (Unitary.coe_mul_star_self U)
  simpa [Matrix.mul_apply, Matrix.star_apply, Complex.mul_re, Complex.normSq_apply,
    mul_comm] using h

/-- The square-moduli in each column of a unitary matrix sum to one. -/
theorem unitary_col_sq_sum (U : Matrix.unitaryGroup ι ℂ) (j : ι) :
    ∑ i, Complex.normSq (U i j) = 1 := by
  have h := congrArg (fun A : Matrix ι ι ℂ ↦ (A j j).re) (Unitary.coe_star_mul_self U)
  simpa [Matrix.mul_apply, Matrix.star_apply, Complex.mul_re, Complex.normSq_apply,
    mul_comm] using h

/-- The ordinary diagonal is a doubly stochastic mixing of the spectral diagonal. -/
theorem diag_eq_spectral_mix {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (i : ι) :
    (A i i).re = ∑ j, Complex.normSq (hA.eigenvectorUnitary i j) * hA.eigenvalues j := by
  conv_lhs => rw [hA.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply]
  rw [Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [Matrix.mul_diagonal, Matrix.star_apply, Complex.mul_re, Complex.mul_im,
    Complex.normSq_apply]
  ring

/-- Pinching in any fixed orthonormal coordinate basis increases entropy. -/
theorem entropy_le_diagonal {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    entropy A ≤ ∑ i, Real.negMulLog (A i i).re := by
  let U := hA.isHermitian.eigenvectorUnitary
  have hi (i : ι) :
      ∑ j, Complex.normSq (U i j) * Real.negMulLog (hA.isHermitian.eigenvalues j) ≤
        Real.negMulLog (A i i).re := by
    rw [diag_eq_spectral_mix hA.isHermitian]
    simpa only [U, smul_eq_mul] using
      Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ)
        (w := fun j ↦ Complex.normSq (U i j))
        (p := hA.isHermitian.eigenvalues) (fun j _ ↦ Complex.normSq_nonneg _)
        (by simpa using unitary_row_sq_sum U i)
        (fun j _ ↦ hA.eigenvalues_nonneg j)
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hi i)
  rw [Finset.sum_comm] at h
  simp only [← Finset.sum_mul, unitary_col_sq_sum, one_mul] at h
  rwa [entropy_eq_sum hA.isHermitian]

/-- Entropy is invariant under every unitary basis change. -/
theorem entropy_unitary_conj (U : Matrix.unitaryGroup ι ℂ)
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    entropy (Unitary.conjStarAlgAut ℂ _ U A) = entropy A := by
  have hφA : (Unitary.conjStarAlgAut ℂ _ U A).IsHermitian := by
    simpa only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      Matrix.isHermitian_mul_mul_conjTranspose (U : Matrix ι ι ℂ) hA
  have hm := StarAlgHomClass.map_cfc (S := ℂ)
    (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U) Real.negMulLog A
    Real.continuous_negMulLog.continuousOn
    (show Continuous (fun P : Matrix ι ι ℂ ↦ (U : Matrix ι ι ℂ) * P * star U) by fun_prop)
    hA hφA
  unfold entropy
  calc
    _ = (Matrix.trace (Unitary.conjStarAlgAut ℂ _ U (cfc Real.negMulLog A))).re :=
      congrArg (fun P : Matrix ι ι ℂ ↦ P.trace.re) hm.symm
    _ = _ := congrArg Complex.re (trace_unitary_conj U _)

/-- The full matrix entropy, not just normalized-state entropy, is concave on
positive semidefinite matrices. -/
theorem concaveOn_entropy :
    ConcaveOn ℝ {A : Matrix ι ι ℂ | A.PosSemidef} entropy := by
  refine ⟨?_, ?_⟩
  · intro A hA B hB a b ha hb _
    exact (hA.smul ha).add (hB.smul hb)
  intro A hA B hB a b ha hb hab
  let C := a • A + b • B
  have hC : C.PosSemidef := (hA.smul ha).add (hB.smul hb)
  let U := hC.isHermitian.eigenvectorUnitary
  let φ := Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) (star U)
  have hp (P : Matrix ι ι ℂ) (hP : P.PosSemidef) : (φ P).PosSemidef := by
    exact hP.mul_mul_conjTranspose_same (star U : Matrix ι ι ℂ)
  have hdiag : φ C = Matrix.diagonal (fun i ↦ (hC.isHermitian.eigenvalues i : ℂ)) := by
    exact hC.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have hlin : φ C = a • φ A + b • φ B := by
    dsimp only [C]
    rw [map_add]
    congr 1 <;> exact (φ.toAlgEquiv.toLinearEquiv.restrictScalars ℝ).map_smul _ _
  have hs (i : ι) :
      a * Real.negMulLog ((φ A) i i).re + b * Real.negMulLog ((φ B) i i).re ≤
        Real.negMulLog (hC.isHermitian.eigenvalues i) := by
    have he : hC.isHermitian.eigenvalues i = a * ((φ A) i i).re + b * ((φ B) i i).re := by
      have ht := congrArg (fun P : Matrix ι ι ℂ ↦ (P i i).re) (hdiag.symm.trans hlin)
      simpa using ht
    rw [he]
    exact Real.concaveOn_negMulLog.2
      ((Complex.nonneg_iff.mp (hp A hA).diag_nonneg).1)
      ((Complex.nonneg_iff.mp (hp B hB).diag_nonneg).1) ha hb hab
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hs i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hEA := entropy_le_diagonal (hp A hA)
  have hEB := entropy_le_diagonal (hp B hB)
  rw [entropy_unitary_conj (star U) hA.isHermitian] at hEA
  rw [entropy_unitary_conj (star U) hB.isHermitian] at hEB
  rw [entropy_eq_sum hC.isHermitian]
  exact le_trans (add_le_add (mul_le_mul_of_nonneg_left hEA ha)
    (mul_le_mul_of_nonneg_left hEB hb)) hsum

end

section
open scoped BigOperators Matrix.Norms.Elementwise
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder
open scoped Matrix.Norms.Elementwise ComplexOrder MatrixOrder
open Matrix Set
open scoped ComplexOrder MatrixOrder

open scoped BigOperators Topology
open Filter Set

/-- A finite-spectrum primitive, continuous even at a zero eigenvalue. -/
def logEntropyPrimitive (a t : ℝ) : ℝ :=
  (t + a) * Real.log (t + a) - t * Real.log t - a * Real.log (t + 1)

theorem logEntropyPrimitive_zero (a : ℝ) :
    logEntropyPrimitive a 0 = - Real.negMulLog a := by
  simp [logEntropyPrimitive, Real.negMulLog]

theorem continuousOn_logEntropyPrimitive (a : ℝ) :
    ContinuousOn (logEntropyPrimitive a) (Ici 0) := by
  have h₁ : Continuous (fun t : ℝ ↦ (t + a) * Real.log (t + a)) :=
    Real.continuous_mul_log.comp (continuous_id.add_const a)
  refine (h₁.continuousOn.sub Real.continuous_mul_log.continuousOn).sub ?_
  apply ContinuousOn.const_mul
  refine Real.continuousOn_log.comp (continuous_id.add_const 1).continuousOn ?_
  intro t ht
  change t + 1 ≠ 0
  have ht0 : 0 ≤ t := ht
  linarith

theorem hasDerivAt_logEntropyPrimitive {a t : ℝ} (ha : 0 ≤ a) (ht : 0 < t) :
    HasDerivAt (logEntropyPrimitive a)
      (Real.log (1 + a / t) - a / (t + 1)) t := by
  have hta : t + a ≠ 0 := by linarith
  have ht1 : t + 1 ≠ 0 := by linarith
  have h₁ := (Real.hasDerivAt_mul_log hta).comp t ((hasDerivAt_id t).add_const a)
  have h₂ := Real.hasDerivAt_mul_log ht.ne'
  have h₃ := ((Real.hasDerivAt_log ht1).comp t ((hasDerivAt_id t).add_const 1)).const_mul a
  convert! (h₁.sub h₂).sub h₃ using 1
  rw [one_add_div ht.ne', Real.log_div hta ht.ne']
  simp only [mul_one, div_eq_mul_inv]
  ring

theorem tendsto_logEntropyPrimitive (a : ℝ) :
    Tendsto (logEntropyPrimitive a) atTop (𝓝 a) := by
  have hdiff := (Real.tendsto_log_comp_add_sub_log a).sub
    (Real.tendsto_log_comp_add_sub_log 1)
  have h := (Real.tendsto_mul_log_one_add_div_atTop a).add (hdiff.const_mul a)
  simp only [sub_zero, mul_zero, add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_gt_atTop (-a)] with t ht hta
  have hne : t + a ≠ 0 := by linarith
  simp only [logEntropyPrimitive, one_add_div ht.ne',
    Real.log_div hne ht.ne']
  ring

theorem entropy_sum_le_of_log_sum_le {ι : Type*} [Fintype ι]
    (c a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (htrace : ∑ i, c i * a i = 0)
    (hlog : ∀ t : ℝ, 0 < t → ∑ i, c i * Real.log (1 + a i / t) ≤ 0) :
    ∑ i, c i * Real.negMulLog (a i) ≤ 0 := by
  let H : ℝ → ℝ := fun t ↦ ∑ i, c i * logEntropyPrimitive (a i) t
  have hcont : ContinuousOn H (Ici 0) :=
    continuousOn_finsetSum _ (fun i _ ↦ (continuousOn_logEntropyPrimitive (a i)).const_mul _)
  have hd (t : ℝ) (ht : 0 < t) :
      HasDerivAt H (∑ i, c i * Real.log (1 + a i / t)) t := by
    have h := HasDerivAt.sum (u := Finset.univ) (fun i _ ↦
      (hasDerivAt_logEntropyPrimitive (ha i) ht).const_mul (c i))
    convert! h using 1
    · ext t
      simp only [H, Finset.sum_apply]
    · simp only [mul_sub, Finset.sum_sub_distrib, ← mul_div_assoc, ← Finset.sum_div,
        htrace, zero_div, sub_zero]
  have hanti : AntitoneOn H (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont
      (fun t ht ↦ (hd t (by simpa using ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by rw [(hd t (by simpa using ht)).deriv]; exact hlog t (by simpa using ht))
  have hlim : Tendsto H atTop (𝓝 0) := by
    have h := tendsto_finsetSum Finset.univ (fun i _ ↦
      (tendsto_logEntropyPrimitive (a i)).const_mul (c i))
    simpa only [htrace] using h
  have hzero : 0 ≤ H 0 := le_of_tendsto hlim (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact hanti (by simp) ht ht)
  simpa only [H, logEntropyPrimitive_zero, mul_neg, Finset.sum_neg_distrib,
    neg_nonneg] using hzero

open scoped BigOperators ComplexOrder MatrixOrder Topology
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def logDetShift (r : ℝ) (A : Matrix ι ι ℂ) : ℝ := Real.log ‖(1 + r • A).det‖

theorem det_unitary_conj (U : Matrix.unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    (Unitary.conjStarAlgAut ℂ _ U A).det = A.det := by
  rw [Unitary.conjStarAlgAut_apply, Matrix.det_mul, Matrix.det_mul]
  have hu := congrArg Matrix.det (Unitary.coe_mul_star_self U)
  rw [Matrix.det_mul, Matrix.det_one] at hu
  calc
    _ = ((U : Matrix ι ι ℂ).det * (star U : Matrix ι ι ℂ).det) * A.det := by ring
    _ = A.det := by simp only [← Unitary.coe_star, hu, one_mul]

theorem logDetShift_eq_sum {A : Matrix ι ι ℂ} (hA : A.PosSemidef)
    {r : ℝ} (hr : 0 ≤ r) :
    logDetShift r A = ∑ i, Real.log (1 + r * hA.isHermitian.eigenvalues i) := by
  let U := hA.isHermitian.eigenvectorUnitary
  let φ := Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U
  have he : 1 + r • A = φ (Matrix.diagonal
      (fun i ↦ ((1 + r * hA.isHermitian.eigenvalues i : ℝ) : ℂ))) := by
    have hd : Matrix.diagonal (fun i ↦ ((1 + r * hA.isHermitian.eigenvalues i : ℝ) : ℂ)) =
        1 + r • Matrix.diagonal (fun i ↦ (hA.isHermitian.eigenvalues i : ℂ)) := by
      ext i j
      by_cases h : i = j <;> simp [h]
    rw [hd, map_add, map_one]
    have hm : φ (r • Matrix.diagonal (fun i ↦ (hA.isHermitian.eigenvalues i : ℂ))) =
        r • φ (Matrix.diagonal (fun i ↦ (hA.isHermitian.eigenvalues i : ℂ))) :=
      (φ.toAlgEquiv.toLinearEquiv.restrictScalars ℝ).map_smul _ _
    rw [hm]
    congr 2
    exact hA.isHermitian.spectral_theorem
  unfold logDetShift
  rw [he, det_unitary_conj, Matrix.det_diagonal, norm_prod]
  have hp (i : ι) : 0 < 1 + r * hA.isHermitian.eigenvalues i :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hr (hA.eigenvalues_nonneg i))
  simp only [Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (hp _)]
  exact Real.log_prod (fun i _ ↦ (hp i).ne')

/-- Entropy may be compared between unequal matrix sizes by their resolvent determinants. -/
theorem entropy_le_of_logDetShift_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (htrace : A.trace.re = B.trace.re)
    (hlog : ∀ r : ℝ, 0 < r → logDetShift r A ≤ logDetShift r B) :
    entropy A ≤ entropy B := by
  have htA : A.trace.re = ∑ i, hA.isHermitian.eigenvalues i := by
    rw [hA.isHermitian.trace_eq_sum_eigenvalues]; simp
  have htB : B.trace.re = ∑ i, hB.isHermitian.eigenvalues i := by
    rw [hB.isHermitian.trace_eq_sum_eigenvalues]; simp
  have hh := entropy_sum_le_of_log_sum_le
    (Sum.elim (fun _ : ι ↦ (1 : ℝ)) (fun _ : κ ↦ -1))
    (Sum.elim hA.isHermitian.eigenvalues hB.isHermitian.eigenvalues) ?_ ?_ ?_
  · simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, one_mul, neg_one_mul,
      Finset.sum_neg_distrib, add_neg_le_iff_le_add, zero_add, entropy_eq_sum hA.isHermitian,
      entropy_eq_sum hB.isHermitian] using hh
  · intro i
    cases i with
    | inl i => exact hA.eigenvalues_nonneg i
    | inr i => exact hB.eigenvalues_nonneg i
  · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, one_mul, neg_one_mul,
      Finset.sum_neg_distrib, ← htA, ← htB, htrace, add_neg_cancel]
  · intro t ht
    have hh := hlog t⁻¹ (inv_pos.mpr ht)
    rw [logDetShift_eq_sum hA (inv_nonneg.mpr ht.le),
      logDetShift_eq_sum hB (inv_nonneg.mpr ht.le)] at hh
    simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, one_mul, neg_one_mul,
      Finset.sum_neg_distrib, add_neg_le_iff_le_add, zero_add, div_eq_mul_inv, mul_comm] using hh

theorem entropy_eq_of_logDetShift_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (htrace : A.trace.re = B.trace.re)
    (hlog : ∀ r : ℝ, 0 < r → logDetShift r A = logDetShift r B) :
    entropy A = entropy B :=
  le_antisymm (entropy_le_of_logDetShift_le hA hB htrace (fun r hr ↦ (hlog r hr).le))
    (entropy_le_of_logDetShift_le hB hA htrace.symm (fun r hr ↦ (hlog r hr).ge))

/-- Nonzero spectra, including their entropy, agree for both rectangular Gram matrices. -/
theorem entropy_mul_conjTranspose {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℂ) : entropy (A * Aᴴ) = entropy (Aᴴ * A) := by
  apply entropy_eq_of_logDetShift_eq (Matrix.posSemidef_self_mul_conjTranspose A)
    (Matrix.posSemidef_conjTranspose_mul_self A)
  · exact congrArg Complex.re (Matrix.trace_mul_comm A Aᴴ)
  · intro r _
    dsimp only [logDetShift]
    congr 2
    simpa only [Matrix.smul_mul, Matrix.mul_smul] using
      Matrix.det_one_add_mul_comm (r • A) Aᴴ

end

section
open scoped BigOperators ComplexOrder MatrixOrder InnerProductSpace
open Matrix
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [Fintype κ] [DecidableEq κ] in
noncomputable def diagonalStarAlgHom : (ι → ℂ) →⋆ₐ[ℂ] Matrix ι ι ℂ :=
  { Matrix.diagonalAlgHom ℂ with
    map_star' := by intro x; ext i j; simp [Matrix.star_apply, Matrix.diagonal_apply]; split_ifs <;> simp_all }

omit [Fintype κ] [DecidableEq κ] in
theorem entropy_diagonal (p : ι → ℝ) :
    entropy (Matrix.diagonal (fun i ↦ (p i : ℂ))) = ∑ i, Real.negMulLog (p i) := by
  classical
  cases isEmpty_or_nonempty ι
  · simp [entropy, Matrix.trace]
  let : ContinuousFunctionalCalculus ℝ (ι → ℂ) IsSelfAdjoint := IsSelfAdjoint.instContinuousFunctionalCalculus
  let φ := diagonalStarAlgHom (ι := ι)
  have hp : IsSelfAdjoint (fun i ↦ (p i : ℂ)) := by ext i; simp
  have hd : (Matrix.diagonal (fun i ↦ (p i : ℂ))).IsHermitian := by
    exact Matrix.isHermitian_diagonal_iff.mpr (fun i ↦ by simp [IsSelfAdjoint])
  have hm := StarAlgHomClass.map_cfc (S := ℂ) φ Real.negMulLog (fun i ↦ (p i : ℂ))
    Real.continuous_negMulLog.continuousOn
    (show Continuous φ by change Continuous (Matrix.diagonal : (ι → ℂ) → Matrix ι ι ℂ); fun_prop) hp hd
  have he : cfc Real.negMulLog (fun i ↦ (p i : ℂ)) = fun i ↦ (Real.negMulLog (p i) : ℂ) := by
    rw [cfc_map_pi (S := ℂ) Real.negMulLog _ Real.continuous_negMulLog.continuousOn hp (fun i ↦ by simp [IsSelfAdjoint])]
    ext i
    exact cfc_algebraMap (A := ℂ) (p i) Real.negMulLog
  unfold entropy
  change (cfc Real.negMulLog (φ (fun i ↦ (p i : ℂ)))).trace.re = _
  calc
    _ = (φ (cfc Real.negMulLog (fun i ↦ (p i : ℂ)))).trace.re := congrArg (fun A : Matrix ι ι ℂ ↦ A.trace.re) hm.symm
    _ = _ := by rw [he]; simp [φ, diagonalStarAlgHom, Matrix.trace_diagonal]

end

section
open scoped BigOperators ComplexOrder MatrixOrder InnerProductSpace
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem entropy_smul (a : ℝ) {P : Matrix ι ι ℂ} (hP : P.IsHermitian) :
    entropy (a • P) = a * entropy P + Real.negMulLog a * P.trace.re := by
  rw [entropy, ← cfc_comp_smul a Real.negMulLog P, trace_cfc_eq hP]
  simp only [smul_eq_mul, Complex.re_sum, Complex.ofReal_re,
    Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    ← entropy_eq_sum hP]
  rw [hP.trace_eq_sum_eigenvalues]
  simp
  ring

end

section
open scoped BigOperators ComplexOrder MatrixOrder InnerProductSpace
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem spectralFactor_column {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (k : ι) :
    ∑ i, Complex.normSq (spectralFactor hA i k) = hA.isHermitian.eigenvalues k := by
  simp only [spectralFactor,Complex.normSq_mul,Complex.normSq_ofReal,← pow_two,
    Real.sq_sqrt (hA.eigenvalues_nonneg k),← Finset.mul_sum,unitary_col_sq_sum,mul_one]

theorem entropy_sum_le (A : α → Matrix ι ι ℂ) (hA : ∀ a, (A a).PosSemidef) :
    entropy (∑ a, A a) ≤ ∑ a, entropy (A a) := by
  let F : Matrix ι (α × ι) ℂ := fun i ak ↦ spectralFactor (hA ak.1) i ak.2
  have hgram : gram F = ∑ a, A a := by
    ext i j
    change (∑ ak : α × ι, spectralFactor (hA ak.1) i ak.2 *
      star (spectralFactor (hA ak.1) j ak.2)) = (∑ a, A a) i j
    simp only [Fintype.sum_prod_type,Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro a _
    exact congrArg (fun M : Matrix ι ι ℂ ↦ M i j) (spectralFactor_gram (hA a))
  have hdiag (ak : α × ι) : ((Fᴴ*F) ak ak).re = (hA ak.1).isHermitian.eigenvalues ak.2 := by
    change (∑ i, star (F i ak)*F i ak).re = _
    simp only [Complex.re_sum,Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,F]
    exact spectralFactor_column (hA ak.1) ak.2
  rw [← hgram]
  change entropy (F*Fᴴ) ≤ _
  rw [entropy_mul_conjTranspose]
  have he := entropy_le_diagonal (Matrix.posSemidef_conjTranspose_mul_self F)
  simpa only [hdiag,Fintype.sum_prod_type,entropy_eq_sum (hA _).isHermitian] using he

theorem entropy_mixture_upper (w : α → ℝ) (A : α → Matrix ι ι ℂ)
    (hw : ∀ a, 0 ≤ w a) (hA : ∀ a, IsDensityMatrix (A a)) :
    entropy (∑ a, w a • A a) ≤ ∑ a, (w a*entropy (A a)+Real.negMulLog (w a)) := by
  have h := entropy_sum_le (fun a ↦ w a • A a) (fun a ↦ (hA a).1.smul (hw a))
  simpa only [entropy_smul _ (hA _).1.isHermitian,(hA _).2,Complex.one_re,mul_one] using h

end

end

end QubitAdditivity.Packing
