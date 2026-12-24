/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib
public import QubitAdditivity.LimitFormulas

/-!
# The spectral decomposition of the reduced operator of a unit vector

For a unit vector `ψ` of `ℓ²(α × β)` the matrix `ρ = Tr_B |ψ⟩⟨ψ|` is a compact positive operator on
`ℓ²(α)`. There are an orthonormal basis `e_n` of `ℓ²(α)` and `q_n ≥ 0` with
`ρ = ∑ q_n |e_n⟩⟨e_n|`, `∑ q_n = 1` and `S(ρ) = -∑ q_n log q_n`.
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder ENNReal InnerProductSpace
open Filter Topology Module End

universe u

variable {α β : Type*}

/-- The Hilbert space `ℓ²(α)`. -/
abbrev L2 (α : Type*) : Type _ := lp (fun _ : α => ℂ) 2

lemma memLp_of_summable {v : α → ℂ} (h : Summable fun i => ‖v i‖ ^ 2) : Memℓp v 2 := by
  refine memℓp_gen ?_
  simpa using h

lemma summable_of_memLp {v : α → ℂ} (h : Memℓp v 2) : Summable fun i => ‖v i‖ ^ 2 := by
  simpa using h.summable (by simp)

lemma L2.norm_sq (x : L2 α) : HasSum (fun i => ‖x i‖ ^ 2) (‖x‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by simp) x
  simpa using h

/-- Coordinates are continuous. -/
lemma L2.hasSum_apply {κ : Type*} {f : κ → L2 α} {x : L2 α} (h : HasSum f x) (a : α) :
    HasSum (fun k => f k a) (x a) := by
  classical
  have h1 := h.mapL (innerSL ℂ (lp.single 2 a (1 : ℂ) : L2 α))
  simpa [lp.inner_single_left] using h1

section Operator

variable {ψ : α × β → ℂ}

lemma summable_column (hψ : HasSum (fun p => ‖ψ p‖ ^ 2) 1) (k : β) :
    Summable fun a => ‖ψ (a, k)‖ ^ 2 :=
  hψ.summable.comp_injective (i := fun a => (a, k)) fun a b h => (Prod.mk.inj h).1

lemma summable_row (hψ : HasSum (fun p => ‖ψ p‖ ^ 2) 1) (a : α) :
    Summable fun k => ‖ψ (a, k)‖ ^ 2 :=
  hψ.summable.comp_injective (i := fun k => (a, k)) fun a b h => (Prod.mk.inj h).2

/-- The column `ψ(·, k)`. -/
noncomputable def column (hψ : HasSum (fun p => ‖ψ p‖ ^ 2) 1) (k : β) : L2 α :=
  ⟨fun a => ψ (a, k), memLp_of_summable (summable_column hψ k)⟩

@[simp] lemma column_apply (hψ : HasSum (fun p => ‖ψ p‖ ^ 2) 1) (k : β) (a : α) :
    column hψ k a = ψ (a, k) := rfl

lemma summable_column_norm (hψ : HasSum (fun p => ‖ψ p‖ ^ 2) 1) :
    Summable fun k => ‖column hψ k‖ ^ 2 := by
  have h1 : HasSum (fun p : β × α => ‖ψ (p.2, p.1)‖ ^ 2) 1 := (Equiv.prodComm β α).hasSum_iff.mpr hψ
  exact (h1.prod_fiberwise fun k => L2.norm_sq (column hψ k)).summable

/-- The rank-one operator `x ↦ ⟨c, x⟩ c`. -/
noncomputable def ketBra (c : L2 α) : L2 α →L[ℂ] L2 α := (innerSL ℂ c).smulRight c

@[simp] lemma ketBra_apply (c x : L2 α) : ketBra c x = ⟪c, x⟫_ℂ • c := by simp [ketBra]

lemma norm_ketBra_le (c : L2 α) : ‖ketBra c‖ ≤ ‖c‖ ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  rw [ketBra_apply, norm_smul, sq]
  calc ‖⟪c, x⟫_ℂ‖ * ‖c‖ ≤ ‖c‖ * ‖x‖ * ‖c‖ := by gcongr; exact norm_inner_le_norm c x
    _ = ‖c‖ * ‖c‖ * ‖x‖ := by ring

lemma isCompactOperator_ketBra (c : L2 α) : IsCompactOperator (ketBra c) := by
  have h1 : IsCompactOperator (ContinuousLinearMap.toSpanSingleton ℂ c) :=
    isCompactOperator_of_locallyCompactSpace_rng (ContinuousLinearMap.toSpanSingleton ℂ c)
  exact h1.comp_clm (innerSL ℂ c)

/-- The reduced operator of `ψ` on `ℓ²(α)`, as the sum of the projections on its columns. -/
noncomputable def reducedOp (hψ : HasSum (fun p => ‖ψ p‖ ^ 2) 1) : L2 α →L[ℂ] L2 α :=
  ∑' k, ketBra (column hψ k)

lemma hasSum_reducedOp (hψ : HasSum (fun p => ‖ψ p‖ ^ 2) 1) :
    HasSum (fun k => ketBra (column hψ k)) (reducedOp hψ) :=
  (Summable.of_norm_bounded (summable_column_norm hψ) fun k => norm_ketBra_le _).hasSum

lemma hasSum_reducedOp_apply (hψ : HasSum (fun p => ‖ψ p‖ ^ 2) 1) (x : L2 α) :
    HasSum (fun k => ⟪column hψ k, x⟫_ℂ • column hψ k) (reducedOp hψ x) := by
  simpa using (hasSum_reducedOp hψ).mapL (ContinuousLinearMap.apply ℂ (L2 α) x)

lemma isCompactOperator_reducedOp (hψ : HasSum (fun p => ‖ψ p‖ ^ 2) 1) :
    IsCompactOperator (reducedOp hψ) := by
  classical
  refine isCompactOperator_of_tendsto (hasSum_reducedOp hψ) (Eventually.of_forall fun F => ?_)
  induction F using Finset.induction_on with
  | empty => simpa using isCompactOperator_zero
  | insert k F hk ih =>
    rw [Finset.sum_insert hk]
    exact (isCompactOperator_ketBra _).add ih

lemma hasSum_inner_reducedOp (hψ : HasSum (fun p => ‖ψ p‖ ^ 2) 1) (x y : L2 α) :
    HasSum (fun k => ⟪x, column hψ k⟫_ℂ * ⟪column hψ k, y⟫_ℂ) ⟪x, reducedOp hψ y⟫_ℂ := by
  have h := (hasSum_reducedOp_apply hψ y).mapL (innerSL ℂ x)
  simpa [inner_smul_right, mul_comm] using h

lemma isSymmetric_reducedOp (hψ : HasSum (fun p => ‖ψ p‖ ^ 2) 1) :
    (reducedOp hψ : L2 α →ₗ[ℂ] L2 α).IsSymmetric := by
  intro x y
  change ⟪reducedOp hψ x, y⟫_ℂ = ⟪x, reducedOp hψ y⟫_ℂ
  have h1 := (hasSum_inner_reducedOp hψ y x).map (starRingEnd ℂ) Complex.continuous_conj
  rw [inner_conj_symm] at h1
  refine h1.unique ?_
  convert hasSum_inner_reducedOp hψ x y using 1
  funext k
  simp [Function.comp_apply, map_mul, inner_conj_symm, mul_comm]

/-- The matrix of the reduced operator is `Tr_B |ψ⟩⟨ψ|`. -/
lemma hasSum_traceRight_mul (hψ : HasSum (fun p => ‖ψ p‖ ^ 2) 1) (x : L2 α) (a : α) :
    HasSum (fun j => traceRight (pureProj ψ) a j * x j) (reducedOp hψ x a) := by
  let F : β × α → ℂ := fun p => ψ (a, p.1) * star (ψ (p.2, p.1)) * x p.2
  have hF : Summable F := by
    have h1 : Summable fun p : β × α => ‖ψ (a, p.1)‖ ^ 2 * ‖x p.2‖ ^ 2 :=
      (summable_row hψ a).mul_of_nonneg (L2.norm_sq x).summable (fun _ => by positivity)
        (fun _ => by positivity)
    have h2 : Summable fun p : β × α => ‖ψ (p.2, p.1)‖ ^ 2 :=
      ((Equiv.prodComm β α).hasSum_iff.mpr hψ).summable
    refine Summable.of_norm_bounded (h1.add h2) fun p => ?_
    simp only [F, norm_mul, norm_star]
    nlinarith [sq_nonneg (‖ψ (a, p.1)‖ * ‖x p.2‖ - ‖ψ (p.2, p.1)‖), norm_nonneg (ψ (a, p.1)),
      norm_nonneg (x p.2), norm_nonneg (ψ (p.2, p.1)),
      mul_nonneg (norm_nonneg (ψ (a, p.1))) (norm_nonneg (x p.2))]
  have hcol : ∀ k, HasSum (fun j => F (k, j)) (⟪column hψ k, x⟫_ℂ * ψ (a, k)) := by
    intro k
    have h := (lp.hasSum_inner (column hψ k) x).mul_right (ψ (a, k))
    refine h.congr_fun fun j => ?_
    simp only [F, column_apply, RCLike.inner_apply, Complex.star_def]
    ring
  have hrow : ∀ j, HasSum (fun k => F (k, j)) (traceRight (pureProj ψ) a j * x j) := by
    intro j
    refine HasSum.mul_right (x j) ?_
    refine Summable.hasSum ?_
    refine Summable.of_norm_bounded ((summable_row hψ a).add (summable_row hψ j)) fun k => ?_
    simp only [pureProj, norm_mul, norm_star]
    nlinarith [sq_nonneg (‖ψ (a, k)‖ - ‖ψ (j, k)‖), sq_nonneg ‖ψ (a, k)‖, sq_nonneg ‖ψ (j, k)‖]
  have h1 := hF.hasSum.prod_fiberwise hcol
  have h2 := L2.hasSum_apply (hasSum_reducedOp_apply hψ x) a
  simp only [lp.coeFn_smul, Pi.smul_apply, column_apply, smul_eq_mul] at h2
  rw [h2.unique h1]
  exact ((Equiv.prodComm α β).hasSum_iff.mpr hF.hasSum).prod_fiberwise hrow

/-- The eigenspaces of the matrix and of the operator have the same dimension. -/
lemma finrank_eigenspaceOf (hψ : HasSum (fun p => ‖ψ p‖ ^ 2) 1) (x : ℝ) :
    finrank ℂ (eigenspaceOf (traceRight (pureProj ψ)) x) =
      finrank ℂ (eigenspace (reducedOp hψ : L2 α →ₗ[ℂ] L2 α) (x : ℂ)) := by
  let L : eigenspace (reducedOp hψ : L2 α →ₗ[ℂ] L2 α) (x : ℂ) →ₗ[ℂ] (α → ℂ) :=
    { toFun := fun v => ((v : L2 α) : α → ℂ)
      map_add' := fun v w => rfl
      map_smul' := fun c v => rfl }
  have hinj : Function.Injective L := fun v w h => Subtype.ext (Subtype.ext h)
  have hrange : LinearMap.range L = eigenspaceOf (traceRight (pureProj ψ)) x := by
    ext v
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨(w : L2 α).2, fun a => ?_⟩
      have h1 := hasSum_traceRight_mul hψ (w : L2 α) a
      have h2 : reducedOp hψ (w : L2 α) = (x : ℂ) • (w : L2 α) := mem_eigenspace_iff.mp w.2
      rw [h2, lp.coeFn_smul] at h1
      exact h1
    · rintro ⟨hv1, hv2⟩
      let w : L2 α := ⟨v, hv1⟩
      have hw : w ∈ eigenspace (reducedOp hψ : L2 α →ₗ[ℂ] L2 α) (x : ℂ) := by
        rw [mem_eigenspace_iff]
        refine Subtype.ext (funext fun a => ?_)
        exact (hasSum_traceRight_mul hψ w a).unique (hv2 a)
      exact ⟨⟨w, hw⟩, rfl⟩
  rw [← hrange]
  exact LinearMap.finrank_range_of_inj hinj

/-- The eigenspace of the reduced operator for the real number `x`. -/
noncomputable def eigenL (hψ : HasSum (fun p => ‖ψ p‖ ^ 2) 1) (x : ℝ) : Submodule ℂ (L2 α) :=
  eigenspace (reducedOp hψ : L2 α →ₗ[ℂ] L2 α) (x : ℂ)

lemma mem_eigenL (hψ : HasSum (fun p => ‖ψ p‖ ^ 2) 1) {x : ℝ} {v : L2 α} :
    v ∈ eigenL hψ x ↔ reducedOp hψ v = (x : ℂ) • v := mem_eigenspace_iff

instance completeSpace_eigenL (hψ : HasSum (fun p => ‖ψ p‖ ^ 2) 1) (x : ℝ) :
    CompleteSpace (eigenL hψ x) := by
  have h : (eigenL hψ x : Set (L2 α)) = {v | reducedOp hψ v = (x : ℂ) • v} := by
    ext v; exact mem_eigenL hψ
  have hc : IsClosed (eigenL hψ x : Set (L2 α)) := by
    rw [h]
    exact isClosed_eq (reducedOp hψ).continuous (continuous_const_smul _)
  exact hc.completeSpace_coe

/-- The reduced operator is positive, so it has no negative eigenvalue. -/
lemma eigenL_neg (hψ : HasSum (fun p => ‖ψ p‖ ^ 2) 1) {x : ℝ} (hx : x < 0) : eigenL hψ x = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  have h1 : reducedOp hψ v = (x : ℂ) • v := (mem_eigenL hψ).mp hv
  have h2 : 0 ≤ (⟪v, reducedOp hψ v⟫_ℂ).re := by
    refine (Complex.hasSum_re (hasSum_inner_reducedOp hψ v v)).nonneg fun k => ?_
    rw [← inner_conj_symm, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  have h3 : ⟪v, reducedOp hψ v⟫_ℂ = ((x * ‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [h1, inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp
  rw [h3, Complex.ofReal_re] at h2
  have h5 : ‖v‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖v‖]
  exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp (le_antisymm h5 (sq_nonneg _)))

/-- The index set of an orthonormal basis of an eigenspace. -/
noncomputable def eigenSet (hψ : HasSum (fun p => ‖ψ p‖ ^ 2) 1) (x : ℝ) : Set (eigenL hψ x) :=
  (exists_hilbertBasis ℂ (eigenL hψ x)).choose

/-- An orthonormal basis of an eigenspace. -/
noncomputable def eigenBasis (hψ : HasSum (fun p => ‖ψ p‖ ^ 2) 1) (x : ℝ) :
    HilbertBasis (eigenSet hψ x) ℂ (eigenL hψ x) :=
  (exists_hilbertBasis ℂ (eigenL hψ x)).choose_spec.choose

/-- The basis vectors of all eigenspaces. -/
noncomputable def eigenVec (hψ : HasSum (fun p => ‖ψ p‖ ^ 2) 1) (n : Σ x : ℝ, eigenSet hψ x) :
    L2 α :=
  (eigenBasis hψ n.1 n.2 : eigenL hψ n.1)

lemma reducedOp_eigenVec (hψ : HasSum (fun p => ‖ψ p‖ ^ 2) 1) (n : Σ x : ℝ, eigenSet hψ x) :
    reducedOp hψ (eigenVec hψ n) = (n.1 : ℂ) • eigenVec hψ n :=
  (mem_eigenL hψ).mp (eigenBasis hψ n.1 n.2 : eigenL hψ n.1).2

lemma orthonormal_eigenVec (hψ : HasSum (fun p => ‖ψ p‖ ^ 2) 1) :
    Orthonormal ℂ (eigenVec hψ) := by
  constructor
  · intro n
    exact (eigenBasis hψ n.1).orthonormal.1 n.2
  · rintro ⟨x, i⟩ ⟨y, j⟩ hne
    by_cases hxy : x = y
    · subst hxy
      have hij : i ≠ j := fun h => hne (by rw [h])
      exact (eigenBasis hψ x).orthonormal.2 hij
    · have h1 : ⟪reducedOp hψ (eigenVec hψ ⟨x, i⟩), eigenVec hψ ⟨y, j⟩⟫_ℂ =
          ⟪eigenVec hψ ⟨x, i⟩, reducedOp hψ (eigenVec hψ ⟨y, j⟩)⟫_ℂ :=
        isSymmetric_reducedOp hψ _ _
      rw [reducedOp_eigenVec, reducedOp_eigenVec, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal, ← sub_eq_zero, ← sub_mul, mul_eq_zero, sub_eq_zero] at h1
      exact h1.resolve_left fun h => hxy (Complex.ofReal_injective h)

lemma inner_eigenL (hψ : HasSum (fun p => ‖ψ p‖ ^ 2) 1) {y : L2 α}
    (hy : ∀ n, ⟪y, eigenVec hψ n⟫_ℂ = 0) (x : ℝ) (z : L2 α) (hz : z ∈ eigenL hψ x) :
    ⟪y, z⟫_ℂ = 0 := by
  have h2 := ((eigenBasis hψ x).hasSum_repr ⟨z, hz⟩).mapL
    ((innerSL ℂ y).comp (eigenL hψ x).subtypeL)
  have h3 : ∀ i, ((innerSL ℂ y).comp (eigenL hψ x).subtypeL)
      ((eigenBasis hψ x).repr ⟨z, hz⟩ i • eigenBasis hψ x i) = 0 := by
    intro i
    rw [map_smul]
    change _ • ⟪y, eigenVec hψ ⟨x, i⟩⟫_ℂ = 0
    rw [hy, smul_zero]
  simp only [h3] at h2
  exact h2.unique hasSum_zero

lemma orthogonal_eigenVec (hψ : HasSum (fun p => ‖ψ p‖ ^ 2) 1) :
    (Submodule.span ℂ (Set.range (eigenVec hψ)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro y hy
  rw [Submodule.mem_orthogonal'] at hy
  have h1 := inner_eigenL hψ fun n => hy _ (Submodule.subset_span ⟨n, rfl⟩)
  have h5 : y ∈ (⨆ μ, eigenspace (reducedOp hψ : L2 α →ₗ[ℂ] L2 α) μ)ᗮ := by
    rw [Submodule.mem_orthogonal']
    intro z hz
    induction hz using Submodule.iSup_induction' with
    | mem μ z hz =>
      by_cases hz0 : z = 0
      · simp [hz0]
      · have h6 := (isSymmetric_reducedOp hψ).conj_eigenvalue_eq_self
          (hasEigenvalue_of_hasEigenvector ⟨hz, hz0⟩)
        obtain ⟨x, rfl⟩ := Complex.conj_eq_iff_real.mp h6
        exact h1 x z hz
    | zero => exact inner_zero_right _
    | add z1 z2 _ _ hz1 hz2 => rw [inner_add_right, hz1, hz2, add_zero]
  rw [ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot
    (isCompactOperator_reducedOp hψ) (isSymmetric_reducedOp hψ)] at h5
  exact (Submodule.mem_bot ℂ).mp h5

lemma eigenVec_nonneg (hψ : HasSum (fun p => ‖ψ p‖ ^ 2) 1) (n : Σ x : ℝ, eigenSet hψ x) :
    0 ≤ n.1 := by
  by_contra hn
  have h1 : eigenVec hψ n = 0 := by
    have h2 : eigenVec hψ n ∈ eigenL hψ n.1 := (eigenBasis hψ n.1 n.2 : eigenL hψ n.1).2
    rw [eigenL_neg hψ (not_le.mp hn)] at h2
    exact (Submodule.mem_bot ℂ).mp h2
  have h2 := (orthonormal_eigenVec hψ).1 n
  rw [h1, norm_zero] at h2
  exact zero_ne_one h2

/-- The matrix entries of the reduced operator in the eigenvectors. -/
lemma hasSum_eigenVec (hψ : HasSum (fun p => ‖ψ p‖ ^ 2) 1) (a j : α) :
    HasSum (fun n : Σ x : ℝ, eigenSet hψ x =>
      (n.1 : ℂ) * (eigenVec hψ n a * star (eigenVec hψ n j))) (traceRight (pureProj ψ) a j) := by
  classical
  let B := HilbertBasis.mkOfOrthogonalEqBot (orthonormal_eigenVec hψ) (orthogonal_eigenVec hψ)
  have hB : ∀ n, B n = eigenVec hψ n := fun n => by
    simp only [B, HilbertBasis.coe_mkOfOrthogonalEqBot]
  let δ : L2 α := lp.single 2 j (1 : ℂ)
  have h2 := L2.hasSum_apply ((B.hasSum_repr δ).mapL (reducedOp hψ)) a
  have h3 : reducedOp hψ δ a = traceRight (pureProj ψ) a j := by
    refine (hasSum_traceRight_mul hψ δ a).unique ?_
    convert hasSum_ite_eq j (traceRight (pureProj ψ) a j) using 1
    funext i
    by_cases hij : i = j
    · subst hij; simp [δ]
    · simp [δ, hij]
  rw [h3] at h2
  refine h2.congr_fun fun n => ?_
  have h4 : B.repr δ n = star (eigenVec hψ n j) := by
    rw [B.repr_apply_apply, hB, ← inner_conj_symm, lp.inner_single_left]
    simp
  rw [map_smul, h4, hB, reducedOp_eigenVec]
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  ring

lemma traceRight_diag (hψ : HasSum (fun p => ‖ψ p‖ ^ 2) 1) (a : α) :
    traceRight (pureProj ψ) a a = ((∑' k, ‖ψ (a, k)‖ ^ 2 : ℝ) : ℂ) := by
  have h1 := Complex.hasSum_ofReal.mpr (summable_row hψ a).hasSum
  rw [← h1.tsum_eq]
  refine tsum_congr fun k => ?_
  rw [pureProj, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- The eigenvalues sum to the trace. -/
lemma hasSum_eigenvalues (hψ : HasSum (fun p => ‖ψ p‖ ^ 2) 1) :
    HasSum (fun n : Σ x : ℝ, eigenSet hψ x => n.1) 1 := by
  have hq := eigenVec_nonneg hψ
  have htrace : ∑' n : Σ x : ℝ, eigenSet hψ x, ENNReal.ofReal n.1 = 1 := by
    have h1 : ∀ n : Σ x : ℝ, eigenSet hψ x, ENNReal.ofReal n.1 =
        ∑' a, ENNReal.ofReal (n.1 * ‖eigenVec hψ n a‖ ^ 2) := by
      intro n
      have h2 := (L2.norm_sq (eigenVec hψ n)).mul_left n.1
      rw [(orthonormal_eigenVec hψ).1 n, one_pow, mul_one] at h2
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun a => mul_nonneg (hq n) (by positivity)) h2.summable,
        h2.tsum_eq]
    have h3 : ∀ a, ∑' n : Σ x : ℝ, eigenSet hψ x, ENNReal.ofReal (n.1 * ‖eigenVec hψ n a‖ ^ 2) =
        ENNReal.ofReal (∑' k, ‖ψ (a, k)‖ ^ 2) := by
      intro a
      have h4 := Complex.hasSum_re (hasSum_eigenVec hψ a a)
      have h5 : ∀ n : Σ x : ℝ, eigenSet hψ x,
          ((n.1 : ℂ) * (eigenVec hψ n a * star (eigenVec hψ n a))).re =
            n.1 * ‖eigenVec hψ n a‖ ^ 2 := by
        intro n
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul,
          Complex.ofReal_re]
      simp only [h5] at h4
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (hq n) (by positivity)) h4.summable,
        h4.tsum_eq, traceRight_diag hψ, Complex.ofReal_re]
    simp only [h1]
    rw [ENNReal.tsum_comm]
    simp only [h3]
    have h7 := hψ.prod_fiberwise fun a => (summable_row hψ a).hasSum
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun a => tsum_nonneg fun k => by positivity) h7.summable,
      h7.tsum_eq, ENNReal.ofReal_one]
  have h1 : Summable fun n : Σ x : ℝ, eigenSet hψ x => n.1 := by
    have h2 := ENNReal.summable_toReal (htrace.trans_ne ENNReal.one_ne_top)
    simpa [ENNReal.toReal_ofReal (hq _)] using h2
  have h3 : ∑' n : Σ x : ℝ, eigenSet hψ x, n.1 = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hq h1] at htrace
    have h4 := congrArg ENNReal.toReal htrace
    rwa [ENNReal.toReal_ofReal (tsum_nonneg hq), ENNReal.toReal_one] at h4
  exact h3 ▸ h1.hasSum

/-- The dimension of an eigenspace is the number of its basis vectors. -/
lemma finrank_mul_eq (hψ : HasSum (fun p => ‖ψ p‖ ^ 2) 1) (x : ℝ) {f : ℝ → ℝ≥0∞} (hf : f 0 = 0) :
    (finrank ℂ (eigenL hψ x) : ℝ≥0∞) * f x = ∑' _ : eigenSet hψ x, f x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h2 : IsEmpty (eigenSet hψ x) := by
      refine ⟨fun i => ?_⟩
      exact absurd (eigenVec_nonneg hψ ⟨x, i⟩) (not_le.mpr hx)
    have h3 : finrank ℂ (eigenL hψ x) = 0 := by rw [eigenL_neg hψ hx, finrank_bot]
    rw [h3]
    simp
  · simp [hf]
  · have h1 : FiniteDimensional ℂ (eigenL hψ x) :=
      ContinuousLinearMap.finite_dimensional_eigenspace (isCompactOperator_reducedOp hψ) (x : ℂ)
        (by exact_mod_cast hx.ne')
    have h2 : Finite (eigenSet hψ x) := (eigenBasis hψ x).orthonormal.linearIndependent.finite
    have : Fintype (eigenSet hψ x) := Fintype.ofFinite _
    rw [finrank_eq_card_basis (eigenBasis hψ x).toOrthonormalBasis.toBasis, tsum_fintype,
      Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

/-- **Spectral decomposition.** For every function `f` with `f 0 = 0` the sum over the eigenvalues
of the matrix with their multiplicities is the sum over the basis of eigenvectors. -/
theorem exists_spectral {α : Type u} {β : Type*} {ψ : α × β → ℂ}
    (hψ : HasSum (fun p => ‖ψ p‖ ^ 2) 1) :
    ∃ (N : Type u) (q : N → ℝ) (e : N → L2 α), (∀ n, 0 ≤ q n) ∧ HasSum q 1 ∧ Orthonormal ℂ e ∧
      (∀ a j, HasSum (fun n => (q n : ℂ) * (e n a * star (e n j)))
        (traceRight (pureProj ψ) a j)) ∧
      ∀ f : ℝ → ℝ≥0∞, f 0 = 0 →
        ∑' x : ℝ, (finrank ℂ (eigenspaceOf (traceRight (pureProj ψ)) x) : ℝ≥0∞) * f x =
          ∑' n, f (q n) := by
  refine ⟨Σ x : ℝ, eigenSet hψ x, fun n => n.1, eigenVec hψ, eigenVec_nonneg hψ,
    hasSum_eigenvalues hψ, orthonormal_eigenVec hψ, hasSum_eigenVec hψ, fun f hf => ?_⟩
  rw [ENNReal.tsum_sigma']
  refine tsum_congr fun x => ?_
  rw [finrank_eigenspaceOf hψ x]
  exact finrank_mul_eq hψ x hf

end Operator

end QubitAdditivity
