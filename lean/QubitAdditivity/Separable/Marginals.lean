/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import QubitAdditivity.Separable.Mixture

/-!
# Purifications, and the entropies of the marginals

Every state on a separable space is the reduced state of a unit vector. The entropy of a state on a
finite-dimensional space is finite, and the entropy of a product is at most the sum of the entropies.
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder ENNReal Topology InnerProductSpace
open MeasureTheory Filter

/-! ### Finite dimension -/

lemma entropy_ne_top_of_finite {ι : Type*} [Finite ι] (A : Matrix ι ι ℂ) : entropy A ≠ ⊤ := by
  classical
  have := Fintype.ofFinite ι
  have hset : {x : ℝ | Module.finrank ℂ (eigenspaceOf A x) ≠ 0}.Finite := by
    refine ((Module.End.finite_hasEigenvalue (Matrix.toLin' A)).preimage
      (Complex.ofReal_injective.injOn)).subset fun x hx => ?_
    have hbot : eigenspaceOf A x ≠ ⊥ := fun h => hx (by rw [h, finrank_bot])
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := v) ⟨?_, hv0⟩
    rw [Module.End.mem_eigenspace_iff]
    funext i
    rw [Matrix.toLin'_apply]
    exact (hasSum_fintype fun j => A i j * v j).unique (hv.2 i)
  rw [entropy, tsum_eq_sum (s := hset.toFinset) fun x hx => ?_]
  · exact ENNReal.sum_ne_top.mpr fun x _ =>
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  · have h0 : Module.finrank ℂ (eigenspaceOf A x) = 0 := by
      by_contra h
      exact hx (hset.mem_toFinset.mpr h)
    rw [h0, Nat.cast_zero, zero_mul]

/-! ### Purification -/

/-- Coordinates of a sequence of vectors in the orthonormal system of Gram and Schmidt. -/
lemma exists_coordinates {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (f : ℕ → E) :
    ∃ c : ℕ → ℕ → ℂ, ∀ i j, HasSum (fun n => c i n * star (c j n)) ⟪f j, f i⟫_ℂ := by
  let g := InnerProductSpace.gramSchmidt ℂ f
  let e : ℕ → E := InnerProductSpace.gramSchmidtNormed ℂ f
  have he : ∀ n, e n = ((‖g n‖ : ℂ)⁻¹) • g n := fun n => rfl
  have hterm : ∀ n i, ⟪e n, f i⟫_ℂ • e n = (⟪g n, f i⟫_ℂ / (‖g n‖ : ℂ) ^ 2) • g n := by
    intro n i
    rw [he, inner_smul_left, smul_smul, map_inv₀, Complex.conj_ofReal]
    congr 1
    rw [div_eq_mul_inv, sq, mul_inv]
    ring
  have hexp : ∀ i, f i = ∑ n ∈ Finset.range (i + 1), ⟪e n, f i⟫_ℂ • e n := by
    intro i
    have h1 := InnerProductSpace.gramSchmidt_def'' ℂ f i
    rw [Finset.sum_range_succ, hterm i i]
    have h2 : ⟪g i, f i⟫_ℂ = (‖g i‖ : ℂ) ^ 2 := by
      conv_lhs => rw [h1]
      rw [inner_add_right, inner_sum, Finset.sum_eq_zero, add_zero, inner_self_eq_norm_sq_to_K]
      · rfl
      · intro n hn
        rw [inner_smul_right, InnerProductSpace.gramSchmidt_orthogonal ℂ f
          (Finset.mem_Iio.mp hn).ne', mul_zero]
    have h3 : (⟪g i, f i⟫_ℂ / (‖g i‖ : ℂ) ^ 2) • g i = g i := by
      rw [h2]
      by_cases h0 : g i = 0
      · rw [h0, smul_zero]
      · rw [div_self (pow_ne_zero 2 (by exact_mod_cast norm_ne_zero_iff.mpr h0)), one_smul]
    rw [h3, add_comm]
    conv_lhs => rw [h1]
    congr 1
    rw [← Nat.Iio_eq_range]
    exact Finset.sum_congr rfl fun n _ => (hterm n i).symm
  refine ⟨fun i n => ⟪e n, f i⟫_ℂ, fun i j => ?_⟩
  have h1 : ⟪f j, f i⟫_ℂ = ∑ n ∈ Finset.range (i + 1), ⟪e n, f i⟫_ℂ * star ⟪e n, f j⟫_ℂ := by
    conv_lhs => rw [hexp i]
    rw [inner_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [inner_smul_right, Complex.star_def, inner_conj_symm]
  rw [h1]
  refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
  have h2 : i < n := by simpa using hn
  change ⟪e n, f i⟫_ℂ * star ⟪e n, f j⟫_ℂ = 0
  rw [he, inner_smul_left, InnerProductSpace.gramSchmidt_inv_triangular ℂ f h2, mul_zero, zero_mul]

lemma hasSum_normSq_of_rows {ι κ : Type*} {ψ : ι × κ → ℂ} {M : Matrix ι ι ℂ}
    (h : ∀ i, HasSum (fun n => ψ (i, n) * star (ψ (i, n))) (M i i)) {a : ℝ}
    (htr : HasSum (fun i => (M i i).re) a) : HasSum (fun p => ‖ψ p‖ ^ 2) a := by
  have h1 : ∀ i, HasSum (fun n => ‖ψ (i, n)‖ ^ 2) (M i i).re := by
    intro i
    refine (Complex.hasSum_re (h i)).congr_fun fun n => ?_
    rw [mul_star_re, Complex.ofReal_re]
  have hs : Summable fun p : ι × κ => ‖ψ p‖ ^ 2 := by
    refine (summable_prod_of_nonneg fun p => by positivity).mpr ⟨fun i => (h1 i).summable, ?_⟩
    simp only [(h1 _).tsum_eq]
    exact htr.summable
  have h2 := hs.hasSum.prod_fiberwise h1
  exact (h2.unique htr) ▸ hs.hasSum

/-- **Purification.** Every state on `ℓ²(ι)` is the reduced state of a unit vector of `ℓ²(ι × ℕ)`. -/
theorem exists_purification {ι : Type*} [Countable ι] {M : Matrix ι ι ℂ} (hM : IsState M) :
    ∃ ψ : ι × ℕ → ℂ, HasSum (fun p => ‖ψ p‖ ^ 2) 1 ∧
      ∀ i j, HasSum (fun n => ψ (i, n) * star (ψ (j, n))) (M i j) := by
  classical
  let e : ι × Unit ≃ ι := Equiv.prodPUnit ι
  have hM' : IsState (M.submatrix e e) := ⟨hM.1.submatrix _, e.hasSum_iff.mpr hM.2⟩
  obtain ⟨μ, hμ⟩ := exists_represents hM'
  have := hμ.prob
  have hmem : ∀ i, MemLp (fun φ : ι × Unit → ℂ => φ (i, ())) 2 μ := fun i =>
    MemLp.of_bound (continuous_apply _).aestronglyMeasurable 1
      (hμ.unit.mono fun φ hφ => mem_coordBall.mp (mem_coordBall_of_hasSum hφ) _)
  let F : ι → Lp ℂ 2 μ := fun i => (hmem i).toLp _
  have hF : ∀ i j, ⟪F j, F i⟫_ℂ = M i j := by
    intro i j
    rw [MeasureTheory.L2.inner_def]
    have h1 := hμ.barycenter (i, ()) (j, ())
    refine Eq.trans (integral_congr_ae ?_) h1
    filter_upwards [(hmem i).coeFn_toLp, (hmem j).coeFn_toLp] with φ h2 h3
    rw [h2, h3]
    exact RCLike.inner_apply _ _
  obtain ⟨k, hk⟩ := exists_injective_nat ι
  let f : ℕ → Lp ℂ 2 μ := Function.extend k F 0
  obtain ⟨c, hc⟩ := exists_coordinates f
  have h2 : ∀ i j, HasSum (fun n => c (k i) n * star (c (k j) n)) (M i j) := by
    intro i j
    have h3 := hc (k i) (k j)
    simp only [f, hk.extend_apply] at h3
    rwa [hF] at h3
  refine ⟨fun p => c (k p.1) p.2, ?_, h2⟩
  exact hasSum_normSq_of_rows (ψ := fun p : ι × ℕ => c (k p.1) p.2) (fun i => h2 i i)
    (by simpa using Complex.hasSum_re hM.2)

/-- The entropy of a product of two states is at most the sum of the entropies. -/
theorem entropy_kronecker_le {ι κ : Type*} [Countable ι] [Countable κ] {A : Matrix ι ι ℂ}
    {B : Matrix κ κ ℂ} (hA : IsState A) (hB : IsState B) :
    entropy (fun p q : ι × κ => A p.1 q.1 * B p.2 q.2) ≤ entropy A + entropy B := by
  obtain ⟨ψ, hψ, hψA⟩ := exists_purification hA
  obtain ⟨φ, hφ, hφB⟩ := exists_purification hB
  have h1 : traceRight (pureProj ψ) = A := by ext i j; exact (hψA i j).tsum_eq
  have h2 : traceRight (pureProj φ) = B := by ext i j; exact (hφB i j).tsum_eq
  have h3 : traceRight (pureProj (tensorVec ψ φ)) =
      fun p q : ι × κ => A p.1 q.1 * B p.2 q.2 := by
    ext p q
    have h4 := (hψA p.1 q.1).mul (hφB p.2 q.2)
      (summable_mul_of_summable_norm (hψA p.1 q.1).summable.norm (hφB p.2 q.2).summable.norm)
    refine Eq.trans (tsum_congr fun k => ?_) h4.tsum_eq
    simp only [pureProj, tensorVec, star_mul']
    ring
  have h5 := entropy_tensorVec_le hψ hφ
  rwa [h1, h2, h3] at h5

/-! ### Marginals -/

section Marginals

variable {α β α' β' : Type*}

/-- A limit of positive matrices is positive. -/
lemma posSemidef_of_tendsto {ι κ : Type*} {l : Filter κ} [l.NeBot] {A : κ → Matrix ι ι ℂ}
    {B : Matrix ι ι ℂ} (h : ∀ i j, Tendsto (fun k => A k i j) l (𝓝 (B i j)))
    (hA : ∀ S : Finset ι, ∀ᶠ k in l,
      ((A k).submatrix (Subtype.val : S → ι) Subtype.val).PosSemidef) : B.PosSemidef := by
  refine posSemidef_of_finite fun S => Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x => ?_⟩
  · ext i j
    refine tendsto_nhds_unique_of_eventuallyEq ((h j i).star) (h i j) ?_
    filter_upwards [hA S] with k hk
    exact congrFun (congrFun hk.isHermitian.eq i) j
  · have hc : Continuous fun M : S → S → ℂ => star x ⬝ᵥ ((M : Matrix S S ℂ) *ᵥ x) := by
      simp only [dotProduct, Matrix.mulVec]
      fun_prop
    have ht : Tendsto (fun k => (fun i j : S => A k i j)) l (𝓝 fun i j : S => B i j) :=
      tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => h i j
    refine ge_of_tendsto ((hc.tendsto _).comp ht) ?_
    filter_upwards [hA S] with k hk
    exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hk).2 x

variable [Countable α] [Countable β] [Countable α'] [Countable β']

lemma IsState.summable_row {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsState ρ) (a c : α) :
    Summable fun k => ρ (a, k) (c, k) := by
  obtain ⟨μ, hμ⟩ := exists_represents hρ
  have hre : Summable fun p => (ρ p p).re := (Complex.hasSum_re hρ.2).summable
  have h1 : ∀ a : α, Summable fun k : β => (ρ (a, k) (a, k)).re := fun a =>
    hre.comp_injective (i := fun k => (a, k)) fun x y h => (Prod.ext_iff.mp h).2
  exact Summable.of_norm_bounded ((h1 a).add (h1 c)) fun k => hμ.norm_entry_le _ _

lemma IsState.traceRight {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsState ρ) :
    IsState (traceRight ρ) := by
  classical
  refine ⟨posSemidef_of_tendsto (l := (atTop : Filter (Finset β)))
    (A := fun F => ∑ k ∈ F, ρ.submatrix (fun a => (a, k)) fun a => (a, k)) (fun a c => ?_)
    fun S => Eventually.of_forall fun F => ?_, ?_⟩
  · simp only [Matrix.sum_apply, Matrix.submatrix_apply]
    exact (hρ.summable_row a c).hasSum
  · refine Matrix.PosSemidef.submatrix ?_ _
    exact Matrix.posSemidef_sum F fun k _ => hρ.1.submatrix _
  · exact hρ.2.prod_fiberwise fun a => (hρ.summable_row a a).hasSum

/-- The exchange of the two parties. -/
def swapParties (ρ : Matrix (α × β) (α × β) ℂ) : Matrix (β × α) (β × α) ℂ :=
  ρ.submatrix Prod.swap Prod.swap

omit [Countable α] [Countable β] in
lemma IsState.swap {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsState ρ) : IsState (swapParties ρ) :=
  ⟨hρ.1.submatrix _, (Equiv.prodComm β α).hasSum_iff.mpr hρ.2⟩

lemma traceRight_tensor {ρ : Matrix (α × β) (α × β) ℂ} {σ : Matrix (α' × β') (α' × β') ℂ}
    (hρ : IsState ρ) (hσ : IsState σ) (p q : α × α') :
    traceRight (bipartiteTensor ρ σ) p q = traceRight ρ p.1 q.1 * traceRight σ p.2 q.2 := by
  have h1 := hρ.summable_row p.1 q.1
  have h2 := hσ.summable_row p.2 q.2
  have h3 : HasSum (fun k : β × β' => ρ (p.1, k.1) (q.1, k.1) * σ (p.2, k.2) (q.2, k.2))
      ((∑' k, ρ (p.1, k) (q.1, k)) * ∑' k, σ (p.2, k) (q.2, k)) :=
    h1.hasSum.mul h2.hasSum (summable_mul_of_summable_norm h1.norm h2.norm)
  exact h3.tsum_eq

lemma entropy_traceRight_tensor_le {ρ : Matrix (α × β) (α × β) ℂ}
    {σ : Matrix (α' × β') (α' × β') ℂ} (hρ : IsState ρ) (hσ : IsState σ) :
    entropy (traceRight (bipartiteTensor ρ σ)) ≤
      entropy (traceRight ρ) + entropy (traceRight σ) := by
  have h : traceRight (bipartiteTensor ρ σ) =
      fun p q : α × α' => traceRight ρ p.1 q.1 * traceRight σ p.2 q.2 :=
    funext fun p => funext fun q => traceRight_tensor hρ hσ p q
  rw [h]
  exact entropy_kronecker_le hρ.traceRight hσ.traceRight

lemma entropy_traceLeft_tensor_le {ρ : Matrix (α × β) (α × β) ℂ}
    {σ : Matrix (α' × β') (α' × β') ℂ} (hρ : IsState ρ) (hσ : IsState σ) :
    entropy (traceLeft (bipartiteTensor ρ σ)) ≤ entropy (traceLeft ρ) + entropy (traceLeft σ) := by
  have h1 : traceLeft (bipartiteTensor ρ σ) =
      traceRight (bipartiteTensor (swapParties ρ) (swapParties σ)) := by
    ext p q; exact tsum_congr fun k => rfl
  have h2 : traceLeft ρ = traceRight (swapParties ρ) := by ext p q; exact tsum_congr fun k => rfl
  have h3 : traceLeft σ = traceRight (swapParties σ) := by ext p q; exact tsum_congr fun k => rfl
  rw [h1, h2, h3]
  exact entropy_traceRight_tensor_le hρ.swap hσ.swap

end Marginals

end QubitAdditivity
