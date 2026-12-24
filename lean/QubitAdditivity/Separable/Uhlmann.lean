/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import QubitAdditivity.Separable.Achieve
public import QubitAdditivity.ConcaveRoofDuality

/-!
# Uhlmann's theorem in finite dimension

`squaredFidelity ρ ω`, the supremum of the squared overlaps of purifications, is `‖√ρ √ω‖₁²` for
positive semidefinite matrices on a finite index type.
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder ENNReal

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma posSemidef_one_sub_support (H : Matrix ι ι ℂ) : (1 - psdPower 0 H).PosSemidef := by
  have h1 : (1 - psdPower 0 H)ᴴ * (1 - psdPower 0 H) = 1 - psdPower 0 H := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, (psdPower_isHermitian 0 H).eq,
      Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, psdPower_zero_idem, sub_self,
      sub_zero]
  rw [← h1]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- `tr √(Aᴴ A) = ‖A‖₁`. -/
lemma trace_psdPower_half (A : Matrix ι ι ℂ) :
    (psdPower (1 / 2) (Aᴴ * A)).trace = ((schattenNorm 1 A : ℝ) : ℂ) := by
  have hH : (Aᴴ * A).IsHermitian := (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian
  have hU : star (hH.eigenvectorUnitary : Matrix ι ι ℂ) * (hH.eigenvectorUnitary : Matrix ι ι ℂ) =
      1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  rw [psdPower, dif_pos hH, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul,
    Matrix.trace_diagonal, schattenNorm, hermEigenvalues_eq_eigenvalues hH, ← Complex.ofReal_sum,
    div_one, Real.rpow_one]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : 0 < hH.eigenvalues j
  · rw [if_pos h, max_eq_right h.le]
  · rw [if_neg h, max_eq_left (not_lt.mp h), Real.zero_rpow (by norm_num)]

section Upper

variable {ρ ω C : Matrix ι ι ℂ} {ψ φ : ι × ℕ → ℂ}

/-- The cross Gram matrix of two purifications, between the inverse roots, is a contraction. -/
lemma contraction_of_gram (hρ : ρ.PosSemidef) (hω : ω.PosSemidef) (hψ : IsPurification ψ ρ)
    (hφ : IsPurification φ ω)
    (hC : ∀ p q, HasSum (fun n => φ (p, n) * star (ψ (q, n))) (Cᴴ p q)) (x : ι → ℂ) :
    (star ((psdPower (-1 / 2) ρ * C * psdPower (-1 / 2) ω) *ᵥ x) ⬝ᵥ
      ((psdPower (-1 / 2) ρ * C * psdPower (-1 / 2) ω) *ᵥ x)).re ≤ (star x ⬝ᵥ x).re := by
  set K := psdPower (-1 / 2) ρ * C * psdPower (-1 / 2) ω
  have h1 := posSemidef_schur hρ hφ hψ hC
  rw [Matrix.conjTranspose_conjTranspose] at h1
  have h2 := h1.conjTranspose_mul_mul_same (psdPower (-1 / 2) ω)
  have h3 : psdPower (-1 / 2) ρ * psdPower (-1 / 2) ρ = psdPower (-1) ρ := by
    rw [psdPower_mul_psdPower]; norm_num
  have h4 : psdPower (-1 / 2) ω * ω * psdPower (-1 / 2) ω = psdPower 0 ω := by
    conv_lhs => rw [show psdPower (-1 / 2) ω * ω = psdPower (-1 / 2) ω * psdPower 1 ω by
      rw [psdPower_one hω]]
    rw [psdPower_mul_psdPower, psdPower_mul_psdPower]; norm_num
  have h5 : Kᴴ * K = psdPower (-1 / 2) ω * (Cᴴ * psdPower (-1) ρ * C) * psdPower (-1 / 2) ω := by
    simp only [K, Matrix.conjTranspose_mul, (psdPower_isHermitian _ _).eq, ← h3, Matrix.mul_assoc]
  have h6 : (1 - Kᴴ * K).PosSemidef := by
    refine (congrArg Matrix.PosSemidef ?_).mp ((posSemidef_one_sub_support ω).add h2)
    rw [(psdPower_isHermitian _ _).eq, Matrix.mul_sub, Matrix.sub_mul, h4, h5]
    abel
  have h7 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp h6).2 x
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.star_mulVec] at h7
  have h8 := (Complex.le_def.mp h7).1
  rw [Complex.sub_re, Complex.zero_re] at h8
  linarith

lemma row_summable (hψ : IsPurification ψ ρ) (i : ι) : Summable fun n => ‖ψ (i, n)‖ ^ 2 := by
  have h1 := Complex.hasSum_re (hψ i i)
  simp only [mul_star_re, Complex.ofReal_re] at h1
  exact h1.summable

/-- The overlap of two purifications is at most `‖√ρ √ω‖₁`. -/
lemma norm_overlap_le (hρ : ρ.PosSemidef) (hω : ω.PosSemidef) (hψ : IsPurification ψ ρ)
    (hφ : IsPurification φ ω) : ‖∑' p, star (ψ p) * φ p‖ ≤
      schattenNorm 1 (psdPower (1 / 2) ρ * psdPower (1 / 2) ω) := by
  let D : Matrix ι ι ℂ := fun p q => ∑' n, φ (p, n) * star (ψ (q, n))
  have hD : ∀ p q, HasSum (fun n => φ (p, n) * star (ψ (q, n))) (D p q) := fun p q =>
    (summable_mul_star (row_summable hφ p) (row_summable hψ q)).hasSum
  have hD' : ∀ p q, HasSum (fun n => ψ (p, n) * star (φ (q, n))) (Dᴴ p q) := by
    intro p q
    refine (hD q p).star.congr_fun fun n => ?_
    rw [star_mul', star_star]
    ring
  have h1 : ∑' p, star (ψ p) * φ p = D.trace := by
    have hs : Summable fun p : ι × ℕ => star (ψ p) * φ p := by
      have h2 : HasSum (fun p : ι × ℕ => star (ψ p) * φ p) (∑ i, D i i) :=
        hasSum_fintype_prod fun i => (hD i i).congr_fun fun n => mul_comm _ _
      exact h2.summable
    have h2 : HasSum (fun p : ι × ℕ => star (ψ p) * φ p) (∑ i, D i i) :=
      hasSum_fintype_prod fun i => (hD i i).congr_fun fun n => mul_comm _ _
    exact h2.tsum_eq
  have h2 : D * psdPower 0 ρ = D := cross_mul_support hρ hψ hD
  have h3 : psdPower 0 ω * D = D := by
    have h4 := congrArg Matrix.conjTranspose (cross_mul_support hω hφ hD')
    rwa [Matrix.conjTranspose_mul, (psdPower_isHermitian _ _).eq,
      Matrix.conjTranspose_conjTranspose] at h4
  set K := psdPower (-1 / 2) ρ * Dᴴ * psdPower (-1 / 2) ω
  have h4 : (Kᴴ * (psdPower (1 / 2) ρ * psdPower (1 / 2) ω)).trace = D.trace := by
    have h5 : Kᴴ = psdPower (-1 / 2) ω * D * psdPower (-1 / 2) ρ := by
      simp only [K, Matrix.conjTranspose_mul, (psdPower_isHermitian _ _).eq,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    have h6 : psdPower (-1 / 2) ρ * psdPower (1 / 2) ρ = psdPower 0 ρ := by
      rw [psdPower_mul_psdPower]; norm_num
    have h7 : psdPower (1 / 2) ω * psdPower (-1 / 2) ω = psdPower 0 ω := by
      rw [psdPower_mul_psdPower]; norm_num
    calc (Kᴴ * (psdPower (1 / 2) ρ * psdPower (1 / 2) ω)).trace =
          (psdPower (-1 / 2) ω * (D * (psdPower (-1 / 2) ρ * psdPower (1 / 2) ρ)) *
            psdPower (1 / 2) ω).trace := by rw [h5]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [h6, h2, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h7, h3]
  rw [h1, ← h4]
  exact (svd_trace_norm_repr (psdPower (1 / 2) ρ * psdPower (1 / 2) ω)).2.2.2 K
    (contraction_of_gram hρ hω hψ hφ (by rwa [Matrix.conjTranspose_conjTranspose]))

end Upper

section Lower

variable {κ : Type} [Fintype κ]

/-- Finitely many columns, and zeros behind them. -/
noncomputable def finiteColumns (e : κ ⊕ ℕ ≃ ℕ) (c : ι → κ → ℂ) : ι × ℕ → ℂ :=
  fun p => Sum.elim (c p.1) (fun _ => 0) (e.symm p.2)

omit [Fintype ι] [DecidableEq ι] in
lemma isPurification_finiteColumns (e : κ ⊕ ℕ ≃ ℕ) {c : ι → κ → ℂ} {ρ : Matrix ι ι ℂ}
    (h : ∀ i j, ∑ l, c i l * star (c j l) = ρ i j) : IsPurification (finiteColumns e c) ρ := by
  intro i j
  refine (e.symm.hasSum_iff (f := fun z => Sum.elim (c i) (fun _ => 0) z *
    star (Sum.elim (c j) (fun _ => 0) z))).mpr ?_
  have h1 := hasSum_sum_type (F := fun z => Sum.elim (c i) (fun _ : ℕ => 0) z *
    star (Sum.elim (c j) (fun _ => 0) z)) (hasSum_fintype _) (b := 0) (by simpa using hasSum_zero)
  refine (congrArg (HasSum _) ?_).mp h1
  rw [add_zero, ← h i j]
  rfl

omit [DecidableEq ι] in
lemma overlap_finiteColumns (e : κ ⊕ ℕ ≃ ℕ) (c d : ι → κ → ℂ) :
    ∑' p, star (finiteColumns e c p) * finiteColumns e d p = ∑ i, ∑ l, star (c i l) * d i l := by
  refine (hasSum_fintype_prod fun i => ?_).tsum_eq
  refine (e.symm.hasSum_iff (f := fun z => star (Sum.elim (c i) (fun _ => 0) z) *
    Sum.elim (d i) (fun _ => 0) z)).mpr ?_
  have h1 := hasSum_sum_type (F := fun z => star (Sum.elim (c i) (fun _ : ℕ => 0) z) *
    Sum.elim (d i) (fun _ => 0) z) (hasSum_fintype _) (b := 0) (by simpa using hasSum_zero)
  rw [add_zero] at h1
  exact h1

/-- Two purifications with the overlap `‖√ρ √ω‖₁`. -/
lemma exists_overlap_eq {ρ ω : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hω : ω.PosSemidef) :
    ∃ ψ φ : ι × ℕ → ℂ, IsPurification ψ ρ ∧ IsPurification φ ω ∧ ∑' p, star (ψ p) * φ p =
      ((schattenNorm 1 (psdPower (1 / 2) ρ * psdPower (1 / 2) ω) : ℝ) : ℂ) := by
  set A := psdPower (1 / 2) ρ * psdPower (1 / 2) ω
  set P := psdPower (-1 / 2) (Aᴴ * A)
  have hHpsd : (Aᴴ * A).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  have hP : Pᴴ = P := (psdPower_isHermitian _ _).eq
  have hPH : P * (Aᴴ * A) = psdPower (1 / 2) (Aᴴ * A) := by
    conv_lhs => rw [show P * (Aᴴ * A) = P * psdPower 1 (Aᴴ * A) by rw [psdPower_one hHpsd]]
    rw [psdPower_mul_psdPower]; norm_num
  have hPHP : P * (Aᴴ * A) * P = psdPower 0 (Aᴴ * A) := by
    rw [hPH, psdPower_mul_psdPower]; norm_num
  let V := (A * P)ᴴ
  have hVV : V * Vᴴ = psdPower 0 (Aᴴ * A) := by
    simp only [V, Matrix.conjTranspose_conjTranspose]
    rw [Matrix.conjTranspose_mul, hP, ← hPHP]
    simp only [Matrix.mul_assoc]
  have hωh : (psdPower (1 / 2) ω)ᴴ = psdPower (1 / 2) ω := (psdPower_isHermitian _ _).eq
  have hrest : (ω - (psdPower (1 / 2) ω * V) * (psdPower (1 / 2) ω * V)ᴴ).PosSemidef := by
    have h1 := (posSemidef_one_sub_support (Aᴴ * A)).conjTranspose_mul_mul_same (psdPower (1 / 2) ω)
    refine (congrArg Matrix.PosSemidef ?_).mp h1
    rw [hωh, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, psdPower_half_mul_self hω, ← hVV,
      Matrix.conjTranspose_mul, hωh]
    simp only [Matrix.mul_assoc]
  obtain ⟨z, hz⟩ := exists_sum_pureProj hrest
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := (ι ⊕ ι) ⊕ ℕ) (β := ℕ)
  refine ⟨finiteColumns e fun i => Sum.elim (fun l => psdPower (1 / 2) ρ i l) fun _ => 0,
    finiteColumns e fun i => Sum.elim (fun l => (psdPower (1 / 2) ω * V) i l) fun l => z l i,
    isPurification_finiteColumns e fun i j => ?_, isPurification_finiteColumns e fun i j => ?_, ?_⟩
  · have h1 := congrFun (congrFun (psdPower_half_mul_self hρ) i) j
    rw [Matrix.mul_apply] at h1
    rw [Fintype.sum_sum_type, ← h1]
    simp only [Sum.elim_inl, Sum.elim_inr, star_zero, mul_zero, Finset.sum_const_zero, add_zero]
    exact Finset.sum_congr rfl fun l _ => by rw [(psdPower_isHermitian (1 / 2) ρ).apply]
  · have h1 := congrFun (congrFun hz i) j
    rw [Matrix.sum_apply, Matrix.sub_apply, Matrix.mul_apply] at h1
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    simp only [pureProj] at h1
    rw [h1]
    simp only [Matrix.conjTranspose_apply]
    ring
  · rw [overlap_finiteColumns, ← trace_psdPower_half A, ← hPH]
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, star_zero, zero_mul,
      Finset.sum_const_zero, add_zero]
    have h1 : ∑ i, ∑ l, star (psdPower (1 / 2) ρ i l) * (psdPower (1 / 2) ω * V) i l =
        (psdPower (1 / 2) ρ * (psdPower (1 / 2) ω * V)).trace := by
      rw [Finset.sum_comm]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply (M := psdPower (1 / 2) ρ)]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by
        rw [(psdPower_isHermitian (1 / 2) ρ).apply]
    rw [h1, ← Matrix.mul_assoc]
    change (A * (A * P)ᴴ).trace = _
    rw [Matrix.conjTranspose_mul, hP, Matrix.trace_mul_comm, Matrix.mul_assoc]

end Lower

/-- **Uhlmann's theorem:** on a finite index type `squaredFidelity` is the squared fidelity
`‖√ρ √ω‖₁²` of `Core`. -/
theorem squaredFidelity_eq_ofReal {ρ ω : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hω : ω.PosSemidef) :
    squaredFidelity ρ ω = ENNReal.ofReal (uhlmannSqFidelity ρ ω) := by
  refine le_antisymm (iSup₂_le fun ψ φ => iSup₂_le fun hψ hφ => ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (norm_nonneg _) (norm_overlap_le hρ hω hψ hφ) 2)) ?_
  obtain ⟨ψ, φ, hψ, hφ, h⟩ := exists_overlap_eq hρ hω
  refine le_trans (le_of_eq ?_) (le_iSup₂_of_le ψ φ (le_iSup₂_of_le hψ hφ le_rfl))
  rw [h, Complex.norm_real, Real.norm_eq_abs, sq_abs, uhlmannSqFidelity]

end QubitAdditivity
