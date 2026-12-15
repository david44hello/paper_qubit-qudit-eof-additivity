/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib
public import QubitAdditivity.Core
public import QubitAdditivity.TwoRowAnalysis
public import QubitAdditivity.Matching

/-!
# Strong Superadditivity of Entanglement of Formation and Exact Entanglement Cost (Section 4)

Proves:
- Shared density-matrix, partial-trace, marginal, reindexing, Kronecker-product spectral,
  pure-state Schmidt entropy, swap-symmetry, convexity, and subadditivity helpers;
- Proposition 4.1 (pure-state strong superadditivity for `dA ≤ 2`);
- Theorem 1.1(1) (mixed-state strong superadditivity for `dA ≤ 2`);
- Theorem 1.1(2) (strong additivity `E_F(ρ ⊗ σ) = E_F(ρ) + E_F(σ)` for `dA ≤ 2`);
- Theorem 1.1(3) (exact entanglement cost `E_C(ρ) = E_F(ρ)` and `E_C(ρ ⊗ σ) = E_F(ρ) + E_C(σ)`
  via `EntanglementCostRegularization`).
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder
open Filter Polynomial

/-- Regrouping equivalence `(A × A') × (B × B') ≃ (A × B) × (A' × B')`. -/
def regroupEquiv (α α' β β' : Type*) :
    (α × α') × (β × β') ≃ (α × β) × (α' × β') where
  toFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  invFun q := ((q.1.1, q.2.1), (q.1.2, q.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

section SharedQuantumStateHelpers

private lemma complex_ofReal_nonneg' {x : ℝ} (hx : 0 ≤ x) : (0 : ℂ) ≤ (x : ℂ) :=
  Complex.le_def.mpr ⟨by simpa using hx, by simp⟩

lemma pureProj_posSemidef {α : Type*} [Fintype α] (ψ : α → ℂ) : (pureProj ψ).PosSemidef := by
  let v : Matrix α (Fin 1) ℂ := fun i _ => ψ i
  have h : pureProj ψ = v * vᴴ := by
    ext i j
    change ψ i * star (ψ j) = ∑ _ : Fin 1, ψ i * star (ψ j)
    simp
  rw [h]
  exact Matrix.posSemidef_self_mul_conjTranspose v

lemma pureProj_trace {α : Type*} [Fintype α] (ψ : α → ℂ) :
    (pureProj ψ).trace = ((∑ i : α, ‖ψ i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, pureProj, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma pureProj_isDensityMatrix {α : Type*} [Fintype α] {ψ : α → ℂ} (hψ : isUnitVec ψ) :
    IsDensityMatrix (pureProj ψ) := by
  refine ⟨pureProj_posSemidef ψ, ?_⟩
  rw [pureProj_trace, hψ, Complex.ofReal_one]

lemma pureProj_smul {α : Type*} (c : ℂ) (ψ : α → ℂ) :
    pureProj (c • ψ) = ((‖c‖ ^ 2 : ℝ) : ℂ) • pureProj ψ := by
  ext i j
  simp only [pureProj, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply, star_mul']
  have hc : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  calc c * ψ i * (star c * star (ψ j))
      = (c * star c) * (ψ i * star (ψ j)) := by ring
    _ = ((‖c‖ ^ 2 : ℝ) : ℂ) * (ψ i * star (ψ j)) := by rw [hc]

lemma vnEntropy_nonneg {α : Type*} [Fintype α] [DecidableEq α]
    {ρ : Matrix α α ℂ} (hρ : ρ.PosSemidef) (htr : ρ.trace.re = 1) :
    0 ≤ vnEntropy ρ := by
  unfold vnEntropy
  rw [neg_nonneg]
  refine Finset.sum_nonpos fun i _ => ?_
  have hi0 := hermEigenvalues_nonneg hρ i
  have hi1 : hermEigenvalues ρ i ≤ 1 := by
    rw [← htr]; exact hermEigenvalues_le_trace_re hρ i
  unfold xLogx
  split_ifs with hle
  · exact le_rfl
  · exact mul_nonpos_of_nonneg_of_nonpos hi0 (Real.log_nonpos hi0 hi1)

lemma vnEntropy_nonneg_of_isDensityMatrix {α : Type*} [Fintype α] [DecidableEq α]
    {ρ : Matrix α α ℂ} (hρ : IsDensityMatrix ρ) :
    0 ≤ vnEntropy ρ :=
  vnEntropy_nonneg hρ.1 (by rw [hρ.2]; simp)

lemma exists_pureDecomp_of_isDensityMatrix {α : Type*} [Fintype α] [DecidableEq α]
    {ρ : Matrix α α ℂ} (hρ : IsDensityMatrix ρ) :
    ∃ (k : ℕ) (t : Fin k → ℝ) (ψ : Fin k → α → ℂ), IsPureDecomp ρ k t ψ := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let U : Matrix α α ℂ := (hρ.1.isHermitian.eigenvectorUnitary : Matrix α α ℂ)
  have hU : Uᴴ * U = 1 := eigUnitary_star_mul_self hρ.1.isHermitian
  let t : Fin (Fintype.card α) → ℝ := fun j => hρ.1.isHermitian.eigenvalues (e.symm j)
  let ψ : Fin (Fintype.card α) → α → ℂ := fun j m => U m (e.symm j)
  refine ⟨Fintype.card α, t, ψ, ?_, ?_, ?_, ?_⟩
  · intro j; exact hρ.1.eigenvalues_nonneg (e.symm j)
  · have hsum : ∑ j : Fin (Fintype.card α), t j = ∑ a : α, hρ.1.isHermitian.eigenvalues a :=
      e.symm.sum_comp hρ.1.isHermitian.eigenvalues
    rw [hsum, ← hermEigenvalues_eq_eigenvalues hρ.1.isHermitian,
        ← trace_re_eq_sum_hermEigenvalues hρ.1.isHermitian, hρ.2]
    simp
  · intro j
    unfold isUnitVec
    have hdiag : (Uᴴ * U) (e.symm j) (e.symm j) = 1 := by rw [hU]; simp
    rw [Matrix.mul_apply] at hdiag
    have hre := congrArg Complex.re hdiag
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.re_sum, Complex.ofReal_re, Complex.one_re] at hre
    exact hre
  · ext m r
    have hspec : ρ = U * Matrix.diagonal (fun i => (hρ.1.isHermitian.eigenvalues i : ℂ)) * Uᴴ :=
      spectral_eq hρ.1.isHermitian
    conv_rhs => rw [hspec]
    simp only [Matrix.sum_apply, Matrix.smul_apply, pureProj, smul_eq_mul, t, ψ,
      Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply]
    rw [e.symm.sum_comp (fun a => (hρ.1.isHermitian.eigenvalues a : ℂ) * (U m a * star (U r a)))]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · simp only [↓reduceIte]; ring
    · intro b _ hba; simp [Ne.symm hba]
    · intro ha; exact absurd (Finset.mem_univ a) ha

lemma reindex_isHermitian {α β : Type*} (e : α ≃ β) {A : Matrix α α ℂ} (hA : A.IsHermitian) :
    (Matrix.reindex e e A).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  have h := congrFun (congrFun hA.eq (e.symm i)) (e.symm j)
  simpa [Matrix.conjTranspose_apply] using h

lemma reindex_posSemidef {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) {A : Matrix α α ℂ} (hA : A.PosSemidef) :
    (Matrix.reindex e e A).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨reindex_isHermitian e hA.isHermitian, fun x => ?_⟩
  have hq : star x ⬝ᵥ (Matrix.reindex e e A *ᵥ x) = star (x ∘ e) ⬝ᵥ (A *ᵥ (x ∘ e)) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.reindex_apply, Matrix.submatrix_apply,
      Pi.star_apply, Function.comp_apply]
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun q _ => by simp
  rw [hq]
  exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 (x ∘ e)

lemma reindex_trace {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (A : Matrix α α ℂ) :
    (Matrix.reindex e e A).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact e.symm.sum_comp fun i => A i i

lemma reindex_isDensityMatrix {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) {ρ : Matrix α α ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (Matrix.reindex e e ρ) :=
  ⟨reindex_posSemidef e hρ.1, by rw [reindex_trace, hρ.2]⟩

private lemma permMatrix_mul_eq {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (A : Matrix α α ℂ) :
    let P : Matrix β α ℂ := fun b a => if e a = b then 1 else 0
    Matrix.reindex e e A = (P * A) * Pᴴ ∧ Pᴴ * P = 1 := by
  intro P
  constructor
  · ext i j
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply, P, apply_ite star, star_one, star_zero]
    rw [Finset.sum_eq_single (e.symm j)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, mul_one]
      rw [Finset.sum_eq_single (e.symm i)]
      · simp
      · intro k _ hk
        have : e k ≠ i := fun h => hk (e.symm_apply_eq.mpr h.symm).symm
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k _ hk
      have : e k ≠ j := fun h => hk (e.symm_apply_eq.mpr h.symm).symm
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · ext a1 a2
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp_rw [Matrix.conjTranspose_apply, P, apply_ite star, star_one, star_zero]
    rw [Finset.sum_eq_single (e a1)]
    · by_cases h : a1 = a2
      · subst h; simp
      · have : e a2 ≠ e a1 := fun heq => h (e.injective heq).symm
        simp [h, this]
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h

lemma sum_hermEigenvalues_reindex {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) {A : Matrix α α ℂ} (hA : A.IsHermitian)
    (f : ℝ → ℝ) (hf0 : f 0 = 0) :
    ∑ i : β, f (hermEigenvalues (Matrix.reindex e e A) i) = ∑ j : α, f (hermEigenvalues A j) := by
  let P : Matrix β α ℂ := fun b a => if e a = b then 1 else 0
  obtain ⟨hPA, hPP⟩ := permMatrix_mul_eq e A
  have h1 : Pᴴ * (P * A) = A := by rw [← Matrix.mul_assoc, hPP, Matrix.one_mul]
  have hPA_herm : (P * A * Pᴴ).IsHermitian := hPA ▸ reindex_isHermitian e hA
  have h1_herm : (Pᴴ * (P * A)).IsHermitian := h1.symm ▸ hA
  have hcomm := sum_hermEigenvalues_mul_comm (A := P * A) (B := Pᴴ) hPA_herm h1_herm f hf0
  rw [← hPA, h1] at hcomm
  exact hcomm

lemma vnEntropy_reindex {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) {A : Matrix α α ℂ} (hA : A.IsHermitian) :
    vnEntropy (Matrix.reindex e e A) = vnEntropy A := by
  unfold vnEntropy
  congr 1
  exact sum_hermEigenvalues_reindex e hA xLogx (by simp [xLogx])

lemma reindex_conjTranspose_mul {α β α' β' : Type*} [Fintype α] [Fintype α']
    (e1 : α ≃ α') (e2 : β ≃ β') (X : Matrix α β ℂ) :
    (Matrix.reindex e1 e2 X)ᴴ * Matrix.reindex e1 e2 X = Matrix.reindex e2 e2 (Xᴴ * X) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  exact e1.symm.sum_comp (fun a => star (X a (e2.symm i)) * X a (e2.symm j))

lemma schattenNorm_reindex {α β α' β' : Type*} [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
    [DecidableEq β] [DecidableEq β']
    (e1 : α ≃ α') (e2 : β ≃ β') (X : Matrix α β ℂ) {r : ℝ} (hr : 0 < r) :
    schattenNorm r (Matrix.reindex e1 e2 X) = schattenNorm r X := by
  unfold schattenNorm
  rw [reindex_conjTranspose_mul]
  have hXX : (Xᴴ * X).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self X
  congr 1
  exact sum_hermEigenvalues_reindex e2 hXX.isHermitian
    (fun x => (max 0 x) ^ (r / 2)) (by simp [Real.zero_rpow (by linarith : r / 2 ≠ 0)])

lemma schattenInftyNorm_reindex {α β α' β' : Type*} [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
    [DecidableEq β] [DecidableEq β']
    (e1 : α ≃ α') (e2 : β ≃ β') (X : Matrix α β ℂ) :
    schattenInftyNorm (Matrix.reindex e1 e2 X) = schattenInftyNorm X := by
  unfold schattenInftyNorm
  rw [reindex_conjTranspose_mul]
  let P : Matrix β' β ℂ := fun b' b => if e2 b = b' then 1 else 0
  obtain ⟨hPA, hPP⟩ := permMatrix_mul_eq e2 (Xᴴ * X)
  have hXX : (Xᴴ * X).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self X
  have h1 : Pᴴ * (P * (Xᴴ * X)) = Xᴴ * X := by rw [← Matrix.mul_assoc, hPP, Matrix.one_mul]
  have hPA_psd : (P * (Xᴴ * X) * Pᴴ).PosSemidef := hPA ▸ reindex_posSemidef e2 hXX
  have h1_psd : (Pᴴ * (P * (Xᴴ * X))).PosSemidef := h1.symm ▸ hXX
  congr 1
  have hcomm := fold_max_hermEigenvalues_mul_comm (A := P * (Xᴴ * X)) (B := Pᴴ) hPA_psd h1_psd
  rw [← hPA, h1] at hcomm
  exact hcomm

lemma ptraceR_posSemidef {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {ρ : Matrix (α × β) (α × β) ℂ} (hρ : ρ.PosSemidef) :
    (ptraceR ρ).PosSemidef := by
  have hH : (ptraceR ρ).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, ptraceR, star_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h := congrFun (congrFun hρ.isHermitian.eq (i, k)) (j, k)
    simpa [Matrix.conjTranspose_apply] using h
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hH, fun x => ?_⟩
  have hexp : star x ⬝ᵥ (ptraceR ρ *ᵥ x) =
      ∑ k : β,
        star (fun p : α × β => if p.2 = k then x p.1 else 0) ⬝ᵥ
          (ρ *ᵥ fun p : α × β => if p.2 = k then x p.1 else 0) := by
    have hinner : ∀ k : β,
        star (fun p : α × β => if p.2 = k then x p.1 else 0) ⬝ᵥ
          (ρ *ᵥ fun p : α × β => if p.2 = k then x p.1 else 0) =
        ∑ i : α, ∑ j : α, star (x i) * (ρ (i, k) (j, k) * x j) := by
      intro k
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single k]
      · simp only [↓reduceIte]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_eq_single k]
        · simp
        · intro b _ hb; simp [hb]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      · intro b _ hb; simp [hb]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [Finset.sum_congr rfl fun k _ => hinner k]
    simp only [dotProduct, Matrix.mulVec, ptraceR, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
    calc ∑ i : α, ∑ j : α, ∑ k : β, star (x i) * (ρ (i, k) (j, k) * x j)
        = ∑ i : α, ∑ k : β, ∑ j : α, star (x i) * (ρ (i, k) (j, k) * x j) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k : β, ∑ i : α, ∑ j : α, star (x i) * (ρ (i, k) (j, k) * x j) := Finset.sum_comm
  rw [hexp]
  exact Finset.sum_nonneg fun k _ => (Matrix.posSemidef_iff_dotProduct_mulVec.mp hρ).2 _

lemma ptraceL_posSemidef {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    {ρ : Matrix (α × β) (α × β) ℂ} (hρ : ρ.PosSemidef) :
    (ptraceL ρ).PosSemidef := by
  have heq : ptraceL ρ = ptraceR (Matrix.reindex (Equiv.prodComm α β) (Equiv.prodComm α β) ρ) := by
    ext i j; simp [ptraceL, ptraceR]
  rw [heq]
  exact ptraceR_posSemidef (reindex_posSemidef (Equiv.prodComm α β) hρ)

lemma ptraceR_trace {α β : Type*} [Fintype α] [Fintype β] (ρ : Matrix (α × β) (α × β) ℂ) :
    (ptraceR ρ).trace = ρ.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, ptraceR]
  exact (Fintype.sum_prod_type (fun p : α × β => ρ p p)).symm

lemma ptraceL_trace {α β : Type*} [Fintype α] [Fintype β] (ρ : Matrix (α × β) (α × β) ℂ) :
    (ptraceL ρ).trace = ρ.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, ptraceL]
  rw [Finset.sum_comm]
  exact (Fintype.sum_prod_type (fun p : α × β => ρ p p)).symm

lemma ptraceR_isDensityMatrix {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (ptraceR ρ) :=
  ⟨ptraceR_posSemidef hρ.1, by rw [ptraceR_trace, hρ.2]⟩

lemma ptraceL_isDensityMatrix {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (ptraceL ρ) :=
  ⟨ptraceL_posSemidef hρ.1, by rw [ptraceL_trace, hρ.2]⟩

lemma ptraceR_sum_smul {α β ι : Type*} [Fintype β] (s : Finset ι) (c : ι → ℂ)
    (A : ι → Matrix (α × β) (α × β) ℂ) :
    ptraceR (∑ k ∈ s, c k • A k) = ∑ k ∈ s, c k • ptraceR (A k) := by
  ext i j
  simp only [ptraceR, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_comm

lemma ptraceL_sum_smul {α β ι : Type*} [Fintype α] (s : Finset ι) (c : ι → ℂ)
    (A : ι → Matrix (α × β) (α × β) ℂ) :
    ptraceL (∑ k ∈ s, c k • A k) = ∑ k ∈ s, c k • ptraceL (A k) := by
  ext i j
  simp only [ptraceL, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_comm

lemma marginalAB_eq_ptraceR_reindex {α α' β β' : Type*} [Fintype α'] [Fintype β']
    (ρ : Matrix ((α × α') × (β × β')) ((α × α') × (β × β')) ℂ) :
    marginalAB ρ = ptraceR (Matrix.reindex (regroupEquiv α α' β β') (regroupEquiv α α' β β') ρ) := by
  ext p q
  simp only [marginalAB, ptraceR, Matrix.reindex_apply, Matrix.submatrix_apply, regroupEquiv,
    Equiv.coe_fn_symm_mk]
  exact (Fintype.sum_prod_type (fun x : α' × β' => ρ ((p.1, x.1), (p.2, x.2)) ((q.1, x.1), (q.2, x.2)))).symm

lemma marginalA'B'_eq_ptraceL_reindex {α α' β β' : Type*}
    [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
    (ρ : Matrix ((α × α') × (β × β')) ((α × α') × (β × β')) ℂ) :
    marginalA'B' ρ =
      ptraceL (Matrix.reindex (regroupEquiv α α' β β') (regroupEquiv α α' β β') ρ) := by
  ext p q
  simp only [marginalA'B', ptraceL, Matrix.reindex_apply, Matrix.submatrix_apply, regroupEquiv,
    Equiv.coe_fn_symm_mk]
  exact (Fintype.sum_prod_type (fun x : α × β => ρ ((x.1, p.1), (x.2, p.2)) ((x.1, q.1), (x.2, q.2)))).symm

lemma marginalAB_posSemidef {α α' β β' : Type*}
    [Fintype α] [Fintype α'] [Fintype β] [Fintype β'] [DecidableEq α'] [DecidableEq β']
    {ρ : Matrix ((α × α') × (β × β')) ((α × α') × (β × β')) ℂ} (hρ : ρ.PosSemidef) :
    (marginalAB ρ).PosSemidef := by
  rw [marginalAB_eq_ptraceR_reindex]
  exact ptraceR_posSemidef (reindex_posSemidef _ hρ)

lemma marginalA'B'_posSemidef {α α' β β' : Type*}
    [Fintype α] [Fintype α'] [Fintype β] [Fintype β'] [DecidableEq α] [DecidableEq β]
    {ρ : Matrix ((α × α') × (β × β')) ((α × α') × (β × β')) ℂ} (hρ : ρ.PosSemidef) :
    (marginalA'B' ρ).PosSemidef := by
  rw [marginalA'B'_eq_ptraceL_reindex]
  exact ptraceL_posSemidef (reindex_posSemidef _ hρ)

lemma marginalAB_trace {α α' β β' : Type*} [Fintype α] [Fintype α'] [Fintype β] [Fintype β']
    (ρ : Matrix ((α × α') × (β × β')) ((α × α') × (β × β')) ℂ) :
    (marginalAB ρ).trace = ρ.trace := by
  rw [marginalAB_eq_ptraceR_reindex, ptraceR_trace, reindex_trace]

lemma marginalA'B'_trace {α α' β β' : Type*} [Fintype α] [Fintype α'] [Fintype β] [Fintype β']
    (ρ : Matrix ((α × α') × (β × β')) ((α × α') × (β × β')) ℂ) :
    (marginalA'B' ρ).trace = ρ.trace := by
  rw [marginalA'B'_eq_ptraceL_reindex, ptraceL_trace, reindex_trace]

lemma marginalAB_isDensityMatrix {α α' β β' : Type*}
    [Fintype α] [Fintype α'] [Fintype β] [Fintype β'] [DecidableEq α'] [DecidableEq β']
    {ρ : Matrix ((α × α') × (β × β')) ((α × α') × (β × β')) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (marginalAB ρ) :=
  ⟨marginalAB_posSemidef hρ.1, by rw [marginalAB_trace, hρ.2]⟩

lemma marginalA'B'_isDensityMatrix {α α' β β' : Type*}
    [Fintype α] [Fintype α'] [Fintype β] [Fintype β'] [DecidableEq α] [DecidableEq β]
    {ρ : Matrix ((α × α') × (β × β')) ((α × α') × (β × β')) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (marginalA'B' ρ) :=
  ⟨marginalA'B'_posSemidef hρ.1, by rw [marginalA'B'_trace, hρ.2]⟩

lemma marginalAB_sum_smul {α α' β β' ι : Type*} [Fintype α'] [Fintype β']
    (s : Finset ι) (c : ι → ℂ)
    (A : ι → Matrix ((α × α') × (β × β')) ((α × α') × (β × β')) ℂ) :
    marginalAB (∑ k ∈ s, c k • A k) = ∑ k ∈ s, c k • marginalAB (A k) := by
  ext p q
  simp only [marginalAB, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ => Finset.sum_comm

lemma marginalA'B'_sum_smul {α α' β β' ι : Type*}
    [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
    (s : Finset ι) (c : ι → ℂ)
    (A : ι → Matrix ((α × α') × (β × β')) ((α × α') × (β × β')) ℂ) :
    marginalA'B' (∑ k ∈ s, c k • A k) = ∑ k ∈ s, c k • marginalA'B' (A k) := by
  ext p q
  simp only [marginalA'B', Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_comm

lemma kronecker_spectral_factor {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {A : Matrix α α ℂ} {B : Matrix β β ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    let W : Matrix (α × β) (α × β) ℂ :=
      Matrix.kronecker (hA.eigenvectorUnitary : Matrix α α ℂ)
                       (hB.eigenvectorUnitary : Matrix β β ℂ)
    Wᴴ * W = 1 ∧
    Matrix.kronecker A B =
      W * Matrix.diagonal (fun p : α × β =>
        ((hA.eigenvalues p.1 * hB.eigenvalues p.2 : ℝ) : ℂ)) * Wᴴ := by
  let U : Matrix α α ℂ := (hA.eigenvectorUnitary : Matrix α α ℂ)
  let V : Matrix β β ℂ := (hB.eigenvectorUnitary : Matrix β β ℂ)
  let W : Matrix (α × β) (α × β) ℂ := Matrix.kronecker U V
  have hU : Uᴴ * U = 1 := eigUnitary_star_mul_self hA
  have hV : Vᴴ * V = 1 := eigUnitary_star_mul_self hB
  have hW_ct : Wᴴ = Matrix.kronecker Uᴴ Vᴴ := by
    ext p q
    simp [W, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul']
  have hW_unit : Wᴴ * W = 1 := by
    rw [hW_ct]
    change Matrix.kroneckerMap (· * ·) Uᴴ Vᴴ * Matrix.kroneckerMap (· * ·) U V = 1
    rw [← Matrix.mul_kronecker_mul, hU, hV, Matrix.one_kronecker_one]
  refine ⟨hW_unit, ?_⟩
  have hspecA : A = U * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ := spectral_eq hA
  have hspecB : B = V * Matrix.diagonal (fun j => (hB.eigenvalues j : ℂ)) * Vᴴ := spectral_eq hB
  have hdiag : Matrix.kroneckerMap (· * ·) (Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)))
      (Matrix.diagonal (fun j => (hB.eigenvalues j : ℂ))) =
      Matrix.diagonal (fun p : α × β => ((hA.eigenvalues p.1 * hB.eigenvalues p.2 : ℝ) : ℂ)) := by
    ext p q
    by_cases hpq : p = q
    · subst hpq; simp [Matrix.kroneckerMap_apply]
    · have hne : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
        by_contra h
        push Not at h
        exact hpq (Prod.ext h.1 h.2)
      rcases hne with h1 | h2
      · simp [Matrix.kroneckerMap_apply, hpq, h1]
      · simp [Matrix.kroneckerMap_apply, hpq, h2]
  change Matrix.kroneckerMap (· * ·) A B = _
  conv_lhs => rw [hspecA, hspecB]
  rw [Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul, hdiag]
  change W * _ * Matrix.kronecker Uᴴ Vᴴ = _
  rw [← hW_ct]

lemma kronecker_posSemidef {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {A : Matrix α α ℂ} {B : Matrix β β ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (Matrix.kronecker A B).PosSemidef := by
  obtain ⟨_, hfac⟩ := kronecker_spectral_factor hA.isHermitian hB.isHermitian
  rw [hfac]
  refine posSemidef_conj_matrix (Matrix.PosSemidef.diagonal fun p => ?_) _
  exact complex_ofReal_nonneg' (mul_nonneg (hA.eigenvalues_nonneg p.1) (hB.eigenvalues_nonneg p.2))

lemma kronecker_roots_charpoly {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {A : Matrix α α ℂ} {B : Matrix β β ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ((Matrix.kronecker A B).charpoly).roots =
      Multiset.map (fun p : α × β =>
        ((hermEigenvalues A p.1 * hermEigenvalues B p.2 : ℝ) : ℂ)) Finset.univ.val := by
  obtain ⟨hW, hfac⟩ := kronecker_spectral_factor hA hB
  rw [hfac, charpoly_conj_unitary hW, Matrix.charpoly_diagonal, Polynomial.roots_prod]
  · simp only [Polynomial.roots_X_sub_C, hermEigenvalues_eq_eigenvalues hA,
      hermEigenvalues_eq_eigenvalues hB]
    exact Multiset.bind_singleton Finset.univ.val _
  · exact Finset.prod_ne_zero_iff.mpr fun p _ => Polynomial.X_sub_C_ne_zero _

lemma sum_hermEigenvalues_kronecker {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {A : Matrix α α ℂ} {B : Matrix β β ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (f : ℝ → ℝ) :
    ∑ p : α × β, f (hermEigenvalues (Matrix.kronecker A B) p) =
      ∑ i : α, ∑ j : β, f (hermEigenvalues A i * hermEigenvalues B j) := by
  have hAB : (Matrix.kronecker A B).PosSemidef := kronecker_posSemidef hA hB
  have hroots := kronecker_roots_charpoly hA.isHermitian hB.isHermitian
  rw [hAB.isHermitian.roots_charpoly_eq_eigenvalues] at hroots
  let g : ℂ → ℝ := fun z => f z.re
  have hsum := congrArg (fun s : Multiset ℂ => (s.map g).sum) hroots
  simp only [Multiset.map_map] at hsum
  have hL : (g ∘ RCLike.ofReal ∘ hAB.isHermitian.eigenvalues) =
      fun p : α × β => f (hermEigenvalues (Matrix.kronecker A B) p) := by
    ext p
    change f (hAB.isHermitian.eigenvalues p) = f (hermEigenvalues (Matrix.kronecker A B) p)
    rw [hermEigenvalues_eq_eigenvalues hAB.isHermitian]
  have hR : (g ∘ fun p : α × β => ((hermEigenvalues A p.1 * hermEigenvalues B p.2 : ℝ) : ℂ)) =
      fun p : α × β => f (hermEigenvalues A p.1 * hermEigenvalues B p.2) := by
    ext p; simp [g]
  rw [hL, hR] at hsum
  change ∑ p : α × β, f (hermEigenvalues (Matrix.kronecker A B) p) =
      ∑ p : α × β, f (hermEigenvalues A p.1 * hermEigenvalues B p.2) at hsum
  rw [hsum, Fintype.sum_prod_type]

lemma vnEntropy_kronecker {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {ρ : Matrix α α ℂ} {σ : Matrix β β ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    vnEntropy (Matrix.kronecker ρ σ) = vnEntropy ρ + vnEntropy σ := by
  unfold vnEntropy
  rw [sum_hermEigenvalues_kronecker hρ.1 hσ.1 xLogx]
  have htrρ : ∑ i : α, hermEigenvalues ρ i = 1 := by
    rw [← trace_re_eq_sum_hermEigenvalues hρ.1.isHermitian, hρ.2]; simp
  have htrσ : ∑ j : β, hermEigenvalues σ j = 1 := by
    rw [← trace_re_eq_sum_hermEigenvalues hσ.1.isHermitian, hσ.2]; simp
  have hterm : ∀ i j,
      xLogx (hermEigenvalues ρ i * hermEigenvalues σ j) =
        xLogx (hermEigenvalues ρ i) * hermEigenvalues σ j +
          hermEigenvalues ρ i * xLogx (hermEigenvalues σ j) := by
    intro i j
    set a := hermEigenvalues ρ i
    set b := hermEigenvalues σ j
    have ha : 0 ≤ a := hermEigenvalues_nonneg hρ.1 i
    have hb : 0 ≤ b := hermEigenvalues_nonneg hσ.1 j
    by_cases ha0 : a = 0
    · simp [ha0, xLogx]
    · by_cases hb0 : b = 0
      · simp [hb0, xLogx]
      · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have hbp : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
        have habp : 0 < a * b := mul_pos hap hbp
        simp only [xLogx, not_le.mpr hap, not_le.mpr hbp, not_le.mpr habp, ↓reduceIte,
          Real.log_mul (ne_of_gt hap) (ne_of_gt hbp)]
        ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, htrσ, htrρ]
  simp only [mul_one, one_mul]
  ring

lemma schattenNorm_kronecker_psd {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {A : Matrix α α ℂ} {B : Matrix β β ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) {r : ℝ} (hr : 1 ≤ r) :
    schattenNorm r (Matrix.kronecker A B) = schattenNorm r A * schattenNorm r B := by
  have hAB : (Matrix.kronecker A B).PosSemidef := kronecker_posSemidef hA hB
  rw [schattenNorm_eq_of_posSemidef hAB hr, schattenNorm_eq_of_posSemidef hA hr,
      schattenNorm_eq_of_posSemidef hB hr]
  rw [sum_hermEigenvalues_kronecker hA hB (fun x => x ^ r)]
  have hmul : ∑ i : α, ∑ j : β, (hermEigenvalues A i * hermEigenvalues B j) ^ r =
      (∑ i : α, (hermEigenvalues A i) ^ r) * (∑ j : β, (hermEigenvalues B j) ^ r) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ =>
      Real.mul_rpow (hermEigenvalues_nonneg hA i) (hermEigenvalues_nonneg hB j)
  rw [hmul, Real.mul_rpow
    (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hermEigenvalues_nonneg hA i) r)
    (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hermEigenvalues_nonneg hB j) r)]

lemma schattenInftyNorm_kronecker_psd {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {A : Matrix α α ℂ} {B : Matrix β β ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    schattenInftyNorm (Matrix.kronecker A B) = schattenInftyNorm A * schattenInftyNorm B := by
  have hAB : (Matrix.kronecker A B).PosSemidef := kronecker_posSemidef hA hB
  rw [schattenInftyNorm_eq_of_posSemidef hAB, schattenInftyNorm_eq_of_posSemidef hA,
      schattenInftyNorm_eq_of_posSemidef hB]
  have hroots := kronecker_roots_charpoly hA.isHermitian hB.isHermitian
  rw [hAB.isHermitian.roots_charpoly_eq_eigenvalues] at hroots
  have hmem_iff : ∀ x : ℝ,
      (∃ p : α × β, hermEigenvalues (Matrix.kronecker A B) p = x) ↔
      (∃ i : α, ∃ j : β, hermEigenvalues A i * hermEigenvalues B j = x) := by
    intro x
    have hmem := congrArg (fun s : Multiset ℂ => (x : ℂ) ∈ s) hroots
    simp only [Multiset.mem_map, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal,
      Complex.ofReal_inj, Finset.mem_val, Finset.mem_univ, true_and] at hmem
    rw [hermEigenvalues_eq_eigenvalues hAB.isHermitian]
    exact hmem.to_iff.trans Prod.exists
  set MA := Finset.univ.fold max 0 (fun i : α => hermEigenvalues A i)
  set MB := Finset.univ.fold max 0 (fun j : β => hermEigenvalues B j)
  set MAB := Finset.univ.fold max 0 (fun p : α × β => hermEigenvalues (Matrix.kronecker A B) p)
  have hMA_nn : 0 ≤ MA := init_le_fold_max _ _ _
  have hMB_nn : 0 ≤ MB := init_le_fold_max _ _ _
  have hMAB_nn : 0 ≤ MAB := init_le_fold_max _ _ _
  apply le_antisymm
  · rw [Finset.fold_max_le]
    refine ⟨mul_nonneg hMA_nn hMB_nn, fun p _ => ?_⟩
    obtain ⟨i, j, hij⟩ := (hmem_iff _).mp ⟨p, rfl⟩
    rw [← hij]
    exact mul_le_mul
      (le_fold_max_of_mem (b := (0 : ℝ)) (f := fun i => hermEigenvalues A i) (Finset.mem_univ i))
      (le_fold_max_of_mem (b := (0 : ℝ)) (f := fun j => hermEigenvalues B j) (Finset.mem_univ j))
      (hermEigenvalues_nonneg hB j) hMA_nn
  · by_cases hMA0 : MA = 0
    · simp [hMA0, hMAB_nn]
    · by_cases hMB0 : MB = 0
      · simp [hMB0, hMAB_nn]
      · have hA_ex : ∃ i : α, hermEigenvalues A i = MA := by
          by_contra hno
          push Not at hno
          have hlt : ∀ i : α, hermEigenvalues A i < MA := fun i =>
            lt_of_le_of_ne
              (le_fold_max_of_mem (b := (0 : ℝ)) (f := fun i => hermEigenvalues A i) (Finset.mem_univ i))
              (hno i)
          have hle_zero : ∀ s : Finset α, s.fold max 0 (fun i => hermEigenvalues A i) < MA := by
            intro s
            induction s using Finset.induction_on with
            | empty => simpa using lt_of_le_of_ne hMA_nn (Ne.symm hMA0)
            | @insert a t ha ih => rw [Finset.fold_insert ha]; exact max_lt (hlt a) ih
          exact lt_irrefl MA (hle_zero Finset.univ)
        have hB_ex : ∃ j : β, hermEigenvalues B j = MB := by
          by_contra hno
          push Not at hno
          have hlt : ∀ j : β, hermEigenvalues B j < MB := fun j =>
            lt_of_le_of_ne
              (le_fold_max_of_mem (b := (0 : ℝ)) (f := fun j => hermEigenvalues B j) (Finset.mem_univ j))
              (hno j)
          have hle_zero : ∀ s : Finset β, s.fold max 0 (fun j => hermEigenvalues B j) < MB := by
            intro s
            induction s using Finset.induction_on with
            | empty => simpa using lt_of_le_of_ne hMB_nn (Ne.symm hMB0)
            | @insert a t ha ih => rw [Finset.fold_insert ha]; exact max_lt (hlt a) ih
          exact lt_irrefl MB (hle_zero Finset.univ)
        obtain ⟨i, hi⟩ := hA_ex
        obtain ⟨j, hj⟩ := hB_ex
        obtain ⟨p, hp⟩ := (hmem_iff (MA * MB)).mpr ⟨i, j, by rw [hi, hj]⟩
        rw [← hp]
        exact le_fold_max_of_mem (b := (0 : ℝ))
          (f := fun p => hermEigenvalues (Matrix.kronecker A B) p) (Finset.mem_univ p)

lemma bipartiteTensor_eq_reindex_kronecker {α β α' β' : Type*}
    (ρ : Matrix (α × β) (α × β) ℂ) (σ : Matrix (α' × β') (α' × β') ℂ) :
    bipartiteTensor ρ σ =
      Matrix.reindex (regroupEquiv α α' β β').symm (regroupEquiv α α' β β').symm
        (Matrix.kronecker ρ σ) := by
  ext p q
  simp [bipartiteTensor, regroupEquiv, Matrix.kroneckerMap_apply]

lemma bipartiteTensor_posSemidef {α β α' β' : Type*}
    [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
    [DecidableEq α] [DecidableEq β] [DecidableEq α'] [DecidableEq β']
    {ρ : Matrix (α × β) (α × β) ℂ} {σ : Matrix (α' × β') (α' × β') ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    (bipartiteTensor ρ σ).PosSemidef := by
  rw [bipartiteTensor_eq_reindex_kronecker]
  exact reindex_posSemidef _ (kronecker_posSemidef hρ hσ)

lemma bipartiteTensor_trace {α β α' β' : Type*}
    [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
    (ρ : Matrix (α × β) (α × β) ℂ) (σ : Matrix (α' × β') (α' × β') ℂ) :
    (bipartiteTensor ρ σ).trace = ρ.trace * σ.trace := by
  rw [bipartiteTensor_eq_reindex_kronecker, reindex_trace]
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b' _ => rfl

lemma bipartiteTensor_isDensityMatrix {α β α' β' : Type*}
    [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
    [DecidableEq α] [DecidableEq β] [DecidableEq α'] [DecidableEq β']
    {ρ : Matrix (α × β) (α × β) ℂ} {σ : Matrix (α' × β') (α' × β') ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    IsDensityMatrix (bipartiteTensor ρ σ) :=
  ⟨bipartiteTensor_posSemidef hρ.1 hσ.1, by rw [bipartiteTensor_trace, hρ.2, hσ.2, mul_one]⟩

lemma marginalAB_bipartiteTensor {α β α' β' : Type*} [Fintype α'] [Fintype β']
    (ρ : Matrix (α × β) (α × β) ℂ) {σ : Matrix (α' × β') (α' × β') ℂ} (hσtr : σ.trace = 1) :
    marginalAB (bipartiteTensor ρ σ) = ρ := by
  ext p q
  simp only [marginalAB, bipartiteTensor]
  have hsum : ∑ a' : α', ∑ b' : β', ρ (p.1, p.2) (q.1, q.2) * σ (a', b') (a', b') =
      ρ (p.1, p.2) (q.1, q.2) * σ.trace := by
    simp only [← Finset.mul_sum, Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type]
  rw [hsum, hσtr, mul_one]

lemma marginalA'B'_bipartiteTensor {α β α' β' : Type*}
    [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
    {ρ : Matrix (α × β) (α × β) ℂ} (hρtr : ρ.trace = 1) (σ : Matrix (α' × β') (α' × β') ℂ) :
    marginalA'B' (bipartiteTensor ρ σ) = σ := by
  ext p q
  simp only [marginalA'B', bipartiteTensor]
  have hsum : ∑ a : α, ∑ b : β, ρ (a, b) (a, b) * σ (p.1, p.2) (q.1, q.2) =
      ρ.trace * σ (p.1, p.2) (q.1, q.2) := by
    simp only [← Finset.sum_mul, Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type]
  rw [hsum, hρtr, one_mul]

lemma bipartiteTensorFin_eq_reindex {dA dB dA' dB' : ℕ}
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
    (σ : Matrix (Fin dA' × Fin dB') (Fin dA' × Fin dB') ℂ) :
    bipartiteTensorFin ρ σ =
      Matrix.reindex (finProdFinEquiv.prodCongr finProdFinEquiv)
        (finProdFinEquiv.prodCongr finProdFinEquiv) (bipartiteTensor ρ σ) := by
  ext p q
  simp [bipartiteTensorFin, bipartiteTensor]

lemma bipartiteTensorFin_isDensityMatrix {dA dB dA' dB' : ℕ}
    {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    {σ : Matrix (Fin dA' × Fin dB') (Fin dA' × Fin dB') ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    IsDensityMatrix (bipartiteTensorFin ρ σ) := by
  rw [bipartiteTensorFin_eq_reindex]
  exact reindex_isDensityMatrix _ (bipartiteTensor_isDensityMatrix hρ hσ)

lemma bipartiteTensorPow_isDensityMatrix {dA dB : ℕ}
    {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ} (hρ : IsDensityMatrix ρ) :
    ∀ n : ℕ, IsDensityMatrix (bipartiteTensorPow ρ n)
  | 0 => by
    refine ⟨?_, ?_⟩
    · have h1 : (bipartiteTensorPow ρ 0) = pureProj (fun _ : Fin 1 × Fin 1 => (1 : ℂ)) := by
        ext p q; simp [bipartiteTensorPow, pureProj]
      rw [h1]
      exact pureProj_posSemidef _
    · change ∑ p : Fin 1 × Fin 1, (1 : ℂ) = 1
      simp
  | n + 1 => bipartiteTensorFin_isDensityMatrix (bipartiteTensorPow_isDensityMatrix hρ n) hρ

lemma vnEntropy_ptraceR_eq_ptraceL {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (ψ : α × β → ℂ) :
    vnEntropy (ptraceR (pureProj ψ)) = vnEntropy (ptraceL (pureProj ψ)) := by
  let M : Matrix α β ℂ := fun a b => ψ (a, b)
  have hR : ptraceR (pureProj ψ) = M * Mᴴ := by
    ext a1 a2; rfl
  have hL : ptraceL (pureProj ψ) = (Mᴴ * M).transpose := by
    ext b1 b2
    change ∑ a : α, ψ (a, b1) * star (ψ (a, b2)) = ∑ a : α, star (M a b2) * M a b1
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hR_psd : (M * Mᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose M
  have hL_psd : (ptraceL (pureProj ψ)).PosSemidef := ptraceL_posSemidef (pureProj_posSemidef ψ)
  have hchar_RL : (X : ℂ[X]) ^ Fintype.card β * (M * Mᴴ).charpoly =
      (X : ℂ[X]) ^ Fintype.card α * (ptraceL (pureProj ψ)).charpoly := by
    rw [hL, Matrix.charpoly_transpose]
    exact Matrix.charpoly_mul_comm' M Mᴴ
  unfold vnEntropy
  congr 1
  rw [hR]
  exact sum_hermEigenvalues_eq_of_charpoly_mul_X hR_psd.isHermitian hL_psd.isHermitian
    hchar_RL xLogx (by simp [xLogx])

lemma entanglementOfFormation_bddBelow {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (ρ : Matrix (α × β) (α × β) ℂ) :
    BddBelow { v : ℝ | ∃ (k : ℕ) (t : Fin k → ℝ) (ψ : Fin k → α × β → ℂ),
      IsPureDecomp ρ k t ψ ∧ v = ∑ j, t j * vnEntropy (ptraceR (pureProj (ψ j))) } := by
  refine ⟨0, ?_⟩
  rintro v ⟨k, t, ψ, ⟨ht_nn, _, hψ_unit, _⟩, rfl⟩
  refine Finset.sum_nonneg fun j _ => mul_nonneg (ht_nn j) ?_
  exact vnEntropy_nonneg_of_isDensityMatrix (ptraceR_isDensityMatrix (pureProj_isDensityMatrix (hψ_unit j)))

lemma entanglementOfFormation_nonempty {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsDensityMatrix ρ) :
    { v : ℝ | ∃ (k : ℕ) (t : Fin k → ℝ) (ψ : Fin k → α × β → ℂ),
      IsPureDecomp ρ k t ψ ∧ v = ∑ j, t j * vnEntropy (ptraceR (pureProj (ψ j))) }.Nonempty := by
  obtain ⟨k, t, ψ, hdec⟩ := exists_pureDecomp_of_isDensityMatrix hρ
  exact ⟨_, k, t, ψ, hdec, rfl⟩

lemma entanglementOfFormation_le_of_isPureDecomp {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {ρ : Matrix (α × β) (α × β) ℂ}
    {k : ℕ} {t : Fin k → ℝ} {ψ : Fin k → α × β → ℂ} (hdec : IsPureDecomp ρ k t ψ) :
    entanglementOfFormation ρ ≤ ∑ j, t j * vnEntropy (ptraceR (pureProj (ψ j))) :=
  csInf_le (entanglementOfFormation_bddBelow ρ) ⟨k, t, ψ, hdec, rfl⟩

lemma entanglementOfFormation_swap {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (ρ : Matrix (α × β) (α × β) ℂ) :
    entanglementOfFormation (swapBipartite ρ) = entanglementOfFormation ρ := by
  unfold entanglementOfFormation
  congr 1
  ext v
  constructor
  · rintro ⟨k, t, ψ, ⟨ht_nn, ht_sum, hψ_unit, hsum⟩, rfl⟩
    let φ : Fin k → α × β → ℂ := fun j p => ψ j (p.2, p.1)
    refine ⟨k, t, φ, ⟨ht_nn, ht_sum, ?_, ?_⟩, ?_⟩
    · intro j
      unfold isUnitVec
      have h1 : ∑ p : α × β, ‖φ j p‖ ^ 2 = ∑ q : β × α, ‖ψ j q‖ ^ 2 :=
        (Equiv.prodComm α β).sum_comp (fun q => ‖ψ j q‖ ^ 2)
      exact h1.trans (hψ_unit j)
    · ext p q
      have h := congrFun (congrFun hsum (p.2, p.1)) (q.2, q.1)
      simpa [swapBipartite, φ, Matrix.sum_apply, Matrix.smul_apply, pureProj] using h
    · refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      have heq : ptraceR (pureProj (φ j)) = ptraceL (pureProj (ψ j)) := by
        ext a1 a2; rfl
      rw [heq, ← vnEntropy_ptraceR_eq_ptraceL]
  · rintro ⟨k, t, ψ, ⟨ht_nn, ht_sum, hψ_unit, hsum⟩, rfl⟩
    let φ : Fin k → β × α → ℂ := fun j p => ψ j (p.2, p.1)
    refine ⟨k, t, φ, ⟨ht_nn, ht_sum, ?_, ?_⟩, ?_⟩
    · intro j
      unfold isUnitVec
      have h1 : ∑ p : β × α, ‖φ j p‖ ^ 2 = ∑ q : α × β, ‖ψ j q‖ ^ 2 :=
        (Equiv.prodComm β α).sum_comp (fun q => ‖ψ j q‖ ^ 2)
      exact h1.trans (hψ_unit j)
    · ext p q
      have h := congrFun (congrFun hsum (p.2, p.1)) (q.2, q.1)
      simpa [swapBipartite, φ, Matrix.sum_apply, Matrix.smul_apply, pureProj] using h
    · refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      have heq : ptraceR (pureProj (φ j)) = ptraceL (pureProj (ψ j)) := by
        ext b1 b2; rfl
      rw [heq, ← vnEntropy_ptraceR_eq_ptraceL]

private lemma entanglementOfFormation_reindex_subset {γ1 γ2 δ1 δ2 : Type*}
    [Fintype γ1] [Fintype γ2] [Fintype δ1] [Fintype δ2]
    [DecidableEq γ1] [DecidableEq γ2] [DecidableEq δ1] [DecidableEq δ2]
    (fA : γ1 ≃ δ1) (fB : γ2 ≃ δ2) (ω : Matrix (γ1 × γ2) (γ1 × γ2) ℂ) :
    { v : ℝ | ∃ (k : ℕ) (t : Fin k → ℝ) (ψ : Fin k → γ1 × γ2 → ℂ),
        IsPureDecomp ω k t ψ ∧ v = ∑ j, t j * vnEntropy (ptraceR (pureProj (ψ j))) } ⊆
    { v : ℝ | ∃ (k : ℕ) (t : Fin k → ℝ) (ψ : Fin k → δ1 × δ2 → ℂ),
        IsPureDecomp (Matrix.reindex (fA.prodCongr fB) (fA.prodCongr fB) ω) k t ψ ∧
        v = ∑ j, t j * vnEntropy (ptraceR (pureProj (ψ j))) } := by
  intro v
  rintro ⟨k, t, ψ, ⟨ht_nn, ht_sum, hψ_unit, hsum⟩, rfl⟩
  let φ : Fin k → δ1 × δ2 → ℂ := fun j p => ψ j (fA.symm p.1, fB.symm p.2)
  refine ⟨k, t, φ, ⟨ht_nn, ht_sum, ?_, ?_⟩, ?_⟩
  · intro j
    unfold isUnitVec
    have h1 : ∑ p : δ1 × δ2, ‖φ j p‖ ^ 2 = ∑ q : γ1 × γ2, ‖ψ j q‖ ^ 2 :=
      (fA.prodCongr fB).symm.sum_comp (fun q => ‖ψ j q‖ ^ 2)
    exact h1.trans (hψ_unit j)
  · ext ⟨p1, p2⟩ ⟨q1, q2⟩
    have h := congrFun (congrFun hsum (fA.symm p1, fB.symm p2)) (fA.symm q1, fB.symm q2)
    simpa [φ, Matrix.sum_apply, Matrix.smul_apply, pureProj, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply] using h
  · refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    have heq : ptraceR (pureProj (φ j)) = Matrix.reindex fA fA (ptraceR (pureProj (ψ j))) := by
      ext a1 a2
      simp only [ptraceR, pureProj, φ, Matrix.reindex_apply, Matrix.submatrix_apply]
      exact fB.symm.sum_comp fun b => ψ j (fA.symm a1, b) * star (ψ j (fA.symm a2, b))
    rw [heq, vnEntropy_reindex fA (ptraceR_posSemidef (pureProj_posSemidef (ψ j))).isHermitian]

lemma entanglementOfFormation_reindex {α β α' β' : Type*}
    [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
    [DecidableEq α] [DecidableEq β] [DecidableEq α'] [DecidableEq β']
    (eA : α ≃ α') (eB : β ≃ β') (ρ : Matrix (α × β) (α × β) ℂ) :
    entanglementOfFormation
        (Matrix.reindex (eA.prodCongr eB) (eA.prodCongr eB) ρ) =
      entanglementOfFormation ρ := by
  let e := eA.prodCongr eB
  unfold entanglementOfFormation
  congr 1
  apply Set.Subset.antisymm
  · have h2 := entanglementOfFormation_reindex_subset eA.symm eB.symm (Matrix.reindex e e ρ)
    have hback : Matrix.reindex (eA.symm.prodCongr eB.symm) (eA.symm.prodCongr eB.symm)
        (Matrix.reindex e e ρ) = ρ := by
      ext ⟨p1, p2⟩ ⟨q1, q2⟩
      simp [e, Equiv.prodCongr_symm, Equiv.prodCongr_apply]
    rw [hback] at h2
    exact h2
  · exact entanglementOfFormation_reindex_subset eA eB ρ

lemma entanglementOfFormation_bipartiteTensorFin {dA dB dA' dB' : ℕ}
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
    (σ : Matrix (Fin dA' × Fin dB') (Fin dA' × Fin dB') ℂ) :
    entanglementOfFormation (bipartiteTensorFin ρ σ) =
      entanglementOfFormation (bipartiteTensor ρ σ) := by
  rw [bipartiteTensorFin_eq_reindex]
  exact entanglementOfFormation_reindex finProdFinEquiv finProdFinEquiv _

lemma entanglementOfFormation_bipartiteTensor_comm {α β α' β' : Type*}
    [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
    [DecidableEq α] [DecidableEq β] [DecidableEq α'] [DecidableEq β']
    (ρ : Matrix (α × β) (α × β) ℂ) (σ : Matrix (α' × β') (α' × β') ℂ) :
    entanglementOfFormation (bipartiteTensor ρ σ) =
      entanglementOfFormation (bipartiteTensor σ ρ) := by
  have heq : bipartiteTensor σ ρ =
      Matrix.reindex ((Equiv.prodComm α α').prodCongr (Equiv.prodComm β β'))
        ((Equiv.prodComm α α').prodCongr (Equiv.prodComm β β')) (bipartiteTensor ρ σ) := by
    ext p q
    simp [bipartiteTensor, mul_comm]
  rw [heq]
  exact (entanglementOfFormation_reindex _ _ _).symm

lemma entanglementOfFormation_convex {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]
    [DecidableEq α] [DecidableEq β]
    (w : ι → ℝ) (ρ : ι → Matrix (α × β) (α × β) ℂ)
    (hw : ∀ l, 0 ≤ w l) (hw_sum : ∑ l, w l = 1) (hρ : ∀ l, IsDensityMatrix (ρ l)) :
    entanglementOfFormation (∑ l, (w l : ℂ) • ρ l) ≤
      ∑ l, w l * entanglementOfFormation (ρ l) := by
  by_contra hlt
  push Not at hlt
  set ε := (entanglementOfFormation (∑ l, (w l : ℂ) • ρ l) -
    ∑ l, w l * entanglementOfFormation (ρ l)) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hpick : ∀ l : ι, ∃ (k : ℕ) (t : Fin k → ℝ) (ψ : Fin k → α × β → ℂ),
      IsPureDecomp (ρ l) k t ψ ∧
      ∑ j, t j * vnEntropy (ptraceR (pureProj (ψ j))) < entanglementOfFormation (ρ l) + ε := by
    intro l
    obtain ⟨v, ⟨k, t, ψ, hdec, rfl⟩, hv⟩ :=
      exists_lt_of_csInf_lt (entanglementOfFormation_nonempty (hρ l))
        (lt_add_of_pos_right (entanglementOfFormation (ρ l)) hε)
    exact ⟨k, t, ψ, hdec, hv⟩
  choose k t ψ hdec hlt_l using hpick
  let K := Σ l : ι, Fin (k l)
  let eK : K ≃ Fin (Fintype.card K) := Fintype.equivFin K
  let T : Fin (Fintype.card K) → ℝ := fun r => w (eK.symm r).1 * t (eK.symm r).1 (eK.symm r).2
  let Ψ : Fin (Fintype.card K) → α × β → ℂ := fun r => ψ (eK.symm r).1 (eK.symm r).2
  have hdec_tot : IsPureDecomp (∑ l, (w l : ℂ) • ρ l) (Fintype.card K) T Ψ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro r; exact mul_nonneg (hw _) ((hdec _).1 _)
    · rw [eK.symm.sum_comp (fun x : K => w x.1 * t x.1 x.2), Fintype.sum_sigma]
      simp_rw [← Finset.mul_sum, (hdec _).2.1, mul_one]
      exact hw_sum
    · intro r; exact (hdec _).2.2.1 _
    · rw [eK.symm.sum_comp (fun x : K => ((w x.1 * t x.1 x.2 : ℝ) : ℂ) • pureProj (ψ x.1 x.2)),
          Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp_rw [Complex.ofReal_mul, mul_smul, ← Finset.smul_sum, (hdec l).2.2.2]
  have hle := entanglementOfFormation_le_of_isPureDecomp hdec_tot
  have hsum_eq : ∑ r : Fin (Fintype.card K), T r * vnEntropy (ptraceR (pureProj (Ψ r))) =
      ∑ l : ι, w l * (∑ j : Fin (k l), t l j * vnEntropy (ptraceR (pureProj (ψ l j)))) := by
    rw [eK.symm.sum_comp (fun x : K =>
        (w x.1 * t x.1 x.2) * vnEntropy (ptraceR (pureProj (ψ x.1 x.2)))), Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsum_eq] at hle
  have hsum_le : ∑ l : ι, w l * (∑ j : Fin (k l), t l j * vnEntropy (ptraceR (pureProj (ψ l j)))) ≤
      ∑ l : ι, w l * (entanglementOfFormation (ρ l) + ε) :=
    Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (le_of_lt (hlt_l l)) (hw l)
  have hrhs : ∑ l : ι, w l * (entanglementOfFormation (ρ l) + ε) =
      (∑ l : ι, w l * entanglementOfFormation (ρ l)) + ε := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw_sum, one_mul]
  have hcomb : entanglementOfFormation (∑ l, (w l : ℂ) • ρ l) ≤
      (∑ l : ι, w l * entanglementOfFormation (ρ l)) + ε := by
    calc entanglementOfFormation (∑ l, (w l : ℂ) • ρ l)
        ≤ ∑ l : ι, w l * (∑ j : Fin (k l), t l j * vnEntropy (ptraceR (pureProj (ψ l j)))) := hle
      _ ≤ ∑ l : ι, w l * (entanglementOfFormation (ρ l) + ε) := hsum_le
      _ = (∑ l : ι, w l * entanglementOfFormation (ρ l)) + ε := hrhs
  dsimp only [ε] at hcomb
  linarith

lemma entanglementOfFormation_subadd {α β α' β' : Type*}
    [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
    [DecidableEq α] [DecidableEq β] [DecidableEq α'] [DecidableEq β']
    {ρ : Matrix (α × β) (α × β) ℂ} {σ : Matrix (α' × β') (α' × β') ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    entanglementOfFormation (bipartiteTensor ρ σ) ≤
      entanglementOfFormation ρ + entanglementOfFormation σ := by
  by_contra hlt
  push Not at hlt
  set ε := (entanglementOfFormation (bipartiteTensor ρ σ) -
    (entanglementOfFormation ρ + entanglementOfFormation σ)) / 4
  have hε : 0 < ε := by dsimp only [ε]; linarith
  obtain ⟨v1, ⟨k1, t1, ψ1, hdec1, rfl⟩, hv1⟩ :=
    exists_lt_of_csInf_lt (entanglementOfFormation_nonempty hρ)
      (lt_add_of_pos_right (entanglementOfFormation ρ) hε)
  obtain ⟨v2, ⟨k2, t2, ψ2, hdec2, rfl⟩, hv2⟩ :=
    exists_lt_of_csInf_lt (entanglementOfFormation_nonempty hσ)
      (lt_add_of_pos_right (entanglementOfFormation σ) hε)
  let e := finProdFinEquiv (m := k1) (n := k2)
  let T : Fin (k1 * k2) → ℝ := fun r => t1 (e.symm r).1 * t2 (e.symm r).2
  let Ψ : Fin (k1 * k2) → (α × α') × (β × β') → ℂ := fun r p =>
    ψ1 (e.symm r).1 (p.1.1, p.2.1) * ψ2 (e.symm r).2 (p.1.2, p.2.2)
  have hdec : IsPureDecomp (bipartiteTensor ρ σ) (k1 * k2) T Ψ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro r; exact mul_nonneg (hdec1.1 _) (hdec2.1 _)
    · rw [e.symm.sum_comp (fun x : Fin k1 × Fin k2 => t1 x.1 * t2 x.2), Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, hdec2.2.1, mul_one]
      exact hdec1.2.1
    · intro r
      unfold isUnitVec
      simp only [Ψ, norm_mul, mul_pow]
      have h1 : ∑ x : (α × α') × (β × β'),
          ‖ψ1 (e.symm r).1 (x.1.1, x.2.1)‖ ^ 2 * ‖ψ2 (e.symm r).2 (x.1.2, x.2.2)‖ ^ 2 =
          (∑ p : α × β, ‖ψ1 (e.symm r).1 p‖ ^ 2) * (∑ q : α' × β', ‖ψ2 (e.symm r).2 q‖ ^ 2) := by
        have hL : ∑ x : (α × α') × (β × β'),
            ‖ψ1 (e.symm r).1 (x.1.1, x.2.1)‖ ^ 2 * ‖ψ2 (e.symm r).2 (x.1.2, x.2.2)‖ ^ 2 =
            ∑ a : α, ∑ a' : α', ∑ b : β, ∑ b' : β',
              ‖ψ1 (e.symm r).1 (a, b)‖ ^ 2 * ‖ψ2 (e.symm r).2 (a', b')‖ ^ 2 := by
          rw [Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type]
        rw [hL]
        calc ∑ a : α, ∑ a' : α', ∑ b : β, ∑ b' : β',
              ‖ψ1 (e.symm r).1 (a, b)‖ ^ 2 * ‖ψ2 (e.symm r).2 (a', b')‖ ^ 2
            = ∑ a : α, ∑ b : β, ∑ a' : α', ∑ b' : β',
              ‖ψ1 (e.symm r).1 (a, b)‖ ^ 2 * ‖ψ2 (e.symm r).2 (a', b')‖ ^ 2 :=
              Finset.sum_congr rfl fun a _ => Finset.sum_comm
          _ = (∑ a : α, ∑ b : β, ‖ψ1 (e.symm r).1 (a, b)‖ ^ 2) *
              (∑ a' : α', ∑ b' : β', ‖ψ2 (e.symm r).2 (a', b')‖ ^ 2) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a' _ => (Finset.mul_sum _ _ _).symm
          _ = (∑ p : α × β, ‖ψ1 (e.symm r).1 p‖ ^ 2) * (∑ q : α' × β', ‖ψ2 (e.symm r).2 q‖ ^ 2) := by
              congr 1
              · exact (Fintype.sum_prod_type (fun p : α × β => ‖ψ1 (e.symm r).1 p‖ ^ 2)).symm
              · exact (Fintype.sum_prod_type (fun q : α' × β' => ‖ψ2 (e.symm r).2 q‖ ^ 2)).symm
      rw [h1, hdec1.2.2.1 _, hdec2.2.2.1 _, mul_one]
    · ext p q
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pureProj, T, Ψ]
      rw [e.symm.sum_comp (fun x : Fin k1 × Fin k2 =>
          ((t1 x.1 * t2 x.2 : ℝ) : ℂ) *
            (ψ1 x.1 (p.1.1, p.2.1) * ψ2 x.2 (p.1.2, p.2.2) *
              star (ψ1 x.1 (q.1.1, q.2.1) * ψ2 x.2 (q.1.2, q.2.2)))),
          Fintype.sum_prod_type]
      have h1 : ∀ i j,
          ((t1 i * t2 j : ℝ) : ℂ) *
            (ψ1 i (p.1.1, p.2.1) * ψ2 j (p.1.2, p.2.2) *
              star (ψ1 i (q.1.1, q.2.1) * ψ2 j (q.1.2, q.2.2))) =
          ((t1 i : ℂ) * (ψ1 i (p.1.1, p.2.1) * star (ψ1 i (q.1.1, q.2.1)))) *
          ((t2 j : ℂ) * (ψ2 j (p.1.2, p.2.2) * star (ψ2 j (q.1.2, q.2.2)))) := by
        intro i j; simp only [Complex.ofReal_mul, star_mul']; ring
      simp_rw [h1, ← Finset.mul_sum, ← Finset.sum_mul]
      have hp1 := congrFun (congrFun hdec1.2.2.2 (p.1.1, p.2.1)) (q.1.1, q.2.1)
      have hp2 := congrFun (congrFun hdec2.2.2.2 (p.1.2, p.2.2)) (q.1.2, q.2.2)
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pureProj] at hp1 hp2
      rw [hp1, hp2]
      rfl
  have hle := entanglementOfFormation_le_of_isPureDecomp hdec
  have hptrace : ∀ r : Fin (k1 * k2),
      ptraceR (pureProj (Ψ r)) =
        Matrix.kronecker (ptraceR (pureProj (ψ1 (e.symm r).1)))
                         (ptraceR (pureProj (ψ2 (e.symm r).2))) := by
    intro r
    ext a1 a2
    change ∑ x : β × β',
        (ψ1 (e.symm r).1 (a1.1, x.1) * ψ2 (e.symm r).2 (a1.2, x.2)) *
          star (ψ1 (e.symm r).1 (a2.1, x.1) * ψ2 (e.symm r).2 (a2.2, x.2)) =
      (∑ b : β, ψ1 (e.symm r).1 (a1.1, b) * star (ψ1 (e.symm r).1 (a2.1, b))) *
        (∑ b' : β', ψ2 (e.symm r).2 (a1.2, b') * star (ψ2 (e.symm r).2 (a2.2, b')))
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b' _ => ?_
    simp only [star_mul']; ring
  have hsum_eq : ∑ r : Fin (k1 * k2), T r * vnEntropy (ptraceR (pureProj (Ψ r))) =
      (∑ i : Fin k1, t1 i * vnEntropy (ptraceR (pureProj (ψ1 i)))) +
      (∑ j : Fin k2, t2 j * vnEntropy (ptraceR (pureProj (ψ2 j)))) := by
    have hterm : ∀ r : Fin (k1 * k2),
        T r * vnEntropy (ptraceR (pureProj (Ψ r))) =
        t1 (e.symm r).1 * t2 (e.symm r).2 *
          (vnEntropy (ptraceR (pureProj (ψ1 (e.symm r).1))) +
           vnEntropy (ptraceR (pureProj (ψ2 (e.symm r).2)))) := by
      intro r
      rw [hptrace r, vnEntropy_kronecker
        (ptraceR_isDensityMatrix (pureProj_isDensityMatrix (hdec1.2.2.1 _)))
        (ptraceR_isDensityMatrix (pureProj_isDensityMatrix (hdec2.2.2.1 _)))]
    simp_rw [hterm]
    rw [e.symm.sum_comp (fun x : Fin k1 × Fin k2 =>
        t1 x.1 * t2 x.2 *
          (vnEntropy (ptraceR (pureProj (ψ1 x.1))) +
           vnEntropy (ptraceR (pureProj (ψ2 x.2))))),
        Fintype.sum_prod_type]
    simp_rw [mul_add, Finset.sum_add_distrib]
    have hA : ∑ i : Fin k1, ∑ j : Fin k2,
        t1 i * t2 j * vnEntropy (ptraceR (pureProj (ψ1 i))) =
        ∑ i : Fin k1, t1 i * vnEntropy (ptraceR (pureProj (ψ1 i))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      calc ∑ j : Fin k2, t1 i * t2 j * vnEntropy (ptraceR (pureProj (ψ1 i)))
          = (∑ j : Fin k2, t2 j) * (t1 i * vnEntropy (ptraceR (pureProj (ψ1 i)))) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
        _ = t1 i * vnEntropy (ptraceR (pureProj (ψ1 i))) := by rw [hdec2.2.1, one_mul]
    have hB : ∑ i : Fin k1, ∑ j : Fin k2,
        t1 i * t2 j * vnEntropy (ptraceR (pureProj (ψ2 j))) =
        ∑ j : Fin k2, t2 j * vnEntropy (ptraceR (pureProj (ψ2 j))) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      calc ∑ i : Fin k1, t1 i * t2 j * vnEntropy (ptraceR (pureProj (ψ2 j)))
          = (∑ i : Fin k1, t1 i) * (t2 j * vnEntropy (ptraceR (pureProj (ψ2 j)))) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = t2 j * vnEntropy (ptraceR (pureProj (ψ2 j))) := by rw [hdec1.2.1, one_mul]
    rw [hA, hB]
  rw [hsum_eq] at hle
  have hcomb : entanglementOfFormation (bipartiteTensor ρ σ) <
      entanglementOfFormation ρ + entanglementOfFormation σ + 2 * ε := by linarith
  dsimp only [ε] at hcomb
  linarith

end SharedQuantumStateHelpers

section Proposition41AndTheorem11

private lemma vnEntropy_fin1_eq_zero {ρ : Matrix (Fin 1) (Fin 1) ℂ} (hρ : IsDensityMatrix ρ) :
    vnEntropy ρ = 0 := by
  have htr : hermEigenvalues ρ 0 = 1 := by
    have h := trace_re_eq_sum_hermEigenvalues hρ.1.isHermitian
    simp only [Fin.sum_univ_one] at h
    rw [hρ.2] at h
    simpa using h.symm
  simp [vnEntropy, htr, xLogx]

private lemma entanglementOfFormation_fin1_eq_zero {dB : ℕ}
    {ρ : Matrix (Fin 1 × Fin dB) (Fin 1 × Fin dB) ℂ} (hρ : IsDensityMatrix ρ) :
    entanglementOfFormation ρ = 0 := by
  apply le_antisymm
  · obtain ⟨k, t, ψ, hdec⟩ := exists_pureDecomp_of_isDensityMatrix hρ
    have hle := entanglementOfFormation_le_of_isPureDecomp hdec
    have h0 : ∑ j : Fin k, t j * vnEntropy (ptraceR (pureProj (ψ j))) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [vnEntropy_fin1_eq_zero (ptraceR_isDensityMatrix (pureProj_isDensityMatrix (hdec.2.2.1 j))),
          mul_zero]
    linarith
  · exact le_csInf (entanglementOfFormation_nonempty hρ) (by
      rintro v ⟨k, t, ψ, ⟨ht_nn, _, hψ_unit, _⟩, rfl⟩
      exact Finset.sum_nonneg fun j _ => mul_nonneg (ht_nn j)
        (vnEntropy_nonneg_of_isDensityMatrix
          (ptraceR_isDensityMatrix (pureProj_isDensityMatrix (hψ_unit j)))))

private lemma trace_rpow_right_deriv {α : Type*} [Fintype α] [DecidableEq α]
    {τ : Matrix α α ℂ} (hτ : IsDensityMatrix τ) :
    Tendsto
      (fun r : ℝ => ((∑ a : α, (max 0 (hermEigenvalues τ a)) ^ r) - 1) / (r - 1))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (- vnEntropy τ)) := by
  let S : ℝ → ℝ := fun r => ∑ a : α, (max 0 (hermEigenvalues τ a)) ^ r
  have hS1 : S 1 = 1 := by
    simp only [S, Real.rpow_one]
    have h1 : ∑ a : α, max 0 (hermEigenvalues τ a) = ∑ a : α, hermEigenvalues τ a :=
      Finset.sum_congr rfl fun a _ => max_zero_hermEigenvalues hτ.1 a
    rw [h1, ← trace_re_eq_sum_hermEigenvalues hτ.1.isHermitian, hτ.2]
    simp
  have hS_deriv : HasDerivAt S (- vnEntropy τ) 1 := by
    have hterm : ∀ a : α,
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
        have heq : (fun t : ℝ => (hermEigenvalues τ a) ^ t) =
            fun t => Real.exp (t * Real.log (hermEigenvalues τ a)) := by
          ext t; rw [Real.rpow_def_of_pos hpos, mul_comm]
        rw [heq]
        have h : HasDerivAt (fun t : ℝ => Real.exp (t * Real.log (hermEigenvalues τ a)))
            (Real.exp (1 * Real.log (hermEigenvalues τ a)) *
              (1 * Real.log (hermEigenvalues τ a))) 1 :=
          ((hasDerivAt_id (1 : ℝ)).mul_const (Real.log (hermEigenvalues τ a))).exp
        convert h using 1
        simp [xLogx, not_le.mpr hpos, Real.exp_log hpos]
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun a _ => hterm a)
    simpa [S, vnEntropy] using hsum
  have hslope := hS_deriv.tendsto_slope_zero_right
  have hmap : Tendsto (fun r : ℝ => r - 1) (nhdsWithin 1 (Set.Ioi 1))
      (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h : Tendsto (fun r : ℝ => r - 1) (nhdsWithin 1 (Set.Ioi 1)) (nhds (1 - 1)) :=
        tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.sub_const (1 : ℝ))
      simpa using h
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact sub_pos.mpr hr
  have hcomp := hslope.comp hmap
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r _
  simp only [Function.comp_apply, smul_eq_mul, add_sub_cancel, hS1, div_eq_inv_mul, S]

private lemma hermEigenvalues_smul_pos {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.PosSemidef) {c : ℝ} (hc : 0 < c) {r : ℝ} :
    ∑ i : α, (hermEigenvalues ((c : ℂ) • A) i) ^ r =
      c ^ r * ∑ i : α, (hermEigenvalues A i) ^ r := by
  have hcA : ((c : ℂ) • A).PosSemidef := hA.smul (complex_ofReal_nonneg' (le_of_lt hc))
  let U : Matrix α α ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix α α ℂ)
  have hU : Uᴴ * U = 1 := eigUnitary_star_mul_self hA.isHermitian
  have hfac : (c : ℂ) • A =
      U * Matrix.diagonal (fun i => ((c * hA.isHermitian.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
    have hspec := spectral_eq hA.isHermitian
    conv_lhs => rw [hspec]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hroots : (((c : ℂ) • A).charpoly).roots =
      Multiset.map (fun i : α => ((c * hA.isHermitian.eigenvalues i : ℝ) : ℂ)) Finset.univ.val := by
    rw [hfac, charpoly_conj_unitary hU, Matrix.charpoly_diagonal, Polynomial.roots_prod]
    · simp only [Polynomial.roots_X_sub_C]
      exact Multiset.bind_singleton Finset.univ.val _
    · exact Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _
  rw [hcA.isHermitian.roots_charpoly_eq_eigenvalues] at hroots
  let g : ℂ → ℝ := fun z => (max 0 z.re) ^ r
  have hsum := congrArg (fun s : Multiset ℂ => (s.map g).sum) hroots
  simp only [Multiset.map_map] at hsum
  have hL : (g ∘ RCLike.ofReal ∘ hcA.isHermitian.eigenvalues) =
      fun i : α => (hermEigenvalues ((c : ℂ) • A) i) ^ r := by
    ext i
    simp only [Function.comp_apply, g, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re]
    rw [← hermEigenvalues_eq_eigenvalues hcA.isHermitian, max_zero_hermEigenvalues hcA i]
  have hR : (g ∘ fun i : α => ((c * hA.isHermitian.eigenvalues i : ℝ) : ℂ)) =
      fun i : α => c ^ r * (hermEigenvalues A i) ^ r := by
    ext i
    simp only [Function.comp_apply, g, Complex.ofReal_re,
      max_eq_right (mul_nonneg (le_of_lt hc) (hA.eigenvalues_nonneg i))]
    rw [hermEigenvalues_eq_eigenvalues hA.isHermitian,
        Real.mul_rpow (le_of_lt hc) (hA.eigenvalues_nonneg i)]
  rw [hL, hR] at hsum
  change ∑ i : α, (hermEigenvalues ((c : ℂ) • A) i) ^ r =
      ∑ i : α, c ^ r * (hermEigenvalues A i) ^ r at hsum
  rw [hsum, ← Finset.mul_sum]

private lemma quadForm_mul_conjTranspose {dB dC : ℕ}
    (U : Matrix (Fin dB) (Fin dC) ℂ) (b : Fin dB → ℂ) :
    (star b ⬝ᵥ ((U * Uᴴ) *ᵥ b)).re = ∑ c : Fin dC, ‖(Uᴴ *ᵥ b) c‖ ^ 2 := by
  have h1 : star b ⬝ᵥ ((U * Uᴴ) *ᵥ b) = star (Uᴴ *ᵥ b) ⬝ᵥ (Uᴴ *ᵥ b) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    congr 1
    ext c
    simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
  rw [h1]
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.re_sum, Complex.ofReal_re]

private lemma sum_conj_unitary_mul {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U * Uᴴ = 1) (f g : Fin d → ℂ) :
    ∑ j : Fin d, (∑ m1 : Fin d, star (U m1 j) * f m1) *
      (∑ m2 : Fin d, U m2 j * star (g m2)) =
    ∑ m : Fin d, f m * star (g m) := by
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m1 _ => ?_
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single m1]
  · have h1 : ∑ j : Fin d, U m1 j * star (U m1 j) = 1 := by
      have h := congrFun (congrFun hU m1) m1
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
    calc ∑ j : Fin d, star (U m1 j) * f m1 * (U m1 j * star (g m1))
        = (∑ j : Fin d, U m1 j * star (U m1 j)) * (f m1 * star (g m1)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = f m1 * star (g m1) := by rw [h1, one_mul]
  · intro m2 _ hm2
    have h0 : ∑ j : Fin d, U m2 j * star (U m1 j) = 0 := by
      have h := congrFun (congrFun hU m2) m1
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hm2] using h
    calc ∑ j : Fin d, star (U m1 j) * f m1 * (U m2 j * star (g m2))
        = (∑ j : Fin d, U m2 j * star (U m1 j)) * (f m1 * star (g m2)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [h0, zero_mul]
  · intro hm1; exact absurd (Finset.mem_univ m1) hm1

/-- **Proposition 4.1:** Pure-state strong superadditivity for `dA ≤ 2`. -/
theorem prop41_pure_strong_superadditivity (hVuong : VuongTwoRowCompression)
    (dA dB dA' dB' : ℕ) (ψ : (Fin dA × Fin dA') × (Fin dB × Fin dB') → ℂ)
    (hdA : dA ≤ 2) (hψ : isUnitVec ψ) :
    entanglementOfFormation (marginalAB (pureProj ψ)) +
      entanglementOfFormation (marginalA'B' (pureProj ψ)) ≤
        vnEntropy (ptraceR (pureProj ψ)) := by
  have hcases : dA = 0 ∨ dA = 1 ∨ dA = 2 := by omega
  rcases hcases with rfl | rfl | rfl
  · exfalso
    have h0 : ∑ i : (Fin 0 × Fin dA') × (Fin dB × Fin dB'), ‖ψ i‖ ^ 2 = 0 := by simp
    have h1 : (0 : ℝ) = 1 := h0.symm.trans hψ
    norm_num at h1
  · have hAB0 : entanglementOfFormation (marginalAB (pureProj ψ)) = 0 :=
      entanglementOfFormation_fin1_eq_zero (marginalAB_isDensityMatrix (pureProj_isDensityMatrix hψ))
    rw [hAB0, zero_add]
    let v : Fin dB → Fin dA' × Fin dB' → ℂ := fun b p => ψ ((0, p.1), (b, p.2))
    let w : Fin dB → ℝ := fun b => ∑ p : Fin dA' × Fin dB', ‖v b p‖ ^ 2
    have hw_nn : ∀ b, 0 ≤ w b := fun b => Finset.sum_nonneg fun p _ => sq_nonneg _
    have hw_sum : ∑ b : Fin dB, w b = 1 := by
      have h1 : ∑ b : Fin dB, w b = ∑ x : (Fin 1 × Fin dA') × (Fin dB × Fin dB'), ‖ψ x‖ ^ 2 := by
        simp only [w, v, Fintype.sum_prod_type, Fin.sum_univ_one]
        rw [Finset.sum_comm]
      rw [h1, hψ]
    have hpos_ex : ∃ b0 : Fin dB, 0 < w b0 := by
      by_contra hno; push Not at hno
      have h0 : ∑ b : Fin dB, w b = 0 :=
        Finset.sum_eq_zero fun b _ => le_antisymm (hno b) (hw_nn b)
      linarith
    obtain ⟨b0, hb0⟩ := hpos_ex
    let vhat : Fin dB → Fin dA' × Fin dB' → ℂ := fun b =>
      if 0 < w b then ((Real.sqrt (w b))⁻¹ : ℂ) • v b
      else ((Real.sqrt (w b0))⁻¹ : ℂ) • v b0
    have hvhat_unit : ∀ b, isUnitVec (vhat b) := by
      intro b
      unfold isUnitVec vhat
      split_ifs with hwb
      · simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, ← Finset.mul_sum]
        rw [inv_pow, Real.sq_sqrt (le_of_lt hwb), inv_mul_cancel₀ (ne_of_gt hwb)]
      · simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, ← Finset.mul_sum]
        rw [inv_pow, Real.sq_sqrt (le_of_lt hb0), inv_mul_cancel₀ (ne_of_gt hb0)]
    have hv_zero : ∀ b, ¬ 0 < w b → v b = 0 := by
      intro b hnb
      have h0 : w b = 0 := le_antisymm (not_lt.mp hnb) (hw_nn b)
      ext p
      have hp0 : ‖v b p‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun q _ => sq_nonneg _).mp h0 p (Finset.mem_univ p)
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (v b p)])
    have hsmul_proj : ∀ b, (w b : ℂ) • pureProj (vhat b) = pureProj (v b) := by
      intro b
      by_cases hwb : 0 < w b
      · simp only [vhat, hwb, ↓reduceIte, pureProj_smul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (le_of_lt hwb),
          smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt hwb), Complex.ofReal_one,
          one_smul]
      · have hw0 : w b = 0 := le_antisymm (not_lt.mp hwb) (hw_nn b)
        have hv0 : v b = 0 := hv_zero b hwb
        ext p q; simp [hw0, hv0, pureProj]
    have hdecomp : IsPureDecomp (marginalA'B' (pureProj ψ)) dB w vhat := by
      refine ⟨hw_nn, hw_sum, hvhat_unit, ?_⟩
      simp_rw [hsmul_proj]
      ext p q
      simp [Matrix.sum_apply, marginalA'B', pureProj, v]
    have hle1 := entanglementOfFormation_le_of_isPureDecomp hdecomp
    have hconc := vnEntropy_concave w (fun b => ptraceR (pureProj (vhat b))) hw_nn hw_sum
      (fun b => ptraceR_posSemidef (pureProj_posSemidef (vhat b)))
      (fun b => by
        rw [(ptraceR_isDensityMatrix (pureProj_isDensityMatrix (hvhat_unit b))).2]; simp)
    have havg : ∑ b : Fin dB, (w b : ℂ) • ptraceR (pureProj (vhat b)) =
        Matrix.reindex (Equiv.uniqueProd (Fin dA') (Fin 1)) (Equiv.uniqueProd (Fin dA') (Fin 1))
          (ptraceR (pureProj ψ)) := by
      rw [← ptraceR_sum_smul]
      simp_rw [hsmul_proj]
      ext a1' a2'
      simp only [ptraceR, Matrix.sum_apply, pureProj, v, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.uniqueProd_symm_apply, Fintype.sum_prod_type]
      have hdef : (default : Fin 1) = 0 := Subsingleton.elim _ _
      rw [hdef, Finset.sum_comm]
    rw [havg, vnEntropy_reindex _ (ptraceR_posSemidef (pureProj_posSemidef ψ)).isHermitian] at hconc
    exact le_trans hle1 hconc
  · let dC := dA' * dB'
    let eC : Fin dA' × Fin dB' ≃ Fin dC := finProdFinEquiv
    let U0 : Matrix (Fin dB) (Fin dC) ℂ := fun b c => ψ ((0, (eC.symm c).1), (b, (eC.symm c).2))
    let U1 : Matrix (Fin dB) (Fin dC) ℂ := fun b c => ψ ((1, (eC.symm c).1), (b, (eC.symm c).2))
    let P0 := U0 * U0ᴴ
    let P1 := U1 * U1ᴴ
    let G := gramMatrixG U0 U1
    have hrhoAB : reducedRhoAB U0 U1 = marginalAB (pureProj ψ) := by
      ext p q
      rcases p with ⟨i, b1⟩
      rcases q with ⟨j, b2⟩
      fin_cases i <;> fin_cases j
      · change (U0 * U0ᴴ) b1 b2 = _
        rw [Matrix.mul_apply]
        simp_rw [Matrix.conjTranspose_apply]
        simp only [U0, marginalAB, pureProj]
        rw [eC.symm.sum_comp (fun x : Fin dA' × Fin dB' =>
          ψ ((0, x.1), (b1, x.2)) * star (ψ ((0, x.1), (b2, x.2)))), Fintype.sum_prod_type]
        rfl
      · change (U0 * U1ᴴ) b1 b2 = _
        rw [Matrix.mul_apply]
        simp_rw [Matrix.conjTranspose_apply]
        simp only [U0, U1, marginalAB, pureProj]
        rw [eC.symm.sum_comp (fun x : Fin dA' × Fin dB' =>
          ψ ((0, x.1), (b1, x.2)) * star (ψ ((1, x.1), (b2, x.2)))), Fintype.sum_prod_type]
        rfl
      · change (U1 * U0ᴴ) b1 b2 = _
        rw [Matrix.mul_apply]
        simp_rw [Matrix.conjTranspose_apply]
        simp only [U0, U1, marginalAB, pureProj]
        rw [eC.symm.sum_comp (fun x : Fin dA' × Fin dB' =>
          ψ ((1, x.1), (b1, x.2)) * star (ψ ((0, x.1), (b2, x.2)))), Fintype.sum_prod_type]
        rfl
      · change (U1 * U1ᴴ) b1 b2 = _
        rw [Matrix.mul_apply]
        simp_rw [Matrix.conjTranspose_apply]
        simp only [U1, marginalAB, pureProj]
        rw [eC.symm.sum_comp (fun x : Fin dA' × Fin dB' =>
          ψ ((1, x.1), (b1, x.2)) * star (ψ ((1, x.1), (b2, x.2)))), Fintype.sum_prod_type]
        rfl
    have hG_tr : G.trace = 1 := by
      have hsec3 := sec3_fuchs_caves_and_polar_matching dB dC U0 U1
      have htr := hsec3.2.2.1
      rw [htr]
      have hP0tr : P0.trace = ((∑ b : Fin dB, ∑ c : Fin dC, ‖U0 b c‖ ^ 2 : ℝ) : ℂ) := by
        simp only [P0, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hP1tr : P1.trace = ((∑ b : Fin dB, ∑ c : Fin dC, ‖U1 b c‖ ^ 2 : ℝ) : ℂ) := by
        simp only [P1, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hP0tr, hP1tr, ← Complex.ofReal_add]
      have hsum1 : (∑ b : Fin dB, ∑ c : Fin dC, ‖U0 b c‖ ^ 2) +
          (∑ b : Fin dB, ∑ c : Fin dC, ‖U1 b c‖ ^ 2) = 1 := by
        rw [← hψ]
        have heq0 : ∑ b : Fin dB, ∑ c : Fin dC, ‖U0 b c‖ ^ 2 =
            ∑ a' : Fin dA', ∑ b : Fin dB, ∑ b' : Fin dB', ‖ψ ((0, a'), (b, b'))‖ ^ 2 := by
          trans ∑ b : Fin dB, ∑ a' : Fin dA', ∑ b' : Fin dB', ‖ψ ((0, a'), (b, b'))‖ ^ 2
          · refine Finset.sum_congr rfl fun b _ => ?_
            rw [eC.symm.sum_comp (fun x : Fin dA' × Fin dB' => ‖ψ ((0, x.1), (b, x.2))‖ ^ 2),
                Fintype.sum_prod_type]
          · exact Finset.sum_comm
        have heq1 : ∑ b : Fin dB, ∑ c : Fin dC, ‖U1 b c‖ ^ 2 =
            ∑ a' : Fin dA', ∑ b : Fin dB, ∑ b' : Fin dB', ‖ψ ((1, a'), (b, b'))‖ ^ 2 := by
          trans ∑ b : Fin dB, ∑ a' : Fin dA', ∑ b' : Fin dB', ‖ψ ((1, a'), (b, b'))‖ ^ 2
          · refine Finset.sum_congr rfl fun b _ => ?_
            rw [eC.symm.sum_comp (fun x : Fin dA' × Fin dB' => ‖ψ ((1, x.1), (b, x.2))‖ ^ 2),
                Fintype.sum_prod_type]
          · exact Finset.sum_comm
        rw [heq0, heq1]
        conv_rhs =>
          rw [Fintype.sum_prod_type]
          simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
      rw [hsum1, Complex.ofReal_one]
    have hsec3 := sec3_fuchs_caves_and_polar_matching dB dC U0 U1
    have hG_psd : G.PosSemidef := hsec3.2.1
    obtain ⟨UB, hUB, hX_eq⟩ := hsec3.2.2.2.1
    have hEF_G : entanglementOfFormation (marginalAB (pureProj ψ)) ≤ vnEntropy G := by
      obtain ⟨_, _, _, _, _, hEF, _, _⟩ := hsec3.2.2.2.2
      rw [← hrhoAB]
      exact hEF hG_tr
    let X : Matrix (Fin 2) (Fin dB) ℂ := fun i j =>
      let b : Fin dB → ℂ := fun m => UB m j
      let Pi := if i.val = 0 then P0 else P1
      (Real.sqrt (star b ⬝ᵥ (Pi *ᵥ b)).re : ℂ)
    have hXX : X * Xᴴ = G := hX_eq
    have hUB_mul : UB * UBᴴ = 1 := unitary_mul_conjTranspose_eq_one hUB
    let T : Matrix (Fin 2 × Fin dA') (Fin dB × Fin dB') ℂ := fun p q =>
      ∑ m : Fin dB, star (UB m q.1) * ψ ((p.1, p.2), (m, q.2))
    have hTT : T * Tᴴ = ptraceR (pureProj ψ) := by
      ext p1 p2
      rw [Matrix.mul_apply]
      simp_rw [Matrix.conjTranspose_apply]
      simp only [T, ptraceR, pureProj, Fintype.sum_prod_type, star_sum, star_mul', star_star]
      rw [Finset.sum_comm]
      calc ∑ b' : Fin dB', ∑ j : Fin dB,
            (∑ m1 : Fin dB, star (UB m1 j) * ψ (p1, (m1, b'))) *
              ∑ m2 : Fin dB, UB m2 j * star (ψ (p2, (m2, b')))
          = ∑ b' : Fin dB', ∑ m : Fin dB, ψ (p1, (m, b')) * star (ψ (p2, (m, b'))) :=
            Finset.sum_congr rfl fun b' _ =>
              sum_conj_unitary_mul hUB_mul (fun m => ψ (p1, (m, b'))) (fun m => ψ (p2, (m, b')))
        _ = ∑ m : Fin dB, ∑ b' : Fin dB', ψ (p1, (m, b')) * star (ψ (p2, (m, b'))) :=
            Finset.sum_comm
    let Tij : Fin 2 → Fin dB → Matrix (Fin dA') (Fin dB') ℂ := fun i j a' b' => T (i, a') (j, b')
    let vij : Fin 2 → Fin dB → Fin dA' × Fin dB' → ℂ := fun i j p => T (i, p.1) (j, p.2)
    let q : Fin 2 → Fin dB → ℝ := fun i j => ∑ p : Fin dA' × Fin dB', ‖vij i j p‖ ^ 2
    have hq_nn : ∀ i j, 0 ≤ q i j := fun i j => Finset.sum_nonneg fun p _ => sq_nonneg _
    have hq_eq_quad : ∀ i j,
        q i j = (star (fun m => UB m j) ⬝ᵥ ((if i.val = 0 then P0 else P1) *ᵥ fun m => UB m j)).re := by
      intro i j
      let b : Fin dB → ℂ := fun m => UB m j
      let Ui : Matrix (Fin dB) (Fin dC) ℂ := if i.val = 0 then U0 else U1
      have hPi : (if i.val = 0 then P0 else P1) = Ui * Uiᴴ := by
        fin_cases i <;> rfl
      rw [hPi, quadForm_mul_conjTranspose Ui b]
      have hvec : ∀ c : Fin dC, ‖vij i j (eC.symm c)‖ = ‖(Uiᴴ *ᵥ b) c‖ := by
        intro c
        have hconj : star (vij i j (eC.symm c)) = (Uiᴴ *ᵥ b) c := by
          fin_cases i
          · change star (∑ m : Fin dB, star (UB m j) * U0 m c) = ∑ m : Fin dB, star (U0 m c) * UB m j
            rw [star_sum]
            refine Finset.sum_congr rfl fun m _ => by rw [star_mul', star_star, mul_comm]
          · change star (∑ m : Fin dB, star (UB m j) * U1 m c) = ∑ m : Fin dB, star (U1 m c) * UB m j
            rw [star_sum]
            refine Finset.sum_congr rfl fun m _ => by rw [star_mul', star_star, mul_comm]
        rw [← norm_star, hconj]
      dsimp only [q]
      rw [← eC.symm.sum_comp (fun p : Fin dA' × Fin dB' => ‖vij i j p‖ ^ 2)]
      exact Finset.sum_congr rfl fun c _ => by rw [hvec c]
    have hsum_v : ∑ i : Fin 2, ∑ j : Fin dB, pureProj (vij i j) = marginalA'B' (pureProj ψ) := by
      ext p1 p2
      simp only [Matrix.sum_apply, pureProj, vij, T, marginalA'B', star_sum, star_mul', star_star]
      refine Finset.sum_congr rfl fun i _ =>
        sum_conj_unitary_mul hUB_mul (fun m => ψ ((i, p1.1), (m, p1.2)))
          (fun m => ψ ((i, p2.1), (m, p2.2)))
    have hq_sum : ∑ i : Fin 2, ∑ j : Fin dB, q i j = 1 := by
      have h1 : ((∑ i : Fin 2, ∑ j : Fin dB, q i j : ℝ) : ℂ) = 1 := by
        simp only [Complex.ofReal_sum]
        have htr : ∑ i : Fin 2, ∑ j : Fin dB, (pureProj (vij i j)).trace =
            (marginalA'B' (pureProj ψ)).trace := by
          rw [← hsum_v, Matrix.trace_sum]
          exact Finset.sum_congr rfl fun i _ => (Matrix.trace_sum _ _).symm
        simp_rw [pureProj_trace] at htr
        rw [htr, marginalA'B'_trace, (pureProj_isDensityMatrix hψ).2]
      exact Complex.ofReal_injective h1
    have hq_pos_ex : ∃ i0 : Fin 2, ∃ j0 : Fin dB, 0 < q i0 j0 := by
      by_contra hno; push Not at hno
      have h0 : ∑ i : Fin 2, ∑ j : Fin dB, q i j = 0 :=
        Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => le_antisymm (hno i j) (hq_nn i j)
      linarith
    obtain ⟨i0, j0, hq0⟩ := hq_pos_ex
    let vhat : Fin 2 → Fin dB → Fin dA' × Fin dB' → ℂ := fun i j =>
      if 0 < q i j then ((Real.sqrt (q i j))⁻¹ : ℂ) • vij i j
      else ((Real.sqrt (q i0 j0))⁻¹ : ℂ) • vij i0 j0
    have hvhat_unit : ∀ i j, isUnitVec (vhat i j) := by
      intro i j
      unfold isUnitVec vhat
      split_ifs with hqij
      · simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, ← Finset.mul_sum]
        rw [inv_pow, Real.sq_sqrt (le_of_lt hqij), inv_mul_cancel₀ (ne_of_gt hqij)]
      · simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, ← Finset.mul_sum]
        rw [inv_pow, Real.sq_sqrt (le_of_lt hq0), inv_mul_cancel₀ (ne_of_gt hq0)]
    have hvij_zero : ∀ i j, ¬ 0 < q i j → vij i j = 0 := by
      intro i j hnq
      have h0 : q i j = 0 := le_antisymm (not_lt.mp hnq) (hq_nn i j)
      ext p
      have hp0 : ‖vij i j p‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg _).mp h0 p (Finset.mem_univ p)
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (vij i j p)])
    let τ : Fin 2 → Fin dB → Matrix (Fin dA') (Fin dA') ℂ := fun i j =>
      ptraceR (pureProj (vhat i j))
    have hτ_dm : ∀ i j, IsDensityMatrix (τ i j) := fun i j =>
      ptraceR_isDensityMatrix (pureProj_isDensityMatrix (hvhat_unit i j))
    have hEF_A'B' : entanglementOfFormation (marginalA'B' (pureProj ψ)) ≤
        ∑ i : Fin 2, ∑ j : Fin dB, q i j * vnEntropy (τ i j) := by
      let e := finProdFinEquiv (m := 2) (n := dB)
      have hdec : IsPureDecomp (marginalA'B' (pureProj ψ)) (2 * dB)
          (fun r => q (e.symm r).1 (e.symm r).2) (fun r => vhat (e.symm r).1 (e.symm r).2) := by
        refine ⟨fun r => hq_nn _ _, ?_, fun r => hvhat_unit _ _, ?_⟩
        · rw [e.symm.sum_comp (fun x : Fin 2 × Fin dB => q x.1 x.2), Fintype.sum_prod_type]
          exact hq_sum
        · rw [e.symm.sum_comp (fun x : Fin 2 × Fin dB => (q x.1 x.2 : ℂ) • pureProj (vhat x.1 x.2)),
              Fintype.sum_prod_type, ← hsum_v]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          by_cases hqij : 0 < q i j
          · simp only [vhat, hqij, ↓reduceIte, pureProj_smul, norm_inv, Complex.norm_real,
              Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (le_of_lt hqij),
              smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt hqij), Complex.ofReal_one,
              one_smul]
          · have hq0' : q i j = 0 := le_antisymm (not_lt.mp hqij) (hq_nn i j)
            have hv0 : vij i j = 0 := hvij_zero i j hqij
            ext p1 p2; simp [hq0', hv0, pureProj]
      have hle := entanglementOfFormation_le_of_isPureDecomp hdec
      rw [e.symm.sum_comp (fun x : Fin 2 × Fin dB => q x.1 x.2 * vnEntropy (τ x.1 x.2)),
          Fintype.sum_prod_type] at hle
      exact hle
    have hTij_mul : ∀ i j,
        Tij i j * (Tij i j)ᴴ = if 0 < q i j then (q i j : ℂ) • τ i j else 0 := by
      intro i j
      by_cases hqij : 0 < q i j
      · simp only [hqij, ↓reduceIte]
        have h1 : (q i j : ℂ) • pureProj (vhat i j) = pureProj (vij i j) := by
          simp only [vhat, hqij, ↓reduceIte, pureProj_smul, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (le_of_lt hqij),
            smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt hqij), Complex.ofReal_one,
            one_smul]
        ext a1' a2'
        have h2 : ((q i j : ℂ) • τ i j) a1' a2' = (ptraceR (pureProj (vij i j))) a1' a2' := by
          rw [← h1]
          simp [τ, ptraceR, Finset.mul_sum]
        rw [h2]
        rfl
      · simp only [hqij, ↓reduceIte]
        have hv0 : vij i j = 0 := hvij_zero i j hqij
        ext a1' a2'
        rw [Matrix.mul_apply]
        simp_rw [Matrix.conjTranspose_apply]
        simp only [Tij, Matrix.zero_apply]
        refine Finset.sum_eq_zero fun b' _ => ?_
        have h0 := congrFun hv0 (a1', b')
        simp [vij] at h0
        simp [h0]
    let Y : ℝ → Matrix (Fin 2) (Fin dB) ℂ := fun r i j =>
      (schattenNorm (2 * r) (Tij i j) : ℂ)
    let Mr : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun r => Y r * (Y r)ᴴ
    have hY_sq : ∀ (r : ℝ), 1 ≤ r → ∀ i j,
        (schattenNorm (2 * r) (Tij i j)) ^ 2 =
          if 0 < q i j then
            q i j * (∑ a' : Fin dA', (max 0 (hermEigenvalues (τ i j) a')) ^ r) ^ (1 / r)
          else 0 := by
      intro r hr i j
      rw [schattenNorm_two_mul_sq (Tij i j) hr, hTij_mul i j]
      by_cases hqij : 0 < q i j
      · simp only [hqij, ↓reduceIte]
        rw [hermEigenvalues_smul_pos (hτ_dm i j).1 hqij]
        have hmax : ∑ a' : Fin dA', (max 0 (hermEigenvalues (τ i j) a')) ^ r =
            ∑ a' : Fin dA', (hermEigenvalues (τ i j) a') ^ r :=
          Finset.sum_congr rfl fun a' _ => by rw [max_zero_hermEigenvalues (hτ_dm i j).1]
        rw [hmax, Real.mul_rpow (Real.rpow_nonneg (le_of_lt hqij) r)
            (Finset.sum_nonneg fun a' _ => Real.rpow_nonneg (hermEigenvalues_nonneg (hτ_dm i j).1 a') r),
            ← Real.rpow_mul (le_of_lt hqij), mul_one_div_cancel (by linarith : r ≠ 0), Real.rpow_one]
      · simp only [hqij, ↓reduceIte]
        have h0 : ∀ a' : Fin dA', hermEigenvalues (0 : Matrix (Fin dA') (Fin dA') ℂ) a' = 0 := by
          intro a'
          have htr := trace_re_eq_sum_hermEigenvalues (Matrix.PosSemidef.zero (n := Fin dA')).isHermitian
          simp only [Matrix.trace_zero, Complex.zero_re] at htr
          exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
            hermEigenvalues_nonneg Matrix.PosSemidef.zero k).mp htr.symm a' (Finset.mem_univ a')
        simp_rw [h0, Real.zero_rpow (by linarith : r ≠ 0), Finset.sum_const_zero,
          Real.zero_rpow (by positivity : (1 / r : ℝ) ≠ 0)]
    have hY_nonneg : ∀ r i j, 0 ≤ schattenNorm (2 * r) (Tij i j) := fun r i j => by
      unfold schattenNorm
      exact Real.rpow_nonneg (Finset.sum_nonneg fun b' _ => Real.rpow_nonneg (le_max_left _ _) _) _
    have hY_eq_sqrt : ∀ (r : ℝ), 1 ≤ r → ∀ i j,
        schattenNorm (2 * r) (Tij i j) =
          if 0 < q i j then
            Real.sqrt (q i j * (∑ a' : Fin dA', (max 0 (hermEigenvalues (τ i j) a')) ^ r) ^ (1 / r))
          else 0 := by
      intro r hr i j
      have hsq := hY_sq r hr i j
      rw [← Real.sqrt_sq (hY_nonneg r i j), hsq]
      split_ifs <;> simp
    have hMr_tr_re : ∀ r : ℝ,
        (Mr r).trace.re = ∑ i : Fin 2, ∑ j : Fin dB, (schattenNorm (2 * r) (Tij i j)) ^ 2 := by
      intro r
      have htrC : (Mr r).trace =
          ((∑ i : Fin 2, ∑ j : Fin dB, (schattenNorm (2 * r) (Tij i j)) ^ 2 : ℝ) : ℂ) := by
        rw [Matrix.trace]
        simp only [Matrix.diag_apply, Mr, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.mul_apply]
        simp_rw [Matrix.conjTranspose_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Y, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, sq]
      rw [htrC, Complex.ofReal_re]
    have hMr_psd_tr : ∀ r : ℝ, 1 ≤ r → (Mr r).PosSemidef ∧ (Mr r).trace.re ≤ 1 := by
      intro r hr
      refine ⟨Matrix.posSemidef_self_mul_conjTranspose (Y r), ?_⟩
      rw [hMr_tr_re r]
      calc ∑ i : Fin 2, ∑ j : Fin dB, (schattenNorm (2 * r) (Tij i j)) ^ 2
          ≤ ∑ i : Fin 2, ∑ j : Fin dB, q i j := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            rw [hY_sq r hr i j]
            split_ifs with hqij
            · have hsum_le1 : ∑ a' : Fin dA', (max 0 (hermEigenvalues (τ i j) a')) ^ r ≤ 1 := by
                have htr1 : ∑ a' : Fin dA', hermEigenvalues (τ i j) a' = 1 := by
                  rw [← trace_re_eq_sum_hermEigenvalues (hτ_dm i j).1.isHermitian, (hτ_dm i j).2]
                  simp
                rw [← htr1]
                refine Finset.sum_le_sum fun a' _ => ?_
                rw [max_zero_hermEigenvalues (hτ_dm i j).1 a']
                have ha0 := hermEigenvalues_nonneg (hτ_dm i j).1 a'
                have ha1 : hermEigenvalues (τ i j) a' ≤ 1 := by
                  have h := hermEigenvalues_le_trace_re (hτ_dm i j).1 a'
                  rw [(hτ_dm i j).2] at h; simpa using h
                by_cases h0 : hermEigenvalues (τ i j) a' = 0
                · rw [h0, Real.zero_rpow (by linarith)]
                · have hap : 0 < hermEigenvalues (τ i j) a' := lt_of_le_of_ne ha0 (Ne.symm h0)
                  simpa using Real.rpow_le_rpow_of_exponent_ge hap ha1 hr
              have hrpow_le1 : (∑ a' : Fin dA', (max 0 (hermEigenvalues (τ i j) a')) ^ r) ^ (1 / r) ≤ 1 := by
                calc (∑ a' : Fin dA', (max 0 (hermEigenvalues (τ i j) a')) ^ r) ^ (1 / r)
                    ≤ (1 : ℝ) ^ (1 / r) :=
                      Real.rpow_le_rpow
                        (Finset.sum_nonneg fun a' _ => Real.rpow_nonneg (le_max_left _ _) _)
                        hsum_le1 (by positivity)
                  _ = 1 := Real.one_rpow _
              nlinarith
            · exact hq_nn i j
        _ = 1 := hq_sum
    have hY_lim : ∀ i j,
        Tendsto (fun r => Y r i j) (nhdsWithin 1 (Set.Ioi 1)) (nhds (X i j)) := by
      intro i j
      have hX_eq_sqrt : X i j = (Real.sqrt (q i j) : ℂ) := by
        simp [X, hq_eq_quad i j]
      rw [hX_eq_sqrt]
      refine (Complex.continuous_ofReal.tendsto _).comp ?_
      by_cases hqij : 0 < q i j
      · have hbranch := eq49_branch_renyi_right_deriv dA' (τ i j) (hτ_dm i j)
        have hS_lim : Tendsto
            (fun r : ℝ => (∑ a' : Fin dA', (max 0 (hermEigenvalues (τ i j) a')) ^ r) ^ (1 / r))
            (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) := by
          have hsub : Tendsto
              (fun r : ℝ => (∑ a' : Fin dA', (max 0 (hermEigenvalues (τ i j) a')) ^ r) ^ (1 / r) - 1)
              (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
            have hmul := hbranch.mul
              (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.sub_const (1 : ℝ)))
            simp only [sub_self, mul_zero] at hmul
            refine hmul.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with r hr
            have hne : r - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hr)
            exact div_mul_cancel₀ _ hne
          simpa using hsub.add_const 1
        have hsqrt_lim := (Real.continuous_sqrt.tendsto (q i j)).comp
          (by simpa [mul_one] using hS_lim.const_mul (q i j))
        refine hsqrt_lim.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with r hr
        rw [hY_eq_sqrt r (le_of_lt hr) i j]
        simp [hqij]
      · have hq0' : q i j = 0 := le_antisymm (not_lt.mp hqij) (hq_nn i j)
        rw [hq0', Real.sqrt_zero]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with r hr
        rw [hY_eq_sqrt r (le_of_lt hr) i j]
        simp [hqij]
    have hMr_lim : ∀ a b : Fin 2,
        Tendsto (fun r => Mr r a b) (nhdsWithin 1 (Set.Ioi 1)) (nhds (G a b)) := by
      intro a b
      rw [← hXX]
      have hMr_ab : ∀ r, Mr r a b = ∑ j : Fin dB, Y r a j * star (Y r b j) := by
        intro r; dsimp only [Mr]; rw [Matrix.mul_apply]; simp_rw [Matrix.conjTranspose_apply]
      have hXX_ab : (X * Xᴴ) a b = ∑ j : Fin dB, X a j * star (X b j) := by
        rw [Matrix.mul_apply]; simp_rw [Matrix.conjTranspose_apply]
      simp_rw [hMr_ab, hXX_ab]
      exact tendsto_finsetSum _ fun j _ =>
        (hY_lim a j).mul ((continuous_star.tendsto _).comp (hY_lim b j))
    have hVuong_ineq : ∀ r : ℝ, 1 < r →
        ((∑ a : Fin 2 × Fin dA', (max 0 (hermEigenvalues (ptraceR (pureProj ψ)) a)) ^ r) - 1) / (r - 1) ≤
        ((∑ a : Fin 2, (max 0 (hermEigenvalues (Mr r) a)) ^ r) - (Mr r).trace.re) / (r - 1) +
        ((Mr r).trace.re - 1) / (r - 1) := by
      intro r hr1
      have hr : 1 ≤ r := le_of_lt hr1
      have hV := (hVuong dA' dB' dB T).1 r hr
      have hV_sq : (schattenNorm (2 * r) T) ^ 2 ≤ (schattenNorm (2 * r) (Y r)) ^ 2 := by
        have hnn1 : 0 ≤ schattenNorm (2 * r) T := by
          unfold schattenNorm
          exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (le_max_left _ _) _) _
        exact pow_le_pow_left₀ hnn1 hV 2
      rw [schattenNorm_two_mul_sq T hr, schattenNorm_two_mul_sq (Y r) hr, hTT] at hV_sq
      have hL_psd : (ptraceR (pureProj ψ)).PosSemidef := ptraceR_posSemidef (pureProj_posSemidef ψ)
      have hR_psd : (Mr r).PosSemidef := (hMr_psd_tr r hr).1
      have hsum_le : ∑ a : Fin 2 × Fin dA', (hermEigenvalues (ptraceR (pureProj ψ)) a) ^ r ≤
          ∑ a : Fin 2, (hermEigenvalues (Mr r) a) ^ r := by
        have hpow := Real.rpow_le_rpow
          (Real.rpow_nonneg
            (Finset.sum_nonneg fun a _ => Real.rpow_nonneg (hermEigenvalues_nonneg hL_psd a) r) _)
          hV_sq (by linarith : 0 ≤ r)
        rw [← Real.rpow_mul
              (Finset.sum_nonneg fun a _ => Real.rpow_nonneg (hermEigenvalues_nonneg hL_psd a) r),
            ← Real.rpow_mul
              (Finset.sum_nonneg fun a _ => Real.rpow_nonneg (hermEigenvalues_nonneg hR_psd a) r),
            one_div_mul_cancel (by linarith : r ≠ 0), Real.rpow_one, Real.rpow_one] at hpow
        exact hpow
      have hmaxL : ∑ a : Fin 2 × Fin dA', (max 0 (hermEigenvalues (ptraceR (pureProj ψ)) a)) ^ r =
          ∑ a : Fin 2 × Fin dA', (hermEigenvalues (ptraceR (pureProj ψ)) a) ^ r :=
        Finset.sum_congr rfl fun a _ => by rw [max_zero_hermEigenvalues hL_psd a]
      have hmaxR : ∑ a : Fin 2, (max 0 (hermEigenvalues (Mr r) a)) ^ r =
          ∑ a : Fin 2, (hermEigenvalues (Mr r) a) ^ r :=
        Finset.sum_congr rfl fun a _ => by rw [max_zero_hermEigenvalues hR_psd a]
      rw [hmaxL, hmaxR]
      have hdiv : 0 < r - 1 := sub_pos.mpr hr1
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hdiv)
      linarith
    have hLHS_lim : Tendsto
        (fun r : ℝ =>
          ((∑ a : Fin 2 × Fin dA', (max 0 (hermEigenvalues (ptraceR (pureProj ψ)) a)) ^ r) - 1) / (r - 1))
        (nhdsWithin 1 (Set.Ioi 1)) (nhds (- vnEntropy (ptraceR (pureProj ψ)))) :=
      trace_rpow_right_deriv (ptraceR_isDensityMatrix (pureProj_isDensityMatrix hψ))
    have hRHS1_lim := eq48_two_by_two_right_deriv Mr G hMr_psd_tr hG_psd hMr_lim
    have hRHS2_lim : Tendsto
        (fun r : ℝ => ((Mr r).trace.re - 1) / (r - 1))
        (nhdsWithin 1 (Set.Ioi 1))
        (nhds (- ∑ i : Fin 2, ∑ j : Fin dB, q i j * vnEntropy (τ i j))) := by
      have hterm_lim : ∀ i j,
          Tendsto
            (fun r : ℝ =>
              if 0 < q i j then
                q i j * (((∑ a' : Fin dA', (max 0 (hermEigenvalues (τ i j) a')) ^ r) ^ (1 / r) - 1) / (r - 1))
              else 0)
            (nhdsWithin 1 (Set.Ioi 1))
            (nhds (-(q i j * vnEntropy (τ i j)))) := by
        intro i j
        by_cases hqij : 0 < q i j
        · simp only [hqij, ↓reduceIte]
          have h := (eq49_branch_renyi_right_deriv dA' (τ i j) (hτ_dm i j)).const_mul (q i j)
          simpa [mul_neg] using h
        · have hq0' : q i j = 0 := le_antisymm (not_lt.mp hqij) (hq_nn i j)
          simp only [hqij, ↓reduceIte]
          rw [hq0', zero_mul, neg_zero]
          exact tendsto_const_nhds
      have hsum_lim : Tendsto
          (fun r : ℝ => ∑ i : Fin 2, ∑ j : Fin dB,
            if 0 < q i j then
              q i j * (((∑ a' : Fin dA', (max 0 (hermEigenvalues (τ i j) a')) ^ r) ^ (1 / r) - 1) / (r - 1))
            else 0)
          (nhdsWithin 1 (Set.Ioi 1))
          (nhds (- ∑ i : Fin 2, ∑ j : Fin dB, q i j * vnEntropy (τ i j))) := by
        have h := tendsto_finsetSum Finset.univ fun i _ =>
          tendsto_finsetSum Finset.univ fun j _ => hterm_lim i j
        simpa [Finset.sum_neg_distrib] using h
      refine hsum_lim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr1
      have hnum : (Mr r).trace.re - 1 =
          ∑ i : Fin 2, ∑ j : Fin dB, ((schattenNorm (2 * r) (Tij i j)) ^ 2 - q i j) := by
        rw [hMr_tr_re r]
        conv_lhs => rw [← hq_sum]
        simp_rw [← Finset.sum_sub_distrib]
      rw [hnum]
      simp_rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hY_sq r (le_of_lt hr1) i j]
      by_cases hqij : 0 < q i j
      · simp only [hqij, ↓reduceIte]
        ring
      · have hq0' : q i j = 0 := le_antisymm (not_lt.mp hqij) (hq_nn i j)
        simp only [hqij, ↓reduceIte]
        rw [hq0', sub_self, zero_div]
    have hlim_le' : - vnEntropy (ptraceR (pureProj ψ)) ≤
        - vnEntropy G + (- ∑ i : Fin 2, ∑ j : Fin dB, q i j * vnEntropy (τ i j)) := by
      refine le_of_tendsto_of_tendsto hLHS_lim (hRHS1_lim.add hRHS2_lim) ?_
      filter_upwards [self_mem_nhdsWithin] with r hr1
      exact hVuong_ineq r hr1
    linarith [hlim_le', hEF_G, hEF_A'B']

/-- **Theorem 1.1(1):** Mixed-state strong superadditivity of entanglement of formation (`dA ≤ 2`). -/
theorem thm1_1_mixed_strong_superadditivity (hVuong : VuongTwoRowCompression)
    (dA dB dA' dB' : ℕ)
    (ρ : Matrix ((Fin dA × Fin dA') × (Fin dB × Fin dB'))
                ((Fin dA × Fin dA') × (Fin dB × Fin dB')) ℂ)
    (hdA : dA ≤ 2) (hρ : IsDensityMatrix ρ) :
    entanglementOfFormation (marginalAB ρ) + entanglementOfFormation (marginalA'B' ρ) ≤
      entanglementOfFormation ρ := by
  refine le_csInf (entanglementOfFormation_nonempty hρ) ?_
  rintro v ⟨k, t, ψ, ⟨ht_nn, ht_sum, hψ_unit, hsum⟩, rfl⟩
  have hmAB : marginalAB ρ = ∑ j : Fin k, (t j : ℂ) • marginalAB (pureProj (ψ j)) := by
    rw [← hsum, marginalAB_sum_smul]
  have hmA'B' : marginalA'B' ρ = ∑ j : Fin k, (t j : ℂ) • marginalA'B' (pureProj (ψ j)) := by
    rw [← hsum, marginalA'B'_sum_smul]
  have hconv1 : entanglementOfFormation (marginalAB ρ) ≤
      ∑ j : Fin k, t j * entanglementOfFormation (marginalAB (pureProj (ψ j))) := by
    rw [hmAB]
    exact entanglementOfFormation_convex t (fun j => marginalAB (pureProj (ψ j))) ht_nn ht_sum
      (fun j => marginalAB_isDensityMatrix (pureProj_isDensityMatrix (hψ_unit j)))
  have hconv2 : entanglementOfFormation (marginalA'B' ρ) ≤
      ∑ j : Fin k, t j * entanglementOfFormation (marginalA'B' (pureProj (ψ j))) := by
    rw [hmA'B']
    exact entanglementOfFormation_convex t (fun j => marginalA'B' (pureProj (ψ j))) ht_nn ht_sum
      (fun j => marginalA'B'_isDensityMatrix (pureProj_isDensityMatrix (hψ_unit j)))
  have hpure : ∑ j : Fin k,
      t j * (entanglementOfFormation (marginalAB (pureProj (ψ j))) +
             entanglementOfFormation (marginalA'B' (pureProj (ψ j)))) ≤
      ∑ j : Fin k, t j * vnEntropy (ptraceR (pureProj (ψ j))) :=
    Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left
        (prop41_pure_strong_superadditivity hVuong dA dB dA' dB' (ψ j) hdA (hψ_unit j)) (ht_nn j)
  simp_rw [mul_add, Finset.sum_add_distrib] at hpure
  linarith

/-- **Theorem 1.1(2):** Strong additivity of entanglement of formation (`dA ≤ 2`). -/
theorem thm1_2_strong_additivity (hVuong : VuongTwoRowCompression)
    (dA dB dA' dB' : ℕ)
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
    (σ : Matrix (Fin dA' × Fin dB') (Fin dA' × Fin dB') ℂ)
    (hdA : dA ≤ 2) (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    entanglementOfFormation (bipartiteTensor ρ σ) =
      entanglementOfFormation ρ + entanglementOfFormation σ := by
  apply le_antisymm
  · exact entanglementOfFormation_subadd hρ hσ
  · have hsup := thm1_1_mixed_strong_superadditivity hVuong dA dB dA' dB'
      (bipartiteTensor ρ σ) hdA (bipartiteTensor_isDensityMatrix hρ hσ)
    rw [marginalAB_bipartiteTensor ρ hσ.2, marginalA'B'_bipartiteTensor hρ.2 σ] at hsup
    exact hsup

private def trivialOneState : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ := fun _ _ => 1

private lemma trivialOneState_isDensityMatrix : IsDensityMatrix trivialOneState := by
  refine ⟨?_, ?_⟩
  · have h1 : trivialOneState = pureProj (fun _ : Fin 1 × Fin 1 => (1 : ℂ)) := by
      ext p q; simp [trivialOneState, pureProj]
    rw [h1]
    exact pureProj_posSemidef _
  · change ∑ p : Fin 1 × Fin 1, (1 : ℂ) = 1
    rw [Fintype.sum_prod_type]
    simp

private lemma entanglementOfFormation_bipartiteTensorFin_unit_left {dA dB : ℕ}
    (ω : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    entanglementOfFormation (bipartiteTensorFin trivialOneState ω) =
      entanglementOfFormation ω := by
  rw [entanglementOfFormation_bipartiteTensorFin]
  have heq : bipartiteTensor trivialOneState ω =
      Matrix.reindex ((Equiv.uniqueProd (Fin dA) (Fin 1)).symm.prodCongr
                      (Equiv.uniqueProd (Fin dB) (Fin 1)).symm)
        ((Equiv.uniqueProd (Fin dA) (Fin 1)).symm.prodCongr
         (Equiv.uniqueProd (Fin dB) (Fin 1)).symm) ω := by
    ext ⟨p1, p2⟩ ⟨q1, q2⟩
    simp [bipartiteTensor, trivialOneState, Equiv.prodCongr_symm, Equiv.prodCongr_apply]
  rw [heq]
  exact entanglementOfFormation_reindex _ _ ω

private lemma entanglementOfFormation_bipartiteTensorFin_unit_right {dA dB : ℕ}
    (ω : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    entanglementOfFormation (bipartiteTensorFin ω trivialOneState) =
      entanglementOfFormation ω := by
  rw [entanglementOfFormation_bipartiteTensorFin, entanglementOfFormation_bipartiteTensor_comm,
      ← entanglementOfFormation_bipartiteTensorFin]
  exact entanglementOfFormation_bipartiteTensorFin_unit_left ω

private lemma entanglementOfFormation_bipartiteTensorFin_comm {dA dB dA' dB' : ℕ}
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
    (σ : Matrix (Fin dA' × Fin dB') (Fin dA' × Fin dB') ℂ) :
    entanglementOfFormation (bipartiteTensorFin ρ σ) =
      entanglementOfFormation (bipartiteTensorFin σ ρ) := by
  rw [entanglementOfFormation_bipartiteTensorFin, entanglementOfFormation_bipartiteTensorFin]
  exact entanglementOfFormation_bipartiteTensor_comm ρ σ

private lemma entanglementOfFormation_bipartiteTensorFin_assoc {d1 d2 d3 e1 e2 e3 : ℕ}
    (A : Matrix (Fin d1 × Fin e1) (Fin d1 × Fin e1) ℂ)
    (B : Matrix (Fin d2 × Fin e2) (Fin d2 × Fin e2) ℂ)
    (C : Matrix (Fin d3 × Fin e3) (Fin d3 × Fin e3) ℂ) :
    entanglementOfFormation (bipartiteTensorFin (bipartiteTensorFin A B) C) =
      entanglementOfFormation (bipartiteTensorFin A (bipartiteTensorFin B C)) := by
  let fA : Fin (d1 * d2 * d3) ≃ Fin (d1 * (d2 * d3)) :=
    finProdFinEquiv.symm.trans ((finProdFinEquiv.symm.prodCongr (Equiv.refl _)).trans
      ((Equiv.prodAssoc _ _ _).trans (((Equiv.refl _).prodCongr finProdFinEquiv).trans finProdFinEquiv)))
  let fB : Fin (e1 * e2 * e3) ≃ Fin (e1 * (e2 * e3)) :=
    finProdFinEquiv.symm.trans ((finProdFinEquiv.symm.prodCongr (Equiv.refl _)).trans
      ((Equiv.prodAssoc _ _ _).trans (((Equiv.refl _).prodCongr finProdFinEquiv).trans finProdFinEquiv)))
  have heq : bipartiteTensorFin A (bipartiteTensorFin B C) =
      Matrix.reindex (fA.prodCongr fB) (fA.prodCongr fB)
        (bipartiteTensorFin (bipartiteTensorFin A B) C) := by
    ext p q
    simp [bipartiteTensorFin, fA, fB, mul_assoc]
  rw [heq]
  exact (entanglementOfFormation_reindex fA fB _).symm

private lemma entanglementOfFormation_bipartiteTensorFin_swap12 {d1 d2 d3 e1 e2 e3 : ℕ}
    (A : Matrix (Fin d1 × Fin e1) (Fin d1 × Fin e1) ℂ)
    (B : Matrix (Fin d2 × Fin e2) (Fin d2 × Fin e2) ℂ)
    (C : Matrix (Fin d3 × Fin e3) (Fin d3 × Fin e3) ℂ) :
    entanglementOfFormation (bipartiteTensorFin A (bipartiteTensorFin B C)) =
      entanglementOfFormation (bipartiteTensorFin B (bipartiteTensorFin A C)) := by
  let gA : Fin (d1 * (d2 * d3)) ≃ Fin (d2 * (d1 * d3)) :=
    finProdFinEquiv.symm.trans (((Equiv.refl _).prodCongr finProdFinEquiv.symm).trans
      ((Equiv.prodAssoc _ _ _).symm.trans
        (((Equiv.prodComm _ _).prodCongr (Equiv.refl _)).trans
          ((Equiv.prodAssoc _ _ _).trans
            (((Equiv.refl _).prodCongr finProdFinEquiv).trans finProdFinEquiv)))))
  let gB : Fin (e1 * (e2 * e3)) ≃ Fin (e2 * (e1 * e3)) :=
    finProdFinEquiv.symm.trans (((Equiv.refl _).prodCongr finProdFinEquiv.symm).trans
      ((Equiv.prodAssoc _ _ _).symm.trans
        (((Equiv.prodComm _ _).prodCongr (Equiv.refl _)).trans
          ((Equiv.prodAssoc _ _ _).trans
            (((Equiv.refl _).prodCongr finProdFinEquiv).trans finProdFinEquiv)))))
  have heq : bipartiteTensorFin B (bipartiteTensorFin A C) =
      Matrix.reindex (gA.prodCongr gB) (gA.prodCongr gB)
        (bipartiteTensorFin A (bipartiteTensorFin B C)) := by
    ext ⟨p1, p2⟩ ⟨q1, q2⟩
    simp only [bipartiteTensorFin, Matrix.reindex_apply, Matrix.submatrix_apply, gA, gB,
      Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply, Equiv.symm_trans_apply,
      Equiv.symm_symm, Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply, Equiv.prodComm_symm,
      Equiv.prodComm_apply, Equiv.refl_symm, Equiv.refl_apply, Equiv.symm_apply_apply,
      Prod.fst_swap, Prod.snd_swap, Prod.map_fst, Prod.map_snd]
    ring
  rw [heq]
  exact (entanglementOfFormation_reindex gA gB _).symm

private lemma entanglementOfFormation_bipartiteTensorFin_assoc_right {d1 d2 d3 d4 e1 e2 e3 e4 : ℕ}
    (A : Matrix (Fin d1 × Fin e1) (Fin d1 × Fin e1) ℂ)
    (B : Matrix (Fin d2 × Fin e2) (Fin d2 × Fin e2) ℂ)
    (C : Matrix (Fin d3 × Fin e3) (Fin d3 × Fin e3) ℂ)
    (D : Matrix (Fin d4 × Fin e4) (Fin d4 × Fin e4) ℂ) :
    entanglementOfFormation (bipartiteTensorFin A (bipartiteTensorFin (bipartiteTensorFin B C) D)) =
      entanglementOfFormation (bipartiteTensorFin A (bipartiteTensorFin B (bipartiteTensorFin C D))) := by
  let fA : Fin (d2 * d3 * d4) ≃ Fin (d2 * (d3 * d4)) :=
    finProdFinEquiv.symm.trans ((finProdFinEquiv.symm.prodCongr (Equiv.refl _)).trans
      ((Equiv.prodAssoc _ _ _).trans (((Equiv.refl _).prodCongr finProdFinEquiv).trans finProdFinEquiv)))
  let fB : Fin (e2 * e3 * e4) ≃ Fin (e2 * (e3 * e4)) :=
    finProdFinEquiv.symm.trans ((finProdFinEquiv.symm.prodCongr (Equiv.refl _)).trans
      ((Equiv.prodAssoc _ _ _).trans (((Equiv.refl _).prodCongr finProdFinEquiv).trans finProdFinEquiv)))
  let hA : Fin (d1 * (d2 * d3 * d4)) ≃ Fin (d1 * (d2 * (d3 * d4))) :=
    finProdFinEquiv.symm.trans (((Equiv.refl _).prodCongr fA).trans finProdFinEquiv)
  let hB : Fin (e1 * (e2 * e3 * e4)) ≃ Fin (e1 * (e2 * (e3 * e4))) :=
    finProdFinEquiv.symm.trans (((Equiv.refl _).prodCongr fB).trans finProdFinEquiv)
  have heq : bipartiteTensorFin A (bipartiteTensorFin B (bipartiteTensorFin C D)) =
      Matrix.reindex (hA.prodCongr hB) (hA.prodCongr hB)
        (bipartiteTensorFin A (bipartiteTensorFin (bipartiteTensorFin B C) D)) := by
    ext p q
    simp [bipartiteTensorFin, hA, hB, fA, fB, mul_assoc]
  rw [heq]
  exact (entanglementOfFormation_reindex hA hB _).symm

private lemma entanglementOfFormation_pow_peel (hVuong : VuongTwoRowCompression)
    {dA dB dA' dB' : ℕ}
    {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    {σ : Matrix (Fin dA' × Fin dB') (Fin dA' × Fin dB') ℂ}
    (hdA : dA ≤ 2) (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    ∀ (n : ℕ) {dA'' dB'' : ℕ}
      (τ : Matrix (Fin dA'' × Fin dB'') (Fin dA'' × Fin dB'') ℂ),
      IsDensityMatrix τ →
      entanglementOfFormation
          (bipartiteTensorFin (bipartiteTensorPow (bipartiteTensorFin ρ σ) n) τ) =
        (n : ℝ) * entanglementOfFormation ρ +
          entanglementOfFormation (bipartiteTensorFin (bipartiteTensorPow σ n) τ)
  | 0, _, _, τ, _ => by
    have hL : entanglementOfFormation
        (bipartiteTensorFin (bipartiteTensorPow (bipartiteTensorFin ρ σ) 0) τ) =
        entanglementOfFormation τ :=
      entanglementOfFormation_bipartiteTensorFin_unit_left τ
    have hR : entanglementOfFormation
        (bipartiteTensorFin (bipartiteTensorPow σ 0) τ) =
        entanglementOfFormation τ :=
      entanglementOfFormation_bipartiteTensorFin_unit_left τ
    rw [hL, hR]
    simp
  | n + 1, _, _, τ, hτ => by
    have hρστ := bipartiteTensorFin_isDensityMatrix hρ (bipartiteTensorFin_isDensityMatrix hσ hτ)
    have hstep1 : entanglementOfFormation
        (bipartiteTensorFin (bipartiteTensorPow (bipartiteTensorFin ρ σ) (n + 1)) τ) =
        entanglementOfFormation
          (bipartiteTensorFin (bipartiteTensorPow (bipartiteTensorFin ρ σ) n)
            (bipartiteTensorFin ρ (bipartiteTensorFin σ τ))) := by
      change entanglementOfFormation
          (bipartiteTensorFin
            (bipartiteTensorFin (bipartiteTensorPow (bipartiteTensorFin ρ σ) n)
              (bipartiteTensorFin ρ σ)) τ) = _
      rw [entanglementOfFormation_bipartiteTensorFin_assoc,
          entanglementOfFormation_bipartiteTensorFin_assoc_right]
    rw [hstep1, entanglementOfFormation_pow_peel hVuong hdA hρ hσ n _ hρστ]
    have hstep2 : entanglementOfFormation
        (bipartiteTensorFin (bipartiteTensorPow σ n)
          (bipartiteTensorFin ρ (bipartiteTensorFin σ τ))) =
        entanglementOfFormation ρ +
          entanglementOfFormation (bipartiteTensorFin (bipartiteTensorPow σ (n + 1)) τ) := by
      rw [entanglementOfFormation_bipartiteTensorFin_swap12,
          entanglementOfFormation_bipartiteTensorFin,
          thm1_2_strong_additivity hVuong dA dB _ _ ρ _ hdA hρ
            (bipartiteTensorFin_isDensityMatrix (bipartiteTensorPow_isDensityMatrix hσ n)
              (bipartiteTensorFin_isDensityMatrix hσ hτ))]
      congr 1
      exact (entanglementOfFormation_bipartiteTensorFin_assoc (bipartiteTensorPow σ n) σ τ).symm
    rw [hstep2]
    push_cast
    ring

/-- **5. Theorem 1.1 (Strong Superadditivity of Entanglement of Formation and Exact Entanglement
Cost, Section 4).**
Parts (1)--(2) and Proposition 4.1 depend solely on `VuongTwoRowCompression`; part (3) combines
part (2) with `[HHT01, Theorem 1]` (`EntanglementCostRegularization`). -/
theorem thm1_strong_superadditivity_and_cost :
    VuongTwoRowCompression →
      -- Proposition 4.1 (pure-state strong superadditivity)
      (∀ (dA dB dA' dB' : ℕ) (ψ : (Fin dA × Fin dA') × (Fin dB × Fin dB') → ℂ),
        dA ≤ 2 → isUnitVec ψ →
        entanglementOfFormation (marginalAB (pureProj ψ)) +
          entanglementOfFormation (marginalA'B' (pureProj ψ)) ≤
            vnEntropy (ptraceR (pureProj ψ))) ∧
      -- Theorem 1.1(1) (mixed-state strong superadditivity)
      (∀ (dA dB dA' dB' : ℕ)
        (ρ : Matrix ((Fin dA × Fin dA') × (Fin dB × Fin dB'))
                    ((Fin dA × Fin dA') × (Fin dB × Fin dB')) ℂ),
        dA ≤ 2 → IsDensityMatrix ρ →
        entanglementOfFormation (marginalAB ρ) + entanglementOfFormation (marginalA'B' ρ) ≤
          entanglementOfFormation ρ) ∧
      -- Theorem 1.1(2) (strong additivity)
      (∀ (dA dB dA' dB' : ℕ)
        (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
        (σ : Matrix (Fin dA' × Fin dB') (Fin dA' × Fin dB') ℂ),
        dA ≤ 2 → IsDensityMatrix ρ → IsDensityMatrix σ →
        entanglementOfFormation (bipartiteTensor ρ σ) =
          entanglementOfFormation ρ + entanglementOfFormation σ) ∧
      -- Theorem 1.1(3) (exact entanglement cost via [HHT01])
      (∀ (ec : EntanglementCostRegularization) (dA dB dA' dB' : ℕ)
        (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
        (σ : Matrix (Fin dA' × Fin dB') (Fin dA' × Fin dB') ℂ),
        dA ≤ 2 → IsDensityMatrix ρ → IsDensityMatrix σ →
        ec.EC ρ = entanglementOfFormation ρ ∧
        ec.EC (bipartiteTensorFin ρ σ) = entanglementOfFormation ρ + ec.EC σ) := by
  intro hVuong
  refine ⟨prop41_pure_strong_superadditivity hVuong,
          thm1_1_mixed_strong_superadditivity hVuong,
          thm1_2_strong_additivity hVuong, ?_⟩
  intro ec dA dB dA' dB' ρ σ hdA hρ hσ
  constructor
  · have hpow_eq : ∀ n : ℕ,
        entanglementOfFormation (bipartiteTensorPow ρ (n + 1)) =
          ((n + 1 : ℕ) : ℝ) * entanglementOfFormation ρ := by
      intro n
      induction n with
      | zero =>
        change entanglementOfFormation (bipartiteTensorFin trivialOneState ρ) =
          ((0 + 1 : ℕ) : ℝ) * entanglementOfFormation ρ
        rw [entanglementOfFormation_bipartiteTensorFin_unit_left ρ]
        norm_num
      | succ n ih =>
        change entanglementOfFormation (bipartiteTensorFin (bipartiteTensorPow ρ (n + 1)) ρ) = _
        rw [entanglementOfFormation_bipartiteTensorFin_comm,
            entanglementOfFormation_bipartiteTensorFin,
            thm1_2_strong_additivity hVuong dA dB _ _ ρ _ hdA hρ
              (bipartiteTensorPow_isDensityMatrix hρ (n + 1)), ih]
        push_cast
        ring
    have hlim_const : Tendsto
        (fun n : ℕ => ((n + 1 : ℝ)⁻¹) * entanglementOfFormation (bipartiteTensorPow ρ (n + 1)))
        atTop (nhds (entanglementOfFormation ρ)) := by
      have hconst : (fun n : ℕ =>
          ((n + 1 : ℝ)⁻¹) * entanglementOfFormation (bipartiteTensorPow ρ (n + 1))) =
          fun _ => entanglementOfFormation ρ := by
        ext n
        rw [hpow_eq n]
        have hne : (n + 1 : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp [hne]
      rw [hconst]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique (ec.hEC_reg ρ hρ) hlim_const
  · have hpeel : ∀ n : ℕ,
        entanglementOfFormation (bipartiteTensorPow (bipartiteTensorFin ρ σ) (n + 1)) =
          ((n + 1 : ℕ) : ℝ) * entanglementOfFormation ρ +
            entanglementOfFormation (bipartiteTensorPow σ (n + 1)) := by
      intro n
      have h := entanglementOfFormation_pow_peel hVuong hdA hρ hσ (n + 1)
        trivialOneState trivialOneState_isDensityMatrix
      rw [entanglementOfFormation_bipartiteTensorFin_unit_right,
          entanglementOfFormation_bipartiteTensorFin_unit_right] at h
      exact h
    have hlim_sum : Tendsto
        (fun n : ℕ => ((n + 1 : ℝ)⁻¹) *
          entanglementOfFormation (bipartiteTensorPow (bipartiteTensorFin ρ σ) (n + 1)))
        atTop (nhds (entanglementOfFormation ρ + ec.EC σ)) := by
      have hlim := tendsto_const_nhds (x := entanglementOfFormation ρ) |>.add (ec.hEC_reg σ hσ)
      refine hlim.congr fun n => ?_
      rw [hpeel n]
      have hne : (n + 1 : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp [hne]
    exact tendsto_nhds_unique
      (ec.hEC_reg (bipartiteTensorFin ρ σ) (bipartiteTensorFin_isDensityMatrix hρ hσ)) hlim_sum

end Proposition41AndTheorem11

end QubitAdditivity
