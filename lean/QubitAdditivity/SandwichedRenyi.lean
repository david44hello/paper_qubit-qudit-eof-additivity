/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib
public import QubitAdditivity.Core
public import QubitAdditivity.TwoRowAnalysis
public import QubitAdditivity.Matching
public import QubitAdditivity.EntanglementOfFormation
public import QubitAdditivity.SchattenMultiplicativity

/-!
# Sandwiched Rényi-`α` Holevo Additivity and Strong-Converse Exponent (Section 6.2)

Proves Theorem 1.4 (`thm4_sandwiched_renyi_and_strong_converse`) from
`thm2_all_order_schatten_multiplicativity` (and `VuongTwoRowCompression`):
- Functional-calculus invariance of `psdPower` under unitary diagonalization, reindexing,
  and Kronecker products;
- Output-filtered Stinespring reduction `D̃_α(Φ_V(ρ) ‖ σ) = (α / (α - 1)) log ‖Φ_{V_σ}(ρ)‖_α`
  and pure-state sufficiency `sup_ρ D̃_α(Φ_V(ρ) ‖ σ) = (α / (α - 1)) log ν_α(V_σ)`;
- Strong additivity `χ_α^*(V ⊗ W) = χ_α^*(V) + χ_α^*(W)`, single-letter regularized capacity
  `C_α(V) = χ_α^*(V)`, `C_α(V ⊗ W) = χ_α^*(V) + C_α(W)` for `dB ≤ 2 ∨ dE ≤ 2`;
- Exact single-letter classical strong-converse exponent `E_{sc,c}(R, V)` and vanishing for
  `R ≤ χ(V)`.
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder
open Filter

section SandwichedRenyiHelpers

lemma sr_reindex_mul {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (A B : Matrix α α ℂ) :
    Matrix.reindex e e (A * B) = Matrix.reindex e e A * Matrix.reindex e e B := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  rw [← e.sum_comp]
  simp

lemma sr_kronecker_mul {α β : Type*} [Fintype α] [Fintype β]
    (A1 A2 : Matrix α α ℂ) (B1 B2 : Matrix β β ℂ) :
    Matrix.kronecker A1 B1 * Matrix.kronecker A2 B2 =
      Matrix.kronecker (A1 * A2) (B1 * B2) := by
  ext p q
  simp only [Matrix.mul_apply, Matrix.kronecker, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

lemma sr_trace_kronecker {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    (Matrix.kronecker A B).trace = A.trace * B.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Unitary-diagonalization characterization of `psdPower`: independent of eigenbasis choice. -/
lemma sr_psdPower_eq_of_unitary_diag {α : Type*} [Fintype α] [DecidableEq α]
    {A U : Matrix α α ℂ} (hA : A.IsHermitian)
    (hU : Uᴴ * U = 1) (d : α → ℝ)
    (hspec : A = U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ) (s : ℝ) :
    psdPower s A =
      U * Matrix.diagonal (fun i => ((if 0 < d i then (d i) ^ s else 0 : ℝ) : ℂ)) * Uᴴ := by
  have hUU : U * Uᴴ = 1 := unitary_mul_conjTranspose_eq_one hU
  let UM : Matrix α α ℂ := (hA.eigenvectorUnitary : Matrix α α ℂ)
  have hUM1 : UMᴴ * UM = 1 := eigUnitary_star_mul_self hA
  have hUM2 : UM * UMᴴ = 1 := eigUnitary_mul_star_self hA
  let W : Matrix α α ℂ := Uᴴ * UM
  have hcomm : Matrix.diagonal (fun i => (d i : ℂ)) * W =
      W * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) := by
    calc Matrix.diagonal (fun i => (d i : ℂ)) * W
        = (Uᴴ * U) * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ * UM := by
            rw [hU, Matrix.one_mul]; simp only [W, Matrix.mul_assoc]
      _ = Uᴴ * (U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ) * UM := by
            simp only [Matrix.mul_assoc]
      _ = Uᴴ * A * UM := by rw [← hspec]
      _ = Uᴴ * (UM * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * UMᴴ) * UM := by
            rw [← spectral_eq hA]
      _ = W * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * (UMᴴ * UM) := by
            simp only [W, Matrix.mul_assoc]
      _ = W * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) := by
            rw [hUM1, Matrix.mul_one]
  let f : ℝ → ℂ := fun x => ((if 0 < x then x ^ s else 0 : ℝ) : ℂ)
  have hf : Matrix.diagonal (fun i => f (d i)) * W =
      W * Matrix.diagonal (fun i => f (hA.eigenvalues i)) := by
    ext i j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hW : W i j = 0
    · simp [hW]
    · have hij := congrFun (congrFun hcomm i) j
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij
      have hsub : ((d i : ℂ) - (hA.eigenvalues j : ℂ)) * W i j = 0 := by
        linear_combination hij
      have hceq : (d i : ℂ) = (hA.eigenvalues j : ℂ) :=
        sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hW)
      have hreq : d i = hA.eigenvalues j := Complex.ofReal_injective hceq
      rw [hreq, mul_comm]
  have hmain : U * Matrix.diagonal (fun i => f (d i)) * Uᴴ =
      UM * Matrix.diagonal (fun i => f (hA.eigenvalues i)) * UMᴴ := by
    calc U * Matrix.diagonal (fun i => f (d i)) * Uᴴ
        = U * Matrix.diagonal (fun i => f (d i)) * (Uᴴ * (UM * UMᴴ)) := by
            rw [hUM2, Matrix.mul_one]
      _ = U * (Matrix.diagonal (fun i => f (d i)) * W) * UMᴴ := by
            simp only [W, Matrix.mul_assoc]
      _ = U * (W * Matrix.diagonal (fun i => f (hA.eigenvalues i))) * UMᴴ := by
            rw [hf]
      _ = (U * Uᴴ) * UM * Matrix.diagonal (fun i => f (hA.eigenvalues i)) * UMᴴ := by
            simp only [W, Matrix.mul_assoc]
      _ = UM * Matrix.diagonal (fun i => f (hA.eigenvalues i)) * UMᴴ := by
            rw [hUU, Matrix.one_mul]
  rw [hmain]
  unfold psdPower
  simp only [hA, ↓reduceDIte]
  rfl

lemma sr_posDef_of_unitary_diag {α : Type*} [Fintype α] [DecidableEq α]
    {A U : Matrix α α ℂ} (hU : Uᴴ * U = 1) (d : α → ℝ)
    (hd : ∀ i, 0 < d i)
    (hspec : A = U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ) :
    A.PosDef := by
  have hD_herm : (Matrix.diagonal (fun i => (d i : ℂ))).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have hA_herm : A.IsHermitian := by
    rw [hspec]
    exact isHermitian_conj_unitary hD_herm
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hA_herm, fun x hx => ?_⟩
  let y : α → ℂ := Uᴴ *ᵥ x
  have hy_ne : y ≠ 0 := by
    intro hy0
    apply hx
    have h1 : U *ᵥ y = x := by
      simp only [y, Matrix.mulVec_mulVec, unitary_mul_conjTranspose_eq_one hU, Matrix.one_mulVec]
    rw [hy0, Matrix.mulVec_zero] at h1
    exact h1.symm
  obtain ⟨i0, hi0⟩ : ∃ i0, y i0 ≠ 0 := Function.ne_iff.mp hy_ne
  have hq : star x ⬝ᵥ (A *ᵥ x) = ((∑ i : α, d i * ‖y i‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : star x ⬝ᵥ (A *ᵥ x) = star y ⬝ᵥ (Matrix.diagonal (fun i => (d i : ℂ)) *ᵥ y) := by
      rw [hspec]
      calc star x ⬝ᵥ ((U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ) *ᵥ x)
          = star x ⬝ᵥ (U *ᵥ (Matrix.diagonal (fun i => (d i : ℂ)) *ᵥ y)) := by
              simp only [y, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = (star x ᵥ* U) ⬝ᵥ (Matrix.diagonal (fun i => (d i : ℂ)) *ᵥ y) := by
              rw [Matrix.dotProduct_mulVec]
        _ = star y ⬝ᵥ (Matrix.diagonal (fun i => (d i : ℂ)) *ᵥ y) := by
              congr 1
              ext i
              simp only [y, Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.star_apply,
                Matrix.conjTranspose_apply, star_sum, star_mul', star_star]
              refine Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [h1]
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.ofReal_sum,
      Complex.ofReal_mul, Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hny : star (y i) * y i = ((‖y i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    calc star (y i) * ((d i : ℂ) * y i)
        = (d i : ℂ) * (star (y i) * y i) := by ring
      _ = (d i : ℂ) * (‖y i‖ : ℂ) ^ 2 := by rw [hny, Complex.ofReal_pow]
  rw [hq]
  have hsum_pos : 0 < ∑ i : α, d i * ‖y i‖ ^ 2 := by
    refine lt_of_lt_of_le (mul_pos (hd i0) (sq_pos_of_pos (norm_pos_iff.mpr hi0))) ?_
    exact Finset.single_le_sum (f := fun i => d i * ‖y i‖ ^ 2)
      (fun i _ => mul_nonneg (le_of_lt (hd i)) (sq_nonneg _)) (Finset.mem_univ i0)
  exact Complex.lt_def.mpr ⟨by rw [Complex.zero_re, Complex.ofReal_re]; exact hsum_pos,
    by rw [Complex.zero_im, Complex.ofReal_im]⟩

lemma sr_psdPower_zero_of_posDef {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.PosDef) :
    psdPower 0 A = 1 := by
  unfold psdPower
  simp only [hA.isHermitian, ↓reduceDIte]
  have hdiag : Matrix.diagonal (fun i =>
      ((if 0 < hA.isHermitian.eigenvalues i then (hA.isHermitian.eigenvalues i) ^ (0 : ℝ)
        else 0 : ℝ) : ℂ)) = (1 : Matrix α α ℂ) := by
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp [hA.eigenvalues_pos i]
    · simp [hij]
  rw [hdiag, Matrix.mul_one]
  exact eigUnitary_mul_star_self hA.isHermitian

lemma sr_psdPower_smul_one {α : Type*} [Fintype α] [DecidableEq α]
    (s : ℝ) {c : ℝ} (hc : 0 < c) :
    psdPower s ((c : ℂ) • (1 : Matrix α α ℂ)) = ((c ^ s : ℝ) : ℂ) • (1 : Matrix α α ℂ) := by
  have hspec : (c : ℂ) • (1 : Matrix α α ℂ) =
      (1 : Matrix α α ℂ) * Matrix.diagonal (fun _ => (c : ℂ)) * (1 : Matrix α α ℂ)ᴴ := by
    ext i j
    simp [Matrix.one_apply]
  have hherm : ((c : ℂ) • (1 : Matrix α α ℂ)).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      star_mul', Complex.star_def, Complex.conj_ofReal]
    by_cases h : j = i
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [sr_psdPower_eq_of_unitary_diag hherm (by simp) (fun _ => c) hspec s]
  ext i j
  simp [Matrix.one_apply, hc]

lemma sr_posDef_smul_one {α : Type*} [Fintype α] [DecidableEq α]
    {c : ℝ} (hc : 0 < c) :
    ((c : ℂ) • (1 : Matrix α α ℂ)).PosDef := by
  refine sr_posDef_of_unitary_diag (U := 1) (by simp) (fun _ => c) (fun _ => hc) ?_
  ext i j
  simp [Matrix.one_apply]

lemma sr_psdPower_reindex {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) {A : Matrix α α ℂ} (hA : A.IsHermitian) (s : ℝ) :
    psdPower s (Matrix.reindex e e A) = Matrix.reindex e e (psdPower s A) := by
  let U : Matrix α α ℂ := (hA.eigenvectorUnitary : Matrix α α ℂ)
  let U' : Matrix β β ℂ := Matrix.reindex e e U
  have hU'_ct : U'ᴴ = Matrix.reindex e e Uᴴ := by
    ext i j; simp [U', Matrix.conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  have hU' : U'ᴴ * U' = 1 := by
    rw [hU'_ct, ← sr_reindex_mul, eigUnitary_star_mul_self hA]
    ext i j; simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
  have hspec : Matrix.reindex e e A =
      U' * Matrix.diagonal (fun j => (hA.eigenvalues (e.symm j) : ℂ)) * U'ᴴ := by
    have hdiag : Matrix.diagonal (fun j => (hA.eigenvalues (e.symm j) : ℂ)) =
        Matrix.reindex e e (Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))) := by
      ext i j
      simp only [Matrix.diagonal_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      by_cases h : i = j
      · subst h; simp
      · simp [h, e.symm.injective.ne h]
    rw [hU'_ct, hdiag, ← sr_reindex_mul, ← sr_reindex_mul, ← spectral_eq hA]
  rw [sr_psdPower_eq_of_unitary_diag (reindex_isHermitian e hA) hU'
    (fun j => hA.eigenvalues (e.symm j)) hspec s]
  unfold psdPower
  simp only [hA, ↓reduceDIte]
  have hdiag : Matrix.diagonal (fun j =>
      ((if 0 < hA.eigenvalues (e.symm j) then (hA.eigenvalues (e.symm j)) ^ s else 0 : ℝ) : ℂ)) =
      Matrix.reindex e e (Matrix.diagonal (fun i =>
        ((if 0 < hA.eigenvalues i then (hA.eigenvalues i) ^ s else 0 : ℝ) : ℂ))) := by
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h, e.symm.injective.ne h]
  rw [hU'_ct, hdiag, ← sr_reindex_mul, ← sr_reindex_mul]
  rfl

lemma sr_posDef_reindex {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) {A : Matrix α α ℂ} (hA : A.PosDef) :
    (Matrix.reindex e e A).PosDef := by
  let U : Matrix α α ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix α α ℂ)
  let U' : Matrix β β ℂ := Matrix.reindex e e U
  have hU'_ct : U'ᴴ = Matrix.reindex e e Uᴴ := by
    ext i j; simp [U', Matrix.conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  have hU' : U'ᴴ * U' = 1 := by
    rw [hU'_ct, ← sr_reindex_mul, eigUnitary_star_mul_self hA.isHermitian]
    ext i j; simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
  refine sr_posDef_of_unitary_diag hU' (fun j => hA.isHermitian.eigenvalues (e.symm j))
    (fun j => hA.eigenvalues_pos (e.symm j)) ?_
  have hdiag : Matrix.diagonal (fun j => (hA.isHermitian.eigenvalues (e.symm j) : ℂ)) =
      Matrix.reindex e e (Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ))) := by
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h, e.symm.injective.ne h]
  rw [hU'_ct, hdiag, ← sr_reindex_mul, ← sr_reindex_mul, ← spectral_eq hA.isHermitian]

lemma sr_posDef_kronecker {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {A : Matrix α α ℂ} {B : Matrix β β ℂ}
    (hA : A.PosDef) (hB : B.PosDef) :
    (Matrix.kronecker A B).PosDef := by
  have ⟨hW, hspec⟩ := kronecker_spectral_factor hA.isHermitian hB.isHermitian
  exact sr_posDef_of_unitary_diag hW
    (fun p => hA.isHermitian.eigenvalues p.1 * hB.isHermitian.eigenvalues p.2)
    (fun p => mul_pos (hA.eigenvalues_pos p.1) (hB.eigenvalues_pos p.2))
    hspec

lemma sr_psdPower_kronecker {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {A : Matrix α α ℂ} {B : Matrix β β ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (s : ℝ) :
    psdPower s (Matrix.kronecker A B) = Matrix.kronecker (psdPower s A) (psdPower s B) := by
  have hAB_psd : (Matrix.kronecker A B).PosSemidef := kronecker_posSemidef hA hB
  let UA : Matrix α α ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix α α ℂ)
  let UB : Matrix β β ℂ := (hB.isHermitian.eigenvectorUnitary : Matrix β β ℂ)
  let W : Matrix (α × β) (α × β) ℂ := Matrix.kronecker UA UB
  have hW_ct : Wᴴ = Matrix.kronecker UAᴴ UBᴴ := by
    ext p q
    simp [W, Matrix.conjTranspose_apply, star_mul']
  have ⟨hW, hspec⟩ := kronecker_spectral_factor hA.isHermitian hB.isHermitian
  rw [sr_psdPower_eq_of_unitary_diag hAB_psd.isHermitian hW
    (fun p => hA.isHermitian.eigenvalues p.1 * hB.isHermitian.eigenvalues p.2) hspec s]
  have hdiag_pow : Matrix.diagonal (fun p : α × β =>
      ((if 0 < hA.isHermitian.eigenvalues p.1 * hB.isHermitian.eigenvalues p.2
        then (hA.isHermitian.eigenvalues p.1 * hB.isHermitian.eigenvalues p.2) ^ s
        else 0 : ℝ) : ℂ)) =
      Matrix.kronecker
        (Matrix.diagonal (fun i =>
          ((if 0 < hA.isHermitian.eigenvalues i then (hA.isHermitian.eigenvalues i) ^ s
            else 0 : ℝ) : ℂ)))
        (Matrix.diagonal (fun j =>
          ((if 0 < hB.isHermitian.eigenvalues j then (hB.isHermitian.eigenvalues j) ^ s
            else 0 : ℝ) : ℂ))) := by
    ext p q
    simp only [Matrix.diagonal_apply, Matrix.kronecker, Matrix.kroneckerMap_apply]
    by_cases hpq : p = q
    · subst hpq
      simp only [↓reduceIte]
      have ha : 0 ≤ hA.isHermitian.eigenvalues p.1 := hA.eigenvalues_nonneg p.1
      have hb : 0 ≤ hB.isHermitian.eigenvalues p.2 := hB.eigenvalues_nonneg p.2
      by_cases ha0 : 0 < hA.isHermitian.eigenvalues p.1
      · by_cases hb0 : 0 < hB.isHermitian.eigenvalues p.2
        · simp [ha0, hb0, mul_pos ha0 hb0, Real.mul_rpow (le_of_lt ha0) (le_of_lt hb0)]
        · have hb_eq : hB.isHermitian.eigenvalues p.2 = 0 := le_antisymm (not_lt.mp hb0) hb
          simp [hb_eq]
      · have ha_eq : hA.isHermitian.eigenvalues p.1 = 0 := le_antisymm (not_lt.mp ha0) ha
        simp [ha_eq]
    · simp only [hpq, ↓reduceIte]
      by_cases h1 : p.1 = q.1
      · have h2 : p.2 ≠ q.2 := fun h => hpq (Prod.ext h1 h)
        simp [h2]
      · simp [h1]
  change W * _ * Wᴴ = _
  rw [hdiag_pow, hW_ct, sr_kronecker_mul, sr_kronecker_mul]
  unfold psdPower
  simp only [hA.isHermitian, hB.isHermitian, ↓reduceDIte]
  rfl

private lemma sr_trace_re_mul_nonneg_of_posSemidef {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  let U : Matrix α α ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix α α ℂ)
  have htr : (A * B).trace =
      (Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) * (Uᴴ * B * U)).trace := by
    calc (A * B).trace
        = (U * Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) * Uᴴ * B).trace := by
            rw [← spectral_eq hA.isHermitian]
      _ = (U * (Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) * Uᴴ * B)).trace := by
            simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) * Uᴴ * B * U).trace := by
            rw [Matrix.trace_mul_comm]
      _ = (Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) * (Uᴴ * B * U)).trace := by
            simp only [Matrix.mul_assoc]
  rw [htr, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.diagonal_mul, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  refine mul_nonneg (hA.eigenvalues_nonneg i) ?_
  have hq : (Uᴴ * B * U) i i = star (fun k => U k i) ⬝ᵥ (B *ᵥ fun k => U k i) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec,
      Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => by ring
  rw [hq]
  simpa [RCLike.re_to_complex] using hB.re_dotProduct_nonneg (fun k => U k i)

/-- Output-filtered Stinespring operator `(M ⊗ I_E) V` satisfying
`cpApply (sr_outputFilter M V) X = M * cpApply V X * Mᴴ`. -/
private def sr_outputFilter {α β γ : Type*} [Fintype β]
    (M : Matrix β β ℂ) (V : Matrix (β × γ) α ℂ) : Matrix (β × γ) α ℂ :=
  fun p a => ∑ b' : β, M p.1 b' * V (b', p.2) a

private lemma sr_cpApply_outputFilter {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (M : Matrix β β ℂ) (V : Matrix (β × γ) α ℂ) (X : Matrix α α ℂ) :
    cpApply (sr_outputFilter M V) X = M * cpApply V X * Mᴴ := by
  ext b1 b2
  simp only [cpApply, ptraceR, sr_outputFilter, Matrix.mul_apply, Matrix.conjTranspose_apply,
    star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  have hL :
      ∑ e : γ, ∑ a2 : α, ∑ b2' : β, ∑ a1 : α, ∑ b1' : β,
        M b1 b1' * V (b1', e) a1 * X a1 a2 * (star (M b2 b2') * star (V (b2', e) a2)) =
      ∑ t : (((γ × α) × β) × α) × β,
        M b1 t.2 * V (t.2, t.1.1.1.1) t.1.2 * X t.1.2 t.1.1.1.2 *
          (star (M b2 t.1.1.2) * star (V (t.1.1.2, t.1.1.1.1) t.1.1.1.2)) := by
    simp only [Fintype.sum_prod_type]
  have hR :
      ∑ b2' : β, ∑ b1' : β, ∑ e : γ, ∑ a2 : α, ∑ a1 : α,
        M b1 b1' * (V (b1', e) a1 * X a1 a2 * star (V (b2', e) a2)) * star (M b2 b2') =
      ∑ t : (((β × β) × γ) × α) × α,
        M b1 t.1.1.1.2 * (V (t.1.1.1.2, t.1.1.2) t.2 * X t.2 t.1.2 *
          star (V (t.1.1.1.1, t.1.1.2) t.1.2)) * star (M b2 t.1.1.1.1) := by
    simp only [Fintype.sum_prod_type]
  rw [hL, hR]
  let e5 : ((((γ × α) × β) × α) × β) ≃ ((((β × β) × γ) × α) × α) :=
    { toFun := fun t => ((((t.1.1.2, t.2), t.1.1.1.1), t.1.1.1.2), t.1.2)
      invFun := fun s => ((((s.1.1.2, s.1.2), s.1.1.1.1), s.2), s.1.1.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine Fintype.sum_equiv e5 _ _ fun t => by simp [e5]; ring

private lemma sr_outputFilter_cpTensorFin {dA dB dE dA' dB' dE' : ℕ}
    (M1 : Matrix (Fin dB) (Fin dB) ℂ) (M2 : Matrix (Fin dB') (Fin dB') ℂ)
    (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ)
    (W : Matrix (Fin dB' × Fin dE') (Fin dA') ℂ) :
    sr_outputFilter (Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.kronecker M1 M2))
      (cpTensorFin V W) =
      cpTensorFin (sr_outputFilter M1 V) (sr_outputFilter M2 W) := by
  ext p a
  simp only [sr_outputFilter, cpTensorFin, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.kronecker, Matrix.kroneckerMap_apply]
  rw [← finProdFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b1' _ => Finset.sum_congr rfl fun b2' _ => by ring

private lemma sr_pos_dOut_of_isCPTP {dA dB dE : ℕ}
    {V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ} (hV : IsCPTP V) (hdA : 0 < dA) :
    0 < dB := by
  by_contra h0
  have hdB0 : dB = 0 := Nat.eq_zero_of_not_pos h0
  subst hdB0
  have h1 := congrFun (congrFun hV ⟨0, hdA⟩) ⟨0, hdA⟩
  simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h1
  have hempty : IsEmpty (Fin 0 × Fin dE) := inferInstance
  rw [Finset.univ_eq_empty, Finset.sum_empty] at h1
  exact zero_ne_one h1

private lemma sr_unitVec_basis {d : ℕ} (hd : 0 < d) :
    isUnitVec (Pi.single (⟨0, hd⟩ : Fin d) (1 : ℂ)) := by
  unfold isUnitVec
  rw [Finset.sum_eq_single (⟨0, hd⟩ : Fin d)]
  · simp
  · intro i _ hi; simp [Pi.single_eq_of_ne hi]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma sr_schattenNorm_filtered_pos {dB : ℕ} {α : ℝ} (hα : 1 < α)
    {τ σ : Matrix (Fin dB) (Fin dB) ℂ} (hτ : IsDensityMatrix τ) (hσ : σ.PosDef) :
    let s := (1 - α) / (2 * α)
    0 < schattenNorm α (psdPower s σ * τ * psdPower s σ) := by
  intro s
  have hA_psd : (psdPower s σ * τ * psdPower s σ).PosSemidef := by
    have hM := posSemidef_conj_matrix hτ.1 (psdPower s σ)
    simpa [(psdPower_isHermitian s σ).eq] using hM
  have hA_ne : psdPower s σ * τ * psdPower s σ ≠ 0 := by
    intro h0
    have hinv : psdPower (-s) σ * psdPower s σ = 1 := by
      rw [psdPower_mul_psdPower, neg_add_cancel, sr_psdPower_zero_of_posDef hσ]
    have hinv2 : psdPower s σ * psdPower (-s) σ = 1 := by
      rw [psdPower_mul_psdPower, add_neg_cancel, sr_psdPower_zero_of_posDef hσ]
    have hτ0 : τ = 0 := by
      calc τ = 1 * τ * 1 := by simp
        _ = (psdPower (-s) σ * psdPower s σ) * τ * (psdPower s σ * psdPower (-s) σ) := by
            rw [hinv, hinv2]
        _ = psdPower (-s) σ * (psdPower s σ * τ * psdPower s σ) * psdPower (-s) σ := by
            simp only [Matrix.mul_assoc]
        _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
    have htr := hτ.2
    rw [hτ0, Matrix.trace_zero] at htr
    exact zero_ne_one htr
  have hex : ∃ i : Fin dB, 0 < hermEigenvalues (psdPower s σ * τ * psdPower s σ) i := by
    by_contra hall
    push Not at hall
    have he0 : ∀ i : Fin dB, hA_psd.isHermitian.eigenvalues i = 0 := fun i =>
      le_antisymm (by simpa [hermEigenvalues_eq_eigenvalues hA_psd.isHermitian] using hall i)
        (hA_psd.eigenvalues_nonneg i)
    have hspec := spectral_eq hA_psd.isHermitian
    have hdiag0 : Matrix.diagonal (fun i => (hA_psd.isHermitian.eigenvalues i : ℂ)) = 0 := by
      ext i j; simp [Matrix.diagonal_apply, he0]
    rw [hdiag0, Matrix.mul_zero, Matrix.zero_mul] at hspec
    exact hA_ne hspec
  obtain ⟨i0, hi0⟩ := hex
  rw [schattenNorm_eq_of_posSemidef hA_psd (le_of_lt hα)]
  refine Real.rpow_pos_of_pos ?_ _
  refine lt_of_lt_of_le (Real.rpow_pos_of_pos hi0 α) ?_
  exact Finset.single_le_sum (fun i _ => Real.rpow_nonneg (hermEigenvalues_nonneg hA_psd i) α)
    (Finset.mem_univ i0)

private lemma sr_schattenNorm_filtered_lower {dB : ℕ} (hdB : 0 < dB) {α : ℝ} (hα : 1 < α)
    {τ σ : Matrix (Fin dB) (Fin dB) ℂ} (hτ : IsDensityMatrix τ)
    (hσ_dm : IsDensityMatrix σ) (hσ : σ.PosDef) :
    let s := (1 - α) / (2 * α)
    (1 : ℝ) / dB ≤ schattenNorm α (psdPower s σ * τ * psdPower s σ) := by
  intro s
  have hA_psd : (psdPower s σ * τ * psdPower s σ).PosSemidef := by
    have hM := posSemidef_conj_matrix hτ.1 (psdPower s σ)
    simpa [(psdPower_isHermitian s σ).eq] using hM
  have hs_neg : 2 * s < 0 := by
    have h1 : 2 * s = (1 - α) / α := by
      dsimp only [s]; field_simp
    rw [h1]
    exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hdiff_psd : (psdPower (2 * s) σ - 1).PosSemidef := by
    let U : Matrix (Fin dB) (Fin dB) ℂ := (hσ.isHermitian.eigenvectorUnitary : Matrix (Fin dB) (Fin dB) ℂ)
    have hUU : U * Uᴴ = 1 := eigUnitary_mul_star_self hσ.isHermitian
    have hpow : psdPower (2 * s) σ =
        U * Matrix.diagonal (fun i => ((hσ.isHermitian.eigenvalues i ^ (2 * s) : ℝ) : ℂ)) * Uᴴ := by
      unfold psdPower
      simp only [hσ.isHermitian, ↓reduceDIte]
      congr 2
      ext i j
      by_cases h1 : i = j
      · subst h1; simp [hσ.eigenvalues_pos i]
      · simp [h1]
    have hsub : psdPower (2 * s) σ - 1 =
        U * Matrix.diagonal (fun i => ((hσ.isHermitian.eigenvalues i ^ (2 * s) - 1 : ℝ) : ℂ)) * Uᴴ := by
      rw [hpow, ← hUU]
      have h1 : U * (1 : Matrix (Fin dB) (Fin dB) ℂ) * Uᴴ = U * Uᴴ := by simp
      rw [← h1, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [hsub]
    refine posSemidef_conj_matrix ?_ U
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x => ?_⟩
    · ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    · have hq : star x ⬝ᵥ (Matrix.diagonal (fun i =>
          ((hσ.isHermitian.eigenvalues i ^ (2 * s) - 1 : ℝ) : ℂ)) *ᵥ x) =
        ((∑ i : Fin dB, (hσ.isHermitian.eigenvalues i ^ (2 * s) - 1) * ‖x i‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.ofReal_sum,
          Complex.ofReal_mul, Complex.ofReal_pow]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hnx : star (x i) * x i = ((‖x i‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        calc star (x i) * (((hσ.isHermitian.eigenvalues i ^ (2 * s) - 1 : ℝ) : ℂ) * x i)
            = ((hσ.isHermitian.eigenvalues i ^ (2 * s) - 1 : ℝ) : ℂ) * (star (x i) * x i) := by ring
          _ = ((hσ.isHermitian.eigenvalues i ^ (2 * s) - 1 : ℝ) : ℂ) * (‖x i‖ : ℂ) ^ 2 := by
              rw [hnx, Complex.ofReal_pow]
      rw [hq]
      refine Complex.le_def.mpr ⟨?_, by rw [Complex.zero_im, Complex.ofReal_im]⟩
      rw [Complex.zero_re, Complex.ofReal_re]
      refine Finset.sum_nonneg fun i _ => mul_nonneg ?_ (sq_nonneg _)
      have hle1 : hσ.isHermitian.eigenvalues i ≤ 1 := by
        have htr : σ.trace.re = 1 := by rw [hσ_dm.2]; simp
        rw [← htr, ← hermEigenvalues_eq_eigenvalues hσ.isHermitian]
        exact hermEigenvalues_le_trace_re hσ_dm.1 i
      have hpos := hσ.eigenvalues_pos i
      have hge1 : 1 ≤ hσ.isHermitian.eigenvalues i ^ (2 * s) := by
        have h := Real.rpow_le_rpow_of_nonpos hpos hle1 (le_of_lt hs_neg)
        simpa using h
      linarith
  have htr_ge : 1 ≤ (psdPower s σ * τ * psdPower s σ).trace.re := by
    have htr1 : (psdPower s σ * τ * psdPower s σ).trace = (τ * psdPower (2 * s) σ).trace := by
      calc (psdPower s σ * τ * psdPower s σ).trace
          = (psdPower s σ * (psdPower s σ * τ)).trace := by rw [Matrix.trace_mul_comm]
        _ = ((psdPower s σ * psdPower s σ) * τ).trace := by rw [Matrix.mul_assoc]
        _ = (psdPower (2 * s) σ * τ).trace := by
            rw [psdPower_mul_psdPower, show s + s = 2 * s by ring]
        _ = (τ * psdPower (2 * s) σ).trace := Matrix.trace_mul_comm _ _
    rw [htr1]
    have hdecomp : (τ * psdPower (2 * s) σ).trace.re =
        τ.trace.re + (τ * (psdPower (2 * s) σ - 1)).trace.re := by
      have hmul : τ * psdPower (2 * s) σ = τ + τ * (psdPower (2 * s) σ - 1) := by
        rw [Matrix.mul_sub, Matrix.mul_one, add_sub_cancel]
      rw [hmul, Matrix.trace_add, Complex.add_re]
    rw [hdecomp, hτ.2, Complex.one_re]
    linarith [sr_trace_re_mul_nonneg_of_posSemidef hτ.1 hdiff_psd]
  have hex : ∃ i0 : Fin dB, (1 : ℝ) / dB ≤ hermEigenvalues (psdPower s σ * τ * psdPower s σ) i0 := by
    by_contra hall
    push Not at hall
    have hdB_pos : (0 : ℝ) < dB := Nat.cast_pos.mpr hdB
    have hlt : ∑ i : Fin dB, hermEigenvalues (psdPower s σ * τ * psdPower s σ) i <
        ∑ _i : Fin dB, ((1 : ℝ) / dB) := by
      refine Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hdB⟩⟩) fun i _ =>
        hall i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
    rw [mul_one_div_cancel (ne_of_gt hdB_pos)] at hlt
    rw [← trace_re_eq_sum_hermEigenvalues hA_psd.isHermitian] at hlt
    linarith
  obtain ⟨i0, hi0⟩ := hex
  rw [schattenNorm_eq_of_posSemidef hA_psd (le_of_lt hα)]
  have h1 : (hermEigenvalues (psdPower s σ * τ * psdPower s σ) i0) ^ α ≤
      ∑ i : Fin dB, (hermEigenvalues (psdPower s σ * τ * psdPower s σ) i) ^ α :=
    Finset.single_le_sum (fun i _ => Real.rpow_nonneg (hermEigenvalues_nonneg hA_psd i) α)
      (Finset.mem_univ i0)
  have hnn : 0 ≤ hermEigenvalues (psdPower s σ * τ * psdPower s σ) i0 :=
    hermEigenvalues_nonneg hA_psd i0
  calc (1 : ℝ) / dB ≤ hermEigenvalues (psdPower s σ * τ * psdPower s σ) i0 := hi0
    _ = ((hermEigenvalues (psdPower s σ * τ * psdPower s σ) i0) ^ α) ^ (1 / α) := by
        rw [← Real.rpow_mul hnn, mul_one_div_cancel (by linarith), Real.rpow_one]
    _ ≤ (∑ i : Fin dB, (hermEigenvalues (psdPower s σ * τ * psdPower s σ) i) ^ α) ^ (1 / α) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hnn α) h1 (by positivity)

private lemma sr_nuR_outputFilter_pos {dA dB dE : ℕ} {α : ℝ} (hα : 1 < α)
    {V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ} (hV : IsCPTP V) (hdA : 0 < dA)
    {σ : Matrix (Fin dB) (Fin dB) ℂ} (hσ : σ.PosDef) :
    let s := (1 - α) / (2 * α)
    0 < nuR α (sr_outputFilter (psdPower s σ) V) := by
  intro s
  let ψ0 : Fin dA → ℂ := Pi.single ⟨0, hdA⟩ 1
  have hψ0 : isUnitVec ψ0 := sr_unitVec_basis hdA
  have hpos : 0 < schattenNorm α (cpApply (sr_outputFilter (psdPower s σ) V) (pureProj ψ0)) := by
    rw [sr_cpApply_outputFilter, (psdPower_isHermitian s σ).eq]
    exact sr_schattenNorm_filtered_pos hα (cpApply_isDensityMatrix hV (pureProj_isDensityMatrix hψ0)) hσ
  exact lt_of_lt_of_le hpos
    (le_csSup (nuR_bddAbove α (le_of_lt hα) _) ⟨ψ0, hψ0, rfl⟩)

/-- Pure-state sufficiency for the inner supremum in `hChiStar_radius`:
`sup_{ρ density} D̃_α(Φ_V(ρ) ‖ σ) = (α / (α - 1)) log ν_α(V_σ)`. -/
private lemma sr_sSup_sandwichedRenyi_eq_log_nuR {dA dB dE : ℕ} {α : ℝ} (hα : 1 < α)
    {V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ} (hV : IsCPTP V) (hdA : 0 < dA)
    {σ : Matrix (Fin dB) (Fin dB) ℂ} (hσ : σ.PosDef) :
    let s := (1 - α) / (2 * α)
    sSup { v : ℝ | ∃ ρ : Matrix (Fin dA) (Fin dA) ℂ,
      IsDensityMatrix ρ ∧ v = sandwichedRenyiDivFullRank α (cpApply V ρ) σ } =
      (α / (α - 1)) * Real.log (nuR α (sr_outputFilter (psdPower s σ) V)) := by
  intro s
  set Vσ := sr_outputFilter (psdPower s σ) V
  set S := { v : ℝ | ∃ ρ : Matrix (Fin dA) (Fin dA) ℂ,
    IsDensityMatrix ρ ∧ v = sandwichedRenyiDivFullRank α (cpApply V ρ) σ }
  have hnu_pos : 0 < nuR α Vσ := sr_nuR_outputFilter_pos hα hV hdA hσ
  have hc_pos : 0 < α / (α - 1) := div_pos (by linarith) (by linarith)
  have hS_ne : S.Nonempty := by
    let ψ0 : Fin dA → ℂ := Pi.single ⟨0, hdA⟩ 1
    exact ⟨sandwichedRenyiDivFullRank α (cpApply V (pureProj ψ0)) σ,
      pureProj ψ0, pureProj_isDensityMatrix (sr_unitVec_basis hdA), rfl⟩
  have hupper : ∀ v ∈ S, v ≤ (α / (α - 1)) * Real.log (nuR α Vσ) := by
    rintro v ⟨ρ, hρ, rfl⟩
    obtain ⟨k, t, ψ, ht_nn, ht_sum, hψ_u, hdecomp⟩ := exists_pureDecomp_of_isDensityMatrix hρ
    have hnorm_le : schattenNorm α (psdPower s σ * cpApply V ρ * psdPower s σ) ≤ nuR α Vσ := by
      have hfilt : psdPower s σ * cpApply V ρ * psdPower s σ = cpApply Vσ ρ := by
        rw [sr_cpApply_outputFilter, (psdPower_isHermitian s σ).eq]
      rw [hfilt, ← hdecomp, cpApply_sum_smul]
      have hterm_psd : ∀ j : Fin k, ((t j : ℂ) • cpApply Vσ (pureProj (ψ j))).PosSemidef := by
        intro j
        have h1 := cpApply_posSemidef Vσ (pureProj_posSemidef (ψ j))
        refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x => ?_⟩
        · ext i1 i2
          simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul',
            Complex.star_def, Complex.conj_ofReal]
          have h := congrFun (congrFun h1.isHermitian.eq i1) i2
          simp only [Matrix.conjTranspose_apply, Complex.star_def] at h
          rw [h]
        · have hq : star x ⬝ᵥ (((t j : ℂ) • cpApply Vσ (pureProj (ψ j))) *ᵥ x) =
              (t j : ℂ) * (star x ⬝ᵥ (cpApply Vσ (pureProj (ψ j)) *ᵥ x)) := by
            simp [Matrix.smul_mulVec, dotProduct_smul]
          rw [hq]
          have hAx := (Matrix.posSemidef_iff_dotProduct_mulVec.mp h1).2 x
          rw [Complex.le_def] at hAx ⊢
          rcases hAx with ⟨hre, him⟩
          simp only [Complex.zero_re, Complex.zero_im] at hre him ⊢
          rw [Complex.mul_re, Complex.mul_im]
          simp [← him, mul_nonneg (ht_nn j) hre]
      calc schattenNorm α (∑ j : Fin k, (t j : ℂ) • cpApply Vσ (pureProj (ψ j)))
          ≤ ∑ j : Fin k, schattenNorm α ((t j : ℂ) • cpApply Vσ (pureProj (ψ j))) :=
              schattenNorm_sum_le_psd _ hterm_psd (le_of_lt hα)
        _ = ∑ j : Fin k, t j * schattenNorm α (cpApply Vσ (pureProj (ψ j))) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              exact schattenNorm_smul_nonneg_psd
                (cpApply_posSemidef Vσ (pureProj_posSemidef (ψ j))) (ht_nn j) (le_of_lt hα)
        _ ≤ ∑ j : Fin k, t j * nuR α Vσ :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
                (le_csSup (nuR_bddAbove α (le_of_lt hα) Vσ) ⟨ψ j, hψ_u j, rfl⟩) (ht_nn j)
        _ = (∑ j : Fin k, t j) * nuR α Vσ := by rw [← Finset.sum_mul]
        _ = nuR α Vσ := by rw [ht_sum, one_mul]
    have hnorm_pos : 0 < schattenNorm α (psdPower s σ * cpApply V ρ * psdPower s σ) :=
      sr_schattenNorm_filtered_pos hα (cpApply_isDensityMatrix hV hρ) hσ
    unfold sandwichedRenyiDivFullRank
    dsimp only
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hnorm_pos hnorm_le) (le_of_lt hc_pos)
  have hS_bdd : BddAbove S := ⟨(α / (α - 1)) * Real.log (nuR α Vσ), hupper⟩
  refine le_antisymm (csSup_le hS_ne hupper) ?_
  refine le_of_forall_lt fun c hc => ?_
  have hexp_lt : Real.exp (((α - 1) / α) * c) < nuR α Vσ := by
    have h1 : ((α - 1) / α) * c < Real.log (nuR α Vσ) := by
      have hpos' : 0 < (α - 1) / α := div_pos (by linarith) (by linarith)
      have hmul := mul_lt_mul_of_pos_left hc hpos'
      have hcancel : ((α - 1) / α) * (α / (α - 1)) = 1 := by field_simp
      rw [← mul_assoc, hcancel, one_mul] at hmul
      exact hmul
    calc Real.exp (((α - 1) / α) * c) < Real.exp (Real.log (nuR α Vσ)) :=
          Real.exp_lt_exp.mpr h1
      _ = nuR α Vσ := Real.exp_log hnu_pos
  have hnu_ne : { u : ℝ | ∃ ψ : Fin dA → ℂ,
      isUnitVec ψ ∧ u = schattenNorm α (cpApply Vσ (pureProj ψ)) }.Nonempty := by
    let ψ0 : Fin dA → ℂ := Pi.single ⟨0, hdA⟩ 1
    exact ⟨schattenNorm α (cpApply Vσ (pureProj ψ0)), ψ0, sr_unitVec_basis hdA, rfl⟩
  obtain ⟨u, ⟨ψ, hψ, rfl⟩, hu⟩ :=
    (lt_csSup_iff (nuR_bddAbove α (le_of_lt hα) Vσ) hnu_ne).mp hexp_lt
  have hmem : sandwichedRenyiDivFullRank α (cpApply V (pureProj ψ)) σ ∈ S :=
    ⟨pureProj ψ, pureProj_isDensityMatrix hψ, rfl⟩
  have hlt_v : c < sandwichedRenyiDivFullRank α (cpApply V (pureProj ψ)) σ := by
    unfold sandwichedRenyiDivFullRank
    dsimp only
    have hfilt : psdPower s σ * cpApply V (pureProj ψ) * psdPower s σ = cpApply Vσ (pureProj ψ) := by
      rw [sr_cpApply_outputFilter, (psdPower_isHermitian s σ).eq]
    rw [hfilt]
    have hlog : ((α - 1) / α) * c < Real.log (schattenNorm α (cpApply Vσ (pureProj ψ))) := by
      have h := Real.log_lt_log (Real.exp_pos _) hu
      rwa [Real.log_exp] at h
    have hmul := mul_lt_mul_of_pos_left hlog hc_pos
    have hcancel : (α / (α - 1)) * ((α - 1) / α) = 1 := by field_simp
    rwa [← mul_assoc, hcancel, one_mul] at hmul
  exact lt_of_lt_of_le hlt_v (le_csSup hS_bdd hmem)

private lemma sr_chiStar_radius_bddBelow {dA dB dE : ℕ} {α : ℝ} (hα : 1 < α)
    {V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ} (hV : IsCPTP V) (hdA : 0 < dA) :
    BddBelow { u : ℝ | ∃ σ : Matrix (Fin dB) (Fin dB) ℂ,
      IsDensityMatrix σ ∧ σ.PosDef ∧
      u = sSup { v : ℝ | ∃ ρ : Matrix (Fin dA) (Fin dA) ℂ,
        IsDensityMatrix ρ ∧ v = sandwichedRenyiDivFullRank α (cpApply V ρ) σ } } := by
  have hdB : 0 < dB := sr_pos_dOut_of_isCPTP hV hdA
  refine ⟨(α / (α - 1)) * Real.log ((1 : ℝ) / dB), ?_⟩
  rintro u ⟨σ, hσ_dm, hσ_pd, rfl⟩
  rw [sr_sSup_sandwichedRenyi_eq_log_nuR hα hV hdA hσ_pd]
  have hc_pos : 0 < α / (α - 1) := div_pos (by linarith) (by linarith)
  refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hc_pos)
  let ψ0 : Fin dA → ℂ := Pi.single ⟨0, hdA⟩ 1
  have hψ0 : isUnitVec ψ0 := sr_unitVec_basis hdA
  have h1 : (1 : ℝ) / dB ≤
      schattenNorm α (cpApply (sr_outputFilter (psdPower ((1 - α) / (2 * α)) σ) V) (pureProj ψ0)) := by
    rw [sr_cpApply_outputFilter, (psdPower_isHermitian _ σ).eq]
    exact sr_schattenNorm_filtered_lower hdB hα
      (cpApply_isDensityMatrix hV (pureProj_isDensityMatrix hψ0)) hσ_dm hσ_pd
  have h2 : schattenNorm α
      (cpApply (sr_outputFilter (psdPower ((1 - α) / (2 * α)) σ) V) (pureProj ψ0)) ≤
      nuR α (sr_outputFilter (psdPower ((1 - α) / (2 * α)) σ) V) :=
    le_csSup (nuR_bddAbove α (le_of_lt hα) _) ⟨ψ0, hψ0, rfl⟩
  exact Real.log_le_log (by positivity) (le_trans h1 h2)

private lemma sr_chiStar_radius_nonempty {dA dB dE : ℕ} {α : ℝ}
    {V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ} (hV : IsCPTP V) (hdA : 0 < dA) :
    { u : ℝ | ∃ σ : Matrix (Fin dB) (Fin dB) ℂ,
      IsDensityMatrix σ ∧ σ.PosDef ∧
      u = sSup { v : ℝ | ∃ ρ : Matrix (Fin dA) (Fin dA) ℂ,
        IsDensityMatrix ρ ∧ v = sandwichedRenyiDivFullRank α (cpApply V ρ) σ } }.Nonempty := by
  have hdB : 0 < dB := sr_pos_dOut_of_isCPTP hV hdA
  have hdB_pos : (0 : ℝ) < dB := Nat.cast_pos.mpr hdB
  let σ : Matrix (Fin dB) (Fin dB) ℂ := (((1 : ℝ) / dB : ℝ) : ℂ) • (1 : Matrix (Fin dB) (Fin dB) ℂ)
  have hσ_pd : σ.PosDef := sr_posDef_smul_one (by positivity)
  have hσ_dm : IsDensityMatrix σ := by
    refine ⟨hσ_pd.posSemidef, ?_⟩
    simp only [σ, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    have hne : ((dB : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hdB_pos)
    push_cast
    field_simp
  exact ⟨_, σ, hσ_dm, hσ_pd, rfl⟩

/-- Reindexing relation between two `Fin`-indexed Stinespring operators. -/
def IsStinespringReindex {dA dB dE dA' dB' dE' : ℕ}
    (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ)
    (V' : Matrix (Fin dB' × Fin dE') (Fin dA') ℂ) : Prop :=
  ∃ (eA : Fin dA ≃ Fin dA') (eB : Fin dB ≃ Fin dB') (eE : Fin dE ≃ Fin dE'),
    ∀ p a, V' p a = V (eB.symm p.1, eE.symm p.2) (eA.symm a)

lemma sr_isStinespringReindex_refl {dA dB dE : ℕ}
    (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ) :
    IsStinespringReindex V V :=
  ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ _ => rfl⟩

lemma sr_isStinespringReindex_symm {dA dB dE dA' dB' dE' : ℕ}
    {V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ}
    {V' : Matrix (Fin dB' × Fin dE') (Fin dA') ℂ}
    (h : IsStinespringReindex V V') :
    IsStinespringReindex V' V := by
  obtain ⟨eA, eB, eE, hV⟩ := h
  refine ⟨eA.symm, eB.symm, eE.symm, fun p a => ?_⟩
  have h1 := hV (eB p.1, eE p.2) (eA a)
  simpa using h1.symm

lemma sr_isStinespringReindex_trans {dA1 dB1 dE1 dA2 dB2 dE2 dA3 dB3 dE3 : ℕ}
    {V1 : Matrix (Fin dB1 × Fin dE1) (Fin dA1) ℂ}
    {V2 : Matrix (Fin dB2 × Fin dE2) (Fin dA2) ℂ}
    {V3 : Matrix (Fin dB3 × Fin dE3) (Fin dA3) ℂ}
    (h12 : IsStinespringReindex V1 V2) (h23 : IsStinespringReindex V2 V3) :
    IsStinespringReindex V1 V3 := by
  obtain ⟨eA1, eB1, eE1, h1⟩ := h12
  obtain ⟨eA2, eB2, eE2, h2⟩ := h23
  refine ⟨eA1.trans eA2, eB1.trans eB2, eE1.trans eE2, fun p a => ?_⟩
  rw [h2, h1]; rfl

lemma sr_isStinespringReindex_cpTensorFin {dA1 dB1 dE1 dA1' dB1' dE1'
    dA2 dB2 dE2 dA2' dB2' dE2' : ℕ}
    {V1 : Matrix (Fin dB1 × Fin dE1) (Fin dA1) ℂ}
    {V1' : Matrix (Fin dB1' × Fin dE1') (Fin dA1') ℂ}
    {V2 : Matrix (Fin dB2 × Fin dE2) (Fin dA2) ℂ}
    {V2' : Matrix (Fin dB2' × Fin dE2') (Fin dA2') ℂ}
    (h1 : IsStinespringReindex V1 V1') (h2 : IsStinespringReindex V2 V2') :
    IsStinespringReindex (cpTensorFin V1 V2) (cpTensorFin V1' V2') := by
  obtain ⟨eA1, eB1, eE1, hV1⟩ := h1
  obtain ⟨eA2, eB2, eE2, hV2⟩ := h2
  refine ⟨finProdFinEquiv.symm.trans ((eA1.prodCongr eA2).trans finProdFinEquiv),
    finProdFinEquiv.symm.trans ((eB1.prodCongr eB2).trans finProdFinEquiv),
    finProdFinEquiv.symm.trans ((eE1.prodCongr eE2).trans finProdFinEquiv), fun p a => ?_⟩
  simp [cpTensorFin, hV1, hV2]

lemma sr_isStinespringReindex_cpTensorFin_comm {dA dB dE dA' dB' dE' : ℕ}
    (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ)
    (W : Matrix (Fin dB' × Fin dE') (Fin dA') ℂ) :
    IsStinespringReindex (cpTensorFin V W) (cpTensorFin W V) := by
  refine ⟨finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans finProdFinEquiv),
    finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans finProdFinEquiv),
    finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans finProdFinEquiv), fun p a => ?_⟩
  simp only [cpTensorFin, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.prodComm_symm,
    Equiv.symm_apply_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  ring

lemma sr_isStinespringReindex_cpTensorFin_interchange
    {dA1 dB1 dE1 dA2 dB2 dE2 dA3 dB3 dE3 dA4 dB4 dE4 : ℕ}
    (V1 : Matrix (Fin dB1 × Fin dE1) (Fin dA1) ℂ)
    (V2 : Matrix (Fin dB2 × Fin dE2) (Fin dA2) ℂ)
    (V3 : Matrix (Fin dB3 × Fin dE3) (Fin dA3) ℂ)
    (V4 : Matrix (Fin dB4 × Fin dE4) (Fin dA4) ℂ) :
    IsStinespringReindex
      (cpTensorFin (cpTensorFin V1 V2) (cpTensorFin V3 V4))
      (cpTensorFin (cpTensorFin V1 V3) (cpTensorFin V2 V4)) := by
  let swap4 : ∀ a b c d : ℕ, Fin ((a * b) * (c * d)) ≃ Fin ((a * c) * (b * d)) := fun a b c d =>
    finProdFinEquiv.symm.trans
      ((finProdFinEquiv.symm.prodCongr finProdFinEquiv.symm).trans
        ((Equiv.prodProdProdComm (Fin a) (Fin b) (Fin c) (Fin d)).trans
          ((finProdFinEquiv.prodCongr finProdFinEquiv).trans finProdFinEquiv)))
  refine ⟨swap4 dA1 dA2 dA3 dA4, swap4 dB1 dB2 dB3 dB4, swap4 dE1 dE2 dE3 dE4, fun p a => ?_⟩
  simp only [cpTensorFin, swap4, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.symm_apply_apply,
    Equiv.prodProdProdComm_symm, Equiv.prodProdProdComm_apply]
  ring

lemma sr_isStinespringReindex_cpTensorPow_one {dA dB dE : ℕ}
    (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ) :
    IsStinespringReindex V (cpTensorPow V 1) := by
  let e1 : ∀ d : ℕ, Fin d ≃ Fin (d ^ 1) := fun d => finCongr (pow_one d).symm
  have he1 : ∀ {d : ℕ} (x : Fin (d ^ 1)),
      (@finProdFinEquiv (d ^ 0) d).symm x = (⟨0, by simp⟩, (e1 d).symm x) := by
    intro d x
    apply Prod.ext
    · apply Fin.ext
      have hval := finProdFinEquiv_symm_apply (m := d ^ 0) (n := d) x
      simp only [hval, Fin.divNat, Fin.val_mk]
      exact Nat.div_eq_of_lt (by simpa using x.isLt)
    · apply Fin.ext
      have hval := finProdFinEquiv_symm_apply (m := d ^ 0) (n := d) x
      simp only [hval, Fin.modNat, Fin.val_mk, e1]
      exact Nat.mod_eq_of_lt (by simpa using x.isLt)
  refine ⟨e1 dA, e1 dB, e1 dE, fun p a => ?_⟩
  change cpTensorFin (cpTensorPow V 0) V p a = _
  simp only [cpTensorFin, cpTensorPow, one_mul, he1]

lemma sr_isStinespringReindex_cpTensorPow_prod {dA dB dE dA' dB' dE' : ℕ}
    (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ)
    (W : Matrix (Fin dB' × Fin dE') (Fin dA') ℂ) (n : ℕ) :
    IsStinespringReindex
      (cpTensorPow (cpTensorFin V W) n)
      (cpTensorFin (cpTensorPow V n) (cpTensorPow W n)) := by
  induction n with
  | zero =>
      refine ⟨finCongr (by simp), finCongr (by simp), finCongr (by simp), fun p a => ?_⟩
      simp [cpTensorPow, cpTensorFin]
  | succ n ih =>
      exact sr_isStinespringReindex_trans
        (sr_isStinespringReindex_cpTensorFin ih (sr_isStinespringReindex_refl (cpTensorFin V W)))
        (sr_isStinespringReindex_cpTensorFin_interchange (cpTensorPow V n) (cpTensorPow W n) V W)

/-- `sr.chiStar` is invariant under Stinespring input/output/environment reindexing. -/
private lemma sr_chiStar_reindex (sr : SandwichedRenyiInterface) {α : ℝ} (hα : 1 < α)
    {dA dB dE dA' dB' dE' : ℕ}
    {V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ}
    {V' : Matrix (Fin dB' × Fin dE') (Fin dA') ℂ}
    (hV : IsCPTP V) (hV' : IsCPTP V') (hdA : 0 < dA) (hdA' : 0 < dA')
    (hre : IsStinespringReindex V V') :
    sr.chiStar α V' = sr.chiStar α V := by
  obtain ⟨eA, eB, eE, hVeq⟩ := hre
  rw [sr.hChiStar_radius α hα V' hV' hdA', sr.hChiStar_radius α hα V hV hdA]
  have hcp : ∀ (ρ : Matrix (Fin dA) (Fin dA) ℂ),
      cpApply V' (Matrix.reindex eA eA ρ) = Matrix.reindex eB eB (cpApply V ρ) := by
    intro ρ
    ext b1' b2'
    simp only [cpApply, ptraceR, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, hVeq]
    rw [← eE.sum_comp]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← eA.sum_comp]
    refine Finset.sum_congr rfl fun a2 _ => ?_
    rw [← eA.sum_comp]
    simp
  have hdiv : ∀ (τ σ : Matrix (Fin dB) (Fin dB) ℂ), σ.IsHermitian →
      sandwichedRenyiDivFullRank α (Matrix.reindex eB eB τ) (Matrix.reindex eB eB σ) =
        sandwichedRenyiDivFullRank α τ σ := by
    intro τ σ hσ
    unfold sandwichedRenyiDivFullRank
    dsimp only
    rw [sr_psdPower_reindex eB hσ, ← sr_reindex_mul, ← sr_reindex_mul,
      schattenNorm_reindex eB eB _ (by linarith)]
  congr 1
  ext u
  constructor
  · rintro ⟨σ', hσ'_dm, hσ'_pd, rfl⟩
    let σ : Matrix (Fin dB) (Fin dB) ℂ := Matrix.reindex eB.symm eB.symm σ'
    have hσ_eq : Matrix.reindex eB eB σ = σ' := by
      ext i j; simp [σ, Matrix.reindex_apply, Matrix.submatrix_apply]
    have hσ_pd : σ.PosDef := sr_posDef_reindex eB.symm hσ'_pd
    have hσ_dm : IsDensityMatrix σ :=
      ⟨hσ_pd.posSemidef, by rw [← hσ'_dm.2]; exact reindex_trace eB.symm σ'⟩
    refine ⟨σ, hσ_dm, hσ_pd, ?_⟩
    congr 1; ext v
    constructor
    · rintro ⟨ρ', hρ', rfl⟩
      let ρ : Matrix (Fin dA) (Fin dA) ℂ := Matrix.reindex eA.symm eA.symm ρ'
      have hρ_eq : Matrix.reindex eA eA ρ = ρ' := by
        ext i j; simp [ρ, Matrix.reindex_apply, Matrix.submatrix_apply]
      have hρ_dm : IsDensityMatrix ρ :=
        ⟨reindex_posSemidef eA.symm hρ'.1, by rw [← hρ'.2]; exact reindex_trace eA.symm ρ'⟩
      refine ⟨ρ, hρ_dm, ?_⟩
      rw [← hρ_eq, hcp ρ, ← hσ_eq, hdiv (cpApply V ρ) σ hσ_pd.isHermitian]
    · rintro ⟨ρ, hρ, rfl⟩
      let ρ' : Matrix (Fin dA') (Fin dA') ℂ := Matrix.reindex eA eA ρ
      have hρ'_dm : IsDensityMatrix ρ' :=
        ⟨reindex_posSemidef eA hρ.1, by rw [← hρ.2]; exact reindex_trace eA ρ⟩
      refine ⟨ρ', hρ'_dm, ?_⟩
      rw [hcp ρ, ← hσ_eq, hdiv (cpApply V ρ) σ hσ_pd.isHermitian]
  · rintro ⟨σ, hσ_dm, hσ_pd, rfl⟩
    let σ' : Matrix (Fin dB') (Fin dB') ℂ := Matrix.reindex eB eB σ
    have hσ'_pd : σ'.PosDef := sr_posDef_reindex eB hσ_pd
    have hσ'_dm : IsDensityMatrix σ' :=
      ⟨hσ'_pd.posSemidef, by rw [← hσ_dm.2]; exact reindex_trace eB σ⟩
    refine ⟨σ', hσ'_dm, hσ'_pd, ?_⟩
    congr 1; ext v
    constructor
    · rintro ⟨ρ, hρ, rfl⟩
      let ρ' : Matrix (Fin dA') (Fin dA') ℂ := Matrix.reindex eA eA ρ
      have hρ'_dm : IsDensityMatrix ρ' :=
        ⟨reindex_posSemidef eA hρ.1, by rw [← hρ.2]; exact reindex_trace eA ρ⟩
      refine ⟨ρ', hρ'_dm, ?_⟩
      rw [hcp ρ, hdiv (cpApply V ρ) σ hσ_pd.isHermitian]
    · rintro ⟨ρ', hρ', rfl⟩
      let ρ : Matrix (Fin dA) (Fin dA) ℂ := Matrix.reindex eA.symm eA.symm ρ'
      have hρ_eq : Matrix.reindex eA eA ρ = ρ' := by
        ext i j; simp [ρ, Matrix.reindex_apply, Matrix.submatrix_apply]
      have hρ_dm : IsDensityMatrix ρ :=
        ⟨reindex_posSemidef eA.symm hρ'.1, by rw [← hρ'.2]; exact reindex_trace eA.symm ρ'⟩
      refine ⟨ρ, hρ_dm, ?_⟩
      rw [← hρ_eq, hcp ρ, hdiv (cpApply V ρ) σ hσ_pd.isHermitian]

/-- Uniform-state upper bound `χ_α^*(V) ≤ log dB` for all `α > 1`. -/
private lemma sr_chiStar_le_log_dim (sr : SandwichedRenyiInterface) {α : ℝ} (hα : 1 < α)
    {dA dB dE : ℕ} {V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ}
    (hV : IsCPTP V) (hdA : 0 < dA) :
    sr.chiStar α V ≤ Real.log (dB : ℝ) := by
  have hdB : 0 < dB := sr_pos_dOut_of_isCPTP hV hdA
  have hdB_pos : (0 : ℝ) < dB := Nat.cast_pos.mpr hdB
  let σ : Matrix (Fin dB) (Fin dB) ℂ := (((1 : ℝ) / dB : ℝ) : ℂ) • (1 : Matrix (Fin dB) (Fin dB) ℂ)
  have hσ_pd : σ.PosDef := sr_posDef_smul_one (by positivity)
  have hσ_dm : IsDensityMatrix σ := by
    refine ⟨hσ_pd.posSemidef, ?_⟩
    simp only [σ, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    have hne : ((dB : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hdB_pos)
    push_cast; field_simp
  rw [sr.hChiStar_radius α hα V hV hdA]
  refine le_trans (csInf_le (sr_chiStar_radius_bddBelow hα hV hdA) ⟨σ, hσ_dm, hσ_pd, rfl⟩) ?_
  rw [sr_sSup_sandwichedRenyi_eq_log_nuR hα hV hdA hσ_pd]
  set s := (1 - α) / (2 * α)
  have hpow : psdPower s σ = (((((1 : ℝ) / dB) ^ s) : ℝ) : ℂ) • (1 : Matrix (Fin dB) (Fin dB) ℂ) :=
    sr_psdPower_smul_one s (by positivity)
  have hnu_le : nuR α (sr_outputFilter (psdPower s σ) V) ≤ ((1 : ℝ) / dB) ^ (2 * s) := by
    have hne : { u : ℝ | ∃ ψ : Fin dA → ℂ,
        isUnitVec ψ ∧
        u = schattenNorm α (cpApply (sr_outputFilter (psdPower s σ) V) (pureProj ψ)) }.Nonempty := by
      let ψ0 : Fin dA → ℂ := Pi.single ⟨0, hdA⟩ 1
      exact ⟨_, ψ0, sr_unitVec_basis hdA, rfl⟩
    refine csSup_le hne ?_
    rintro u ⟨ψ, hψ, rfl⟩
    rw [sr_cpApply_outputFilter (psdPower s σ) V (pureProj ψ), (psdPower_isHermitian s σ).eq, hpow]
    have hsmul :
        (((((1 : ℝ) / dB) ^ s : ℝ) : ℂ) • (1 : Matrix (Fin dB) (Fin dB) ℂ)) *
          cpApply V (pureProj ψ) *
        (((((1 : ℝ) / dB) ^ s : ℝ) : ℂ) • (1 : Matrix (Fin dB) (Fin dB) ℂ)) =
        ((((((1 : ℝ) / dB) ^ (2 * s)) : ℝ) : ℂ)) • cpApply V (pureProj ψ) := by
      rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
        ← Complex.ofReal_mul, ← Real.rpow_add (by positivity), show s + s = 2 * s by ring]
    rw [hsmul, schattenNorm_smul_nonneg_psd
      (cpApply_posSemidef V (pureProj_posSemidef ψ)) (Real.rpow_nonneg (by positivity) _)
      (le_of_lt hα)]
    have hle1 : schattenNorm α (cpApply V (pureProj ψ)) ≤ 1 := by
      have hdm := cpApply_isDensityMatrix hV (pureProj_isDensityMatrix hψ)
      have hle := schattenNorm_le_trace_re hdm.1 (le_of_lt hα)
      rwa [hdm.2, Complex.one_re] at hle
    calc ((1 : ℝ) / dB) ^ (2 * s) * schattenNorm α (cpApply V (pureProj ψ))
        ≤ ((1 : ℝ) / dB) ^ (2 * s) * 1 :=
            mul_le_mul_of_nonneg_left hle1 (Real.rpow_nonneg (by positivity) _)
      _ = ((1 : ℝ) / dB) ^ (2 * s) := mul_one _
  have hnu_pos : 0 < nuR α (sr_outputFilter (psdPower s σ) V) :=
    sr_nuR_outputFilter_pos hα hV hdA hσ_pd
  have hc_pos : 0 < α / (α - 1) := div_pos (by linarith) (by linarith)
  calc (α / (α - 1)) * Real.log (nuR α (sr_outputFilter (psdPower s σ) V))
      ≤ (α / (α - 1)) * Real.log (((1 : ℝ) / dB) ^ (2 * s)) :=
          mul_le_mul_of_nonneg_left (Real.log_le_log hnu_pos hnu_le) (le_of_lt hc_pos)
    _ = (α / (α - 1)) * ((2 * s) * Real.log ((1 : ℝ) / dB)) := by
          rw [Real.log_rpow (by positivity)]
    _ = (α / (α - 1)) * ((2 * s) * (- Real.log (dB : ℝ))) := by
          rw [one_div, Real.log_inv]
    _ = Real.log (dB : ℝ) := by
          have h2s : 2 * s = (1 - α) / α := by dsimp only [s]; field_simp
          rw [h2s]
          have hne1 : α - 1 ≠ 0 := by linarith
          have hne2 : α ≠ 0 := by linarith
          field_simp
          ring

/-- **8. Theorem 1.4 (Sandwiched Rényi-`α` Holevo Additivity and Exact Single-Letter Classical
Strong-Converse Exponent, Section 6.2).** -/
theorem thm4_sandwiched_renyi_and_strong_converse :
    VuongTwoRowCompression →
      ∀ (sr : SandwichedRenyiInterface) (α : ℝ), 1 < α →
      ∀ (dA dB dE dA' dB' dE' : ℕ)
        (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ)
        (W : Matrix (Fin dB' × Fin dE') (Fin dA') ℂ),
        IsCPTP V → IsCPTP W → (dB ≤ 2 ∨ dE ≤ 2) → 0 < dA → 0 < dA' →
        -- Eq. (1.10): strong additivity of χ_α^*
        sr.chiStar α (cpTensorFin V W) = sr.chiStar α V + sr.chiStar α W ∧
        sr.CAlpha α V = sr.chiStar α V ∧
        sr.CAlpha α (cpTensorFin V W) = sr.chiStar α V + sr.CAlpha α W ∧
        -- Eq. (1.11): exact single-letter classical strong-converse exponent & vanishing below χ(N)
        (∀ R : ℝ, 0 ≤ R →
          sr.Esc R V =
            sSup { u : ℝ | ∃ β : ℝ, 1 < β ∧ u = ((β - 1) / β) * (R - sr.chiStar β V) } ∧
          (R ≤ holevoCap V → sr.Esc R V = 0)) := by
  intro hVuong sr α hα dA dB dE dA' dB' dE' V W hV hW hdim hdA hdA'
  have hNuRMult :
      ∀ (dIn dOut dE0 dIn' dOut' dE0' : ℕ)
        (V0 : Matrix (Fin dOut × Fin dE0) (Fin dIn) ℂ)
        (W0 : Matrix (Fin dOut' × Fin dE0') (Fin dIn') ℂ),
        (dOut ≤ 2 ∨ dE0 ≤ 2) →
        ∀ r : ℝ, 1 ≤ r →
          nuR r (cpTensorFin V0 W0) = nuR r V0 * nuR r W0 :=
    fun dIn dOut dE0 dIn' dOut' dE0' V0 W0 h0 r hr =>
      ((thm2_all_order_schatten_multiplicativity hVuong dIn dOut dE0 dIn' dOut' dE0' V0 W0 h0).1 r hr).2
  have hchiStar_add : ∀ (β : ℝ), 1 < β →
      ∀ (dUIn dUOut dUE : ℕ) (U : Matrix (Fin dUOut × Fin dUE) (Fin dUIn) ℂ),
        IsCPTP U → 0 < dUIn →
        sr.chiStar β (cpTensorFin V U) = sr.chiStar β V + sr.chiStar β U := by
    intro β hβ dUIn dUOut dUE U hU hdUIn
    have hVU : IsCPTP (cpTensorFin V U) := cpTensorFin_isCPTP hV hU
    have hdVU : 0 < dA * dUIn := Nat.mul_pos hdA hdUIn
    refine le_antisymm ?_ (sr.hChiStar_superadd β hβ V U hV hU hdA hdUIn)
    set s := (1 - β) / (2 * β)
    have hpair : ∀ (σ1 : Matrix (Fin dB) (Fin dB) ℂ) (σ2 : Matrix (Fin dUOut) (Fin dUOut) ℂ),
        IsDensityMatrix σ1 → σ1.PosDef → IsDensityMatrix σ2 → σ2.PosDef →
        sr.chiStar β (cpTensorFin V U) ≤
          (β / (β - 1)) * Real.log (nuR β (sr_outputFilter (psdPower s σ1) V)) +
          (β / (β - 1)) * Real.log (nuR β (sr_outputFilter (psdPower s σ2) U)) := by
      intro σ1 σ2 hσ1_dm hσ1_pd hσ2_dm hσ2_pd
      let σ12 : Matrix (Fin (dB * dUOut)) (Fin (dB * dUOut)) ℂ :=
        Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.kronecker σ1 σ2)
      have hσ12_pd : σ12.PosDef := sr_posDef_reindex finProdFinEquiv (sr_posDef_kronecker hσ1_pd hσ2_pd)
      have hσ12_dm : IsDensityMatrix σ12 := by
        refine ⟨hσ12_pd.posSemidef, ?_⟩
        rw [reindex_trace, sr_trace_kronecker, hσ1_dm.2, hσ2_dm.2, mul_one]
      have hle_inf : sr.chiStar β (cpTensorFin V U) ≤
          sSup { v : ℝ | ∃ ρ : Matrix (Fin (dA * dUIn)) (Fin (dA * dUIn)) ℂ,
            IsDensityMatrix ρ ∧ v = sandwichedRenyiDivFullRank β (cpApply (cpTensorFin V U) ρ) σ12 } := by
        rw [sr.hChiStar_radius β hβ (cpTensorFin V U) hVU hdVU]
        exact csInf_le (sr_chiStar_radius_bddBelow hβ hVU hdVU) ⟨σ12, hσ12_dm, hσ12_pd, rfl⟩
      rw [sr_sSup_sandwichedRenyi_eq_log_nuR hβ hVU hdVU hσ12_pd] at hle_inf
      have hpow12 : psdPower s σ12 =
          Matrix.reindex finProdFinEquiv finProdFinEquiv
            (Matrix.kronecker (psdPower s σ1) (psdPower s σ2)) := by
        rw [sr_psdPower_reindex finProdFinEquiv (kronecker_posSemidef hσ1_dm.1 hσ2_dm.1).isHermitian,
          sr_psdPower_kronecker hσ1_dm.1 hσ2_dm.1]
      rw [hpow12, sr_outputFilter_cpTensorFin] at hle_inf
      have hmult := hNuRMult dA dB dE dUIn dUOut dUE
        (sr_outputFilter (psdPower s σ1) V) (sr_outputFilter (psdPower s σ2) U) hdim β (le_of_lt hβ)
      rw [hmult] at hle_inf
      have hpos1 := sr_nuR_outputFilter_pos hβ hV hdA hσ1_pd
      have hpos2 := sr_nuR_outputFilter_pos hβ hU hdUIn hσ2_pd
      rw [Real.log_mul (ne_of_gt hpos1) (ne_of_gt hpos2), mul_add] at hle_inf
      exact hle_inf
    rw [sr.hChiStar_radius β hβ V hV hdA, sr.hChiStar_radius β hβ U hU hdUIn]
    have hstep1 : ∀ (σ2 : Matrix (Fin dUOut) (Fin dUOut) ℂ),
        IsDensityMatrix σ2 → σ2.PosDef →
        sr.chiStar β (cpTensorFin V U) -
          (β / (β - 1)) * Real.log (nuR β (sr_outputFilter (psdPower s σ2) U)) ≤
        sInf { u : ℝ | ∃ σ1 : Matrix (Fin dB) (Fin dB) ℂ,
          IsDensityMatrix σ1 ∧ σ1.PosDef ∧
          u = sSup { v : ℝ | ∃ ρ : Matrix (Fin dA) (Fin dA) ℂ,
            IsDensityMatrix ρ ∧ v = sandwichedRenyiDivFullRank β (cpApply V ρ) σ1 } } := by
      intro σ2 hσ2_dm hσ2_pd
      refine le_csInf (sr_chiStar_radius_nonempty hV hdA) ?_
      rintro u ⟨σ1, hσ1_dm, hσ1_pd, rfl⟩
      rw [sr_sSup_sandwichedRenyi_eq_log_nuR hβ hV hdA hσ1_pd]
      linarith [hpair σ1 σ2 hσ1_dm hσ1_pd hσ2_dm hσ2_pd]
    have hstep2 : sr.chiStar β (cpTensorFin V U) -
        sInf { u : ℝ | ∃ σ1 : Matrix (Fin dB) (Fin dB) ℂ,
          IsDensityMatrix σ1 ∧ σ1.PosDef ∧
          u = sSup { v : ℝ | ∃ ρ : Matrix (Fin dA) (Fin dA) ℂ,
            IsDensityMatrix ρ ∧ v = sandwichedRenyiDivFullRank β (cpApply V ρ) σ1 } } ≤
        sInf { u : ℝ | ∃ σ2 : Matrix (Fin dUOut) (Fin dUOut) ℂ,
          IsDensityMatrix σ2 ∧ σ2.PosDef ∧
          u = sSup { v : ℝ | ∃ ρ : Matrix (Fin dUIn) (Fin dUIn) ℂ,
            IsDensityMatrix ρ ∧ v = sandwichedRenyiDivFullRank β (cpApply U ρ) σ2 } } := by
      refine le_csInf (sr_chiStar_radius_nonempty hU hdUIn) ?_
      rintro u ⟨σ2, hσ2_dm, hσ2_pd, rfl⟩
      rw [sr_sSup_sandwichedRenyi_eq_log_nuR hβ hU hdUIn hσ2_pd]
      linarith [hstep1 σ2 hσ2_dm hσ2_pd]
    linarith
  have hpow_V : ∀ (β : ℝ), 1 < β → ∀ (n : ℕ),
      sr.chiStar β (cpTensorPow V (n + 1)) = ((n + 1 : ℝ)) * sr.chiStar β V := by
    intro β hβ n
    induction n with
    | zero =>
        simp only [Nat.cast_zero, zero_add, one_mul]
        exact sr_chiStar_reindex sr hβ hV (cpTensorPow_isCPTP hV 1) hdA
          (pow_pos hdA 1) (sr_isStinespringReindex_cpTensorPow_one V)
    | succ n ih =>
        have hre := sr_isStinespringReindex_cpTensorFin_comm V (cpTensorPow V (n + 1))
        have hstep : sr.chiStar β (cpTensorPow V (n + 2)) =
            sr.chiStar β (cpTensorFin V (cpTensorPow V (n + 1))) :=
          sr_chiStar_reindex sr hβ
            (cpTensorFin_isCPTP hV (cpTensorPow_isCPTP hV (n + 1)))
            (cpTensorPow_isCPTP hV (n + 2))
            (Nat.mul_pos hdA (pow_pos hdA (n + 1)))
            (pow_pos hdA (n + 2)) hre
        rw [hstep,
          hchiStar_add β hβ _ _ _ (cpTensorPow V (n + 1)) (cpTensorPow_isCPTP hV (n + 1))
            (pow_pos hdA (n + 1)),
          ih]
        push_cast; ring
  have hCAlpha_V : ∀ (β : ℝ), 1 < β → sr.CAlpha β V = sr.chiStar β V := by
    intro β hβ
    have hlim := sr.hCAlpha_reg β hβ V hV hdA
    have hconst : (fun n : ℕ => ((n + 1 : ℝ)⁻¹) * sr.chiStar β (cpTensorPow V (n + 1))) =
        fun _ : ℕ => sr.chiStar β V := by
      ext n
      rw [hpow_V β hβ n, inv_mul_cancel_left₀ (by positivity)]
    rw [hconst] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hpow_V_add : ∀ (n : ℕ) (dUIn dUOut dUE : ℕ)
      (U : Matrix (Fin dUOut × Fin dUE) (Fin dUIn) ℂ),
      IsCPTP U → 0 < dUIn →
      sr.chiStar α (cpTensorFin (cpTensorPow V (n + 1)) U) =
        ((n + 1 : ℝ)) * sr.chiStar α V + sr.chiStar α U := by
    intro n
    induction n with
    | zero =>
        intro dUIn dUOut dUE U hU hdUIn
        have hre := sr_isStinespringReindex_cpTensorFin
          (sr_isStinespringReindex_cpTensorPow_one V) (sr_isStinespringReindex_refl U)
        rw [sr_chiStar_reindex sr hα (cpTensorFin_isCPTP hV hU)
          (cpTensorFin_isCPTP (cpTensorPow_isCPTP hV 1) hU)
          (Nat.mul_pos hdA hdUIn) (Nat.mul_pos (pow_pos hdA 1) hdUIn) hre,
          hchiStar_add α hα dUIn dUOut dUE U hU hdUIn]
        simp
    | succ n ih =>
        intro dUIn dUOut dUE U hU hdUIn
        let swap3 : ∀ a b c : ℕ, Fin ((a * b) * c) ≃ Fin (b * (a * c)) := fun a b c =>
          finProdFinEquiv.symm.trans
            ((finProdFinEquiv.symm.prodCongr (Equiv.refl (Fin c))).trans
              (((Equiv.prodComm (Fin a) (Fin b)).prodCongr (Equiv.refl (Fin c))).trans
                ((Equiv.prodAssoc (Fin b) (Fin a) (Fin c)).trans
                  (((Equiv.refl (Fin b)).prodCongr finProdFinEquiv).trans finProdFinEquiv))))
        have hswap3 : ∀ {a b c : ℕ} (x : Fin ((a * b) * c)),
            finProdFinEquiv.symm (swap3 a b c x) =
              ((finProdFinEquiv.symm (finProdFinEquiv.symm x).1).2,
               finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm x).1).1,
                 (finProdFinEquiv.symm x).2)) := by
          intro a b c x
          simp [swap3]
        have hre : IsStinespringReindex
            (cpTensorFin V (cpTensorFin (cpTensorPow V (n + 1)) U))
            (cpTensorFin (cpTensorPow V (n + 2)) U) := by
          refine ⟨(swap3 (dA ^ (n + 1)) dA dUIn).symm, (swap3 (dB ^ (n + 1)) dB dUOut).symm,
            (swap3 (dE ^ (n + 1)) dE dUE).symm, fun p a => ?_⟩
          change cpTensorFin (cpTensorFin (cpTensorPow V (n + 1)) V) U p a =
            cpTensorFin V (cpTensorFin (cpTensorPow V (n + 1)) U)
              (swap3 (dB ^ (n + 1)) dB dUOut p.1, swap3 (dE ^ (n + 1)) dE dUE p.2)
              (swap3 (dA ^ (n + 1)) dA dUIn a)
          simp only [cpTensorFin]
          rw [hswap3 (a := dB ^ (n + 1)) (b := dB) (c := dUOut) p.1,
              hswap3 (a := dE ^ (n + 1)) (b := dE) (c := dUE) p.2,
              hswap3 (a := dA ^ (n + 1)) (b := dA) (c := dUIn) a]
          simp only [Equiv.symm_apply_apply]
          ring
        rw [sr_chiStar_reindex sr hα
          (cpTensorFin_isCPTP hV (cpTensorFin_isCPTP (cpTensorPow_isCPTP hV (n + 1)) hU))
          (cpTensorFin_isCPTP (cpTensorPow_isCPTP hV (n + 2)) hU)
          (Nat.mul_pos hdA (Nat.mul_pos (pow_pos hdA (n + 1)) hdUIn))
          (Nat.mul_pos (pow_pos hdA (n + 2)) hdUIn) hre,
          hchiStar_add α hα _ _ _ (cpTensorFin (cpTensorPow V (n + 1)) U)
            (cpTensorFin_isCPTP (cpTensorPow_isCPTP hV (n + 1)) hU)
            (Nat.mul_pos (pow_pos hdA (n + 1)) hdUIn),
          ih dUIn dUOut dUE U hU hdUIn]
        push_cast; ring
  refine ⟨hchiStar_add α hα dA' dB' dE' W hW hdA', hCAlpha_V α hα, ?_, ?_⟩
  · have hVW : IsCPTP (cpTensorFin V W) := cpTensorFin_isCPTP hV hW
    have hdVW : 0 < dA * dA' := Nat.mul_pos hdA hdA'
    have hlimVW := sr.hCAlpha_reg α hα (cpTensorFin V W) hVW hdVW
    have hlimW := sr.hCAlpha_reg α hα W hW hdA'
    have hterm : ∀ n : ℕ,
        ((n + 1 : ℝ)⁻¹) * sr.chiStar α (cpTensorPow (cpTensorFin V W) (n + 1)) =
        sr.chiStar α V + ((n + 1 : ℝ)⁻¹) * sr.chiStar α (cpTensorPow W (n + 1)) := by
      intro n
      have hre := sr_isStinespringReindex_symm
        (sr_isStinespringReindex_cpTensorPow_prod V W (n + 1))
      rw [sr_chiStar_reindex sr hα
        (cpTensorFin_isCPTP (cpTensorPow_isCPTP hV (n + 1)) (cpTensorPow_isCPTP hW (n + 1)))
        (cpTensorPow_isCPTP hVW (n + 1))
        (Nat.mul_pos (pow_pos hdA (n + 1)) (pow_pos hdA' (n + 1)))
        (pow_pos hdVW (n + 1)) hre,
        hpow_V_add n _ _ _ (cpTensorPow W (n + 1)) (cpTensorPow_isCPTP hW (n + 1))
          (pow_pos hdA' (n + 1)),
        mul_add, inv_mul_cancel_left₀ (by positivity)]
    have hfun : (fun n : ℕ => ((n + 1 : ℝ)⁻¹) * sr.chiStar α (cpTensorPow (cpTensorFin V W) (n + 1))) =
        (fun n : ℕ => sr.chiStar α V + ((n + 1 : ℝ)⁻¹) * sr.chiStar α (cpTensorPow W (n + 1))) :=
      funext hterm
    rw [hfun] at hlimVW
    exact tendsto_nhds_unique hlimVW (tendsto_const_nhds.add hlimW)
  · intro R hR
    have hEsc : sr.Esc R V =
        sSup { u : ℝ | ∃ β : ℝ, 1 < β ∧ u = ((β - 1) / β) * (R - sr.chiStar β V) } := by
      rw [sr.hEsc_formula R hR V hV hdA]
      congr 1; ext u
      constructor
      · rintro ⟨β, hβ, rfl⟩; exact ⟨β, hβ, by rw [hCAlpha_V β hβ]⟩
      · rintro ⟨β, hβ, rfl⟩; exact ⟨β, hβ, by rw [hCAlpha_V β hβ]⟩
    refine ⟨hEsc, fun hRle => ?_⟩
    rw [hEsc]
    set T := { u : ℝ | ∃ β : ℝ, 1 < β ∧ u = ((β - 1) / β) * (R - sr.chiStar β V) }
    have hT_ne : T.Nonempty := ⟨((2 - 1) / 2) * (R - sr.chiStar 2 V), 2, by norm_num, rfl⟩
    have hT_le0 : ∀ u ∈ T, u ≤ 0 := by
      rintro u ⟨β, hβ, rfl⟩
      have hge := sr.hChiStar_ge_holevo β hβ V hV hdA
      exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by linarith) (by linarith)) (by linarith)
    have hT_bdd : BddAbove T := ⟨0, hT_le0⟩
    refine le_antisymm (csSup_le hT_ne hT_le0) ?_
    refine le_of_forall_lt fun c hc => ?_
    have hB_le : ∀ β : ℝ, 1 < β → ((β - 1) / β) * (R - Real.log (dB : ℝ)) ≤ sSup T := by
      intro β hβ
      have hle_log := sr_chiStar_le_log_dim sr hβ hV hdA
      have h1 : ((β - 1) / β) * (R - Real.log (dB : ℝ)) ≤ ((β - 1) / β) * (R - sr.chiStar β V) :=
        mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (by linarith) (by linarith))
      exact le_trans h1 (le_csSup hT_bdd ⟨β, hβ, rfl⟩)
    by_cases hM : 0 ≤ R - Real.log (dB : ℝ)
    · have h2 := hB_le 2 (by norm_num)
      have hnn : 0 ≤ ((2 - 1 : ℝ) / 2) * (R - Real.log (dB : ℝ)) := by positivity
      linarith
    · push Not at hM
      set M : ℝ := Real.log (dB : ℝ) - R
      have hM_pos : 0 < M := by linarith
      set δ : ℝ := (-c) / (2 * M)
      have hδ_pos : 0 < δ := div_pos (by linarith) (by linarith)
      set β : ℝ := 1 + δ
      have hβ : 1 < β := by linarith
      have hbound : c < ((β - 1) / β) * (R - Real.log (dB : ℝ)) := by
        have h1 : (β - 1) / β < δ := by
          have hβ_pos : 0 < β := by linarith
          rw [div_lt_iff₀ hβ_pos]
          have hsub : β - 1 = δ := by dsimp only [β]; ring
          rw [hsub]
          nlinarith
        have h2 : ((β - 1) / β) * M < δ * M := mul_lt_mul_of_pos_right h1 hM_pos
        have h3 : δ * M = -c / 2 := by
          dsimp only [δ]
          field_simp
        have h4 : ((β - 1) / β) * (R - Real.log (dB : ℝ)) = -(((β - 1) / β) * M) := by
          dsimp only [M]; ring
        linarith
      exact lt_of_lt_of_le hbound (hB_le β hβ)

end SandwichedRenyiHelpers

end QubitAdditivity
