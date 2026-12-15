/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib
public import QubitAdditivity.Core
public import QubitAdditivity.TwoRowAnalysis

/-!
# Matching the Fuchs--Caves Basis and Polar-Unitary Purifier Ensemble (Section 3)

Unconditional proofs of:
- Shared functional-calculus (`psdPower`), unitary spectral invariance, Klein's inequality,
  concavity of von Neumann entropy, and PSD Schatten triangle inequalities;
- Polar decomposition (`W * Z = |Z|` with unitary `W`) and Cayley-transform unitary
  diagonalization;
- Lemma 3.1 (`f = ‖U_0* U_1‖_1 = ‖√P_0 √P_1‖_1`, `G ≥ 0`, `Tr(G) = Tr(P_0) + Tr(P_1)`);
- Lemma 3.2 (singular-marginal Fuchs--Caves orthonormal basis `X X* = G`);
- Lemma 3.3 (polar-unitary orthonormal basis `∑ |z_k⟩⟨z_k| = ρ_{AB}`,
  `∑ D_k (Tr_B |z_k⟩⟨z_k|) D_k* = G`);
- Proposition 3.4(1)--(2) (`E_F(ρ_{AB}) ≤ S(G)` and `‖G‖_r ≤ ∑_k ‖Tr_B |z_k⟩⟨z_k|‖_r =
  ∑_k ‖Tr_A |z_k⟩⟨z_k|‖_r` for all `1 ≤ r ≤ ∞`).
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder
open Polynomial

section FunctionalCalculusAndUnitary

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

lemma unitary_mul_conjTranspose_eq_one {U : Matrix α α ℂ} (hU : Uᴴ * U = 1) :
    U * Uᴴ = 1 := by
  have hdet : IsUnit U.det := by
    have h1 := congrArg Matrix.det hU
    rw [Matrix.det_mul, Matrix.det_one] at h1
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul_eq_one h1)
  have hinv : Uᴴ = U⁻¹ := by
    calc Uᴴ = Uᴴ * (U * U⁻¹) := by rw [Matrix.mul_nonsing_inv U hdet, Matrix.mul_one]
      _ = (Uᴴ * U) * U⁻¹ := by rw [Matrix.mul_assoc]
      _ = U⁻¹ := by rw [hU, Matrix.one_mul]
  rw [hinv, Matrix.mul_nonsing_inv U hdet]

lemma mul_eq_one_comm_complex {A B : Matrix α α ℂ} (h : A * B = 1) : B * A = 1 := by
  have hdet : IsUnit B.det := by
    have h1 := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_one] at h1
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul_eq_one h1)
  have hinv : A = B⁻¹ := by
    calc A = A * (B * B⁻¹) := by rw [Matrix.mul_nonsing_inv B hdet, Matrix.mul_one]
      _ = (A * B) * B⁻¹ := by rw [Matrix.mul_assoc]
      _ = B⁻¹ := by rw [h, Matrix.one_mul]
  rw [hinv, Matrix.mul_nonsing_inv B hdet]

private lemma complex_ofReal_nonneg {x : ℝ} (hx : 0 ≤ x) : (0 : ℂ) ≤ (x : ℂ) :=
  Complex.le_def.mpr ⟨by simpa using hx, by simp⟩

omit [DecidableEq α] in
lemma isHermitian_conj_unitary {A U : Matrix α α ℂ} (hA : A.IsHermitian) :
    (U * A * Uᴴ).IsHermitian := by
  change (U * A * Uᴴ)ᴴ = U * A * Uᴴ
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hA.eq, Matrix.mul_assoc]

omit [DecidableEq α] [DecidableEq β] in
lemma posSemidef_conj_matrix {A : Matrix α α ℂ} (hA : A.PosSemidef) (M : Matrix β α ℂ) :
    (M * A * Mᴴ).PosSemidef := by
  simpa [Matrix.mul_assoc] using hA.mul_mul_conjTranspose_same M

omit [Fintype α] [DecidableEq α] in
lemma posSemidef_sum {ι : Type*} (s : Finset ι) (A : ι → Matrix α α ℂ)
    (hA : ∀ k ∈ s, (A k).PosSemidef) :
    (∑ k ∈ s, A k).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.PosSemidef.zero]
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hA a (Finset.mem_insert_self a t)).add
      (ih fun k hk => hA k (Finset.mem_insert_of_mem hk))

lemma eigUnitary_star_mul_self {A : Matrix α α ℂ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix α α ℂ)ᴴ * (hA.eigenvectorUnitary : Matrix α α ℂ) = 1 :=
  hA.eigenvectorUnitary.2.1

lemma eigUnitary_mul_star_self {A : Matrix α α ℂ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix α α ℂ) * (hA.eigenvectorUnitary : Matrix α α ℂ)ᴴ = 1 :=
  hA.eigenvectorUnitary.2.2

lemma spectral_eq {A : Matrix α α ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix α α ℂ) *
      Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
      (hA.eigenvectorUnitary : Matrix α α ℂ)ᴴ := by
  have h := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  have hd : Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) =
      Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) := rfl
  rw [hd] at h
  exact h

lemma mulVec_eigUnitary_col {A : Matrix α α ℂ} (hA : A.IsHermitian) (k : α) :
    A *ᵥ (fun m => (hA.eigenvectorUnitary : Matrix α α ℂ) m k) =
      (hA.eigenvalues k : ℂ) • (fun m => (hA.eigenvectorUnitary : Matrix α α ℂ) m k) := by
  set U : Matrix α α ℂ := (hA.eigenvectorUnitary : Matrix α α ℂ)
  have hU : Uᴴ * U = 1 := eigUnitary_star_mul_self hA
  have hspec : A = U * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ := spectral_eq hA
  conv_lhs => rw [hspec]
  have hcol : Uᴴ *ᵥ (fun m => U m k) = Pi.single k 1 := by
    ext i
    have hmul : (Uᴴ * U) i k = if i = k then 1 else 0 := by rw [hU, Matrix.one_apply]
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.single_apply] using hmul
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hcol]
  ext m
  simp only [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Pi.single_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single k]
  · simp [mul_comm]
  · intro i _ hik; simp [hik]
  · intro hk; exact absurd (Finset.mem_univ k) hk

omit [DecidableEq α] in
lemma herm_star_mulVec {A : Matrix α α ℂ} (hA : A.IsHermitian) (x : α → ℂ) :
    star (A *ᵥ x) = star x ᵥ* A := by
  ext m
  simp only [Pi.star_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, star_sum, star_mul']
  refine Finset.sum_congr rfl fun r _ => ?_
  have hmr : star (A m r) = A r m := by
    have := congrFun (congrFun hA.eq r) m
    simpa [Matrix.conjTranspose_apply] using this
  rw [hmr, mul_comm]

omit [DecidableEq α] in
lemma herm_quadForm_im_zero {A : Matrix α α ℂ} (hA : A.IsHermitian) (x : α → ℂ) :
    (star x ⬝ᵥ (A *ᵥ x)).im = 0 := by
  have hsym : star (star x ⬝ᵥ (A *ᵥ x)) = star x ⬝ᵥ (A *ᵥ x) := by
    have h1 : star (star x ⬝ᵥ (A *ᵥ x)) = star (A *ᵥ x) ⬝ᵥ x := by
      simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [h1, herm_star_mulVec hA, Matrix.dotProduct_mulVec]
  have him := congrArg Complex.im hsym
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

omit [DecidableEq α] in
lemma sum_quadForm_eq_trace_conj (U A : Matrix α α ℂ) :
    ∑ k : α, star (fun m => U m k) ⬝ᵥ (A *ᵥ fun m => U m k) = (Uᴴ * A * U).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Matrix.conjTranspose_apply, Pi.star_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma sum_quadForm_unitary_eq_trace {U : Matrix α α ℂ} (hU : Uᴴ * U = 1) (A : Matrix α α ℂ) :
    ∑ k : α, star (fun m => U m k) ⬝ᵥ (A *ᵥ fun m => U m k) = A.trace := by
  rw [sum_quadForm_eq_trace_conj, Matrix.trace_mul_cycle, unitary_mul_conjTranspose_eq_one hU,
      Matrix.one_mul]

lemma charpoly_conj_unitary {A U : Matrix α α ℂ} (hU : Uᴴ * U = 1) :
    (U * A * Uᴴ).charpoly = A.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]

lemma sum_hermEigenvalues_conj_unitary {A U : Matrix α α ℂ} (hA : A.IsHermitian)
    (hU : Uᴴ * U = 1) (f : ℝ → ℝ) (hf0 : f 0 = 0) :
    ∑ i : α, f (hermEigenvalues (U * A * Uᴴ) i) = ∑ i : α, f (hermEigenvalues A i) := by
  have hchar : (X : ℂ[X]) ^ Fintype.card α * (U * A * Uᴴ).charpoly =
      (X : ℂ[X]) ^ Fintype.card α * A.charpoly := by
    rw [charpoly_conj_unitary hU]
  exact sum_hermEigenvalues_eq_of_charpoly_mul_X (isHermitian_conj_unitary hA) hA hchar f hf0

lemma vnEntropy_conj_unitary {A U : Matrix α α ℂ} (hA : A.IsHermitian) (hU : Uᴴ * U = 1) :
    vnEntropy (U * A * Uᴴ) = vnEntropy A := by
  unfold vnEntropy
  congr 1
  exact sum_hermEigenvalues_conj_unitary hA hU xLogx (by simp [xLogx])

lemma schattenNorm_eq_of_posSemidef {A : Matrix α α ℂ} (hA : A.PosSemidef) {r : ℝ} (_hr : 1 ≤ r) :
    schattenNorm r A = (∑ i : α, (hermEigenvalues A i) ^ r) ^ (1 / r) := by
  have hsq : Aᴴ * A = A * A := by rw [hA.isHermitian.eq]
  let U : Matrix α α ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix α α ℂ)
  let d : α → ℝ := hA.isHermitian.eigenvalues
  have hU : Uᴴ * U = 1 := eigUnitary_star_mul_self hA.isHermitian
  have hspec : A = U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ := spectral_eq hA.isHermitian
  have hAA : A * A = U * Matrix.diagonal (fun i => ((d i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
    rw [hspec]
    calc (U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ) *
         (U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ)
        = U * Matrix.diagonal (fun i => (d i : ℂ)) * (Uᴴ * U) *
          Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ := by simp [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => (d i : ℂ)) *
          Matrix.diagonal (fun i => (d i : ℂ))) * Uᴴ := by
          rw [hU, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => ((d i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
          congr 2
          rw [Matrix.diagonal_mul_diagonal]
          ext i j
          by_cases hij : i = j <;> simp [hij, sq]
  have hroots : ((Aᴴ * A).charpoly).roots =
      Multiset.map (fun i : α => ((d i ^ 2 : ℝ) : ℂ)) Finset.univ.val := by
    rw [hsq, hAA, charpoly_conj_unitary hU, Matrix.charpoly_diagonal, Polynomial.roots_prod]
    · simp only [Polynomial.roots_X_sub_C]
      exact Multiset.bind_singleton Finset.univ.val (fun i : α => ((d i ^ 2 : ℝ) : ℂ))
    · exact Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _
  have hrootsA := (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian.roots_charpoly_eq_eigenvalues
  rw [hrootsA] at hroots
  let g : ℂ → ℝ := fun z => (max 0 z.re) ^ (r / 2)
  have hsum := congrArg (fun s : Multiset ℂ => (s.map g).sum) hroots
  simp only [Multiset.map_map] at hsum
  have hfn1 : (g ∘ RCLike.ofReal ∘
      (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian.eigenvalues) =
      fun i : α => (max 0 (hermEigenvalues (Aᴴ * A) i)) ^ (r / 2) := by
    ext i
    simp only [Function.comp_apply, g, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re]
    rw [← hermEigenvalues_eq_eigenvalues (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian]
  have hfn2 : (g ∘ fun i : α => ((d i ^ 2 : ℝ) : ℂ)) = fun i : α => (d i) ^ r := by
    ext i
    have hdi : 0 ≤ d i := hA.eigenvalues_nonneg i
    simp only [Function.comp_apply, g, Complex.ofReal_re, max_eq_right (sq_nonneg (d i))]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hdi]
    congr 1; push_cast; ring
  rw [hfn1, hfn2] at hsum
  unfold schattenNorm
  rw [hermEigenvalues_eq_eigenvalues hA.isHermitian]
  exact congrArg (fun x : ℝ => x ^ (1 / r)) hsum

lemma schattenInftyNorm_eq_of_posSemidef {A : Matrix α α ℂ} (hA : A.PosSemidef) :
    schattenInftyNorm A = Finset.univ.fold max 0 (fun i : α => hermEigenvalues A i) := by
  have hsq : Aᴴ * A = A * A := by rw [hA.isHermitian.eq]
  let U : Matrix α α ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix α α ℂ)
  let d : α → ℝ := hA.isHermitian.eigenvalues
  have hU : Uᴴ * U = 1 := eigUnitary_star_mul_self hA.isHermitian
  have hspec : A = U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ := spectral_eq hA.isHermitian
  have hAA : A * A = U * Matrix.diagonal (fun i => ((d i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
    rw [hspec]
    calc (U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ) *
         (U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ)
        = U * Matrix.diagonal (fun i => (d i : ℂ)) * (Uᴴ * U) *
          Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ := by simp [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => (d i : ℂ)) *
          Matrix.diagonal (fun i => (d i : ℂ))) * Uᴴ := by
          rw [hU, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => ((d i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
          congr 2; rw [Matrix.diagonal_mul_diagonal]
          ext i j; by_cases hij : i = j <;> simp [hij, sq]
  have hroots : ((Aᴴ * A).charpoly).roots =
      Multiset.map (fun i : α => ((d i ^ 2 : ℝ) : ℂ)) Finset.univ.val := by
    rw [hsq, hAA, charpoly_conj_unitary hU, Matrix.charpoly_diagonal, Polynomial.roots_prod]
    · simp only [Polynomial.roots_X_sub_C]
      exact Multiset.bind_singleton Finset.univ.val (fun i : α => ((d i ^ 2 : ℝ) : ℂ))
    · exact Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _
  have hrootsA := (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian.roots_charpoly_eq_eigenvalues
  rw [hrootsA] at hroots
  have hmem_iff : ∀ x : ℝ,
      (∃ i : α, hermEigenvalues (Aᴴ * A) i = x) ↔ (∃ j : α, d j ^ 2 = x) := by
    intro x
    have hmem := congrArg (fun s : Multiset ℂ => (x : ℂ) ∈ s) hroots
    simp only [Multiset.mem_map, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal,
      Complex.ofReal_inj, Finset.mem_val, Finset.mem_univ, true_and] at hmem
    rw [hermEigenvalues_eq_eigenvalues (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian]
    exact hmem.to_iff
  have hfold_sq : Finset.univ.fold max 0 (fun i : α => max 0 (hermEigenvalues (Aᴴ * A) i)) =
      (Finset.univ.fold max 0 (fun i : α => hermEigenvalues A i)) ^ 2 := by
    set M := Finset.univ.fold max 0 (fun i : α => hermEigenvalues A i)
    have hMnn : 0 ≤ M := init_le_fold_max _ _ _
    apply le_antisymm
    · rw [Finset.fold_max_le]
      refine ⟨sq_nonneg M, fun i _ => ?_⟩
      rw [max_zero_hermEigenvalues (Matrix.posSemidef_conjTranspose_mul_self A)]
      obtain ⟨j, hj⟩ := (hmem_iff _).mp ⟨i, rfl⟩
      rw [← hj]
      have hdj_le : d j ≤ M := by
        have hle : hermEigenvalues A j ≤ M :=
          le_fold_max_of_mem (b := (0 : ℝ)) (f := fun i : α => hermEigenvalues A i) (Finset.mem_univ j)
        rw [hermEigenvalues_eq_eigenvalues hA.isHermitian] at hle
        exact hle
      exact pow_le_pow_left₀ (hA.eigenvalues_nonneg j) hdj_le 2
    · have hle : M ≤ Real.sqrt (Finset.univ.fold max 0
          (fun i : α => max 0 (hermEigenvalues (Aᴴ * A) i))) := by
        rw [Finset.fold_max_le]
        refine ⟨Real.sqrt_nonneg _, fun j _ => ?_⟩
        rw [hermEigenvalues_eq_eigenvalues hA.isHermitian]
        obtain ⟨i, hi⟩ := (hmem_iff (d j ^ 2)).mpr ⟨j, rfl⟩
        refine Real.le_sqrt_of_sq_le ?_
        rw [← hi, ← max_zero_hermEigenvalues (Matrix.posSemidef_conjTranspose_mul_self A) i]
        exact le_fold_max_of_mem (f := fun i : α => max 0 (hermEigenvalues (Aᴴ * A) i)) (Finset.mem_univ i)
      calc M ^ 2 ≤ (Real.sqrt (Finset.univ.fold max 0
              (fun i : α => max 0 (hermEigenvalues (Aᴴ * A) i)))) ^ 2 :=
            pow_le_pow_left₀ hMnn hle 2
        _ = Finset.univ.fold max 0 (fun i : α => max 0 (hermEigenvalues (Aᴴ * A) i)) :=
            Real.sq_sqrt (init_le_fold_max _ _ _)
  unfold schattenInftyNorm
  rw [hfold_sq, Real.sqrt_sq (init_le_fold_max _ _ _)]

lemma schattenNorm_conj_unitary_psd {A U : Matrix α α ℂ} (hA : A.PosSemidef) (hU : Uᴴ * U = 1)
    {r : ℝ} (hr : 1 ≤ r) :
    schattenNorm r (U * A * Uᴴ) = schattenNorm r A := by
  have hrpos : 0 < r := by linarith
  have hUAU : (U * A * Uᴴ).PosSemidef := posSemidef_conj_matrix hA U
  rw [schattenNorm_eq_of_posSemidef hUAU hr, schattenNorm_eq_of_posSemidef hA hr]
  congr 1
  exact sum_hermEigenvalues_conj_unitary hA.isHermitian hU (fun x => x ^ r)
    (Real.zero_rpow (ne_of_gt hrpos))

lemma schattenInftyNorm_conj_unitary_psd {A U : Matrix α α ℂ} (hA : A.PosSemidef)
    (hU : Uᴴ * U = 1) :
    schattenInftyNorm (U * A * Uᴴ) = schattenInftyNorm A := by
  have hUAU : (U * A * Uᴴ).PosSemidef := posSemidef_conj_matrix hA U
  rw [schattenInftyNorm_eq_of_posSemidef hUAU, schattenInftyNorm_eq_of_posSemidef hA]
  have h2 : (Uᴴ * (U * A)).PosSemidef := by
    rw [← Matrix.mul_assoc, hU, Matrix.one_mul]; exact hA
  have h := fold_max_hermEigenvalues_mul_comm (A := U * A) (B := Uᴴ) hUAU h2
  rw [← Matrix.mul_assoc, hU, Matrix.one_mul] at h
  have hL : (fun i : α => max 0 (hermEigenvalues (U * A * Uᴴ) i)) =
      fun i : α => hermEigenvalues (U * A * Uᴴ) i := by
    ext i; exact max_zero_hermEigenvalues hUAU i
  have hR : (fun i : α => max 0 (hermEigenvalues A i)) =
      fun i : α => hermEigenvalues A i := by
    ext i; exact max_zero_hermEigenvalues hA i
  rw [hL, hR] at h
  exact h

lemma psdPower_isHermitian (s : ℝ) (A : Matrix α α ℂ) : (psdPower s A).IsHermitian := by
  unfold psdPower
  split_ifs with h
  · apply isHermitian_conj_unitary
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.conjTranspose_apply, hij, Ne.symm hij]
  · simp [Matrix.IsHermitian]

lemma psdPower_posSemidef (s : ℝ) (A : Matrix α α ℂ) : (psdPower s A).PosSemidef := by
  unfold psdPower
  split_ifs with h
  · apply posSemidef_conj_matrix
    apply Matrix.PosSemidef.diagonal
    intro i
    by_cases hi : 0 < h.eigenvalues i
    · simp only [hi, ↓reduceIte]
      exact complex_ofReal_nonneg (Real.rpow_nonneg (le_of_lt hi) s)
    · simp [hi]
  · exact Matrix.PosSemidef.zero

lemma psdPower_mul_psdPower (s t : ℝ) (A : Matrix α α ℂ) :
    psdPower s A * psdPower t A = psdPower (s + t) A := by
  unfold psdPower
  split_ifs with h
  · set U : Matrix α α ℂ := (h.eigenvectorUnitary : Matrix α α ℂ)
    have hU : Uᴴ * U = 1 := eigUnitary_star_mul_self h
    calc (U * Matrix.diagonal (fun i =>
            ((if 0 < h.eigenvalues i then h.eigenvalues i ^ s else 0 : ℝ) : ℂ)) * Uᴴ) *
         (U * Matrix.diagonal (fun i =>
            ((if 0 < h.eigenvalues i then h.eigenvalues i ^ t else 0 : ℝ) : ℂ)) * Uᴴ)
        = U * (Matrix.diagonal (fun i =>
            ((if 0 < h.eigenvalues i then h.eigenvalues i ^ s else 0 : ℝ) : ℂ)) *
          Matrix.diagonal (fun i =>
            ((if 0 < h.eigenvalues i then h.eigenvalues i ^ t else 0 : ℝ) : ℂ))) * Uᴴ := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]
      _ = U * Matrix.diagonal (fun i =>
            ((if 0 < h.eigenvalues i then h.eigenvalues i ^ (s + t) else 0 : ℝ) : ℂ)) * Uᴴ := by
          congr 2
          rw [Matrix.diagonal_mul_diagonal]
          ext i j
          by_cases hij : i = j
          · subst hij
            simp only [Matrix.diagonal_apply_eq]
            by_cases hi : 0 < h.eigenvalues i
            · simp only [hi, ↓reduceIte, ← Complex.ofReal_mul, Real.rpow_add hi]
            · simp [hi]
          · simp [hij]
  · simp

lemma psdPower_one {A : Matrix α α ℂ} (hA : A.PosSemidef) : psdPower 1 A = A := by
  unfold psdPower
  split_ifs with h
  · have hdiag : Matrix.diagonal (fun i =>
        ((if 0 < h.eigenvalues i then h.eigenvalues i ^ (1 : ℝ) else 0 : ℝ) : ℂ)) =
        Matrix.diagonal (fun i => (h.eigenvalues i : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq]
        by_cases hi : 0 < h.eigenvalues i
        · simp [hi]
        · have h0 : h.eigenvalues i = 0 :=
            le_antisymm (not_lt.mp hi) (hA.eigenvalues_nonneg i)
          simp [h0]
      · simp [hij]
    rw [hdiag]
    exact (spectral_eq h).symm
  · exact absurd hA.isHermitian h

lemma psdPower_half_mul_self {A : Matrix α α ℂ} (hA : A.PosSemidef) :
    psdPower (1 / 2) A * psdPower (1 / 2) A = A := by
  rw [psdPower_mul_psdPower]
  norm_num
  exact psdPower_one hA

lemma psdPower_zero_mul {A : Matrix α α ℂ} (hA : A.PosSemidef) :
    psdPower 0 A * A = A := by
  calc psdPower 0 A * A = psdPower 0 A * psdPower 1 A := by rw [psdPower_one hA]
    _ = psdPower (0 + 1) A := psdPower_mul_psdPower 0 1 A
    _ = A := by rw [zero_add, psdPower_one hA]

lemma mul_psdPower_zero {A : Matrix α α ℂ} (hA : A.PosSemidef) :
    A * psdPower 0 A = A := by
  calc A * psdPower 0 A = psdPower 1 A * psdPower 0 A := by rw [psdPower_one hA]
    _ = psdPower (1 + 0) A := psdPower_mul_psdPower 1 0 A
    _ = A := by rw [add_zero, psdPower_one hA]

lemma psdPower_zero_idem (A : Matrix α α ℂ) : psdPower 0 A * psdPower 0 A = psdPower 0 A := by
  rw [psdPower_mul_psdPower, add_zero]

lemma proj_mul_psdPower_half_eq {P B : Matrix α α ℂ} (hB : B.PosSemidef)
    (hQB : psdPower 0 P * B = B) :
    psdPower 0 P * psdPower (1 / 2) B = psdPower (1 / 2) B := by
  set Q := psdPower 0 P
  have hQ_herm : Q.IsHermitian := psdPower_isHermitian 0 P
  set R := (1 - Q) * psdPower (1 / 2) B
  have hRR : R * Rᴴ = 0 := by
    have h1Q_herm : (1 - Q)ᴴ = 1 - Q := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hQ_herm.eq]
    have h1Q_B : (1 - Q) * B = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, hQB, sub_self]
    calc R * Rᴴ
        = (1 - Q) * (psdPower (1 / 2) B * psdPower (1 / 2) B) * (1 - Q) := by
          simp only [R, Matrix.conjTranspose_mul, (psdPower_isHermitian (1 / 2) B).eq,
            h1Q_herm, Matrix.mul_assoc]
      _ = (1 - Q) * B * (1 - Q) := by rw [psdPower_half_mul_self hB]
      _ = 0 := by rw [h1Q_B, Matrix.zero_mul]
  have hR_zero : R = 0 := by
    ext i j
    have hdiag : (R * Rᴴ) i i = 0 := by rw [hRR]; rfl
    rw [Matrix.mul_apply] at hdiag
    have hre := congrArg Complex.re hdiag
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.re_sum, Complex.ofReal_re, Complex.zero_re] at hre
    have hsq0 : ‖R i j‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg ‖R i k‖)).mp hre j (Finset.mem_univ j)
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (R i j)])
  have hsub : psdPower (1 / 2) B - Q * psdPower (1 / 2) B = 0 := by
    simpa [R, Matrix.sub_mul, Matrix.one_mul] using hR_zero
  exact (sub_eq_zero.mp hsub).symm

end FunctionalCalculusAndUnitary

section EntropyConcavityAndSchattenTriangle

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma herm_quadForm_eq_sum_eigenvalues {A : Matrix α α ℂ} (hA : A.IsHermitian) (x : α → ℂ) :
    (star x ⬝ᵥ (A *ᵥ x)).re =
      ∑ i : α, hermEigenvalues A i *
        ‖((hA.eigenvectorUnitary : Matrix α α ℂ)ᴴ *ᵥ x) i‖ ^ 2 := by
  let U : Matrix α α ℂ := (hA.eigenvectorUnitary : Matrix α α ℂ)
  have hspec : A = U * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ := spectral_eq hA
  let y : α → ℂ := Uᴴ *ᵥ x
  have h1 : star x ⬝ᵥ (A *ᵥ x) =
      ∑ i : α, (hA.eigenvalues i : ℂ) * (star (y i) * y i) := by
    have hmul : A *ᵥ x = U *ᵥ (Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *ᵥ y) := by
      conv_lhs => rw [hspec]
      simp [y, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hmul, Matrix.dotProduct_mulVec]
    have hleft : star x ᵥ* U = star y := by
      ext i
      simp [y, Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
    rw [hleft]
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [h1, hermEigenvalues_eq_eigenvalues hA]
  have h2 : ∀ i : α, ((hA.eigenvalues i : ℂ) * (star (y i) * y i)).re =
      hA.eigenvalues i * ‖y i‖ ^ 2 := by
    intro i
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        ← Complex.ofReal_mul, Complex.ofReal_re]
  simp only [Complex.re_sum, h2, y, U]

lemma herm_quadForm_eigenvector {A : Matrix α α ℂ} (hA : A.IsHermitian) (j : α) :
    (star (fun m => (hA.eigenvectorUnitary : Matrix α α ℂ) m j) ⬝ᵥ
      (A *ᵥ fun m => (hA.eigenvectorUnitary : Matrix α α ℂ) m j)).re =
      hermEigenvalues A j := by
  let U : Matrix α α ℂ := (hA.eigenvectorUnitary : Matrix α α ℂ)
  have hU : Uᴴ * U = 1 := eigUnitary_star_mul_self hA
  rw [herm_quadForm_eq_sum_eigenvalues hA]
  have hcol : ∀ l : α, (Uᴴ *ᵥ fun m => U m j) l = if l = j then 1 else 0 := by
    intro l
    have hmul : (Uᴴ * U) l j = if l = j then 1 else 0 := by rw [hU, Matrix.one_apply]
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hmul
  rw [Finset.sum_eq_single j]
  · change hermEigenvalues A j * ‖(Uᴴ *ᵥ fun m => U m j) j‖ ^ 2 = hermEigenvalues A j
    rw [hcol j]; simp
  · intro l _ hlj
    change hermEigenvalues A l * ‖(Uᴴ *ᵥ fun m => U m j) l‖ ^ 2 = 0
    rw [hcol l]; simp [hlj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

lemma unitary_transition_row_sum {U V : Matrix α α ℂ} (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (i : α) :
    ∑ j : α, ‖(Uᴴ * V) i j‖ ^ 2 = 1 := by
  have hW : (Uᴴ * V) * (Uᴴ * V)ᴴ = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc V Vᴴ, unitary_mul_conjTranspose_eq_one hV, Matrix.one_mul, hU]
  have hdiag : ((Uᴴ * V) * (Uᴴ * V)ᴴ) i i = 1 := by rw [hW]; simp
  rw [Matrix.mul_apply] at hdiag
  have hre := congrArg Complex.re hdiag
  simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.re_sum, Complex.ofReal_re, Complex.one_re] at hre
  exact hre

lemma unitary_transition_col_sum {U V : Matrix α α ℂ} (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (j : α) :
    ∑ i : α, ‖(Uᴴ * V) i j‖ ^ 2 = 1 := by
  have hW : (Uᴴ * V)ᴴ * (Uᴴ * V) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc U Uᴴ, unitary_mul_conjTranspose_eq_one hU, Matrix.one_mul, hV]
  have hdiag : ((Uᴴ * V)ᴴ * (Uᴴ * V)) j j = 1 := by rw [hW]; simp
  rw [Matrix.mul_apply] at hdiag
  have hre := congrArg Complex.re hdiag
  simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.re_sum, Complex.ofReal_re, Complex.one_re] at hre
  exact hre

omit [Fintype α] [DecidableEq α] in
/-- Finite-sum Minkowski inequality on `ℝ` for nonnegative terms (`1 ≤ r`). -/
lemma real_Lp_sum_le {ι : Type*} (s : Finset ι) (t : Finset α) (q : ι → α → ℝ)
    (hq : ∀ k ∈ s, ∀ i ∈ t, 0 ≤ q k i) {r : ℝ} (hr : 1 ≤ r) :
    (∑ i ∈ t, (∑ k ∈ s, q k i) ^ r) ^ (1 / r) ≤
      ∑ k ∈ s, (∑ i ∈ t, (q k i) ^ r) ^ (1 / r) := by
  classical
  have hrpos : 0 < r := by linarith
  induction s using Finset.induction_on with
  | empty =>
    simp [Real.zero_rpow (ne_of_gt hrpos), Real.zero_rpow (ne_of_gt (inv_pos.mpr hrpos))]
  | @insert a u ha ih =>
    rw [Finset.sum_insert ha]
    have hq_a : ∀ i ∈ t, 0 ≤ q a i := fun i hi => hq a (Finset.mem_insert_self a u) i hi
    have hq_u : ∀ k ∈ u, ∀ i ∈ t, 0 ≤ q k i := fun k hk i hi =>
      hq k (Finset.mem_insert_of_mem hk) i hi
    have hsum_u_nn : ∀ i ∈ t, 0 ≤ ∑ k ∈ u, q k i := fun i hi =>
      Finset.sum_nonneg fun k hk => hq_u k hk i hi
    have hadd := Real.Lp_add_le (s := t) (f := fun i => q a i) (g := fun i => ∑ k ∈ u, q k i) hr
    have h1 : (∑ i ∈ t, (∑ k ∈ insert a u, q k i) ^ r) ^ (1 / r) =
        (∑ i ∈ t, |q a i + ∑ k ∈ u, q k i| ^ r) ^ (1 / r) := by
      congr 1; refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_insert ha, abs_of_nonneg (add_nonneg (hq_a i hi) (hsum_u_nn i hi))]
    have h2 : (∑ i ∈ t, |q a i| ^ r) ^ (1 / r) = (∑ i ∈ t, (q a i) ^ r) ^ (1 / r) := by
      congr 1; refine Finset.sum_congr rfl fun i hi => by rw [abs_of_nonneg (hq_a i hi)]
    have h3 : (∑ i ∈ t, |∑ k ∈ u, q k i| ^ r) ^ (1 / r) =
        (∑ i ∈ t, (∑ k ∈ u, q k i) ^ r) ^ (1 / r) := by
      congr 1; refine Finset.sum_congr rfl fun i hi => by rw [abs_of_nonneg (hsum_u_nn i hi)]
    rw [h1]
    calc (∑ i ∈ t, |q a i + ∑ k ∈ u, q k i| ^ r) ^ (1 / r)
        ≤ (∑ i ∈ t, |q a i| ^ r) ^ (1 / r) + (∑ i ∈ t, |∑ k ∈ u, q k i| ^ r) ^ (1 / r) := hadd
      _ = (∑ i ∈ t, (q a i) ^ r) ^ (1 / r) + (∑ i ∈ t, (∑ k ∈ u, q k i) ^ r) ^ (1 / r) := by
          rw [h2, h3]
      _ ≤ (∑ i ∈ t, (q a i) ^ r) ^ (1 / r) + ∑ k ∈ u, (∑ i ∈ t, (q k i) ^ r) ^ (1 / r) :=
          add_le_add_right (ih hq_u) _

/-- **Concavity of von Neumann entropy** for finite convex combinations of PSD matrices
(via Klein's inequality). -/
theorem vnEntropy_concave {ι : Type*} [Fintype ι] (w : ι → ℝ) (A : ι → Matrix α α ℂ)
    (hw : ∀ k, 0 ≤ w k) (hw_sum : ∑ k, w k = 1)
    (hA : ∀ k, (A k).PosSemidef) (hAtr : ∀ k, (A k).trace.re = 1) :
    ∑ k, w k * vnEntropy (A k) ≤ vnEntropy (∑ k, (w k : ℂ) • A k) := by
  set B : Matrix α α ℂ := ∑ k, (w k : ℂ) • A k
  have hB_psd : B.PosSemidef :=
    posSemidef_sum Finset.univ _ fun k _ => (hA k).smul (complex_ofReal_nonneg (hw k))
  let VB : Matrix α α ℂ := (hB_psd.isHermitian.eigenvectorUnitary : Matrix α α ℂ)
  have hVB : VBᴴ * VB = 1 := eigUnitary_star_mul_self hB_psd.isHermitian
  let μ : α → ℝ := hermEigenvalues B
  have hμ_nn : ∀ j, 0 ≤ μ j := fun j => hermEigenvalues_nonneg hB_psd j
  have hμ_sum : ∑ j : α, μ j = 1 := by
    rw [← trace_re_eq_sum_hermEigenvalues hB_psd.isHermitian]
    simp [B, Matrix.trace_sum, Matrix.trace_smul, hAtr, hw_sum]
  have hklein : ∀ k : ι, 0 < w k →
      ∑ j : α, (star (fun m => VB m j) ⬝ᵥ (A k *ᵥ fun m => VB m j)).re *
          (if μ j = 0 then 0 else Real.log (μ j)) ≤
        ∑ i : α, xLogx (hermEigenvalues (A k) i) := by
    intro k hwk
    let VA : Matrix α α ℂ := ((hA k).isHermitian.eigenvectorUnitary : Matrix α α ℂ)
    have hVA : VAᴴ * VA = 1 := eigUnitary_star_mul_self (hA k).isHermitian
    let lamk : α → ℝ := hermEigenvalues (A k)
    let P : α → α → ℝ := fun i j => ‖(VAᴴ * VB) i j‖ ^ 2
    have hP_nn : ∀ i j, 0 ≤ P i j := fun i j => sq_nonneg _
    have hP_row : ∀ i, ∑ j : α, P i j = 1 := unitary_transition_row_sum hVA hVB
    have hP_col : ∀ j, ∑ i : α, P i j = 1 := unitary_transition_col_sum hVA hVB
    have hquad : ∀ j : α,
        (star (fun m => VB m j) ⬝ᵥ (A k *ᵥ fun m => VB m j)).re =
          ∑ i : α, lamk i * P i j := by
      intro j
      have h := herm_quadForm_eq_sum_eigenvalues (hA k).isHermitian (fun m => VB m j)
      refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
      simp [lamk, P, VA, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    have hsupp : ∀ j : α, μ j = 0 → ∀ i : α, lamk i * P i j = 0 := by
      intro j hμ0 i
      have hBq : (star (fun m => VB m j) ⬝ᵥ (B *ᵥ fun m => VB m j)).re = 0 := by
        simpa [VB, μ, hμ0] using herm_quadForm_eigenvector hB_psd.isHermitian j
      have hBexp : (star (fun m => VB m j) ⬝ᵥ (B *ᵥ fun m => VB m j)).re =
          ∑ r : ι, w r * (star (fun m => VB m j) ⬝ᵥ (A r *ᵥ fun m => VB m j)).re := by
        simp only [B, Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
          Complex.re_sum, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
      rw [hBexp] at hBq
      have hterm0 : w k * (star (fun m => VB m j) ⬝ᵥ (A k *ᵥ fun m => VB m j)).re = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun r _ =>
          mul_nonneg (hw r) (by simpa [RCLike.re_to_complex] using (hA r).re_dotProduct_nonneg _)).mp
          hBq k (Finset.mem_univ k)
      have hAk0 : (star (fun m => VB m j) ⬝ᵥ (A k *ᵥ fun m => VB m j)).re = 0 :=
        (mul_eq_zero.mp hterm0).resolve_left (ne_of_gt hwk)
      rw [hquad j] at hAk0
      exact (Finset.sum_eq_zero_iff_of_nonneg fun l _ =>
        mul_nonneg (hermEigenvalues_nonneg (hA k) l) (hP_nn l j)).mp hAk0 i (Finset.mem_univ i)
    have hpt : ∀ i j : α,
        lamk i * P i j * (if μ j = 0 then 0 else Real.log (μ j)) - P i j * xLogx (lamk i) ≤
          P i j * (μ j - lamk i) := by
      intro i j
      by_cases hlam0 : lamk i = 0
      · simp only [hlam0, zero_mul, xLogx, le_refl, ↓reduceIte, mul_zero, sub_self, sub_zero]
        exact mul_nonneg (hP_nn i j) (hμ_nn j)
      · have hlampos : 0 < lamk i := lt_of_le_of_ne (hermEigenvalues_nonneg (hA k) i) (Ne.symm hlam0)
        by_cases hP0 : P i j = 0
        · simp [hP0]
        · have hPpos : 0 < P i j := lt_of_le_of_ne (hP_nn i j) (Ne.symm hP0)
          have hμne : μ j ≠ 0 := by
            intro h0
            exact (mul_ne_zero (ne_of_gt hlampos) (ne_of_gt hPpos)) (hsupp j h0 i)
          have hμpos : 0 < μ j := lt_of_le_of_ne (hμ_nn j) (Ne.symm hμne)
          simp only [hμne, ↓reduceIte, xLogx, not_le.mpr hlampos]
          have hlog : Real.log (μ j / lamk i) ≤ μ j / lamk i - 1 :=
            Real.log_le_sub_one_of_pos (div_pos hμpos hlampos)
          rw [Real.log_div (ne_of_gt hμpos) (ne_of_gt hlampos)] at hlog
          have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hlampos)
          have h1 : lamk i * (Real.log (μ j) - Real.log (lamk i)) ≤ μ j - lamk i := by
            have heq : lamk i * (μ j / lamk i - 1) = μ j - lamk i := by field_simp
            linarith
          have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hPpos)
          linarith
    have hsum_ij := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hpt i j
    simp only [Finset.sum_sub_distrib] at hsum_ij
    have hL1 : ∑ i : α, ∑ j : α, lamk i * P i j * (if μ j = 0 then 0 else Real.log (μ j)) =
        ∑ j : α, (star (fun m => VB m j) ⬝ᵥ (A k *ᵥ fun m => VB m j)).re *
          (if μ j = 0 then 0 else Real.log (μ j)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => by rw [hquad j, Finset.sum_mul]
    have hL2 : ∑ i : α, ∑ j : α, P i j * xLogx (lamk i) = ∑ i : α, xLogx (lamk i) :=
      Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, hP_row i, one_mul]
    have hR : ∑ i : α, ∑ j : α, P i j * (μ j - lamk i) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      have hR1 : ∑ i : α, ∑ j : α, P i j * μ j = 1 := by
        rw [Finset.sum_comm]
        calc ∑ j : α, ∑ i : α, P i j * μ j = ∑ j : α, (∑ i : α, P i j) * μ j :=
              Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
          _ = ∑ j : α, μ j := by simp [hP_col]
          _ = 1 := hμ_sum
      have hR2 : ∑ i : α, ∑ j : α, P i j * lamk i = 1 := by
        calc ∑ i : α, ∑ j : α, P i j * lamk i = ∑ i : α, (∑ j : α, P i j) * lamk i :=
              Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
          _ = ∑ i : α, lamk i := by simp [hP_row]
          _ = (A k).trace.re := (trace_re_eq_sum_hermEigenvalues (hA k).isHermitian).symm
          _ = 1 := hAtr k
      rw [hR1, hR2, sub_self]
    rw [hL1, hL2, hR] at hsum_ij
    linarith
  have havg : ∑ k : ι, w k *
      (∑ j : α, (star (fun m => VB m j) ⬝ᵥ (A k *ᵥ fun m => VB m j)).re *
          (if μ j = 0 then 0 else Real.log (μ j))) ≤
      ∑ k : ι, w k * (∑ i : α, xLogx (hermEigenvalues (A k) i)) := by
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hwk : w k = 0
    · simp [hwk]
    · exact mul_le_mul_of_nonneg_left
        (hklein k (lt_of_le_of_ne (hw k) (Ne.symm hwk))) (hw k)
  have hLHS_eq : ∑ k : ι, w k *
      (∑ j : α, (star (fun m => VB m j) ⬝ᵥ (A k *ᵥ fun m => VB m j)).re *
          (if μ j = 0 then 0 else Real.log (μ j))) =
      ∑ j : α, xLogx (μ j) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hBq : (star (fun m => VB m j) ⬝ᵥ (B *ᵥ fun m => VB m j)).re = μ j :=
      herm_quadForm_eigenvector hB_psd.isHermitian j
    have hsum_k : ∑ k : ι, w k * (star (fun m => VB m j) ⬝ᵥ (A k *ᵥ fun m => VB m j)).re = μ j := by
      rw [← hBq]
      simp only [B, Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
        Complex.re_sum, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    calc ∑ k : ι, w k * ((star (fun m => VB m j) ⬝ᵥ (A k *ᵥ fun m => VB m j)).re *
            (if μ j = 0 then 0 else Real.log (μ j)))
        = (∑ k : ι, w k * (star (fun m => VB m j) ⬝ᵥ (A k *ᵥ fun m => VB m j)).re) *
            (if μ j = 0 then 0 else Real.log (μ j)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
      _ = μ j * (if μ j = 0 then 0 else Real.log (μ j)) := by rw [hsum_k]
      _ = xLogx (μ j) := by
          by_cases h0 : μ j = 0
          · simp [h0, xLogx]
          · have hpos : 0 < μ j := lt_of_le_of_ne (hμ_nn j) (Ne.symm h0)
            simp [h0, xLogx, not_le.mpr hpos]
  rw [hLHS_eq] at havg
  unfold vnEntropy
  simp only [mul_neg, Finset.sum_neg_distrib]
  linarith

/-- **Triangle inequality for Schatten `r`-norm (`1 ≤ r < ∞`) on finite sums of PSD matrices.** -/
theorem schattenNorm_sum_le_psd {ι : Type*} [Fintype ι] (A : ι → Matrix α α ℂ)
    (hA : ∀ k, (A k).PosSemidef) {r : ℝ} (hr : 1 ≤ r) :
    schattenNorm r (∑ k, A k) ≤ ∑ k, schattenNorm r (A k) := by
  set B : Matrix α α ℂ := ∑ k, A k
  have hB_psd : B.PosSemidef := posSemidef_sum Finset.univ A fun k _ => hA k
  let UB : Matrix α α ℂ := (hB_psd.isHermitian.eigenvectorUnitary : Matrix α α ℂ)
  have hUB : UBᴴ * UB = 1 := eigUnitary_star_mul_self hB_psd.isHermitian
  let q : ι → α → ℝ := fun k i =>
    (star (fun m => UB m i) ⬝ᵥ (A k *ᵥ fun m => UB m i)).re
  have hq_nn : ∀ k i, 0 ≤ q k i := fun k i => by
    simpa [q, RCLike.re_to_complex] using (hA k).re_dotProduct_nonneg _
  have heigB : ∀ i : α, hermEigenvalues B i = ∑ k : ι, q k i := by
    intro i
    rw [← herm_quadForm_eigenvector hB_psd.isHermitian i]
    simp only [B, q, UB, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
  have hmink : (∑ i : α, (∑ k : ι, q k i) ^ r) ^ (1 / r) ≤
      ∑ k : ι, (∑ i : α, (q k i) ^ r) ^ (1 / r) :=
    real_Lp_sum_le Finset.univ Finset.univ q (fun k _ i _ => hq_nn k i) hr
  have hjensen : ∀ k : ι, (∑ i : α, (q k i) ^ r) ^ (1 / r) ≤ schattenNorm r (A k) := by
    intro k
    rw [schattenNorm_eq_of_posSemidef (hA k) hr]
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hq_nn k i) r) ?_
      (by positivity)
    let UA : Matrix α α ℂ := ((hA k).isHermitian.eigenvectorUnitary : Matrix α α ℂ)
    have hUA : UAᴴ * UA = 1 := eigUnitary_star_mul_self (hA k).isHermitian
    let P : α → α → ℝ := fun j i => ‖(UAᴴ * UB) j i‖ ^ 2
    have hP_col : ∀ i, ∑ j : α, P j i = 1 := unitary_transition_col_sum hUA hUB
    have hP_row : ∀ j, ∑ i : α, P j i = 1 := unitary_transition_row_sum hUA hUB
    have hq_exp : ∀ i : α, q k i = ∑ j : α, P j i * hermEigenvalues (A k) j := by
      intro i
      have h := herm_quadForm_eq_sum_eigenvalues (hA k).isHermitian (fun m => UB m i)
      refine h.trans (Finset.sum_congr rfl fun j _ => ?_)
      rw [mul_comm]
      simp [P, UA, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    have hstep : ∀ i : α, (q k i) ^ r ≤ ∑ j : α, P j i * (hermEigenvalues (A k) j) ^ r := by
      intro i
      rw [hq_exp i]
      exact (convexOn_rpow hr).map_sum_le (fun j _ => sq_nonneg _) (hP_col i)
        (fun j _ => Set.mem_Ici.mpr (hermEigenvalues_nonneg (hA k) j))
    calc ∑ i : α, (q k i) ^ r
        ≤ ∑ i : α, ∑ j : α, P j i * (hermEigenvalues (A k) j) ^ r :=
          Finset.sum_le_sum fun i _ => hstep i
      _ = ∑ j : α, (∑ i : α, P j i) * (hermEigenvalues (A k) j) ^ r := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ j : α, (hermEigenvalues (A k) j) ^ r := by simp [hP_row]
  rw [schattenNorm_eq_of_posSemidef hB_psd hr]
  calc (∑ i : α, (hermEigenvalues B i) ^ r) ^ (1 / r)
      = (∑ i : α, (∑ k : ι, q k i) ^ r) ^ (1 / r) := by simp [heigB]
    _ ≤ ∑ k : ι, (∑ i : α, (q k i) ^ r) ^ (1 / r) := hmink
    _ ≤ ∑ k : ι, schattenNorm r (A k) := Finset.sum_le_sum fun k _ => hjensen k

/-- **Triangle inequality for Schatten `∞`-norm on finite sums of PSD matrices.** -/
theorem schattenInftyNorm_sum_le_psd {ι : Type*} [Fintype ι] (A : ι → Matrix α α ℂ)
    (hA : ∀ k, (A k).PosSemidef) :
    schattenInftyNorm (∑ k, A k) ≤ ∑ k, schattenInftyNorm (A k) := by
  set B : Matrix α α ℂ := ∑ k, A k
  have hB_psd : B.PosSemidef := posSemidef_sum Finset.univ A fun k _ => hA k
  let UB : Matrix α α ℂ := (hB_psd.isHermitian.eigenvectorUnitary : Matrix α α ℂ)
  have hUB : UBᴴ * UB = 1 := eigUnitary_star_mul_self hB_psd.isHermitian
  rw [schattenInftyNorm_eq_of_posSemidef hB_psd, Finset.fold_max_le]
  refine ⟨Finset.sum_nonneg fun k _ => Real.sqrt_nonneg _, fun i _ => ?_⟩
  have heigB : hermEigenvalues B i =
      ∑ k : ι, (star (fun m => UB m i) ⬝ᵥ (A k *ᵥ fun m => UB m i)).re := by
    rw [← herm_quadForm_eigenvector hB_psd.isHermitian i]
    simp only [B, UB, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
  rw [heigB]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [schattenInftyNorm_eq_of_posSemidef (hA k)]
  let UA : Matrix α α ℂ := ((hA k).isHermitian.eigenvectorUnitary : Matrix α α ℂ)
  have hUA : UAᴴ * UA = 1 := eigUnitary_star_mul_self (hA k).isHermitian
  rw [herm_quadForm_eq_sum_eigenvalues (hA k).isHermitian]
  set M := Finset.univ.fold max 0 (fun j : α => hermEigenvalues (A k) j)
  have hcol : ∑ j : α, ‖(UAᴴ *ᵥ fun m => UB m i) j‖ ^ 2 = 1 := by
    have := unitary_transition_col_sum hUA hUB i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  calc ∑ j : α, hermEigenvalues (A k) j * ‖(UAᴴ *ᵥ fun m => UB m i) j‖ ^ 2
      ≤ ∑ j : α, M * ‖(UAᴴ *ᵥ fun m => UB m i) j‖ ^ 2 :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right
            (le_fold_max_of_mem (f := fun j : α => hermEigenvalues (A k) j) (Finset.mem_univ j))
            (sq_nonneg _)
    _ = M * ∑ j : α, ‖(UAᴴ *ᵥ fun m => UB m i) j‖ ^ 2 := (Finset.mul_sum _ _ _).symm
    _ = M := by rw [hcol, mul_one]

end EntropyConcavityAndSchattenTriangle

section PolarAndUnitaryDiagonalization

/-- **Polar decomposition:** For any square complex matrix `Z`, there exists a unitary matrix `W`
such that `Wᴴ * W = 1` and `W * Z = psdPower (1 / 2) (Zᴴ * Z)`. -/
theorem exists_polar_unitary {d : ℕ} (Z : Matrix (Fin d) (Fin d) ℂ) :
    ∃ W : Matrix (Fin d) (Fin d) ℂ,
      Wᴴ * W = 1 ∧ W * Z = psdPower (1 / 2) (Zᴴ * Z) := by
  have hZZ : (Zᴴ * Z).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self Z
  let VR : Matrix (Fin d) (Fin d) ℂ := (hZZ.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  have hVR : VRᴴ * VR = 1 := eigUnitary_star_mul_self hZZ.isHermitian
  have hVR' : VR * VRᴴ = 1 := eigUnitary_mul_star_self hZZ.isHermitian
  let lam : Fin d → ℝ := hZZ.isHermitian.eigenvalues
  let σ : Fin d → ℝ := fun k => Real.sqrt (lam k)
  let s : Set (Fin d) := { k | 0 < lam k }
  let uvec : Fin d → EuclideanSpace ℂ (Fin d) := fun k =>
    (WithLp.equiv 2 (Fin d → ℂ)).symm (fun m => ((σ k)⁻¹ : ℂ) * (Z *ᵥ fun r => VR r k) m)
  have hinner_Zv : ∀ j k : Fin d,
      star (Z *ᵥ fun r => VR r j) ⬝ᵥ (Z *ᵥ fun r => VR r k) =
        if j = k then (lam k : ℂ) else 0 := by
    intro j k
    have hspec : Zᴴ * Z = VR * Matrix.diagonal (fun i => (lam i : ℂ)) * VRᴴ :=
      spectral_eq hZZ.isHermitian
    have hmul : (VRᴴ * (Zᴴ * Z) * VR) j k = if j = k then (lam k : ℂ) else 0 := by
      rw [hspec]
      calc (VRᴴ * (VR * Matrix.diagonal (fun i => (lam i : ℂ)) * VRᴴ) * VR) j k
          = ((VRᴴ * VR) * Matrix.diagonal (fun i => (lam i : ℂ)) * (VRᴴ * VR)) j k := by
            simp [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun i => (lam i : ℂ)) j k := by rw [hVR, Matrix.one_mul, Matrix.mul_one]
        _ = if j = k then (lam k : ℂ) else 0 := by by_cases hjk : j = k <;> simp [hjk]
    rw [← hmul]
    have hdot : star (Z *ᵥ fun r => VR r j) ⬝ᵥ (Z *ᵥ fun r => VR r k) =
        (star (fun r => VR r j) ⬝ᵥ ((Zᴴ * Z) *ᵥ fun r => VR r k)) := by
      calc star (Z *ᵥ fun r => VR r j) ⬝ᵥ (Z *ᵥ fun r => VR r k)
          = (star (fun r => VR r j) ᵥ* Zᴴ) ⬝ᵥ (Z *ᵥ fun r => VR r k) := by
            congr 1; ext m
            simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
              star_sum, star_mul', mul_comm]
        _ = star (fun r => VR r j) ⬝ᵥ (Zᴴ *ᵥ (Z *ᵥ fun r => VR r k)) :=
            (Matrix.dotProduct_mulVec _ _ _).symm
        _ = star (fun r => VR r j) ⬝ᵥ ((Zᴴ * Z) *ᵥ fun r => VR r k) := by
            rw [Matrix.mulVec_mulVec]
    rw [hdot]
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.star_apply,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    refine Finset.sum_congr rfl fun l _ => ?_
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]
    ring
  have horth : Orthonormal ℂ (s.domRestrict uvec) := by
    rw [orthonormal_iff_ite]
    rintro ⟨j, hj⟩ ⟨k, hk⟩
    have hjpos : 0 < lam j := hj
    have hkpos : 0 < lam k := hk
    have hσj : 0 < σ j := Real.sqrt_pos.mpr hjpos
    have hσk : 0 < σ k := Real.sqrt_pos.mpr hkpos
    change inner ℂ (uvec j) (uvec k) = if (⟨j, hj⟩ : s) = ⟨k, hk⟩ then 1 else 0
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    have hdot' : dotProduct (uvec k).ofLp (star (uvec j).ofLp) =
        ((σ j)⁻¹ * (σ k)⁻¹ : ℂ) *
          (star (Z *ᵥ fun r => VR r j) ⬝ᵥ (Z *ᵥ fun r => VR r k)) := by
      simp only [uvec, dotProduct, Pi.star_apply, WithLp.equiv_symm_apply]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp
      ring
    rw [hdot', hinner_Zv j k]
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte]
      have hsq : σ j * σ j = lam j := Real.mul_self_sqrt (le_of_lt hjpos)
      have hne : (σ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hσj)
      rw [← hsq]
      push_cast
      field_simp [hne]
    · have hne : (⟨j, hj⟩ : s) ≠ ⟨k, hk⟩ := fun h => hjk (congrArg Subtype.val h)
      simp [hjk, hne]
  obtain ⟨bL, hbL⟩ := horth.exists_orthonormalBasis_extension_of_card_eq (by simp)
  let VL : Matrix (Fin d) (Fin d) ℂ := fun m k => (bL k).ofLp m
  have hVL : VLᴴ * VL = 1 := by
    ext j k
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hjk := orthonormal_iff_ite.mp bL.orthonormal j k
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hjk
    calc ∑ x : Fin d, VLᴴ j x * VL x k
        = ∑ x : Fin d, (bL k).ofLp x * (starRingEnd ℂ) ((bL j).ofLp x) :=
          Finset.sum_congr rfl fun x _ => by
            change star ((bL j).ofLp x) * (bL k).ofLp x = _
            rw [mul_comm, Complex.star_def]
      _ = if j = k then 1 else 0 := by simpa [dotProduct] using hjk
  have hSVD : Z * VR = VL * Matrix.diagonal (fun k => (σ k : ℂ)) := by
    ext m k
    rw [Matrix.mul_diagonal]
    have hLHS : (Z * VR) m k = (Z *ᵥ fun r => VR r k) m := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [hLHS]
    by_cases hk : 0 < lam k
    · have hσk : 0 < σ k := Real.sqrt_pos.mpr hk
      have hne : (σ k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hσk)
      have hbk : VL m k = ((σ k)⁻¹ : ℂ) * (Z *ᵥ fun r => VR r k) m := by
        have := congrArg (fun x : EuclideanSpace ℂ (Fin d) => x.ofLp m) (hbL k hk)
        simpa [VL, uvec] using this
      rw [hbk]
      field_simp [hne]
    · have hlam0 : lam k = 0 := le_antisymm (not_lt.mp hk) (hZZ.eigenvalues_nonneg k)
      have hσ0 : σ k = 0 := by simp [σ, hlam0]
      rw [hσ0, Complex.ofReal_zero, mul_zero]
      have hnorm0 := hinner_Zv k k
      simp only [↓reduceIte, hlam0, Complex.ofReal_zero] at hnorm0
      have hre := congrArg Complex.re hnorm0
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
        ← Complex.ofReal_pow, Complex.re_sum, Complex.ofReal_re, Complex.zero_re] at hre
      have hm0 : ‖(Z *ᵥ fun r => VR r k) m‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).mp hre m (Finset.mem_univ m)
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg ((Z *ᵥ fun r => VR r k) m)])
  refine ⟨VR * VLᴴ, ?_, ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc VRᴴ VR, hVR, Matrix.one_mul, unitary_mul_conjTranspose_eq_one hVL]
  · calc (VR * VLᴴ) * Z
        = VR * VLᴴ * (Z * VR) * VRᴴ := by simp only [Matrix.mul_assoc, hVR', Matrix.mul_one]
      _ = VR * (VLᴴ * VL) * Matrix.diagonal (fun k => (σ k : ℂ)) * VRᴴ := by
          rw [hSVD]; simp [Matrix.mul_assoc]
      _ = VR * Matrix.diagonal (fun k => (σ k : ℂ)) * VRᴴ := by rw [hVL, Matrix.mul_one]
      _ = psdPower (1 / 2) (Zᴴ * Z) := by
          unfold psdPower
          split_ifs with h
          · congr 2
            ext i j
            by_cases hij : i = j
            · subst hij
              simp only [Matrix.diagonal_apply_eq]
              by_cases hi : 0 < h.eigenvalues i
              · simp only [hi, ↓reduceIte, σ, lam, Real.sqrt_eq_rpow]
              · have h0 : h.eigenvalues i = 0 := le_antisymm (not_lt.mp hi) (hZZ.eigenvalues_nonneg i)
                simp [σ, lam, h0]
            · simp [hij]
          · exact absurd hZZ.isHermitian h

/-- **Cayley-transform unitary diagonalization:** Every unitary matrix `W` admits a unitary
eigenbasis `UC` with unimodular eigenvalues `e^{i θ_k}`. -/
theorem exists_unitary_eigenbasis {d : ℕ} (W : Matrix (Fin d) (Fin d) ℂ) (hW : Wᴴ * W = 1) :
    ∃ (UC : Matrix (Fin d) (Fin d) ℂ) (θ : Fin d → ℝ),
      UCᴴ * UC = 1 ∧
      ∀ k : Fin d, W *ᵥ (fun m => UC m k) =
        Complex.exp (Complex.I * (θ k : ℂ)) • (fun m => UC m k) := by
  have hex : ∃ α : ℝ, (W.charpoly).eval (Complex.exp (Complex.I * (α : ℂ))) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hinf : Set.Infinite (Set.range (fun n : ℕ => Complex.exp (Complex.I * ((n : ℝ) : ℂ)))) := by
      refine Set.infinite_range_of_injective ?_
      intro m n hmn
      rw [Complex.exp_eq_exp_iff_exists_int] at hmn
      obtain ⟨k, hk⟩ := hmn
      by_cases hkeq : k = 0
      · subst hkeq
        simp only [Int.cast_zero, zero_mul, add_zero] at hk
        have h1 : ((m : ℝ) : ℂ) = ((n : ℝ) : ℂ) := mul_left_cancel₀ Complex.I_ne_zero hk
        exact_mod_cast Complex.ofReal_injective h1
      · have h1 : ((m : ℝ) : ℂ) = ((n : ℝ) : ℂ) + ((2 * Real.pi * k : ℝ) : ℂ) := by
          apply mul_left_cancel₀ Complex.I_ne_zero
          convert hk using 1
          push_cast; ring
        have hreal : (m : ℝ) = (n : ℝ) + 2 * Real.pi * (k : ℝ) := by
          exact_mod_cast h1
        have hpi : (((((m : ℤ) - (n : ℤ)) : ℚ) / (2 * (k : ℚ)) : ℚ) : ℝ) = Real.pi := by
          have hk0 : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hkeq
          push_cast
          field_simp [hk0]
          linarith
        exact absurd ⟨((m : ℤ) - (n : ℤ) : ℚ) / (2 * k : ℚ), hpi⟩ irrational_pi
    have hsub : Set.range (fun n : ℕ => Complex.exp (Complex.I * ((n : ℝ) : ℂ))) ⊆
        { z : ℂ | (W.charpoly).eval z = 0 } := by
      rintro _ ⟨n, rfl⟩
      exact hall n
    have hfin : { z : ℂ | (W.charpoly).eval z = 0 }.Finite := by
      have hne : W.charpoly ≠ 0 := W.charpoly_monic.ne_zero
      refine (W.charpoly.roots.toFinset.finite_toSet).subset ?_
      intro z hz
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne,
        Polynomial.IsRoot.def]
      exact hz
    exact hinf (hfin.subset hsub)
  obtain ⟨α, hα⟩ := hex
  set c : ℂ := Complex.exp (Complex.I * (α : ℂ))
  have hc_conj : star c = c⁻¹ := by
    simp only [c, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal, neg_mul, Complex.exp_neg]
  have hc_ne : c ≠ 0 := Complex.exp_ne_zero _
  set W0 : Matrix (Fin d) (Fin d) ℂ := c⁻¹ • W
  have hW0_unit : W0ᴴ * W0 = 1 := by
    simp only [W0, Matrix.conjTranspose_smul, star_inv₀, hc_conj, inv_inv,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc_ne, one_smul, hW]
  have hW0_unit' : W0 * W0ᴴ = 1 := unitary_mul_conjTranspose_eq_one hW0_unit
  have hdet_ne : (1 - W0).det ≠ 0 := by
    have hev : (W.charpoly).eval c = (c • (1 : Matrix (Fin d) (Fin d) ℂ) - W).det := by
      rw [Matrix.charpoly]
      change (Polynomial.evalRingHom c) (Matrix.det (Matrix.charmatrix W)) = _
      rw [RingHom.map_det]
      congr 1
      ext i j
      by_cases hij : i = j
      · subst hij; simp [Matrix.charmatrix]
      · simp [Matrix.charmatrix, hij]
    rw [hev] at hα
    have hfac : c • (1 - W0) = c • (1 : Matrix (Fin d) (Fin d) ℂ) - W := by
      simp [W0, smul_sub, smul_smul, mul_inv_cancel₀ hc_ne]
    intro h0
    have hdet0 : (c • (1 - W0)).det = 0 := by rw [Matrix.det_smul, h0, mul_zero]
    rw [hfac] at hdet0
    exact hα hdet0
  set Inv : Matrix (Fin d) (Fin d) ℂ := (1 - W0)⁻¹
  have hInvL : Inv * (1 - W0) = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_ne)
  have hInvR : (1 - W0) * Inv = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet_ne)
  have hcomm : (1 + W0) * Inv = Inv * (1 + W0) := by
    have h1 : (1 - W0) * (1 + W0) = (1 + W0) * (1 - W0) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
        Matrix.one_mul, Matrix.mul_one]
      abel
    calc (1 + W0) * Inv
        = Inv * (1 - W0) * (1 + W0) * Inv := by rw [hInvL, Matrix.one_mul]
      _ = Inv * ((1 - W0) * (1 + W0)) * Inv := by simp [Matrix.mul_assoc]
      _ = Inv * ((1 + W0) * (1 - W0)) * Inv := by rw [h1]
      _ = Inv * (1 + W0) * ((1 - W0) * Inv) := by simp [Matrix.mul_assoc]
      _ = Inv * (1 + W0) := by rw [hInvR, Matrix.mul_one]
  set H : Matrix (Fin d) (Fin d) ℂ := Complex.I • ((1 + W0) * Inv)
  have hH_herm : H.IsHermitian := by
    change Hᴴ = H
    have h1mW0_H : (1 - W0)ᴴ = - W0ᴴ * (1 - W0) := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.neg_mul, Matrix.mul_sub,
          Matrix.mul_one, hW0_unit]
      abel
    have h1pW0_H : (1 + W0)ᴴ = W0ᴴ * (1 + W0) := by
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.mul_add, Matrix.mul_one, hW0_unit]
      abel
    have hInvH : Invᴴ = - Inv * W0 := by
      have hmul : (1 - W0)ᴴ * (- Inv * W0) = 1 := by
        have hneg : - Inv * W0 = -(Inv * W0) := Matrix.neg_mul Inv W0
        rw [h1mW0_H, hneg, Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_mul, neg_neg,
            Matrix.mul_assoc, ← Matrix.mul_assoc (1 - W0) Inv, hInvR, Matrix.one_mul, hW0_unit]
      have hmul2 : (1 - W0)ᴴ * Invᴴ = 1 := by
        rw [← Matrix.conjTranspose_mul, hInvL, Matrix.conjTranspose_one]
      have hmul_comm : (- Inv * W0) * (1 - W0)ᴴ = 1 := mul_eq_one_comm_complex hmul
      calc Invᴴ = ((- Inv * W0) * (1 - W0)ᴴ) * Invᴴ := by rw [hmul_comm, Matrix.one_mul]
        _ = (- Inv * W0) * ((1 - W0)ᴴ * Invᴴ) := by simp [Matrix.mul_assoc]
        _ = - Inv * W0 := by rw [hmul2, Matrix.mul_one]
    calc Hᴴ = (-Complex.I) • (Invᴴ * (1 + W0)ᴴ) := by
          simp [H, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul]
      _ = (-Complex.I) • ((- Inv * W0) * (W0ᴴ * (1 + W0))) := by rw [hInvH, h1pW0_H]
      _ = Complex.I • (Inv * (W0 * W0ᴴ) * (1 + W0)) := by
          simp [Matrix.mul_assoc, smul_neg, neg_smul]
      _ = Complex.I • (Inv * (1 + W0)) := by rw [hW0_unit', Matrix.mul_one]
      _ = H := by rw [← hcomm]
  have hCayley : (H + Complex.I • (1 : Matrix (Fin d) (Fin d) ℂ)) * W0 =
      H - Complex.I • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    have h1 : H * (1 - W0) = Complex.I • (1 + W0) := by
      calc H * (1 - W0) = Complex.I • ((1 + W0) * (Inv * (1 - W0))) := by
            simp only [H, Matrix.smul_mul, Matrix.mul_assoc]
        _ = Complex.I • (1 + W0) := by rw [hInvL, Matrix.mul_one]
    rw [Matrix.mul_sub, Matrix.mul_one] at h1
    have hI1 : (Complex.I • (1 : Matrix (Fin d) (Fin d) ℂ)) * W0 = Complex.I • W0 := by
      rw [Matrix.smul_mul, Matrix.one_mul]
    rw [Matrix.add_mul, hI1]
    have h2 : H - H * W0 = Complex.I • (1 : Matrix (Fin d) (Fin d) ℂ) + Complex.I • W0 := by
      simpa [smul_add] using h1
    rw [eq_sub_iff_add_eq]
    calc (H * W0 + Complex.I • W0) + Complex.I • (1 : Matrix (Fin d) (Fin d) ℂ)
        = H * W0 + (Complex.I • (1 : Matrix (Fin d) (Fin d) ℂ) + Complex.I • W0) := by abel
      _ = H * W0 + (H - H * W0) := by rw [← h2]
      _ = H := by abel
  let UC : Matrix (Fin d) (Fin d) ℂ := (hH_herm.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  have hUC : UCᴴ * UC = 1 := eigUnitary_star_mul_self hH_herm
  let μ : Fin d → ℂ := fun k =>
    c * (((hH_herm.eigenvalues k : ℂ) - Complex.I) / ((hH_herm.eigenvalues k : ℂ) + Complex.I))
  have hμ_norm : ∀ k : Fin d, ‖μ k‖ = 1 := by
    intro k
    have hc1 : ‖c‖ = 1 := by
      have : Complex.I * (α : ℂ) = (α : ℂ) * Complex.I := mul_comm _ _
      rw [show c = Complex.exp ((α : ℂ) * Complex.I) by simp [c, this]]
      exact Complex.norm_exp_ofReal_mul_I α
    have hnum_den : ‖((hH_herm.eigenvalues k : ℂ) - Complex.I)‖ =
        ‖((hH_herm.eigenvalues k : ℂ) + Complex.I)‖ := by
      have hconj : star ((hH_herm.eigenvalues k : ℂ) + Complex.I) =
          (hH_herm.eigenvalues k : ℂ) - Complex.I := by
        simp [sub_eq_add_neg]
      rw [← hconj, norm_star]
    have hden_ne : ‖((hH_herm.eigenvalues k : ℂ) + Complex.I)‖ ≠ 0 := by
      rw [norm_ne_zero_iff]
      intro h0
      have him := congrArg Complex.im h0
      simp at him
    simp only [μ, norm_mul, norm_div, hc1, one_mul, hnum_den, div_self hden_ne]
  let θ : Fin d → ℝ := fun k => Complex.arg (μ k)
  refine ⟨UC, θ, hUC, fun k => ?_⟩
  have hμ_eq : Complex.exp (Complex.I * (θ k : ℂ)) = μ k := by
    have h := Complex.norm_mul_exp_arg_mul_I (μ k)
    rw [hμ_norm k, Complex.ofReal_one, one_mul, mul_comm] at h
    exact h
  rw [hμ_eq]
  have hHeig : H *ᵥ (fun m => UC m k) = (hH_herm.eigenvalues k : ℂ) • (fun m => UC m k) :=
    mulVec_eigUnitary_col hH_herm k
  have hrel := congrArg (fun M => M *ᵥ (fun m => UC m k)) hCayley
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hrel
  have hleft : (H + Complex.I • (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ (W0 *ᵥ fun m => UC m k) =
      ((hH_herm.eigenvalues k : ℂ) - Complex.I) • (fun m => UC m k) := by
    rw [hHeig, ← sub_smul] at hrel
    simpa [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hrel
  have hHW0 : H * W0 = W0 * H := by
    have h1 : W0 * (1 + W0) = (1 + W0) * W0 := by simp [Matrix.mul_add, Matrix.add_mul]
    have h2 : W0 * Inv = Inv * W0 := by
      have h3 : (1 - W0) * W0 = W0 * (1 - W0) := by simp [Matrix.sub_mul, Matrix.mul_sub]
      calc W0 * Inv = Inv * (1 - W0) * W0 * Inv := by rw [hInvL, Matrix.one_mul]
        _ = Inv * ((1 - W0) * W0) * Inv := by simp [Matrix.mul_assoc]
        _ = Inv * (W0 * (1 - W0)) * Inv := by rw [h3]
        _ = Inv * W0 * ((1 - W0) * Inv) := by simp [Matrix.mul_assoc]
        _ = Inv * W0 := by rw [hInvR, Matrix.mul_one]
    simp only [H, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, h2, ← Matrix.mul_assoc W0, h1]
  have hHeigW0 : H *ᵥ (W0 *ᵥ fun m => UC m k) =
      (hH_herm.eigenvalues k : ℂ) • (W0 *ᵥ fun m => UC m k) := by
    rw [Matrix.mulVec_mulVec, hHW0, ← Matrix.mulVec_mulVec, hHeig, Matrix.mulVec_smul]
  have hI1v : (Complex.I • (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ (W0 *ᵥ fun m => UC m k) =
      Complex.I • (W0 *ᵥ fun m => UC m k) := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [Matrix.add_mulVec, hHeigW0, hI1v, ← add_smul] at hleft
  have hden_ne : (hH_herm.eigenvalues k : ℂ) + Complex.I ≠ 0 := by
    intro h0; have him := congrArg Complex.im h0; simp at him
  have hW0eig : W0 *ᵥ (fun m => UC m k) =
      (((hH_herm.eigenvalues k : ℂ) - Complex.I) / ((hH_herm.eigenvalues k : ℂ) + Complex.I)) •
        (fun m => UC m k) := by
    have h := congrArg (fun v => (((hH_herm.eigenvalues k : ℂ) + Complex.I)⁻¹) • v) hleft
    simp only [smul_smul, inv_mul_cancel₀ hden_ne, one_smul] at h
    rw [div_eq_inv_mul, h]
  have hW_eq : W = c • W0 := by simp [W0, smul_smul, mul_inv_cancel₀ hc_ne]
  rw [hW_eq, Matrix.smul_mulVec, hW0eig, smul_smul]

end PolarAndUnitaryDiagonalization

section Section3MainProofs

private lemma ptraceR_pureProj_posSemidef {α β : Type*} [Fintype α] [Fintype β]
    (ψ : α × β → ℂ) : (ptraceR (pureProj ψ)).PosSemidef := by
  let col : β → Matrix α (Fin 1) ℂ := fun b i _ => ψ (i, b)
  have hsum_b : ptraceR (pureProj ψ) = ∑ b : β, col b * (col b)ᴴ := by
    ext i j
    rw [Matrix.sum_apply]
    change ∑ b : β, ψ (i, b) * star (ψ (j, b)) = ∑ b : β, (col b * (col b)ᴴ) i j
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.mul_apply, Fin.sum_univ_one]
    rfl
  rw [hsum_b]
  exact posSemidef_sum Finset.univ _ fun b _ => Matrix.posSemidef_self_mul_conjTranspose _

private lemma ptraceL_pureProj_posSemidef {α β : Type*} [Fintype α] [Fintype β]
    (ψ : α × β → ℂ) : (ptraceL (pureProj ψ)).PosSemidef := by
  let col : α → Matrix β (Fin 1) ℂ := fun a b _ => ψ (a, b)
  have hsum_a : ptraceL (pureProj ψ) = ∑ a : α, col a * (col a)ᴴ := by
    ext i j
    rw [Matrix.sum_apply]
    change ∑ a : α, ψ (a, i) * star (ψ (a, j)) = ∑ a : α, (col a * (col a)ᴴ) i j
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_apply, Fin.sum_univ_one]
    rfl
  rw [hsum_a]
  exact posSemidef_sum Finset.univ _ fun a _ => Matrix.posSemidef_self_mul_conjTranspose _

/-- **Section 3 Matching Engine (Lemmas 3.1--3.3 & Proposition 3.4).** -/
theorem sec3_fuchs_caves_and_polar_matching :
    ∀ (dB dC : ℕ) (U0 U1 : Matrix (Fin dB) (Fin dC) ℂ),
      let P0 := U0 * U0ᴴ
      let P1 := U1 * U1ᴴ
      let G := gramMatrixG U0 U1
      let ρAB := reducedRhoAB U0 U1
      schattenNorm 1 (U0ᴴ * U1) =
        schattenNorm 1 (psdPower (1 / 2) P0 * psdPower (1 / 2) P1) ∧
      G.PosSemidef ∧
      G.trace = P0.trace + P1.trace ∧
      (∃ UB : Matrix (Fin dB) (Fin dB) ℂ,
        UBᴴ * UB = 1 ∧
        let X : Matrix (Fin 2) (Fin dB) ℂ := fun i j =>
          let b : Fin dB → ℂ := fun m => UB m j
          let Pi := if i.val = 0 then P0 else P1
          (Real.sqrt (star b ⬝ᵥ (Pi *ᵥ b)).re : ℂ)
        X * Xᴴ = G) ∧
      (∃ (UC : Matrix (Fin dC) (Fin dC) ℂ) (φ : Fin dC → ℝ),
        UCᴴ * UC = 1 ∧
        let z : Fin dC → Fin 2 × Fin dB → ℂ := fun k p =>
          let v : Fin dC → ℂ := fun m => UC m k
          if p.1.val = 0 then (U0 *ᵥ v) p.2 else (U1 *ᵥ v) p.2
        let D : Fin dC → Matrix (Fin 2) (Fin 2) ℂ := fun k =>
          !![1, 0; 0, Complex.exp (Complex.I * (φ k : ℂ))]
        (∑ k : Fin dC, pureProj (z k) = ρAB) ∧
        (∑ k : Fin dC, D k * ptraceR (pureProj (z k)) * (D k)ᴴ = G) ∧
        (G.trace = 1 → entanglementOfFormation ρAB ≤ vnEntropy G) ∧
        (∀ r : ℝ, 1 ≤ r →
          schattenNorm r G ≤ ∑ k : Fin dC, schattenNorm r (ptraceR (pureProj (z k))) ∧
          ∀ k : Fin dC,
            schattenNorm r (ptraceR (pureProj (z k))) =
              schattenNorm r (ptraceL (pureProj (z k)))) ∧
        (schattenInftyNorm G ≤ ∑ k : Fin dC, schattenInftyNorm (ptraceR (pureProj (z k))) ∧
          ∀ k : Fin dC,
            schattenInftyNorm (ptraceR (pureProj (z k))) =
              schattenInftyNorm (ptraceL (pureProj (z k))))) := by
  intro dB dC U0 U1
  dsimp only
  set P0 := U0 * U0ᴴ
  set P1 := U1 * U1ᴴ
  set G := gramMatrixG U0 U1
  set ρAB := reducedRhoAB U0 U1
  have hP0_psd : P0.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose U0
  have hP1_psd : P1.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose U1
  set sP0 := psdPower (1 / 2) P0
  set sP1 := psdPower (1 / 2) P1
  have hsP0_h : sP0.IsHermitian := psdPower_isHermitian (1 / 2) P0
  have hsP1_h : sP1.IsHermitian := psdPower_isHermitian (1 / 2) P1
  -- (1a) Lemma 3.1 trace-norm identity
  have hf_eq : schattenNorm 1 (U0ᴴ * U1) = schattenNorm 1 (sP0 * sP1) := by
    unfold schattenNorm
    simp only [one_div, inv_one, Real.rpow_one]
    have hZ1 : ((U0ᴴ * U1)ᴴ * (U0ᴴ * U1)).PosSemidef :=
      Matrix.posSemidef_conjTranspose_mul_self (U0ᴴ * U1)
    have hZ2 : ((sP0 * sP1)ᴴ * (sP0 * sP1)).PosSemidef :=
      Matrix.posSemidef_conjTranspose_mul_self (sP0 * sP1)
    have hM : (sP0 * P1 * sP0).PosSemidef := by
      simpa [hsP0_h.eq, Matrix.mul_assoc] using posSemidef_conj_matrix hP1_psd sP0
    have hL : ∑ j : Fin dC, (max 0 (hermEigenvalues ((U0ᴴ * U1)ᴴ * (U0ᴴ * U1)) j)) ^ ((2 : ℝ)⁻¹) =
        ∑ i : Fin dB, (hermEigenvalues (sP0 * P1 * sP0) i) ^ ((2 : ℝ)⁻¹) := by
      have hmax : ∑ j : Fin dC, (max 0 (hermEigenvalues ((U0ᴴ * U1)ᴴ * (U0ᴴ * U1)) j)) ^ ((2 : ℝ)⁻¹) =
          ∑ j : Fin dC, (hermEigenvalues ((U0ᴴ * U1)ᴴ * (U0ᴴ * U1)) j) ^ ((2 : ℝ)⁻¹) :=
        Finset.sum_congr rfl fun j _ => by rw [max_zero_hermEigenvalues hZ1]
      rw [hmax]
      have hfac1 : (U0ᴴ * U1)ᴴ * (U0ᴴ * U1) = (U1ᴴ * sP0) * (sP0 * U1) := by
        calc (U0ᴴ * U1)ᴴ * (U0ᴴ * U1)
            = U1ᴴ * P0 * U1 := by
              rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
              simp [P0, Matrix.mul_assoc]
          _ = U1ᴴ * (sP0 * sP0) * U1 := by rw [psdPower_half_mul_self hP0_psd]
          _ = (U1ᴴ * sP0) * (sP0 * U1) := by simp [Matrix.mul_assoc]
      have hfac2 : (sP0 * U1) * (U1ᴴ * sP0) = sP0 * P1 * sP0 := by simp [P1, Matrix.mul_assoc]
      rw [hfac1]
      have hcomm := sum_hermEigenvalues_mul_comm (A := U1ᴴ * sP0) (B := sP0 * U1)
        (hfac1 ▸ hZ1.isHermitian) (hfac2 ▸ hM.isHermitian)
        (fun x => x ^ ((2 : ℝ)⁻¹)) (Real.zero_rpow (by norm_num))
      rw [hfac2] at hcomm
      exact hcomm
    have hR : ∑ j : Fin dB, (max 0 (hermEigenvalues ((sP0 * sP1)ᴴ * (sP0 * sP1)) j)) ^ ((2 : ℝ)⁻¹) =
        ∑ i : Fin dB, (hermEigenvalues (sP0 * P1 * sP0) i) ^ ((2 : ℝ)⁻¹) := by
      have hmax : ∑ j : Fin dB, (max 0 (hermEigenvalues ((sP0 * sP1)ᴴ * (sP0 * sP1)) j)) ^ ((2 : ℝ)⁻¹) =
          ∑ j : Fin dB, (hermEigenvalues ((sP0 * sP1)ᴴ * (sP0 * sP1)) j) ^ ((2 : ℝ)⁻¹) :=
        Finset.sum_congr rfl fun j _ => by rw [max_zero_hermEigenvalues hZ2]
      rw [hmax]
      have hfac2 : (sP0 * sP1) * (sP0 * sP1)ᴴ = sP0 * P1 * sP0 := by
        rw [Matrix.conjTranspose_mul, hsP0_h.eq, hsP1_h.eq, Matrix.mul_assoc,
            ← Matrix.mul_assoc sP1 sP1, psdPower_half_mul_self hP1_psd]
        simp [Matrix.mul_assoc]
      have hcomm := sum_hermEigenvalues_mul_comm (A := (sP0 * sP1)ᴴ) (B := sP0 * sP1)
        hZ2.isHermitian (hfac2 ▸ hM.isHermitian)
        (fun x => x ^ ((2 : ℝ)⁻¹)) (Real.zero_rpow (by norm_num))
      rw [hfac2] at hcomm
      exact hcomm
    rw [hL, hR]
  -- (3) Build Lemma 3.3 polar-unitary ensemble
  set Z := U0ᴴ * U1
  obtain ⟨W, hW_unit, hWZ⟩ := exists_polar_unitary Z
  obtain ⟨UC, θ, hUC_unit, hW_eig⟩ := exists_unitary_eigenbasis W hW_unit
  have hUC_unit' : UC * UCᴴ = 1 := unitary_mul_conjTranspose_eq_one hUC_unit
  let vcol : Fin dC → Fin dC → ℂ := fun k m => UC m k
  let cZ : Fin dC → ℂ := fun k => star (vcol k) ⬝ᵥ (Z *ᵥ vcol k)
  let φ : Fin dC → ℝ := fun k => -(Complex.arg (cZ k))
  let z : Fin dC → Fin 2 × Fin dB → ℂ := fun k p =>
    if p.1.val = 0 then (U0 *ᵥ vcol k) p.2 else (U1 *ᵥ vcol k) p.2
  let D : Fin dC → Matrix (Fin 2) (Fin 2) ℂ := fun k =>
    !![1, 0; 0, Complex.exp (Complex.I * (φ k : ℂ))]
  have hD_unit : ∀ k, (D k)ᴴ * D k = 1 := by
    intro k
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, Matrix.mul_apply,
      ← Complex.exp_conj, ← Complex.exp_add]
  have hsum_cZ : ∑ k : Fin dC, ‖cZ k‖ = schattenNorm 1 (sP0 * sP1) := by
    rw [← hf_eq]
    have hZZ : (Zᴴ * Z).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self Z
    have habsZ_psd : (psdPower (1 / 2) (Zᴴ * Z)).PosSemidef := psdPower_posSemidef (1 / 2) (Zᴴ * Z)
    have hterm : ∀ k : Fin dC,
        (‖cZ k‖ : ℂ) = star (vcol k) ⬝ᵥ (psdPower (1 / 2) (Zᴴ * Z) *ᵥ vcol k) := by
      intro k
      have hWeig_star : Wᴴ *ᵥ vcol k = Complex.exp (-(Complex.I * (θ k : ℂ))) • vcol k := by
        have h1 := congrArg (fun v => Wᴴ *ᵥ v) (hW_eig k)
        rw [Matrix.mulVec_mulVec, hW_unit, Matrix.one_mulVec, Matrix.mulVec_smul] at h1
        have h2 := congrArg (fun v => Complex.exp (-(Complex.I * (θ k : ℂ))) • v) h1
        simp only [smul_smul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_smul] at h2
        exact h2.symm
      have hval : star (vcol k) ⬝ᵥ (psdPower (1 / 2) (Zᴴ * Z) *ᵥ vcol k) =
          Complex.exp (Complex.I * (θ k : ℂ)) * cZ k := by
        rw [← hWZ, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
        have hleft : star (vcol k) ᵥ* W = star (Wᴴ *ᵥ vcol k) := by
          ext m
          simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
            star_sum, star_mul', mul_comm]
        rw [hleft, hWeig_star]
        have hst : star (Complex.exp (-(Complex.I * (θ k : ℂ))) • vcol k) =
            Complex.exp (Complex.I * (θ k : ℂ)) • star (vcol k) := by
          ext m
          simp [← Complex.exp_conj]
        rw [hst, smul_dotProduct, smul_eq_mul]
      have hre_nn : 0 ≤ (star (vcol k) ⬝ᵥ (psdPower (1 / 2) (Zᴴ * Z) *ᵥ vcol k)).re := by
        simpa [RCLike.re_to_complex] using habsZ_psd.re_dotProduct_nonneg (vcol k)
      have him_0 : (star (vcol k) ⬝ᵥ (psdPower (1 / 2) (Zᴴ * Z) *ᵥ vcol k)).im = 0 :=
        herm_quadForm_im_zero (psdPower_isHermitian (1 / 2) (Zᴴ * Z)) (vcol k)
      have hreal : star (vcol k) ⬝ᵥ (psdPower (1 / 2) (Zᴴ * Z) *ᵥ vcol k) =
          ((star (vcol k) ⬝ᵥ (psdPower (1 / 2) (Zᴴ * Z) *ᵥ vcol k)).re : ℂ) :=
        Complex.ext rfl (by simpa using him_0)
      have hnorm_eq : ‖star (vcol k) ⬝ᵥ (psdPower (1 / 2) (Zᴴ * Z) *ᵥ vcol k)‖ = ‖cZ k‖ := by
        rw [hval, norm_mul]
        have h1 : ‖Complex.exp (Complex.I * (θ k : ℂ))‖ = 1 := by
          rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I (θ k)
        rw [h1, one_mul]
      rw [hreal, Complex.norm_real, Real.norm_of_nonneg hre_nn] at hnorm_eq
      rw [hreal, hnorm_eq]
    have htr_abs : (psdPower (1 / 2) (Zᴴ * Z)).trace = (schattenNorm 1 Z : ℂ) := by
      unfold psdPower
      split_ifs with h
      · rw [Matrix.trace_mul_cycle]
        change (((h.eigenvectorUnitary : Matrix (Fin dC) (Fin dC) ℂ)ᴴ *
            (h.eigenvectorUnitary : Matrix (Fin dC) (Fin dC) ℂ)) * _).trace = _
        rw [eigUnitary_star_mul_self h, Matrix.one_mul, Matrix.trace_diagonal]
        unfold schattenNorm
        simp only [one_div, inv_one, Real.rpow_one, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hermEigenvalues_eq_eigenvalues h, max_eq_right (hZZ.eigenvalues_nonneg j)]
        by_cases hj : 0 < h.eigenvalues j
        · simp [hj]
        · have h0 : h.eigenvalues j = 0 := le_antisymm (not_lt.mp hj) (hZZ.eigenvalues_nonneg j)
          simp [h0, Real.zero_rpow (by norm_num : (2 : ℝ)⁻¹ ≠ 0)]
      · exact absurd hZZ.isHermitian h
    have hsum_C : ((∑ k : Fin dC, ‖cZ k‖ : ℝ) : ℂ) = (schattenNorm 1 Z : ℂ) := by
      rw [Complex.ofReal_sum, ← htr_abs]
      calc ∑ k : Fin dC, (‖cZ k‖ : ℂ)
          = ∑ k : Fin dC, star (vcol k) ⬝ᵥ (psdPower (1 / 2) (Zᴴ * Z) *ᵥ vcol k) :=
            Finset.sum_congr rfl fun k _ => hterm k
        _ = (psdPower (1 / 2) (Zᴴ * Z)).trace :=
            sum_quadForm_unitary_eq_trace hUC_unit (psdPower (1 / 2) (Zᴴ * Z))
    exact Complex.ofReal_injective hsum_C
  have hsum_z : ∑ k : Fin dC, pureProj (z k) = ρAB := by
    ext p q
    simp only [Matrix.sum_apply, pureProj, z, ρAB, reducedRhoAB]
    rcases p with ⟨i, b1⟩
    rcases q with ⟨j, b2⟩
    have hblock : ∀ (A B : Matrix (Fin dB) (Fin dC) ℂ),
        ∑ k : Fin dC, (A *ᵥ vcol k) b1 * star ((B *ᵥ vcol k) b2) = (A * Bᴴ) b1 b2 := by
      intro A B
      have h1 : ∑ k : Fin dC, (A *ᵥ vcol k) b1 * star ((B *ᵥ vcol k) b2) =
          ((A * UC) * (B * UC)ᴴ) b1 b2 := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, vcol, Matrix.conjTranspose_apply]
      rw [h1, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc UC UCᴴ,
          hUC_unit', Matrix.one_mul]
    fin_cases i <;> fin_cases j
    · simpa using hblock U0 U0
    · simpa using hblock U0 U1
    · simpa using hblock U1 U0
    · simpa using hblock U1 U1
  have hsum_D : ∑ k : Fin dC, D k * ptraceR (pureProj (z k)) * (D k)ᴴ = G := by
    have hdiag_entry : ∀ k : Fin dC,
        let τ := D k * ptraceR (pureProj (z k)) * (D k)ᴴ
        τ 0 0 = star (vcol k) ⬝ᵥ ((U0ᴴ * U0) *ᵥ vcol k) ∧
        τ 1 1 = star (vcol k) ⬝ᵥ ((U1ᴴ * U1) *ᵥ vcol k) ∧
        τ 0 1 = (‖cZ k‖ : ℂ) ∧
        τ 1 0 = (‖cZ k‖ : ℂ) := by
      intro k
      have hphase : Complex.exp (-(Complex.I * (φ k : ℂ))) * star (cZ k) = (‖cZ k‖ : ℂ) := by
        have h1 := Complex.norm_mul_exp_arg_mul_I (cZ k)
        have h2 := congrArg star h1
        simp only [Complex.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
          Complex.conj_I] at h2
        have h3 := congrArg (fun w => Complex.exp (Complex.I * (Complex.arg (cZ k) : ℂ)) * w) h2
        have hexp : Complex.exp (Complex.I * (Complex.arg (cZ k) : ℂ)) *
            Complex.exp ((Complex.arg (cZ k) : ℂ) * -Complex.I) = 1 := by
          rw [← Complex.exp_add]
          have : Complex.I * (Complex.arg (cZ k) : ℂ) + (Complex.arg (cZ k) : ℂ) * -Complex.I = 0 := by ring
          rw [this, Complex.exp_zero]
        have h4 : Complex.exp (-(Complex.I * (φ k : ℂ))) * star (cZ k) =
            Complex.exp (Complex.I * (Complex.arg (cZ k) : ℂ)) * star (cZ k) := by simp [φ]
        rw [h4]
        calc Complex.exp (Complex.I * (Complex.arg (cZ k) : ℂ)) * star (cZ k)
            = Complex.exp (Complex.I * (Complex.arg (cZ k) : ℂ)) *
              ((‖cZ k‖ : ℂ) * Complex.exp ((Complex.arg (cZ k) : ℂ) * -Complex.I)) := by
              simpa [Complex.star_def] using h3.symm
          _ = (‖cZ k‖ : ℂ) * (Complex.exp (Complex.I * (Complex.arg (cZ k) : ℂ)) *
              Complex.exp ((Complex.arg (cZ k) : ℂ) * -Complex.I)) := by ring
          _ = (‖cZ k‖ : ℂ) := by rw [hexp, mul_one]
      have hphase' : Complex.exp (Complex.I * (φ k : ℂ)) * cZ k = (‖cZ k‖ : ℂ) := by
        have h := congrArg star hphase
        simpa [Complex.star_def, ← Complex.exp_conj, mul_comm] using h
      have hpt_gen : ∀ (A B : Matrix (Fin dB) (Fin dC) ℂ),
          ∑ b : Fin dB, (A *ᵥ vcol k) b * star ((B *ᵥ vcol k) b) =
            star (vcol k) ⬝ᵥ ((Bᴴ * A) *ᵥ vcol k) := by
        intro A B
        simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Pi.star_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => by ring
      have hpt00 : ptraceR (pureProj (z k)) 0 0 = star (vcol k) ⬝ᵥ ((U0ᴴ * U0) *ᵥ vcol k) := by
        simpa [ptraceR, pureProj, z] using hpt_gen U0 U0
      have hpt11 : ptraceR (pureProj (z k)) 1 1 = star (vcol k) ⬝ᵥ ((U1ᴴ * U1) *ᵥ vcol k) := by
        simpa [ptraceR, pureProj, z] using hpt_gen U1 U1
      have hpt10 : ptraceR (pureProj (z k)) 1 0 = cZ k := by
        simpa [ptraceR, pureProj, z, cZ, Z] using hpt_gen U1 U0
      have hpt01 : ptraceR (pureProj (z k)) 0 1 = star (cZ k) := by
        rw [← hpt10]; simp [ptraceR, pureProj, mul_comm]
      have hconj_exp : star (Complex.exp (Complex.I * (φ k : ℂ))) =
          Complex.exp (-(Complex.I * (φ k : ℂ))) := by
        simp [← Complex.exp_conj]
      have hexp_mul : Complex.exp (Complex.I * (φ k : ℂ)) *
          Complex.exp (-(Complex.I * (φ k : ℂ))) = 1 := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [D, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct, hpt00]
      · simp only [D, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          star_zero, zero_mul, zero_add, mul_zero, hconj_exp, hpt11]
        calc Complex.exp (Complex.I * (φ k : ℂ)) * (star (vcol k) ⬝ᵥ (U1ᴴ * U1) *ᵥ vcol k) *
              Complex.exp (-(Complex.I * (φ k : ℂ)))
            = (Complex.exp (Complex.I * (φ k : ℂ)) * Complex.exp (-(Complex.I * (φ k : ℂ)))) *
              (star (vcol k) ⬝ᵥ (U1ᴴ * U1) *ᵥ vcol k) := by ring
          _ = star (vcol k) ⬝ᵥ (U1ᴴ * U1) *ᵥ vcol k := by rw [hexp_mul, one_mul]
      · simp only [D, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          star_zero, zero_mul, zero_add, mul_zero, add_zero, one_mul, hconj_exp, hpt01]
        rw [mul_comm]
        exact hphase
      · simp only [D, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          star_zero, star_one, zero_mul, zero_add, mul_zero, add_zero, mul_one, hpt10]
        exact hphase'
    have htr_U : ∀ (U : Matrix (Fin dB) (Fin dC) ℂ),
        ∑ k : Fin dC, star (vcol k) ⬝ᵥ ((Uᴴ * U) *ᵥ vcol k) = (U * Uᴴ).trace := by
      intro U
      rw [sum_quadForm_unitary_eq_trace hUC_unit (Uᴴ * U), Matrix.trace_mul_comm]
    ext i j
    fin_cases i <;> fin_cases j
    · simp only [Matrix.sum_apply, Fin.zero_eta, G, gramMatrixG, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero]
      rw [Finset.sum_congr rfl fun k _ => (hdiag_entry k).1]
      exact htr_U U0
    · simp only [Matrix.sum_apply, Fin.zero_eta, Fin.mk_one, G, gramMatrixG, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [Finset.sum_congr rfl fun k _ => (hdiag_entry k).2.2.1, ← Complex.ofReal_sum, hsum_cZ]
    · simp only [Matrix.sum_apply, Fin.zero_eta, Fin.mk_one, G, gramMatrixG, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [Finset.sum_congr rfl fun k _ => (hdiag_entry k).2.2.2, ← Complex.ofReal_sum, hsum_cZ]
    · simp only [Matrix.sum_apply, Fin.mk_one, G, gramMatrixG, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_one]
      rw [Finset.sum_congr rfl fun k _ => (hdiag_entry k).2.1]
      exact htr_U U1
  have htau_psd : ∀ k : Fin dC, (ptraceR (pureProj (z k))).PosSemidef :=
    fun k => ptraceR_pureProj_posSemidef (z k)
  have hG_psd : G.PosSemidef := by
    rw [← hsum_D]
    exact posSemidef_sum Finset.univ _ fun k _ => posSemidef_conj_matrix (htau_psd k) (D k)
  have hG_tr : G.trace = P0.trace + P1.trace := by
    simp [G, gramMatrixG, Matrix.trace, Fin.sum_univ_two, P0, P1]
  -- (2) Lemma 3.2: Fuchs--Caves orthonormal basis UB via H_tilde = H - (1 - Q)
  have hFC : ∃ UB : Matrix (Fin dB) (Fin dB) ℂ,
      UBᴴ * UB = 1 ∧
      let X : Matrix (Fin 2) (Fin dB) ℂ := fun i j =>
        let b : Fin dB → ℂ := fun m => UB m j
        let Pi := if i.val = 0 then P0 else P1
        (Real.sqrt (star b ⬝ᵥ (Pi *ᵥ b)).re : ℂ)
      X * Xᴴ = G := by
    set Q := psdPower 0 P0
    set invsP0 := psdPower (-(1 / 2 : ℝ)) P0
    set M := sP0 * P1 * sP0
    have hM_psd : M.PosSemidef := by
      have h := posSemidef_conj_matrix hP1_psd sP0
      rw [hsP0_h.eq] at h
      exact h
    set sM := psdPower (1 / 2) M
    set H := invsP0 * sM * invsP0
    have hH_psd : H.PosSemidef := by
      have h := posSemidef_conj_matrix (psdPower_posSemidef (1 / 2) M) invsP0
      rw [(psdPower_isHermitian (-(1 / 2 : ℝ)) P0).eq] at h
      exact h
    have hQ_herm : Q.IsHermitian := psdPower_isHermitian 0 P0
    have hQ_idem : Q * Q = Q := psdPower_zero_idem P0
    have hQH : Q * H = H := by
      have h1 : Q * invsP0 = invsP0 := by simp only [Q, invsP0, psdPower_mul_psdPower, zero_add]
      simp only [H, ← Matrix.mul_assoc, h1]
    have hHQ : H * Q = H := by
      have h1 : invsP0 * Q = invsP0 := by simp only [Q, invsP0, psdPower_mul_psdPower, add_zero]
      simp only [H, Matrix.mul_assoc, h1]
    have hQM : Q * M = M := by
      have h1 : Q * sP0 = sP0 := by simp only [Q, sP0, psdPower_mul_psdPower, zero_add]
      simp only [M, ← Matrix.mul_assoc, h1]
    have hQsM : Q * sM = sM := proj_mul_psdPower_half_eq hM_psd hQM
    have hHPH : H * P0 * H = Q * P1 * Q := by
      have hinvs : invsP0 * sP0 = Q := by
        simp only [invsP0, sP0, Q, psdPower_mul_psdPower, neg_add_cancel]
      have hsinv : sP0 * invsP0 = Q := by
        simp only [invsP0, sP0, Q, psdPower_mul_psdPower, add_neg_cancel]
      have hsMQ : sM * Q = sM := by
        have h := congrArg Matrix.conjTranspose hQsM
        rw [Matrix.conjTranspose_mul, (psdPower_isHermitian (1 / 2) M).eq, hQ_herm.eq] at h
        exact h
      calc H * P0 * H
          = invsP0 * sM * (invsP0 * sP0) * (sP0 * invsP0) * sM * invsP0 := by
            conv_lhs => rw [← psdPower_half_mul_self hP0_psd]
            simp only [H, sP0, Matrix.mul_assoc]
        _ = invsP0 * (sM * Q) * (Q * sM) * invsP0 := by rw [hinvs, hsinv]; simp [Matrix.mul_assoc]
        _ = invsP0 * (sM * sM) * invsP0 := by rw [hsMQ, hQsM]; simp [Matrix.mul_assoc]
        _ = invsP0 * (sP0 * P1 * sP0) * invsP0 := by rw [psdPower_half_mul_self hM_psd]
        _ = (invsP0 * sP0) * P1 * (sP0 * invsP0) := by simp [Matrix.mul_assoc]
        _ = Q * P1 * Q := by rw [hinvs, hsinv]
    set Htilde : Matrix (Fin dB) (Fin dB) ℂ := H - (1 - Q)
    have hHt_herm : Htilde.IsHermitian := by
      change (H - (1 - Q))ᴴ = H - (1 - Q)
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
          hH_psd.isHermitian.eq, hQ_herm.eq]
    let UB : Matrix (Fin dB) (Fin dB) ℂ := (hHt_herm.eigenvectorUnitary : Matrix (Fin dB) (Fin dB) ℂ)
    have hUB : UBᴴ * UB = 1 := eigUnitary_star_mul_self hHt_herm
    refine ⟨UB, hUB, ?_⟩
    dsimp only
    let bcol : Fin dB → Fin dB → ℂ := fun j m => UB m j
    have hdiag_X : ∀ (P : Matrix (Fin dB) (Fin dB) ℂ), P.PosSemidef →
        ∑ j : Fin dB,
          ((Real.sqrt (star (bcol j) ⬝ᵥ (P *ᵥ bcol j)).re : ℂ) *
           star (Real.sqrt (star (bcol j) ⬝ᵥ (P *ᵥ bcol j)).re : ℂ)) = P.trace := by
      intro P hP
      have hterm : ∀ j : Fin dB,
          (Real.sqrt (star (bcol j) ⬝ᵥ (P *ᵥ bcol j)).re : ℂ) *
            star (Real.sqrt (star (bcol j) ⬝ᵥ (P *ᵥ bcol j)).re : ℂ) =
            star (bcol j) ⬝ᵥ (P *ᵥ bcol j) := by
        intro j
        have hnn : 0 ≤ (star (bcol j) ⬝ᵥ (P *ᵥ bcol j)).re := by
          simpa [RCLike.re_to_complex] using hP.re_dotProduct_nonneg (bcol j)
        have him0 := herm_quadForm_im_zero hP.isHermitian (bcol j)
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hnn]
        exact Complex.ext rfl (by simp [him0])
      rw [Finset.sum_congr rfl fun j _ => hterm j]
      exact sum_quadForm_unitary_eq_trace hUB P
    have hoff_X : ∑ j : Fin dB,
        Real.sqrt (star (bcol j) ⬝ᵥ (P0 *ᵥ bcol j)).re *
          Real.sqrt (star (bcol j) ⬝ᵥ (P1 *ᵥ bcol j)).re =
        schattenNorm 1 (sP0 * sP1) := by
      have hterm_j : ∀ j : Fin dB,
          ((Real.sqrt (star (bcol j) ⬝ᵥ (P0 *ᵥ bcol j)).re *
            Real.sqrt (star (bcol j) ⬝ᵥ (P1 *ᵥ bcol j)).re : ℝ) : ℂ) =
            star (bcol j) ⬝ᵥ ((H * P0) *ᵥ bcol j) := by
        intro j
        set hj := hHt_herm.eigenvalues j
        have heig : Htilde *ᵥ bcol j = (hj : ℂ) • bcol j :=
          mulVec_eigUnitary_col hHt_herm j
        have h1Q_Ht : (1 - Q) * Htilde = -(1 - Q) := by
          simp only [Htilde, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one,
            hQH, hQ_idem]; abel
        have hQ_Ht : Q * Htilde = H := by
          simp only [Htilde, Matrix.mul_sub, Matrix.mul_one, hQH, hQ_idem, sub_self, sub_zero]
        by_cases hsign : 0 ≤ hj
        · have h1Qb : (1 - Q) *ᵥ bcol j = 0 := by
            have h1 : (1 - Q) *ᵥ (Htilde *ᵥ bcol j) = (hj : ℂ) • ((1 - Q) *ᵥ bcol j) := by
              rw [heig, Matrix.mulVec_smul]
            rw [Matrix.mulVec_mulVec, h1Q_Ht, Matrix.neg_mulVec] at h1
            have h2 : ((hj + 1 : ℝ) : ℂ) • ((1 - Q) *ᵥ bcol j) = 0 := by
              push_cast; rw [add_smul, one_smul, ← h1]; abel
            exact (smul_eq_zero.mp h2).resolve_left (Complex.ofReal_ne_zero.mpr (by linarith))
          have hQb : Q *ᵥ bcol j = bcol j := by
            have h1 : bcol j - Q *ᵥ bcol j = 0 := by
              simpa [Matrix.sub_mulVec, Matrix.one_mulVec] using h1Qb
            exact (sub_eq_zero.mp h1).symm
          have hHb : H *ᵥ bcol j = (hj : ℂ) • bcol j := by
            have h1 := congrArg (fun v => Q *ᵥ v) heig
            rw [Matrix.mulVec_mulVec, hQ_Ht, Matrix.mulVec_smul, hQb] at h1
            exact h1
          have hleftH : star (bcol j) ᵥ* H = (hj : ℂ) • star (bcol j) := by
            rw [← herm_star_mulVec hH_psd.isHermitian, hHb]
            ext m; simp
          have hleftQ : star (bcol j) ᵥ* Q = star (bcol j) := by
            rw [← herm_star_mulVec hQ_herm, hQb]
          have hX1sq : (star (bcol j) ⬝ᵥ (P1 *ᵥ bcol j)).re =
              hj ^ 2 * (star (bcol j) ⬝ᵥ (P0 *ᵥ bcol j)).re := by
            have h1 : star (bcol j) ⬝ᵥ (P1 *ᵥ bcol j) =
                star (bcol j) ⬝ᵥ ((H * P0 * H) *ᵥ bcol j) := by
              rw [hHPH]
              calc star (bcol j) ⬝ᵥ (P1 *ᵥ bcol j)
                  = (star (bcol j) ᵥ* Q) ⬝ᵥ (P1 *ᵥ (Q *ᵥ bcol j)) := by rw [hleftQ, hQb]
                _ = star (bcol j) ⬝ᵥ (Q *ᵥ (P1 *ᵥ (Q *ᵥ bcol j))) :=
                    (Matrix.dotProduct_mulVec _ _ _).symm
                _ = star (bcol j) ⬝ᵥ ((Q * P1 * Q) *ᵥ bcol j) := by
                    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
            have h2 : star (bcol j) ⬝ᵥ ((H * P0 * H) *ᵥ bcol j) =
                ((hj ^ 2 : ℝ) : ℂ) * (star (bcol j) ⬝ᵥ (P0 *ᵥ bcol j)) := by
              calc star (bcol j) ⬝ᵥ ((H * P0 * H) *ᵥ bcol j)
                  = star (bcol j) ⬝ᵥ (H *ᵥ (P0 *ᵥ (H *ᵥ bcol j))) := by
                    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
                _ = (star (bcol j) ᵥ* H) ⬝ᵥ (P0 *ᵥ ((hj : ℂ) • bcol j)) := by
                    rw [hHb, Matrix.dotProduct_mulVec]
                _ = ((hj ^ 2 : ℝ) : ℂ) * (star (bcol j) ⬝ᵥ (P0 *ᵥ bcol j)) := by
                    rw [hleftH, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
                        smul_eq_mul, smul_eq_mul]
                    push_cast; ring
            rw [h1, h2]
            simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          have hP0_nn : 0 ≤ (star (bcol j) ⬝ᵥ (P0 *ᵥ bcol j)).re := by
            simpa [RCLike.re_to_complex] using hP0_psd.re_dotProduct_nonneg (bcol j)
          have hP0_im := herm_quadForm_im_zero hP0_psd.isHermitian (bcol j)
          have hprod : Real.sqrt (star (bcol j) ⬝ᵥ (P0 *ᵥ bcol j)).re *
              Real.sqrt (star (bcol j) ⬝ᵥ (P1 *ᵥ bcol j)).re =
              hj * (star (bcol j) ⬝ᵥ (P0 *ᵥ bcol j)).re := by
            rw [hX1sq, Real.sqrt_mul (sq_nonneg hj), Real.sqrt_sq hsign]
            calc Real.sqrt (star (bcol j) ⬝ᵥ (P0 *ᵥ bcol j)).re *
                  (hj * Real.sqrt (star (bcol j) ⬝ᵥ (P0 *ᵥ bcol j)).re)
                = hj * (Real.sqrt (star (bcol j) ⬝ᵥ (P0 *ᵥ bcol j)).re *
                    Real.sqrt (star (bcol j) ⬝ᵥ (P0 *ᵥ bcol j)).re) := by ring
              _ = hj * (star (bcol j) ⬝ᵥ (P0 *ᵥ bcol j)).re := by rw [Real.mul_self_sqrt hP0_nn]
          rw [hprod]
          have hRHS : star (bcol j) ⬝ᵥ ((H * P0) *ᵥ bcol j) =
              (hj : ℂ) * (star (bcol j) ⬝ᵥ (P0 *ᵥ bcol j)) := by
            rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hleftH, smul_dotProduct, smul_eq_mul]
          rw [hRHS]
          have hreal : star (bcol j) ⬝ᵥ (P0 *ᵥ bcol j) =
              ((star (bcol j) ⬝ᵥ (P0 *ᵥ bcol j)).re : ℂ) :=
            Complex.ext rfl (by simp [hP0_im])
          conv_rhs => rw [hreal]
          rw [← Complex.ofReal_mul]
        · have hneg : hj < 0 := not_le.mp hsign
          have hQb : Q *ᵥ bcol j = 0 := by
            have h1 := congrArg (fun v => Q *ᵥ v) heig
            rw [Matrix.mulVec_mulVec, hQ_Ht, Matrix.mulVec_smul] at h1
            have hHq : star (Q *ᵥ bcol j) ⬝ᵥ (H *ᵥ (Q *ᵥ bcol j)) =
                (hj : ℂ) * (star (Q *ᵥ bcol j) ⬝ᵥ (Q *ᵥ bcol j)) := by
              rw [Matrix.mulVec_mulVec, hHQ, h1, dotProduct_smul, smul_eq_mul]
            have hre := congrArg Complex.re hHq
            simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
            have hnn1 : 0 ≤ (star (Q *ᵥ bcol j) ⬝ᵥ (H *ᵥ (Q *ᵥ bcol j))).re := by
              simpa [RCLike.re_to_complex] using hH_psd.re_dotProduct_nonneg (Q *ᵥ bcol j)
            have hnn2 : 0 ≤ (star (Q *ᵥ bcol j) ⬝ᵥ (Q *ᵥ bcol j)).re := by
              simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
                ← Complex.ofReal_pow, Complex.re_sum, Complex.ofReal_re]
              exact Finset.sum_nonneg fun m _ => sq_nonneg _
            have h0 : (star (Q *ᵥ bcol j) ⬝ᵥ (Q *ᵥ bcol j)).re = 0 := by nlinarith
            simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
              ← Complex.ofReal_pow, Complex.re_sum, Complex.ofReal_re] at h0
            ext m
            have hm0 : ‖(Q *ᵥ bcol j) m‖ ^ 2 = 0 :=
              (Finset.sum_eq_zero_iff_of_nonneg fun r _ => sq_nonneg _).mp h0 m (Finset.mem_univ m)
            exact norm_eq_zero.mp (by nlinarith [norm_nonneg ((Q *ᵥ bcol j) m)])
          have hP0b : P0 *ᵥ bcol j = 0 := by
            rw [← mul_psdPower_zero hP0_psd, ← Matrix.mulVec_mulVec, hQb, Matrix.mulVec_zero]
          simp [hP0b, ← Matrix.mulVec_mulVec]
      have hsum_C : ((∑ j : Fin dB,
          Real.sqrt (star (bcol j) ⬝ᵥ (P0 *ᵥ bcol j)).re *
            Real.sqrt (star (bcol j) ⬝ᵥ (P1 *ᵥ bcol j)).re : ℝ) : ℂ) =
          (schattenNorm 1 (sP0 * sP1) : ℂ) := by
        rw [Complex.ofReal_sum, Finset.sum_congr rfl fun j _ => hterm_j j,
            sum_quadForm_unitary_eq_trace hUB (H * P0)]
        have hinvs : invsP0 * sP0 = Q := by
          simp only [invsP0, sP0, Q, psdPower_mul_psdPower, neg_add_cancel]
        have hsinv : sP0 * invsP0 = Q := by
          simp only [invsP0, sP0, Q, psdPower_mul_psdPower, add_neg_cancel]
        have htr_sM : (H * P0).trace = sM.trace := by
          calc (H * P0).trace
              = (invsP0 * sM * invsP0 * (sP0 * sP0)).trace := by
                rw [psdPower_half_mul_self hP0_psd]
            _ = (sP0 * (invsP0 * sM * invsP0 * sP0)).trace := by
                rw [← Matrix.mul_assoc (invsP0 * sM * invsP0) sP0 sP0, Matrix.trace_mul_comm]
            _ = ((sP0 * invsP0) * sM * (invsP0 * sP0)).trace := by simp [Matrix.mul_assoc]
            _ = (Q * sM * Q).trace := by rw [hsinv, hinvs]
            _ = (sM * Q).trace := by rw [hQsM]
            _ = (Q * sM).trace := Matrix.trace_mul_comm sM Q
            _ = sM.trace := by rw [hQsM]
        rw [htr_sM]
        unfold sM psdPower
        split_ifs with h
        · rw [Matrix.trace_mul_cycle]
          change (((h.eigenvectorUnitary : Matrix (Fin dB) (Fin dB) ℂ)ᴴ *
              (h.eigenvectorUnitary : Matrix (Fin dB) (Fin dB) ℂ)) * _).trace = _
          rw [eigUnitary_star_mul_self h, Matrix.one_mul, Matrix.trace_diagonal]
          have hM_eq : (sP0 * sP1) * (sP0 * sP1)ᴴ = M := by
            rw [Matrix.conjTranspose_mul, hsP0_h.eq, hsP1_h.eq, Matrix.mul_assoc,
                ← Matrix.mul_assoc sP1 sP1, psdPower_half_mul_self hP1_psd]
            simp [M, Matrix.mul_assoc]
          have hZ2 : ((sP0 * sP1)ᴴ * (sP0 * sP1)).PosSemidef :=
            Matrix.posSemidef_conjTranspose_mul_self (sP0 * sP1)
          have hcomm := sum_hermEigenvalues_mul_comm (A := (sP0 * sP1)ᴴ) (B := sP0 * sP1)
            hZ2.isHermitian (hM_eq ▸ h)
            (fun x => x ^ ((2 : ℝ)⁻¹)) (Real.zero_rpow (by norm_num))
          rw [hM_eq] at hcomm
          unfold schattenNorm
          simp only [one_div, inv_one, Real.rpow_one]
          have hmax : ∑ j : Fin dB, (max 0 (hermEigenvalues ((sP0 * sP1)ᴴ * (sP0 * sP1)) j)) ^ ((2 : ℝ)⁻¹) =
              ∑ j : Fin dB, (hermEigenvalues ((sP0 * sP1)ᴴ * (sP0 * sP1)) j) ^ ((2 : ℝ)⁻¹) :=
            Finset.sum_congr rfl fun j _ => by rw [max_zero_hermEigenvalues hZ2]
          rw [hmax, hcomm, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hermEigenvalues_eq_eigenvalues h]
          by_cases hi : 0 < h.eigenvalues i
          · simp [hi]
          · have h0 : h.eigenvalues i = 0 := le_antisymm (not_lt.mp hi) (hM_psd.eigenvalues_nonneg i)
            simp [h0, Real.zero_rpow (by norm_num : (2 : ℝ)⁻¹ ≠ 0)]
        · exact absurd hM_psd.isHermitian h
      exact Complex.ofReal_injective hsum_C
    ext i j
    fin_cases i <;> fin_cases j
    · change ∑ x : Fin dB,
          (Real.sqrt (star (bcol x) ⬝ᵥ (P0 *ᵥ bcol x)).re : ℂ) *
            star (Real.sqrt (star (bcol x) ⬝ᵥ (P0 *ᵥ bcol x)).re : ℂ) = P0.trace
      exact hdiag_X P0 hP0_psd
    · change ∑ x : Fin dB,
          (Real.sqrt (star (bcol x) ⬝ᵥ (P0 *ᵥ bcol x)).re : ℂ) *
            star (Real.sqrt (star (bcol x) ⬝ᵥ (P1 *ᵥ bcol x)).re : ℂ) =
          (schattenNorm 1 (sP0 * sP1) : ℂ)
      simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
      exact congrArg Complex.ofReal hoff_X
    · change ∑ x : Fin dB,
          (Real.sqrt (star (bcol x) ⬝ᵥ (P1 *ᵥ bcol x)).re : ℂ) *
            star (Real.sqrt (star (bcol x) ⬝ᵥ (P0 *ᵥ bcol x)).re : ℂ) =
          (schattenNorm 1 (sP0 * sP1) : ℂ)
      simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
      have hcomm : ∑ x : Fin dB,
          Real.sqrt (star (bcol x) ⬝ᵥ (P1 *ᵥ bcol x)).re *
            Real.sqrt (star (bcol x) ⬝ᵥ (P0 *ᵥ bcol x)).re =
          ∑ x : Fin dB,
          Real.sqrt (star (bcol x) ⬝ᵥ (P0 *ᵥ bcol x)).re *
            Real.sqrt (star (bcol x) ⬝ᵥ (P1 *ᵥ bcol x)).re :=
        Finset.sum_congr rfl fun x _ => mul_comm _ _
      rw [hcomm]
      exact congrArg Complex.ofReal hoff_X
    · change ∑ x : Fin dB,
          (Real.sqrt (star (bcol x) ⬝ᵥ (P1 *ᵥ bcol x)).re : ℂ) *
            star (Real.sqrt (star (bcol x) ⬝ᵥ (P1 *ᵥ bcol x)).re : ℂ) = P1.trace
      exact hdiag_X P1 hP1_psd
  -- (3c) Proposition 3.4(1)
  have hprop34_1 : G.trace = 1 → entanglementOfFormation ρAB ≤ vnEntropy G := by
    intro hGtr1
    let w : Fin dC → ℝ := fun k => ∑ p : Fin 2 × Fin dB, ‖z k p‖ ^ 2
    have hw_nn : ∀ k, 0 ≤ w k := fun k => Finset.sum_nonneg fun p _ => sq_nonneg _
    have hw_tr : ∀ k, (ptraceR (pureProj (z k))).trace = (w k : ℂ) := by
      intro k
      simp only [Matrix.trace, Matrix.diag_apply, ptraceR, pureProj, w, Complex.ofReal_sum]
      rw [← Fintype.sum_prod_type']
      refine Finset.sum_congr rfl fun p _ => by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hw_sum : ∑ k : Fin dC, w k = 1 := by
      have h1 : ((∑ k : Fin dC, w k : ℝ) : ℂ) = 1 := by
        rw [Complex.ofReal_sum, ← hGtr1, ← hsum_D, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.trace_mul_cycle, hD_unit k, Matrix.one_mul, hw_tr k]
      exact Complex.ofReal_injective h1
    have hpos_exists : ∃ k0 : Fin dC, 0 < w k0 := by
      by_contra hno
      push Not at hno
      have h0 : ∑ k : Fin dC, w k = 0 :=
        Finset.sum_eq_zero fun k _ => le_antisymm (hno k) (hw_nn k)
      linarith
    obtain ⟨k0, hk0⟩ := hpos_exists
    let zhat : Fin dC → Fin 2 × Fin dB → ℂ := fun k =>
      if 0 < w k then ((Real.sqrt (w k))⁻¹ : ℂ) • z k
      else ((Real.sqrt (w k0))⁻¹ : ℂ) • z k0
    have hzhat_unit : ∀ k, isUnitVec (zhat k) := by
      intro k
      unfold isUnitVec zhat
      split_ifs with hwk
      · simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, ← Finset.mul_sum]
        rw [inv_pow, Real.sq_sqrt (le_of_lt hwk), inv_mul_cancel₀ (ne_of_gt hwk)]
      · simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, ← Finset.mul_sum]
        rw [inv_pow, Real.sq_sqrt (le_of_lt hk0), inv_mul_cancel₀ (ne_of_gt hk0)]
    have hz_zero : ∀ k, ¬ 0 < w k → z k = 0 := by
      intro k hnk
      have h0 : w k = 0 := le_antisymm (not_lt.mp hnk) (hw_nn k)
      ext p
      have hp0 : ‖z k p‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun q _ => sq_nonneg _).mp h0 p (Finset.mem_univ p)
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (z k p)])
    have hdecomp : IsPureDecomp ρAB dC w zhat := by
      refine ⟨hw_nn, hw_sum, hzhat_unit, ?_⟩
      rw [← hsum_z]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hwk : 0 < w k
      · ext p q
        simp only [Matrix.smul_apply, pureProj, zhat, hwk, ↓reduceIte, Pi.smul_apply,
          smul_eq_mul, Complex.star_def, map_mul, map_inv₀, Complex.conj_ofReal]
        have hsq : (w k : ℂ) * (((Real.sqrt (w k) : ℂ)⁻¹) * ((Real.sqrt (w k) : ℂ)⁻¹)) = 1 := by
          rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
              ← mul_inv, Real.mul_self_sqrt (le_of_lt hwk), mul_inv_cancel₀ (ne_of_gt hwk),
              Complex.ofReal_one]
        calc (w k : ℂ) * (((Real.sqrt (w k) : ℂ)⁻¹ * z k p) *
                ((Real.sqrt (w k) : ℂ)⁻¹ * (starRingEnd ℂ) (z k q)))
            = ((w k : ℂ) * ((Real.sqrt (w k) : ℂ)⁻¹ * (Real.sqrt (w k) : ℂ)⁻¹)) *
                (z k p * (starRingEnd ℂ) (z k q)) := by ring
          _ = z k p * (starRingEnd ℂ) (z k q) := by rw [hsq, one_mul]
      · have hw0 : w k = 0 := le_antisymm (not_lt.mp hwk) (hw_nn k)
        have hzk0 : z k = 0 := hz_zero k hwk
        ext p q; simp [hw0, hzk0, pureProj]
    let Ak : Fin dC → Matrix (Fin 2) (Fin 2) ℂ := fun k =>
      D k * ptraceR (pureProj (zhat k)) * (D k)ᴴ
    have hAk_psd : ∀ k, (Ak k).PosSemidef := fun k =>
      posSemidef_conj_matrix (ptraceR_pureProj_posSemidef (zhat k)) (D k)
    have hAk_tr : ∀ k, (Ak k).trace.re = 1 := by
      intro k
      have h1 : (Ak k).trace = (ptraceR (pureProj (zhat k))).trace := by
        simp only [Ak]
        rw [Matrix.trace_mul_cycle, hD_unit k, Matrix.one_mul]
      rw [h1]
      have h2 : (ptraceR (pureProj (zhat k))).trace = ((∑ p, ‖zhat k p‖ ^ 2 : ℝ) : ℂ) := by
        simp only [Matrix.trace, Matrix.diag_apply, ptraceR, pureProj, Complex.ofReal_sum]
        rw [← Fintype.sum_prod_type']
        refine Finset.sum_congr rfl fun p _ => by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [h2, hzhat_unit k]; simp
    have hG_comb : ∑ k : Fin dC, (w k : ℂ) • Ak k = G := by
      rw [← hsum_D]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hwk : 0 < w k
      · have hsmul : (w k : ℂ) • ptraceR (pureProj (zhat k)) = ptraceR (pureProj (z k)) := by
          ext i j
          simp only [Matrix.smul_apply, ptraceR, pureProj, zhat, hwk, ↓reduceIte, Pi.smul_apply,
            smul_eq_mul, Complex.star_def, map_mul, map_inv₀, Complex.conj_ofReal, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          have hsq : (w k : ℂ) * (((Real.sqrt (w k) : ℂ)⁻¹) * ((Real.sqrt (w k) : ℂ)⁻¹)) = 1 := by
            rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
                ← mul_inv, Real.mul_self_sqrt (le_of_lt hwk), mul_inv_cancel₀ (ne_of_gt hwk),
                Complex.ofReal_one]
          calc (w k : ℂ) * (((Real.sqrt (w k) : ℂ)⁻¹ * z k (i, b)) *
                  ((Real.sqrt (w k) : ℂ)⁻¹ * (starRingEnd ℂ) (z k (j, b))))
              = ((w k : ℂ) * ((Real.sqrt (w k) : ℂ)⁻¹ * (Real.sqrt (w k) : ℂ)⁻¹)) *
                  (z k (i, b) * (starRingEnd ℂ) (z k (j, b))) := by ring
            _ = z k (i, b) * (starRingEnd ℂ) (z k (j, b)) := by rw [hsq, one_mul]
        calc (w k : ℂ) • Ak k
            = (D k * ((w k : ℂ) • ptraceR (pureProj (zhat k)))) * (D k)ᴴ := by
              simp only [Ak, Matrix.smul_mul, Matrix.mul_smul]
          _ = D k * ptraceR (pureProj (z k)) * (D k)ᴴ := by rw [hsmul]
      · have hw0 : w k = 0 := le_antisymm (not_lt.mp hwk) (hw_nn k)
        have hzk0 : z k = 0 := hz_zero k hwk
        have hp0 : ptraceR (pureProj (z k)) = 0 := by ext a b; simp [hzk0, ptraceR, pureProj]
        simp [hw0, hp0]
    have hconc := vnEntropy_concave w Ak hw_nn hw_sum hAk_psd hAk_tr
    rw [hG_comb] at hconc
    have hinv_k : ∀ k, vnEntropy (Ak k) = vnEntropy (ptraceR (pureProj (zhat k))) := fun k =>
      vnEntropy_conj_unitary (ptraceR_pureProj_posSemidef (zhat k)).isHermitian (hD_unit k)
    have hmem : ∑ k : Fin dC, w k * vnEntropy (ptraceR (pureProj (zhat k))) ∈
        { v : ℝ | ∃ (m : ℕ) (t : Fin m → ℝ) (ψ : Fin m → Fin 2 × Fin dB → ℂ),
          IsPureDecomp ρAB m t ψ ∧ v = ∑ j, t j * vnEntropy (ptraceR (pureProj (ψ j))) } :=
      ⟨dC, w, zhat, hdecomp, rfl⟩
    have hbdd : BddBelow { v : ℝ | ∃ (m : ℕ) (t : Fin m → ℝ) (ψ : Fin m → Fin 2 × Fin dB → ℂ),
        IsPureDecomp ρAB m t ψ ∧ v = ∑ j, t j * vnEntropy (ptraceR (pureProj (ψ j))) } := by
      refine ⟨0, ?_⟩
      rintro v ⟨m, t, ψ, ⟨ht_nn, _, hψ_unit, _⟩, rfl⟩
      refine Finset.sum_nonneg fun j _ => mul_nonneg (ht_nn j) ?_
      have hpsd := ptraceR_pureProj_posSemidef (ψ j)
      have htr : (ptraceR (pureProj (ψ j))).trace.re = 1 := by
        have h2 : (ptraceR (pureProj (ψ j))).trace = ((∑ p, ‖ψ j p‖ ^ 2 : ℝ) : ℂ) := by
          simp only [Matrix.trace, Matrix.diag_apply, ptraceR, pureProj, Complex.ofReal_sum]
          rw [← Fintype.sum_prod_type']
          refine Finset.sum_congr rfl fun p _ => by
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [h2, hψ_unit j]; simp
      unfold vnEntropy
      rw [neg_nonneg]
      refine Finset.sum_nonpos fun i _ => ?_
      have hi0 := hermEigenvalues_nonneg hpsd i
      have hi1 : hermEigenvalues (ptraceR (pureProj (ψ j))) i ≤ 1 := by
        rw [← htr]; exact hermEigenvalues_le_trace_re hpsd i
      unfold xLogx
      split_ifs with hle
      · exact le_rfl
      · exact mul_nonpos_of_nonneg_of_nonpos hi0 (Real.log_nonpos hi0 hi1)
    calc entanglementOfFormation ρAB
        ≤ ∑ k : Fin dC, w k * vnEntropy (ptraceR (pureProj (zhat k))) := csInf_le hbdd hmem
      _ = ∑ k : Fin dC, w k * vnEntropy (Ak k) := Finset.sum_congr rfl fun k _ => by rw [hinv_k k]
      _ ≤ vnEntropy G := hconc
  -- (3d) Proposition 3.4(2): Schmidt equality
  have hschmidt : ∀ (ψ : Fin 2 × Fin dB → ℂ),
      (∀ r : ℝ, 1 ≤ r →
        schattenNorm r (ptraceR (pureProj ψ)) = schattenNorm r (ptraceL (pureProj ψ))) ∧
      schattenInftyNorm (ptraceR (pureProj ψ)) = schattenInftyNorm (ptraceL (pureProj ψ)) := by
    intro ψ
    let M : Matrix (Fin 2) (Fin dB) ℂ := fun i b => ψ (i, b)
    have hR : ptraceR (pureProj ψ) = M * Mᴴ := by
      ext i j
      change ∑ b : Fin dB, ψ (i, b) * star (ψ (j, b)) = ∑ b : Fin dB, M i b * star (M j b)
      rfl
    have hL : ptraceL (pureProj ψ) = (Mᴴ * M).transpose := by
      ext b1 b2
      change ∑ i : Fin 2, ψ (i, b1) * star (ψ (i, b2)) = ∑ i : Fin 2, star (M i b2) * M i b1
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hR_psd : (M * Mᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose M
    have hMM_psd : (Mᴴ * M).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self M
    have hL_psd : (ptraceL (pureProj ψ)).PosSemidef := ptraceL_pureProj_posSemidef ψ
    have hchar_L : (ptraceL (pureProj ψ)).charpoly = (Mᴴ * M).charpoly := by
      rw [hL, Matrix.charpoly_transpose]
    have hchar_RL : (X : ℂ[X]) ^ Fintype.card (Fin dB) * (M * Mᴴ).charpoly =
        (X : ℂ[X]) ^ Fintype.card (Fin 2) * (ptraceL (pureProj ψ)).charpoly := by
      rw [hchar_L]; exact Matrix.charpoly_mul_comm' M Mᴴ
    constructor
    · intro r hr
      have hrpos : 0 < r := by linarith
      rw [hR, schattenNorm_eq_of_posSemidef hR_psd hr, schattenNorm_eq_of_posSemidef hL_psd hr]
      congr 1
      exact sum_hermEigenvalues_eq_of_charpoly_mul_X hR_psd.isHermitian hL_psd.isHermitian
        hchar_RL (fun x => x ^ r) (Real.zero_rpow (ne_of_gt hrpos))
    · rw [hR, schattenInftyNorm_eq_of_posSemidef hR_psd, schattenInftyNorm_eq_of_posSemidef hL_psd]
      have h1 := fold_max_hermEigenvalues_mul_comm (A := M) (B := Mᴴ) hR_psd hMM_psd
      have hL1 : (fun i : Fin 2 => max 0 (hermEigenvalues (M * Mᴴ) i)) =
          fun i : Fin 2 => hermEigenvalues (M * Mᴴ) i := by
        ext i; exact max_zero_hermEigenvalues hR_psd i
      have hR1 : (fun j : Fin dB => max 0 (hermEigenvalues (Mᴴ * M) j)) =
          fun j : Fin dB => hermEigenvalues (Mᴴ * M) j := by
        ext j; exact max_zero_hermEigenvalues hMM_psd j
      rw [hL1, hR1] at h1
      rw [h1]
      have hroots : ((ptraceL (pureProj ψ)).charpoly).roots = ((Mᴴ * M).charpoly).roots := by
        rw [hchar_L]
      rw [hL_psd.isHermitian.roots_charpoly_eq_eigenvalues,
          hMM_psd.isHermitian.roots_charpoly_eq_eigenvalues] at hroots
      have hmem_iff : ∀ x : ℝ,
          (∃ i : Fin dB, hermEigenvalues (Mᴴ * M) i = x) ↔
          (∃ j : Fin dB, hermEigenvalues (ptraceL (pureProj ψ)) j = x) := by
        intro x
        have hmem := congrArg (fun s : Multiset ℂ => (x : ℂ) ∈ s) hroots
        simp only [Multiset.mem_map, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal,
          Complex.ofReal_inj, Finset.mem_val, Finset.mem_univ, true_and] at hmem
        rw [hermEigenvalues_eq_eigenvalues hMM_psd.isHermitian,
            hermEigenvalues_eq_eigenvalues hL_psd.isHermitian]
        exact hmem.to_iff.symm
      apply le_antisymm
      · rw [Finset.fold_max_le]
        refine ⟨init_le_fold_max _ _ _, fun i _ => ?_⟩
        obtain ⟨j, hj⟩ := (hmem_iff _).mp ⟨i, rfl⟩
        rw [← hj]
        exact le_fold_max_of_mem (f := fun j => hermEigenvalues (ptraceL (pureProj ψ)) j)
          (Finset.mem_univ j)
      · rw [Finset.fold_max_le]
        refine ⟨init_le_fold_max _ _ _, fun j _ => ?_⟩
        obtain ⟨i, hi⟩ := (hmem_iff _).mpr ⟨j, rfl⟩
        rw [← hi]
        exact le_fold_max_of_mem (f := fun i => hermEigenvalues (Mᴴ * M) i) (Finset.mem_univ i)
  refine ⟨hf_eq, hG_psd, hG_tr, hFC, UC, φ, hUC_unit, hsum_z, hsum_D, hprop34_1, ?_, ?_⟩
  · intro r hr
    refine ⟨?_, fun k => (hschmidt (z k)).1 r hr⟩
    rw [← hsum_D]
    calc schattenNorm r (∑ k : Fin dC, D k * ptraceR (pureProj (z k)) * (D k)ᴴ)
        ≤ ∑ k : Fin dC, schattenNorm r (D k * ptraceR (pureProj (z k)) * (D k)ᴴ) :=
          schattenNorm_sum_le_psd _ (fun k => posSemidef_conj_matrix (htau_psd k) (D k)) hr
      _ = ∑ k : Fin dC, schattenNorm r (ptraceR (pureProj (z k))) :=
          Finset.sum_congr rfl fun k _ =>
            schattenNorm_conj_unitary_psd (htau_psd k) (hD_unit k) hr
  · refine ⟨?_, fun k => (hschmidt (z k)).2⟩
    rw [← hsum_D]
    calc schattenInftyNorm (∑ k : Fin dC, D k * ptraceR (pureProj (z k)) * (D k)ᴴ)
        ≤ ∑ k : Fin dC, schattenInftyNorm (D k * ptraceR (pureProj (z k)) * (D k)ᴴ) :=
          schattenInftyNorm_sum_le_psd _ (fun k => posSemidef_conj_matrix (htau_psd k) (D k))
      _ = ∑ k : Fin dC, schattenInftyNorm (ptraceR (pureProj (z k))) :=
          Finset.sum_congr rfl fun k _ =>
            schattenInftyNorm_conj_unitary_psd (htau_psd k) (hD_unit k)

end Section3MainProofs

end QubitAdditivity
