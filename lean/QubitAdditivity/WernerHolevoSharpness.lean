/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import QubitAdditivity.Core

/-!
# Dimension-Three Sharpness via Werner--Holevo Channel and Antisymmetric State (Theorem 1.8, Section 9)

Unconditional finite-dimensional matrix proof of `thm8_werner_holevo_sharpness`:
- `wernerHolevoV` is CPTP and realizes `wernerHolevoChannel X = (1/2) ((Tr X) I_3 - X^T)`;
- `antisymmetricState = (1/3) V V*` is a density matrix;
- Every pure input to `W_3` and every pure branch in the support of `ρ_as` has output spectrum
  `(1/2, 1/2, 0)`, yielding `ν_r(W_3) = L_r(ρ_as) = 2^{1/r - 1}` for all `1 ≤ r < ∞` and
  `ν_∞(W_3) = L_∞(ρ_as) = 1/2`;
- For the maximally entangled input `Φ` and the nine Weyl-shifted Bell states `φ_{ab}` giving a
  uniform pure decomposition of `ρ_as^{⊗ 2}`, every branch has maximum output eigenvalue `1/3`,
  giving `ν_r(W_3 ⊗ W_3) ≥ 1/3 > 4^{1/r - 1} = ν_r(W_3)^2` and
  `L_r(ρ_as^{⊗ 2}) ≥ 1/3 > 4^{1/r - 1} = L_r(ρ_as)^2` for all `5 ≤ r ≤ ∞`.
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder

section SpectralHelpers

private def e33 : Fin 3 × Fin 3 ≃ Fin 9 := finProdFinEquiv (m := 3) (n := 3)

private lemma posSemidef_mul_conjTranspose_self_mat {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (M : Matrix α β ℂ) :
    (M * Mᴴ).PosSemidef := by
  simpa using Matrix.posSemidef_conjTranspose_mul_self Mᴴ

private lemma re_star_dot_self {δ : Type*} [Fintype δ] (x : δ → ℂ) :
    (star x ⬝ᵥ x).re = ∑ p : δ, ‖x p‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hmul : star (x p) * x p = ((‖x p‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hmul, Complex.ofReal_re]

private lemma isHermitian_spectral_eq {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix α α ℂ) *
        Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
        (hA.eigenvectorUnitary : Matrix α α ℂ)ᴴ := by
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    RCLike.ofReal_eq_complex_ofReal, Function.comp_def] using hA.spectral_theorem

private lemma hermEigenvalues_multiset_eq_of_unitary_diag {α : Type*} [Fintype α] [DecidableEq α]
    (A U : Matrix α α ℂ) (d : α → ℝ)
    (hU : Uᴴ * U = 1)
    (hA : A = U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ) :
    Finset.univ.val.map (hermEigenvalues A) = Finset.univ.val.map d := by
  have hD_herm : (Matrix.diagonal (fun i => (d i : ℂ))).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have hAherm : A.IsHermitian := by
    rw [hA]
    change (U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ)ᴴ =
      U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc, hD_herm.eq]
  have hchar_d : A.charpoly = ∏ i : α, (Polynomial.X - Polynomial.C (d i : ℂ)) := by
    rw [hA, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU, one_mul, Matrix.charpoly_diagonal]
  set V : Matrix α α ℂ := (hAherm.eigenvectorUnitary : Matrix α α ℂ)
  have hV : Vᴴ * V = 1 := hAherm.eigenvectorUnitary.prop.1
  have hA_spec : A = V * Matrix.diagonal (fun i => (hAherm.eigenvalues i : ℂ)) * Vᴴ :=
    isHermitian_spectral_eq hAherm
  have hchar_e : A.charpoly = ∏ i : α, (Polynomial.X - Polynomial.C (hAherm.eigenvalues i : ℂ)) := by
    conv_lhs => rw [hA_spec]
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hV, one_mul, Matrix.charpoly_diagonal]
  have hpoly_eq :
      ∏ i : α, (Polynomial.X - Polynomial.C (hAherm.eigenvalues i : ℂ)) =
        ∏ i : α, (Polynomial.X - Polynomial.C (d i : ℂ)) :=
    hchar_e.symm.trans hchar_d
  have hroots :
      Finset.univ.val.map (fun i => (hAherm.eigenvalues i : ℂ)) =
        Finset.univ.val.map (fun i => (d i : ℂ)) := by
    have hl : (∏ i : α, (Polynomial.X - Polynomial.C (hAherm.eigenvalues i : ℂ))).roots =
        Finset.univ.val.map (fun i => (hAherm.eigenvalues i : ℂ)) := by
      rw [Finset.prod_eq_multiset_prod]
      change (Multiset.map ((fun a : ℂ => Polynomial.X - Polynomial.C a) ∘
        (fun i : α => (hAherm.eigenvalues i : ℂ))) Finset.univ.val).prod.roots = _
      rw [← Multiset.map_map]
      exact Polynomial.roots_multiset_prod_X_sub_C _
    have hr : (∏ i : α, (Polynomial.X - Polynomial.C (d i : ℂ))).roots =
        Finset.univ.val.map (fun i => (d i : ℂ)) := by
      rw [Finset.prod_eq_multiset_prod]
      change (Multiset.map ((fun a : ℂ => Polynomial.X - Polynomial.C a) ∘
        (fun i : α => (d i : ℂ))) Finset.univ.val).prod.roots = _
      rw [← Multiset.map_map]
      exact Polynomial.roots_multiset_prod_X_sub_C _
    rw [← hl, ← hr, hpoly_eq]
  have hre := congrArg (Multiset.map Complex.re) hroots
  simp only [Multiset.map_map, Function.comp_def, Complex.ofReal_re] at hre
  simpa [hermEigenvalues, hAherm] using hre

private lemma schattenNorm_of_psd_unitary_diag {α : Type*} [Fintype α] [DecidableEq α]
    (A U : Matrix α α ℂ) (d : α → ℝ) (r : ℝ)
    (hU : Uᴴ * U = 1) (hd : ∀ i, 0 ≤ d i)
    (hA : A = U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ) :
    schattenNorm r A = (∑ i : α, (d i) ^ r) ^ (1 / r) := by
  have hAherm : A.IsHermitian := by
    rw [hA]
    change (U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ)ᴴ =
      U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ
    have hD : (Matrix.diagonal (fun i => (d i : ℂ)))ᴴ = Matrix.diagonal (fun i => (d i : ℂ)) := by
      ext i j; by_cases h : i = j <;> simp [h, Ne.symm]
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc, hD]
  have hAA : Aᴴ * A = U * Matrix.diagonal (fun i => ((d i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
    rw [hAherm.eq, hA]
    calc (U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ) *
            (U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ)
        = U * Matrix.diagonal (fun i => (d i : ℂ)) * (Uᴴ * U) *
            Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => (d i : ℂ)) * Matrix.diagonal (fun i => (d i : ℂ))) * Uᴴ := by
            rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => ((d i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
            congr 2; ext i j
            by_cases h : i = j
            · subst h; simp [sq]
            · simp [h]
  have hms := hermEigenvalues_multiset_eq_of_unitary_diag (Aᴴ * A) U (fun i => d i ^ 2) hU hAA
  have hsum :
      ∑ j : α, (max 0 (hermEigenvalues (Aᴴ * A) j)) ^ (r / 2) =
        ∑ j : α, (d j) ^ r := by
    have h1 :
        (Finset.univ.val.map (fun j : α => (max 0 (hermEigenvalues (Aᴴ * A) j)) ^ (r / 2))).sum =
          (Finset.univ.val.map (fun j : α => (max 0 (d j ^ 2)) ^ (r / 2))).sum := by
      have hl :
          Finset.univ.val.map (fun j : α => (max 0 (hermEigenvalues (Aᴴ * A) j)) ^ (r / 2)) =
            (Finset.univ.val.map (hermEigenvalues (Aᴴ * A))).map (fun x => (max 0 x) ^ (r / 2)) := by
        rw [Multiset.map_map]; rfl
      have hr :
          Finset.univ.val.map (fun j : α => (max 0 (d j ^ 2)) ^ (r / 2)) =
            (Finset.univ.val.map (fun j => d j ^ 2)).map (fun x => (max 0 x) ^ (r / 2)) := by
        rw [Multiset.map_map]; rfl
      rw [hl, hr, hms]
    change (Finset.univ.val.map (fun j : α => (max 0 (hermEigenvalues (Aᴴ * A) j)) ^ (r / 2))).sum = _
    rw [h1]
    change ∑ j : α, (max 0 (d j ^ 2)) ^ (r / 2) = ∑ j : α, (d j) ^ r
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [max_eq_right (sq_nonneg (d j)), ← Real.rpow_natCast (d j) 2,
      ← Real.rpow_mul (hd j)]
    congr 1
    push_cast
    ring
  unfold schattenNorm
  rw [hsum]

private lemma le_fold_max_of_mem {α : Type*} [DecidableEq α] {s : Finset α} {f : α → ℝ}
    {i : α} (hi : i ∈ s) : f i ≤ s.fold max 0 f := by
  induction s using Finset.induction_on with
  | empty => simp at hi
  | @insert a t ha ih =>
    rw [Finset.fold_insert ha]
    rcases Finset.mem_insert.1 hi with rfl | ht
    · exact le_max_left _ _
    · exact le_trans (ih ht) (le_max_right _ _)

private lemma zero_le_fold_max {α : Type*} [DecidableEq α] {s : Finset α} {f : α → ℝ} :
    0 ≤ s.fold max 0 f := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.fold_insert ha]
    exact le_trans ih (le_max_right _ _)

private lemma fold_max_nonneg_eq_iff {α : Type*} [DecidableEq α] {s : Finset α} {f : α → ℝ}
    (M : ℝ) (hM : 0 ≤ M) :
    s.fold max 0 f ≤ M ↔ ∀ i ∈ s, f i ≤ M := by
  constructor
  · intro h i hi
    exact le_trans (le_fold_max_of_mem hi) h
  · intro h
    induction s using Finset.induction_on with
    | empty => simpa using hM
    | @insert a t ha ih =>
      rw [Finset.fold_insert ha]
      exact max_le (h a (Finset.mem_insert_self _ _))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma schattenInftyNorm_of_psd_unitary_diag {α : Type*} [Fintype α] [DecidableEq α]
    (A U : Matrix α α ℂ) (d : α → ℝ)
    (hU : Uᴴ * U = 1) (hd : ∀ i, 0 ≤ d i)
    (hA : A = U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ) :
    schattenInftyNorm A = Finset.univ.fold max 0 d := by
  have hAherm : A.IsHermitian := by
    rw [hA]
    change (U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ)ᴴ =
      U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ
    have hD : (Matrix.diagonal (fun i => (d i : ℂ)))ᴴ = Matrix.diagonal (fun i => (d i : ℂ)) := by
      ext i j; by_cases h : i = j <;> simp [h, Ne.symm]
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc, hD]
  have hAA : Aᴴ * A = U * Matrix.diagonal (fun i => ((d i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
    rw [hAherm.eq, hA]
    calc (U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ) *
            (U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ)
        = U * Matrix.diagonal (fun i => (d i : ℂ)) * (Uᴴ * U) *
            Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => (d i : ℂ)) * Matrix.diagonal (fun i => (d i : ℂ))) * Uᴴ := by
            rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => ((d i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
            congr 2; ext i j
            by_cases h : i = j
            · subst h; simp [sq]
            · simp [h]
  have hms := hermEigenvalues_multiset_eq_of_unitary_diag (Aᴴ * A) U (fun i => d i ^ 2) hU hAA
  have hfold :
      Finset.univ.fold max 0 (fun j : α => max 0 (hermEigenvalues (Aᴴ * A) j)) =
        Finset.univ.fold max 0 (fun j : α => d j ^ 2) := by
    have h1 :
        (Finset.univ.val.map (fun j : α => max 0 (hermEigenvalues (Aᴴ * A) j))).fold max 0 =
          (Finset.univ.val.map (fun j : α => max 0 (d j ^ 2))).fold max 0 := by
      have hl :
          Finset.univ.val.map (fun j : α => max 0 (hermEigenvalues (Aᴴ * A) j)) =
            (Finset.univ.val.map (hermEigenvalues (Aᴴ * A))).map (fun x => max 0 x) := by
        rw [Multiset.map_map]; rfl
      have hr :
          Finset.univ.val.map (fun j : α => max 0 (d j ^ 2)) =
            (Finset.univ.val.map (fun j => d j ^ 2)).map (fun x => max 0 x) := by
        rw [Multiset.map_map]; rfl
      rw [hl, hr, hms]
    change (Finset.univ.val.map (fun j : α => max 0 (hermEigenvalues (Aᴴ * A) j))).fold max 0 = _
    rw [h1]
    change Finset.univ.fold max 0 (fun j : α => max 0 (d j ^ 2)) = _
    apply le_antisymm
    · rw [fold_max_nonneg_eq_iff _ zero_le_fold_max]
      intro j _
      rw [max_eq_right (sq_nonneg (d j))]
      exact le_fold_max_of_mem (f := fun i : α => d i ^ 2) (Finset.mem_univ j)
    · rw [fold_max_nonneg_eq_iff _ zero_le_fold_max]
      intro j _
      have hj : d j ^ 2 = max 0 (d j ^ 2) := (max_eq_right (sq_nonneg (d j))).symm
      rw [hj]
      exact le_fold_max_of_mem (f := fun i : α => max 0 (d i ^ 2)) (Finset.mem_univ j)
  unfold schattenInftyNorm
  rw [hfold]
  apply le_antisymm
  · rw [Real.sqrt_le_iff]
    refine ⟨zero_le_fold_max, ?_⟩
    rw [fold_max_nonneg_eq_iff _ (sq_nonneg _)]
    intro j _
    exact pow_le_pow_left₀ (hd j) (le_fold_max_of_mem (f := d) (Finset.mem_univ j)) 2
  · rw [fold_max_nonneg_eq_iff _ (Real.sqrt_nonneg _)]
    intro j _
    have hle : d j ^ 2 ≤ Finset.univ.fold max 0 (fun i : α => d i ^ 2) :=
      le_fold_max_of_mem (f := fun i : α => d i ^ 2) (Finset.mem_univ j)
    rw [← Real.sqrt_sq (hd j)]
    exact Real.sqrt_le_sqrt hle

private lemma rayleigh_le_schattenInftyNorm {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (hA : A.PosSemidef) (v : α → ℂ) (hv : isUnitVec v) :
    (star v ⬝ᵥ (A *ᵥ v)).re ≤ schattenInftyNorm A := by
  have hAherm := hA.isHermitian
  set U : Matrix α α ℂ := (hAherm.eigenvectorUnitary : Matrix α α ℂ)
  have hU : Uᴴ * U = 1 := hAherm.eigenvectorUnitary.prop.1
  have hUU : U * Uᴴ = 1 := hAherm.eigenvectorUnitary.prop.2
  have hA_spec : A = U * Matrix.diagonal (fun i => (hAherm.eigenvalues i : ℂ)) * Uᴴ :=
    isHermitian_spectral_eq hAherm
  have hd : ∀ i, 0 ≤ hAherm.eigenvalues i := hA.eigenvalues_nonneg
  rw [schattenInftyNorm_of_psd_unitary_diag A U hAherm.eigenvalues hU hd hA_spec]
  set w : α → ℂ := Uᴴ *ᵥ v
  have hw_norm : ∑ i : α, ‖w i‖ ^ 2 = 1 := by
    have hdot : (star w ⬝ᵥ w).re = (star v ⬝ᵥ v).re := by
      have h1 : star w ⬝ᵥ w = star v ⬝ᵥ ((U * Uᴴ) *ᵥ v) := by
        simp only [w, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
          Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
      rw [h1, hUU, Matrix.one_mulVec]
    rw [← re_star_dot_self w, hdot, re_star_dot_self v]
    exact hv
  have hray : (star v ⬝ᵥ (A *ᵥ v)).re = ∑ i : α, hAherm.eigenvalues i * ‖w i‖ ^ 2 := by
    have h1 : star v ⬝ᵥ (A *ᵥ v) =
        star w ⬝ᵥ (Matrix.diagonal (fun i => (hAherm.eigenvalues i : ℂ)) *ᵥ w) := by
      conv_lhs => rw [hA_spec]
      simp only [w, Matrix.mulVec_mulVec, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
        Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
      rw [Matrix.mul_assoc]
    rw [h1]
    simp only [dotProduct, Pi.star_apply, Matrix.mulVec_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hmul : star (w i) * ((hAherm.eigenvalues i : ℂ) * w i) =
        ((hAherm.eigenvalues i * ‖w i‖ ^ 2 : ℝ) : ℂ) := by
      have hc : star (w i) * w i = ((‖w i‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc star (w i) * ((hAherm.eigenvalues i : ℂ) * w i)
          = (hAherm.eigenvalues i : ℂ) * (star (w i) * w i) := by ring
        _ = (hAherm.eigenvalues i : ℂ) * ((‖w i‖ ^ 2 : ℝ) : ℂ) := by rw [hc]
        _ = ((hAherm.eigenvalues i * ‖w i‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hmul, Complex.ofReal_re]
  rw [hray]
  calc ∑ i : α, hAherm.eigenvalues i * ‖w i‖ ^ 2
      ≤ ∑ i : α, (Finset.univ.fold max 0 hAherm.eigenvalues) * ‖w i‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact mul_le_mul_of_nonneg_right
          (le_fold_max_of_mem (f := hAherm.eigenvalues) (Finset.mem_univ i)) (sq_nonneg _)
    _ = (Finset.univ.fold max 0 hAherm.eigenvalues) * ∑ i : α, ‖w i‖ ^ 2 := by
        rw [← Finset.mul_sum]
    _ = Finset.univ.fold max 0 hAherm.eigenvalues := by rw [hw_norm, mul_one]

private lemma schattenInftyNorm_le_schattenNorm {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (hA : A.PosSemidef) (r : ℝ) (hr : 1 ≤ r) :
    schattenInftyNorm A ≤ schattenNorm r A := by
  have hAherm := hA.isHermitian
  set U : Matrix α α ℂ := (hAherm.eigenvectorUnitary : Matrix α α ℂ)
  have hU : Uᴴ * U = 1 := hAherm.eigenvectorUnitary.prop.1
  have hA_spec : A = U * Matrix.diagonal (fun i => (hAherm.eigenvalues i : ℂ)) * Uᴴ :=
    isHermitian_spectral_eq hAherm
  have hd : ∀ i, 0 ≤ hAherm.eigenvalues i := hA.eigenvalues_nonneg
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  rw [schattenInftyNorm_of_psd_unitary_diag A U hAherm.eigenvalues hU hd hA_spec,
    schattenNorm_of_psd_unitary_diag A U hAherm.eigenvalues r hU hd hA_spec]
  rw [fold_max_nonneg_eq_iff _ (Real.rpow_nonneg (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hd i) r) _)]
  intro i _
  have hle : (hAherm.eigenvalues i) ^ r ≤ ∑ j : α, (hAherm.eigenvalues j) ^ r :=
    Finset.single_le_sum (f := fun j => (hAherm.eigenvalues j) ^ r)
      (fun j _ => Real.rpow_nonneg (hd j) r) (Finset.mem_univ i)
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (hd i) r) hle (one_div_nonneg.2 hr0.le)
  rw [← Real.rpow_mul (hd i), mul_one_div_cancel hr0.ne', Real.rpow_one] at hrpow
  exact hrpow

private lemma schatten_le_one_of_psd_trace_le_one {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (hA : A.PosSemidef) (htr : A.trace.re ≤ 1) :
    schattenInftyNorm A ≤ 1 ∧ (∀ r : ℝ, 1 ≤ r → schattenNorm r A ≤ 1) := by
  have hAherm := hA.isHermitian
  set U : Matrix α α ℂ := (hAherm.eigenvectorUnitary : Matrix α α ℂ)
  have hU : Uᴴ * U = 1 := hAherm.eigenvectorUnitary.prop.1
  have hA_spec : A = U * Matrix.diagonal (fun i => (hAherm.eigenvalues i : ℂ)) * Uᴴ :=
    isHermitian_spectral_eq hAherm
  have hd : ∀ i, 0 ≤ hAherm.eigenvalues i := hA.eigenvalues_nonneg
  have hsum_eq : ∑ i : α, hAherm.eigenvalues i = A.trace.re := by
    have htrc : A.trace = ∑ i : α, (hAherm.eigenvalues i : ℂ) := by
      conv_lhs => rw [hA_spec]
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, one_mul, Matrix.trace_diagonal]
    have hre := congrArg Complex.re htrc
    simpa [Complex.re_sum] using hre.symm
  have hd_le_one : ∀ i : α, hAherm.eigenvalues i ≤ 1 := fun i =>
    le_trans (Finset.single_le_sum (f := hAherm.eigenvalues) (fun j _ => hd j) (Finset.mem_univ i))
      (hsum_eq.le.trans htr)
  constructor
  · rw [schattenInftyNorm_of_psd_unitary_diag A U hAherm.eigenvalues hU hd hA_spec,
      fold_max_nonneg_eq_iff _ zero_le_one]
    intro i _
    exact hd_le_one i
  · intro r hr
    have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
    rw [schattenNorm_of_psd_unitary_diag A U hAherm.eigenvalues r hU hd hA_spec]
    have hsum_le : ∑ i : α, (hAherm.eigenvalues i) ^ r ≤ 1 := by
      calc ∑ i : α, (hAherm.eigenvalues i) ^ r
          ≤ ∑ i : α, hAherm.eigenvalues i := by
            refine Finset.sum_le_sum fun i _ => ?_
            rcases eq_or_lt_of_le (hd i) with h0 | hpos
            · rw [← h0, Real.zero_rpow hr0.ne']
            · simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos (hd_le_one i) hr
        _ = A.trace.re := hsum_eq
        _ ≤ 1 := htr
    calc (∑ i : α, (hAherm.eigenvalues i) ^ r) ^ (1 / r)
        ≤ (1 : ℝ) ^ (1 / r) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hd i) r) hsum_le
            (one_div_nonneg.2 hr0.le)
      _ = 1 := Real.one_rpow _

end SpectralHelpers

section SingleCopyWernerHolevo

private lemma inv_sqrt2_sq :
    (((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) ^ 2 = ((2 : ℂ)⁻¹) := by
  rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma inv_sqrt2_mul_self :
    (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) = ((2 : ℂ)⁻¹) := by
  rw [← sq]
  exact inv_sqrt2_sq

private lemma wernerHolevoV_isCPTP : IsCPTP wernerHolevoV := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Fin.sum_univ_three, wernerHolevoV]
  fin_cases i <;> fin_cases j <;>
    simp [eps3, inv_sqrt2_mul_self] <;> norm_num

private lemma cpApply_wernerHolevoV (X : Matrix (Fin 3) (Fin 3) ℂ) :
    cpApply wernerHolevoV X = wernerHolevoChannel X := by
  ext a b
  simp only [cpApply, ptraceR, wernerHolevoChannel, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.transpose_apply, Matrix.trace,
    Matrix.diag, smul_eq_mul, Fin.sum_univ_three, wernerHolevoV]
  fin_cases a <;> fin_cases b <;>
    simp [eps3] <;> ring_nf <;> simp only [inv_sqrt2_sq] <;> ring

private lemma antisymmetricState_isDensity : IsDensityMatrix antisymmetricState := by
  constructor
  · have hpsd : (wernerHolevoV * wernerHolevoVᴴ).PosSemidef :=
      posSemidef_mul_conjTranspose_self_mat wernerHolevoV
    have hsmul : antisymmetricState = ((3 : ℝ)⁻¹ : ℝ) • (wernerHolevoV * wernerHolevoVᴴ) := by
      ext i j; simp [antisymmetricState, Complex.real_smul]
    rw [hsmul]
    exact hpsd.smul (by norm_num)
  · simp only [antisymmetricState, Matrix.trace_smul, smul_eq_mul,
      Matrix.trace_mul_comm wernerHolevoV wernerHolevoVᴴ]
    have hcptp := wernerHolevoV_isCPTP
    unfold IsCPTP at hcptp
    rw [hcptp, Matrix.trace_one, Fintype.card_fin]
    norm_num

private lemma pureProj_isHermitian {α : Type*} [Fintype α] [DecidableEq α] (ψ : α → ℂ) :
    (pureProj ψ).IsHermitian := by
  ext i j
  simp [pureProj, Matrix.conjTranspose_apply, mul_comm]

private lemma pureProj_mul_self_of_unit {α : Type*} [Fintype α] [DecidableEq α]
    (ψ : α → ℂ) (hψ : isUnitVec ψ) :
    pureProj ψ * pureProj ψ = pureProj ψ := by
  ext i j
  simp only [Matrix.mul_apply, pureProj]
  have hsum : ∑ k : α, star (ψ k) * ψ k = 1 := by
    have h1 : ∀ k : α, star (ψ k) * ψ k = ((‖ψ k‖ ^ 2 : ℝ) : ℂ) := fun k => by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [h1]
    rw [← Complex.ofReal_sum, hψ, Complex.ofReal_one]
  calc ∑ k : α, ψ i * star (ψ k) * (ψ k * star (ψ j))
      = ψ i * (∑ k : α, star (ψ k) * ψ k) * star (ψ j) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
    _ = ψ i * star (ψ j) := by rw [hsum, mul_one]

private lemma pureProj_trace_of_unit {α : Type*} [Fintype α] [DecidableEq α]
    (ψ : α → ℂ) (hψ : isUnitVec ψ) :
    (pureProj ψ).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag, pureProj]
  have h1 : ∀ k : α, ψ k * star (ψ k) = ((‖ψ k‖ ^ 2 : ℝ) : ℂ) := fun k => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [h1]
  rw [← Complex.ofReal_sum, hψ, Complex.ofReal_one]

private lemma matrix_mul_pureProj_mul_conjTranspose {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (V : Matrix β α ℂ) (ψ : α → ℂ) :
    V * pureProj ψ * Vᴴ = pureProj (V *ᵥ ψ) := by
  ext p q
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pureProj, Matrix.mulVec, dotProduct,
    star_sum, star_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma wernerHolevo_pureProj_spectrum (ψ : Fin 3 → ℂ) (hψ : isUnitVec ψ) :
    (∀ r : ℝ, 1 ≤ r →
      schattenNorm r (cpApply wernerHolevoV (pureProj ψ)) = (2 : ℝ) ^ (1 / r - 1)) ∧
    schattenInftyNorm (cpApply wernerHolevoV (pureProj ψ)) = 1 / 2 := by
  rw [cpApply_wernerHolevoV]
  set w : Fin 3 → ℂ := fun i => star (ψ i)
  have hw : isUnitVec w := by
    unfold isUnitVec at hψ ⊢
    simpa [w] using hψ
  have htrans : (pureProj ψ).transpose = pureProj w := by
    ext i j
    simp [pureProj, w, mul_comm]
  have hP_herm : (pureProj w).IsHermitian := pureProj_isHermitian w
  have hP_sq : pureProj w * pureProj w = pureProj w := pureProj_mul_self_of_unit w hw
  have hP_tr : (pureProj w).trace = 1 := pureProj_trace_of_unit w hw
  set U : Matrix (Fin 3) (Fin 3) ℂ := (hP_herm.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℂ)
  have hU : Uᴴ * U = 1 := hP_herm.eigenvectorUnitary.prop.1
  have hUU : U * Uᴴ = 1 := hP_herm.eigenvectorUnitary.prop.2
  set μ : Fin 3 → ℝ := hP_herm.eigenvalues
  have hP_spec : pureProj w = U * Matrix.diagonal (fun i => (μ i : ℂ)) * Uᴴ :=
    isHermitian_spectral_eq hP_herm
  have hμ_idem : ∀ i : Fin 3, μ i = 0 ∨ μ i = 1 := by
    have hDsq : Matrix.diagonal (fun i => ((μ i : ℂ) * (μ i : ℂ))) =
        Matrix.diagonal (fun i => (μ i : ℂ)) := by
      have h1 : Uᴴ * (pureProj w * pureProj w) * U = Uᴴ * pureProj w * U := by rw [hP_sq]
      have hL : Uᴴ * (pureProj w * pureProj w) * U =
          Matrix.diagonal (fun i => ((μ i : ℂ) * (μ i : ℂ))) := by
        calc Uᴴ * (pureProj w * pureProj w) * U
            = Uᴴ * ((U * Matrix.diagonal (fun i => (μ i : ℂ)) * Uᴴ) *
                (U * Matrix.diagonal (fun i => (μ i : ℂ)) * Uᴴ)) * U := by rw [← hP_spec]
          _ = (Uᴴ * U) * Matrix.diagonal (fun i => (μ i : ℂ)) * (Uᴴ * U) *
              Matrix.diagonal (fun i => (μ i : ℂ)) * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal (fun i => (μ i : ℂ)) * Matrix.diagonal (fun i => (μ i : ℂ)) := by
              rw [hU]; simp
          _ = Matrix.diagonal (fun i => ((μ i : ℂ) * (μ i : ℂ))) := by
              ext a b; by_cases h : a = b <;> simp [h]
      have hR : Uᴴ * pureProj w * U = Matrix.diagonal (fun i => (μ i : ℂ)) := by
        calc Uᴴ * pureProj w * U
            = Uᴴ * (U * Matrix.diagonal (fun i => (μ i : ℂ)) * Uᴴ) * U := by rw [← hP_spec]
          _ = (Uᴴ * U) * Matrix.diagonal (fun i => (μ i : ℂ)) * (Uᴴ * U) := by
              simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal (fun i => (μ i : ℂ)) := by rw [hU]; simp
      rw [← hL, ← hR, h1]
    intro i
    have hi := congrFun (congrFun hDsq i) i
    simp only [Matrix.diagonal_apply_eq] at hi
    have hre : μ i * μ i = μ i := by
      have := congrArg Complex.re hi
      simpa using this
    have hfac : μ i * (μ i - 1) = 0 := by linarith
    rcases mul_eq_zero.1 hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  have hμ_sum : μ 0 + μ 1 + μ 2 = 1 := by
    have htr : (pureProj w).trace = ∑ i : Fin 3, (μ i : ℂ) := by
      conv_lhs => rw [hP_spec]
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, one_mul, Matrix.trace_diagonal]
    rw [hP_tr] at htr
    have hre := congrArg Complex.re htr
    simp only [Complex.one_re, Fin.sum_univ_three, Complex.add_re, Complex.ofReal_re] at hre
    linarith
  set d : Fin 3 → ℝ := fun i => (1 - μ i) / 2
  have hd_nonneg : ∀ i, 0 ≤ d i := fun i => by
    rcases hμ_idem i with h0 | h1
    · simp [d, h0]
    · simp [d, h1]
  have hW_diag : wernerHolevoChannel (pureProj ψ) =
      U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ := by
    rw [wernerHolevoChannel, pureProj_trace_of_unit ψ hψ, one_smul, htrans]
    have h1 : (1 : Matrix (Fin 3) (Fin 3) ℂ) = U * Matrix.diagonal (fun _ => (1 : ℂ)) * Uᴴ := by
      rw [Matrix.diagonal_one, Matrix.mul_one, hUU]
    have hsub : (1 : Matrix (Fin 3) (Fin 3) ℂ) - pureProj w =
        U * (Matrix.diagonal (fun _ => (1 : ℂ)) - Matrix.diagonal (fun i => (μ i : ℂ))) * Uᴴ := by
      conv_lhs => rw [h1, hP_spec]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    rw [hsub, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext a b
    by_cases h : a = b
    · subst h; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply_eq,
        smul_eq_mul, d]; push_cast; ring
    · simp [h]
  constructor
  · intro r hr
    have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
    rw [schattenNorm_of_psd_unitary_diag _ U d r hU hd_nonneg hW_diag, Fin.sum_univ_three]
    have hsum_d : d 0 ^ r + d 1 ^ r + d 2 ^ r = 2 * ((1 / 2 : ℝ) ^ r) := by
      rcases hμ_idem 0 with h0 | h0 <;>
      rcases hμ_idem 1 with h1 | h1 <;>
      rcases hμ_idem 2 with h2 | h2
      · linarith
      · simp [d, h0, h1, h2, Real.zero_rpow hr0.ne']; ring
      · simp [d, h0, h1, h2, Real.zero_rpow hr0.ne']; ring
      · linarith
      · simp [d, h0, h1, h2, Real.zero_rpow hr0.ne']; ring
      · linarith
      · linarith
      · linarith
    rw [hsum_d, Real.mul_rpow (by norm_num) (Real.rpow_nonneg (by norm_num) r),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_one_div_cancel hr0.ne', Real.rpow_one]
    have h2 : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
    rw [h2, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
  · rw [schattenInftyNorm_of_psd_unitary_diag _ U d hU hd_nonneg hW_diag]
    apply le_antisymm
    · rw [fold_max_nonneg_eq_iff _ (by norm_num)]
      intro i _
      rcases hμ_idem i with h0 | h1
      · simp [d, h0]
      · simp [d, h1]
    · rcases hμ_idem 0 with h0 | h0
      · have hle := le_fold_max_of_mem (s := Finset.univ) (f := d) (Finset.mem_univ (0 : Fin 3))
        simpa [d, h0] using hle
      · rcases hμ_idem 1 with h1 | h1
        · have hle := le_fold_max_of_mem (s := Finset.univ) (f := d) (Finset.mem_univ (1 : Fin 3))
          simpa [d, h1] using hle
        · rcases hμ_idem 2 with h2 | h2
          · have hle := le_fold_max_of_mem (s := Finset.univ) (f := d) (Finset.mem_univ (2 : Fin 3))
            simpa [d, h2] using hle
          · linarith

private lemma nuR_wernerHolevoV (r : ℝ) (hr : 1 ≤ r) :
    nuR r wernerHolevoV = (2 : ℝ) ^ (1 / r - 1) := by
  unfold nuR
  have hset : { u : ℝ | ∃ ψ : Fin 3 → ℂ, isUnitVec ψ ∧
      u = schattenNorm r (cpApply wernerHolevoV (pureProj ψ)) } =
      { (2 : ℝ) ^ (1 / r - 1) } := by
    ext u
    constructor
    · rintro ⟨ψ, hψ, rfl⟩
      exact (wernerHolevo_pureProj_spectrum ψ hψ).1 r hr
    · intro hu
      rw [Set.mem_singleton_iff] at hu
      refine ⟨fun i => if i = 0 then 1 else 0, ?_, ?_⟩
      · simp [isUnitVec, Fin.sum_univ_three]
      · rw [hu, (wernerHolevo_pureProj_spectrum _ (by simp [isUnitVec, Fin.sum_univ_three])).1 r hr]
  rw [hset, csSup_singleton]

private lemma nuInfty_wernerHolevoV : nuInfty wernerHolevoV = 1 / 2 := by
  unfold nuInfty
  have hset : { u : ℝ | ∃ ψ : Fin 3 → ℂ, isUnitVec ψ ∧
      u = schattenInftyNorm (cpApply wernerHolevoV (pureProj ψ)) } =
      { (1 / 2 : ℝ) } := by
    ext u
    constructor
    · rintro ⟨ψ, hψ, rfl⟩
      exact (wernerHolevo_pureProj_spectrum ψ hψ).2
    · intro hu
      rw [Set.mem_singleton_iff] at hu
      refine ⟨fun i => if i = 0 then 1 else 0, ?_, ?_⟩
      · simp [isUnitVec, Fin.sum_univ_three]
      · rw [hu, (wernerHolevo_pureProj_spectrum _ (by simp [isUnitVec, Fin.sum_univ_three])).2]
  rw [hset, csSup_singleton]

private lemma antisymmetric_pureDecomp_branch
    {k : ℕ} {t : Fin k → ℝ} {ψ : Fin k → Fin 3 × Fin 3 → ℂ}
    (hdec : IsPureDecomp antisymmetricState k t ψ)
    (j : Fin k) (htj : 0 < t j) :
    ∃ φ : Fin 3 → ℂ, isUnitVec φ ∧
      ptraceR (pureProj (ψ j)) = cpApply wernerHolevoV (pureProj φ) := by
  set P : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ := wernerHolevoV * wernerHolevoVᴴ
  have hcptp : wernerHolevoVᴴ * wernerHolevoV = 1 := wernerHolevoV_isCPTP
  have hP_sq : P * P = P := by
    calc P * P = wernerHolevoV * (wernerHolevoVᴴ * wernerHolevoV) * wernerHolevoVᴴ := by
          simp only [P, Matrix.mul_assoc]
      _ = P := by rw [hcptp, Matrix.mul_one]
  have hQ_herm : (1 - P).IsHermitian := by
    change (1 - P)ᴴ = 1 - P
    simp [P, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul]
  have hQ_sq : (1 - P) * (1 - P) = 1 - P := by
    rw [sub_mul, one_mul, mul_sub, mul_one, hP_sq]
    abel
  have hQ_rho : (1 - P) * antisymmetricState = 0 := by
    simp only [antisymmetricState, Matrix.mul_smul, sub_mul, one_mul, P]
    rw [hP_sq, sub_self]
  have htr_zero : ((1 - P) * antisymmetricState).trace.re = 0 := by
    rw [hQ_rho]; simp
  have htr_sum :
      ((1 - P) * antisymmetricState).trace.re =
        ∑ l : Fin k, t l * ∑ p : Fin 3 × Fin 3, ‖((1 - P) *ᵥ ψ l) p‖ ^ 2 := by
    rw [← hdec.2.2.2, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    congr 1
    have htr_l : ((1 - P) * pureProj (ψ l)).trace =
        star ((1 - P) *ᵥ ψ l) ⬝ᵥ ((1 - P) *ᵥ ψ l) := by
      have h1 : ((1 - P) * pureProj (ψ l)).trace =
          star (ψ l) ⬝ᵥ ((1 - P) *ᵥ ψ l) := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pureProj, dotProduct,
          Matrix.mulVec, Pi.star_apply]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
      rw [h1]
      have h2 : star ((1 - P) *ᵥ ψ l) ⬝ᵥ ((1 - P) *ᵥ ψ l) =
          star (ψ l) ⬝ᵥ (((1 - P)ᴴ * (1 - P)) *ᵥ ψ l) := by
        simp only [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
      rw [h2, hQ_herm.eq, hQ_sq]
    rw [htr_l]
    exact re_star_dot_self _
  rw [htr_sum] at htr_zero
  have hterm_zero : t j * ∑ p : Fin 3 × Fin 3, ‖((1 - P) *ᵥ ψ j) p‖ ^ 2 = 0 := by
    have hnonneg : ∀ l ∈ Finset.univ,
        0 ≤ t l * ∑ p : Fin 3 × Fin 3, ‖((1 - P) *ᵥ ψ l) p‖ ^ 2 := fun l _ =>
      mul_nonneg (hdec.1 l) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 htr_zero j (Finset.mem_univ j)
  have hnorm_zero : ∑ p : Fin 3 × Fin 3, ‖((1 - P) *ᵥ ψ j) p‖ ^ 2 = 0 :=
    (mul_eq_zero.1 hterm_zero).resolve_left htj.ne'
  have hQ_vec : (1 - P) *ᵥ ψ j = 0 := by
    ext p
    have hp : ‖((1 - P) *ᵥ ψ j) p‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1 hnorm_zero p (Finset.mem_univ p)
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 hp)
  have hP_vec : P *ᵥ ψ j = ψ j := by
    have : ψ j - P *ᵥ ψ j = 0 := by
      simpa [Matrix.sub_mulVec, Matrix.one_mulVec] using hQ_vec
    exact (sub_eq_zero.1 this).symm
  set φ : Fin 3 → ℂ := wernerHolevoVᴴ *ᵥ ψ j
  have hVφ : wernerHolevoV *ᵥ φ = ψ j := by
    simpa [φ, P, Matrix.mulVec_mulVec] using hP_vec
  have hφ_unit : isUnitVec φ := by
    have hdot : (star φ ⬝ᵥ φ).re = (star (ψ j) ⬝ᵥ ψ j).re := by
      have h1 : star φ ⬝ᵥ φ = star (ψ j) ⬝ᵥ (P *ᵥ ψ j) := by
        simp only [φ, P, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
          Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
      rw [h1, hP_vec]
    unfold isUnitVec
    rw [← re_star_dot_self φ, hdot, re_star_dot_self (ψ j)]
    exact hdec.2.2.1 j
  refine ⟨φ, hφ_unit, ?_⟩
  rw [cpApply, matrix_mul_pureProj_mul_conjTranspose, hVφ]

private lemma antisymmetricState_canonical_decomp :
    IsPureDecomp antisymmetricState 3 (fun _ => 1 / 3) (fun j p => wernerHolevoV p j) := by
  refine ⟨fun _ => by norm_num, by simp, ?_, ?_⟩
  · intro j
    have hcptp := congrFun (congrFun wernerHolevoV_isCPTP j) j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hcptp
    have hre := congrArg Complex.re hcptp
    simp only [Complex.re_sum, Complex.one_re] at hre
    unfold isUnitVec
    rw [← hre]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hmul : star (wernerHolevoV p j) * wernerHolevoV p j = ((‖wernerHolevoV p j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hmul, Complex.ofReal_re]
  · ext p q
    simp only [antisymmetricState, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.sum_apply, pureProj, smul_eq_mul, Fin.sum_univ_three]
    push_cast
    ring

private lemma concaveRoofL_antisymmetric (r : ℝ) (hr : 1 ≤ r) :
    concaveRoofL r antisymmetricState = (2 : ℝ) ^ (1 / r - 1) := by
  unfold concaveRoofL
  have hset : { v : ℝ | ∃ (k : ℕ) (t : Fin k → ℝ) (ψ : Fin k → Fin 3 × Fin 3 → ℂ),
      IsPureDecomp antisymmetricState k t ψ ∧
      v = ∑ j, t j * schattenNorm r (ptraceR (pureProj (ψ j))) } =
      { (2 : ℝ) ^ (1 / r - 1) } := by
    ext v
    constructor
    · rintro ⟨k, t, ψ, hdec, rfl⟩
      rw [Set.mem_singleton_iff]
      have hterm : ∀ j : Fin k,
          t j * schattenNorm r (ptraceR (pureProj (ψ j))) = t j * (2 : ℝ) ^ (1 / r - 1) := by
        intro j
        rcases eq_or_lt_of_le (hdec.1 j) with h0 | hpos
        · simp [← h0]
        · rcases antisymmetric_pureDecomp_branch hdec j hpos with ⟨φ, hφ, hptr⟩
          rw [hptr, (wernerHolevo_pureProj_spectrum φ hφ).1 r hr]
      simp_rw [hterm]
      rw [← Finset.sum_mul, hdec.2.1, one_mul]
    · intro hv
      rw [Set.mem_singleton_iff] at hv
      refine ⟨3, fun _ => 1 / 3, fun j p => wernerHolevoV p j,
        antisymmetricState_canonical_decomp, ?_⟩
      rw [hv]
      have hterm : ∀ j : Fin 3,
          (1 / 3 : ℝ) * schattenNorm r (ptraceR (pureProj (fun p => wernerHolevoV p j))) =
            (1 / 3 : ℝ) * (2 : ℝ) ^ (1 / r - 1) := by
        intro j
        rcases antisymmetric_pureDecomp_branch antisymmetricState_canonical_decomp j
            (by norm_num) with ⟨φ, hφ, hptr⟩
        rw [hptr, (wernerHolevo_pureProj_spectrum φ hφ).1 r hr]
      simp_rw [hterm]
      simp
  rw [hset, csSup_singleton]

private lemma concaveRoofLInfty_antisymmetric :
    concaveRoofLInfty antisymmetricState = 1 / 2 := by
  unfold concaveRoofLInfty
  have hset : { v : ℝ | ∃ (k : ℕ) (t : Fin k → ℝ) (ψ : Fin k → Fin 3 × Fin 3 → ℂ),
      IsPureDecomp antisymmetricState k t ψ ∧
      v = ∑ j, t j * schattenInftyNorm (ptraceR (pureProj (ψ j))) } =
      { (1 / 2 : ℝ) } := by
    ext v
    constructor
    · rintro ⟨k, t, ψ, hdec, rfl⟩
      rw [Set.mem_singleton_iff]
      have hterm : ∀ j : Fin k,
          t j * schattenInftyNorm (ptraceR (pureProj (ψ j))) = t j * (1 / 2 : ℝ) := by
        intro j
        rcases eq_or_lt_of_le (hdec.1 j) with h0 | hpos
        · simp [← h0]
        · rcases antisymmetric_pureDecomp_branch hdec j hpos with ⟨φ, hφ, hptr⟩
          rw [hptr, (wernerHolevo_pureProj_spectrum φ hφ).2]
      simp_rw [hterm]
      rw [← Finset.sum_mul, hdec.2.1, one_mul]
    · intro hv
      rw [Set.mem_singleton_iff] at hv
      refine ⟨3, fun _ => 1 / 3, fun j p => wernerHolevoV p j,
        antisymmetricState_canonical_decomp, ?_⟩
      rw [hv]
      have hterm : ∀ j : Fin 3,
          (1 / 3 : ℝ) * schattenInftyNorm (ptraceR (pureProj (fun p => wernerHolevoV p j))) =
            (1 / 3 : ℝ) * (1 / 2 : ℝ) := by
        intro j
        rcases antisymmetric_pureDecomp_branch antisymmetricState_canonical_decomp j
            (by norm_num) with ⟨φ, hφ, hptr⟩
        rw [hptr, (wernerHolevo_pureProj_spectrum φ hφ).2]
      simp_rw [hterm]
      simp
  rw [hset, csSup_singleton]

end SingleCopyWernerHolevo

section TwoCopySharpness

private noncomputable def zeta3 : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / 3)

private lemma zeta3_cube : zeta3 ^ 3 = 1 := by
  unfold zeta3
  rw [← Complex.exp_nat_mul]
  have h : ((3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

private lemma star_zeta3_mul_self : star zeta3 * zeta3 = 1 := by
  unfold zeta3
  rw [Complex.star_def, ← Complex.exp_conj]
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  rw [← Complex.exp_add]
  have h : 2 * ↑Real.pi * -Complex.I / 3 + 2 * ↑Real.pi * Complex.I / 3 = 0 := by ring
  rw [h, Complex.exp_zero]

private lemma zeta3_sum_zero : 1 + zeta3 + zeta3 ^ 2 = 0 := by
  have h1 : (zeta3 - 1) * (1 + zeta3 + zeta3 ^ 2) = zeta3 ^ 3 - 1 := by ring
  rw [zeta3_cube, sub_self] at h1
  have hne : zeta3 ≠ 1 := by
    intro heq
    have hre := congrArg Complex.re heq
    unfold zeta3 at hre
    have hmul : 2 * ↑Real.pi * Complex.I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hmul, Complex.exp_ofReal_mul_I_re, Complex.one_re] at hre
    have hcos : Real.cos (2 * Real.pi / 3) = - (1 / 2) := by
      have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
    linarith
  exact (mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 hne)

/-- Weyl-shifted maximally entangled basis `φ_{ab}` on `Fin 9` (Section 9.2, Eq. (9.6)). -/
private noncomputable def weylBell (a b : Fin 3) : Fin 9 → ℂ := fun k =>
  let p := e33.symm k
  if p.2 = p.1 + a then ((Real.sqrt 3 : ℝ)⁻¹ : ℂ) * zeta3 ^ (b.val * p.1.val) else 0

/-- Dual eigenvector `v_{ab} = (I ⊗ conj(U_{ab})) φ` for the covariance output state. -/
private noncomputable def weylBellConj (a b : Fin 3) : Fin 9 → ℂ := fun k =>
  let p := e33.symm k
  if p.2 = p.1 + a then ((Real.sqrt 3 : ℝ)⁻¹ : ℂ) * (star zeta3) ^ (b.val * p.1.val) else 0

private lemma inv_sqrt3_mul_self :
    (((Real.sqrt 3 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 3 : ℝ)⁻¹ : ℂ)) = ((3 : ℂ)⁻¹) := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

private lemma norm_inv_sqrt3_sq :
    ‖(((Real.sqrt 3 : ℝ)⁻¹ : ℂ))‖ ^ 2 = (1 / 3 : ℝ) := by
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 3),
    inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), one_div]

private lemma norm_zeta3_pow (n : ℕ) : ‖zeta3 ^ n‖ = 1 := by
  rw [norm_pow]
  have h1 : ‖zeta3‖ = 1 := by
    unfold zeta3
    have hmul : 2 * ↑Real.pi * Complex.I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hmul, Complex.norm_exp_ofReal_mul_I]
  rw [h1, one_pow]

private lemma norm_star_zeta3_pow (n : ℕ) : ‖(star zeta3) ^ n‖ = 1 := by
  rw [norm_pow, norm_star]
  have h1 : ‖zeta3‖ = 1 := by
    unfold zeta3
    have hmul : 2 * ↑Real.pi * Complex.I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hmul, Complex.norm_exp_ofReal_mul_I]
  rw [h1, one_pow]

private lemma weylBell_isUnit (a b : Fin 3) : isUnitVec (weylBell a b) := by
  unfold isUnitVec
  rw [← Equiv.sum_comp e33]
  simp only [weylBell, Equiv.symm_apply_apply, Fintype.sum_prod_type]
  have hinner : ∀ i : Fin 3,
      ∑ j : Fin 3, ‖if j = i + a then ((Real.sqrt 3 : ℝ)⁻¹ : ℂ) * zeta3 ^ (b.val * i.val) else 0‖ ^ 2 =
        1 / 3 := by
    intro i
    rw [Finset.sum_eq_single (i + a)]
    · simp only [↓reduceIte, norm_mul, norm_zeta3_pow, mul_one, norm_inv_sqrt3_sq]
    · intro j _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  simp

private lemma weylBellConj_isUnit (a b : Fin 3) : isUnitVec (weylBellConj a b) := by
  unfold isUnitVec
  rw [← Equiv.sum_comp e33]
  simp only [weylBellConj, Equiv.symm_apply_apply, Fintype.sum_prod_type]
  have hinner : ∀ i : Fin 3,
      ∑ j : Fin 3,
        ‖if j = i + a then ((Real.sqrt 3 : ℝ)⁻¹ : ℂ) * (star zeta3) ^ (b.val * i.val) else 0‖ ^ 2 =
        1 / 3 := by
    intro i
    rw [Finset.sum_eq_single (i + a)]
    · simp only [↓reduceIte, norm_mul, norm_star_zeta3_pow, mul_one, norm_inv_sqrt3_sq]
    · intro j _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  simp

private lemma weylBell_completeness :
    ∑ p : Fin 3 × Fin 3, pureProj (weylBell p.1 p.2) = (1 : Matrix (Fin 9) (Fin 9) ℂ) := by
  ext k l
  set pk := e33.symm k
  set pl := e33.symm l
  have hkl : k = l ↔ pk = pl := e33.symm.injective.eq_iff.symm
  simp only [Matrix.sum_apply, pureProj, weylBell, Matrix.one_apply, hkl, Fintype.sum_prod_type]
  have hstar_inv3 : star (((Real.sqrt 3 : ℝ)⁻¹ : ℂ)) = ((Real.sqrt 3 : ℝ)⁻¹ : ℂ) := by simp
  by_cases h1 : pk.2 - pk.1 = pl.2 - pl.1
  · have hsum_a :
        ∑ a : Fin 3, ∑ b : Fin 3,
          (if pk.2 = pk.1 + a then ((Real.sqrt 3 : ℝ)⁻¹ : ℂ) * zeta3 ^ (b.val * pk.1.val) else 0) *
          star (if pl.2 = pl.1 + a then ((Real.sqrt 3 : ℝ)⁻¹ : ℂ) * zeta3 ^ (b.val * pl.1.val) else 0) =
        ∑ b : Fin 3,
          (((3 : ℂ)⁻¹) * (zeta3 ^ (b.val * pk.1.val) * (star zeta3) ^ (b.val * pl.1.val))) := by
      rw [Finset.sum_eq_single (pk.2 - pk.1)]
      · refine Finset.sum_congr rfl fun b _ => ?_
        have hpk : pk.2 = pk.1 + (pk.2 - pk.1) := (add_sub_cancel pk.1 pk.2).symm
        have hpl : pl.2 = pl.1 + (pk.2 - pk.1) := by rw [h1]; exact (add_sub_cancel pl.1 pl.2).symm
        rw [ite_eq_left hpk, ite_eq_left hpl]
        simp only [star_mul, star_pow, hstar_inv3]
        calc ((Real.sqrt 3 : ℝ)⁻¹ : ℂ) * zeta3 ^ (b.val * pk.1.val) *
              ((star zeta3) ^ (b.val * pl.1.val) * ((Real.sqrt 3 : ℝ)⁻¹ : ℂ))
            = (((Real.sqrt 3 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 3 : ℝ)⁻¹ : ℂ)) *
              (zeta3 ^ (b.val * pk.1.val) * (star zeta3) ^ (b.val * pl.1.val)) := by ring
          _ = (3 : ℂ)⁻¹ * (zeta3 ^ (b.val * pk.1.val) * (star zeta3) ^ (b.val * pl.1.val)) := by
              rw [inv_sqrt3_mul_self]
      · intro a _ ha
        refine Finset.sum_eq_zero fun b _ => ?_
        have hne : pk.2 ≠ pk.1 + a := by
          intro heq
          apply ha
          rw [heq, add_sub_cancel_left]
        rw [ite_eq_right hne, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum_a]
    by_cases hfst : pk.1 = pl.1
    · have hpeq : pk = pl := by
        ext
        · exact congrArg Fin.val hfst
        · have : pk.2 = pl.2 := by
            have h2 := h1; rw [hfst] at h2
            exact sub_left_inj.1 h2
          exact congrArg Fin.val this
      simp only [hpeq, ↓reduceIte]
      have hterm : ∀ b : Fin 3,
          zeta3 ^ (b.val * pl.1.val) * (star zeta3) ^ (b.val * pl.1.val) = 1 := fun b => by
        rw [← mul_pow, mul_comm, star_zeta3_mul_self, one_pow]
      simp_rw [hterm]
      simp
    · have hpne : pk ≠ pl := fun h => hfst (congrArg Prod.fst h)
      simp only [hpne, ↓reduceIte]
      rw [← Finset.mul_sum]
      have hsum_zero :
          ∑ b : Fin 3, zeta3 ^ (b.val * pk.1.val) * (star zeta3) ^ (b.val * pl.1.val) = 0 := by
        have hsz : star zeta3 = zeta3 ^ 2 := by
          have := star_zeta3_mul_self
          calc star zeta3 = star zeta3 * zeta3 ^ 3 := by rw [zeta3_cube, mul_one]
            _ = (star zeta3 * zeta3) * zeta3 ^ 2 := by ring
            _ = zeta3 ^ 2 := by rw [this, one_mul]
        have hpow : ∀ b : Fin 3,
            zeta3 ^ (b.val * pk.1.val) * (star zeta3) ^ (b.val * pl.1.val) =
              (zeta3 ^ (pk.1.val + 2 * pl.1.val)) ^ b.val := fun b => by
          rw [hsz, ← pow_mul, ← pow_add, ← pow_mul]
          congr 1
          ring
        simp_rw [hpow, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one]
        set w : ℂ := zeta3 ^ (pk.1.val + 2 * pl.1.val)
        have hw_mod : w = zeta3 ∨ w = zeta3 ^ 2 := by
          have hz_mod : ∀ n : ℕ, zeta3 ^ n = zeta3 ^ (n % 3) := fun n => by
            conv_lhs => rw [← Nat.div_add_mod n 3]
            rw [pow_add, pow_mul, zeta3_cube, one_pow, one_mul]
          change zeta3 ^ (pk.1.val + 2 * pl.1.val) = zeta3 ∨
            zeta3 ^ (pk.1.val + 2 * pl.1.val) = zeta3 ^ 2
          rw [hz_mod]
          have hne_val : pk.1.val ≠ pl.1.val := fun h => hfst (Fin.ext h)
          have h1lt : pk.1.val < 3 := pk.1.isLt
          have h2lt : pl.1.val < 3 := pl.1.isLt
          have hmod : (pk.1.val + 2 * pl.1.val) % 3 = 1 ∨ (pk.1.val + 2 * pl.1.val) % 3 = 2 := by
            omega
          rcases hmod with hm | hm <;> rw [hm]
          · exact Or.inl (pow_one _)
          · exact Or.inr rfl
        rcases hw_mod with hw | hw
        · rw [hw]; exact zeta3_sum_zero
        · rw [hw]
          calc 1 + zeta3 ^ 2 + (zeta3 ^ 2) ^ 2
              = 1 + zeta3 ^ 2 + zeta3 * zeta3 ^ 3 := by ring
            _ = 1 + zeta3 + zeta3 ^ 2 := by rw [zeta3_cube]; ring
            _ = 0 := zeta3_sum_zero
      rw [hsum_zero, mul_zero]
  · have hpne : pk ≠ pl := fun h => h1 (by rw [h])
    simp only [hpne, ↓reduceIte]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases hpa : pk.2 = pk.1 + a
    · have hpb : pl.2 ≠ pl.1 + a := by
        intro heq
        apply h1
        rw [hpa, heq, add_sub_cancel_left, add_sub_cancel_left]
      rw [ite_eq_right hpb, star_zero, mul_zero]
    · rw [ite_eq_right hpa, zero_mul]

/-- Closed-form action of `W_3 ⊗ W_3` via `cpApply (cpTensorFin wernerHolevoV wernerHolevoV)`. -/
private lemma cpApply_wernerHolevo_tensor (X : Matrix (Fin 9) (Fin 9) ℂ) (k l : Fin 9) :
    let pk := e33.symm k
    let pl := e33.symm l
    cpApply (cpTensorFin wernerHolevoV wernerHolevoV) X k l =
      ((4 : ℂ)⁻¹) * (
        (if pk.1 = pl.1 ∧ pk.2 = pl.2 then X.trace else 0)
        - (if pk.1 = pl.1 then ∑ a : Fin 3, X (e33 (a, pl.2)) (e33 (a, pk.2)) else 0)
        - (if pk.2 = pl.2 then ∑ b : Fin 3, X (e33 (pl.1, b)) (e33 (pk.1, b)) else 0)
        + X l k) := by
  intro pk pl
  have hstep :
      cpApply (cpTensorFin wernerHolevoV wernerHolevoV) X k l =
        ∑ a1 : Fin 3, ∑ a2 : Fin 3, ∑ b1 : Fin 3, ∑ b2 : Fin 3,
          ((∑ e1 : Fin 3, wernerHolevoV (pk.1, e1) a1 * star (wernerHolevoV (pl.1, e1) b1)) *
           (∑ e2 : Fin 3, wernerHolevoV (pk.2, e2) a2 * star (wernerHolevoV (pl.2, e2) b2))) *
          X (e33 (a1, a2)) (e33 (b1, b2)) := by
    simp only [cpApply, ptraceR, cpTensorFin, Matrix.mul_apply, Matrix.conjTranspose_apply]
    change ∑ x : Fin 9, ∑ y : Fin 9,
      (∑ z : Fin 9,
        wernerHolevoV (pk.1, (e33.symm x).1) (e33.symm z).1 *
          wernerHolevoV (pk.2, (e33.symm x).2) (e33.symm z).2 * X z y) *
      star (wernerHolevoV (pl.1, (e33.symm x).1) (e33.symm y).1 *
            wernerHolevoV (pl.2, (e33.symm x).2) (e33.symm y).2) = _
    rw [← Equiv.sum_comp e33]
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
    have hre1 :
        ∀ e1 e2 : Fin 3,
          (∑ y : Fin 9,
            (∑ z : Fin 9,
              wernerHolevoV (pk.1, e1) (e33.symm z).1 *
                wernerHolevoV (pk.2, e2) (e33.symm z).2 * X z y) *
            star (wernerHolevoV (pl.1, e1) (e33.symm y).1 *
                  wernerHolevoV (pl.2, e2) (e33.symm y).2)) =
          ∑ a1 : Fin 3, ∑ a2 : Fin 3, ∑ b1 : Fin 3, ∑ b2 : Fin 3,
            (wernerHolevoV (pk.1, e1) a1 * star (wernerHolevoV (pl.1, e1) b1)) *
            (wernerHolevoV (pk.2, e2) a2 * star (wernerHolevoV (pl.2, e2) b2)) *
            X (e33 (a1, a2)) (e33 (b1, b2)) := by
      intro e1 e2
      rw [← Equiv.sum_comp e33]
      simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
      have hinner : ∀ b1 b2 : Fin 3,
          (∑ z : Fin 9,
            wernerHolevoV (pk.1, e1) (e33.symm z).1 *
              wernerHolevoV (pk.2, e2) (e33.symm z).2 *
              X z (e33 (b1, b2))) *
          star (wernerHolevoV (pl.1, e1) b1 * wernerHolevoV (pl.2, e2) b2) =
          ∑ a1 : Fin 3, ∑ a2 : Fin 3,
            (wernerHolevoV (pk.1, e1) a1 * star (wernerHolevoV (pl.1, e1) b1)) *
            (wernerHolevoV (pk.2, e2) a2 * star (wernerHolevoV (pl.2, e2) b2)) *
            X (e33 (a1, a2)) (e33 (b1, b2)) := by
        intro b1 b2
        rw [← Equiv.sum_comp e33]
        simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, Finset.sum_mul, star_mul]
        refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ => by ring
      simp_rw [hinner]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext b2; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a1 _ => ?_
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext b2; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    simp_rw [hre1]
    have hswap : ∀ (f : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℂ),
        ∑ e1, ∑ e2, ∑ a1, ∑ a2, ∑ b1, ∑ b2, f e1 e2 a1 a2 b1 b2 =
        ∑ a1, ∑ a2, ∑ b1, ∑ b2, ∑ e1, ∑ e2, f e1 e2 a1 a2 b1 b2 := by
      intro f
      have h1 : ∀ g : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℂ,
          ∑ e, ∑ a1, ∑ a2, ∑ b1, ∑ b2, g e a1 a2 b1 b2 =
          ∑ a1, ∑ a2, ∑ b1, ∑ b2, ∑ e, g e a1 a2 b1 b2 := fun g => by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a1 _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a2 _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b1 _ => ?_
        exact Finset.sum_comm
      conv_lhs => arg 2; ext e1; rw [h1]
      rw [h1]
    rw [hswap]
    refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ =>
      Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ => ?_
    conv_lhs => arg 2; ext e1; rw [← Finset.sum_mul]
    rw [← Finset.sum_mul]
    congr 1
    simp only [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  have hsingle : ∀ (p q a b : Fin 3),
      ∑ e : Fin 3, wernerHolevoV (p, e) a * star (wernerHolevoV (q, e) b) =
        ((2 : ℂ)⁻¹) * ((if p = q ∧ a = b then 1 else 0) - (if p = b ∧ q = a then 1 else 0)) := by
    intro p q a b
    have hE := congrFun (congrFun (cpApply_wernerHolevoV (Matrix.single a b 1)) p) q
    simp only [cpApply, ptraceR, Matrix.mul_apply, Matrix.conjTranspose_apply,
      wernerHolevoChannel, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.transpose_apply, Matrix.trace, Matrix.diag, smul_eq_mul] at hE
    have hL :
        ∑ e : Fin 3, ∑ x : Fin 3,
          (∑ y : Fin 3, wernerHolevoV (p, e) y * Matrix.single a b (1 : ℂ) y x) *
            star (wernerHolevoV (q, e) x) =
          ∑ e : Fin 3, wernerHolevoV (p, e) a * star (wernerHolevoV (q, e) b) := by
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single a]
        · simp [Matrix.single]
        · intro y _ hy; simp [Matrix.single, Ne.symm hy]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x _ hx
        have : ∑ y : Fin 3, wernerHolevoV (p, e) y * Matrix.single a b (1 : ℂ) y x = 0 :=
          Finset.sum_eq_zero fun y _ => by simp [Matrix.single, Ne.symm hx]
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hR :
        (∑ i : Fin 3, Matrix.single a b (1 : ℂ) i i) * (if p = q then 1 else 0) -
          Matrix.single a b (1 : ℂ) q p =
          (if p = q ∧ a = b then (1 : ℂ) else 0) - (if p = b ∧ q = a then 1 else 0) := by
      have htr : ∑ i : Fin 3, Matrix.single a b (1 : ℂ) i i = if a = b then 1 else 0 := by
        rw [Finset.sum_eq_single a]
        · by_cases hab : a = b
          · simp [Matrix.single, hab]
          · simp [Matrix.single, hab, Ne.symm hab]
        · intro i _ hi; simp [Matrix.single, Ne.symm hi]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [htr]
      by_cases hpq : p = q <;> by_cases hab : a = b <;> by_cases hpb : p = b <;>
        by_cases hqa : q = a <;> simp [Matrix.single, hpq, hab, hpb, hqa, eq_comm]
    rw [hL, hR] at hE
    exact hE
  rw [hstep]
  simp_rw [hsingle]
  have htrX : X.trace = ∑ a1 : Fin 3, ∑ a2 : Fin 3,
      X (e33 (a1, a2)) (e33 (a1, a2)) := by
    rw [Matrix.trace, ← Equiv.sum_comp e33]
    simp [Matrix.diag, Fintype.sum_prod_type]
  have hXlk : X l k = X (e33 pl) (e33 pk) := by
    simp [pk, pl]
  rw [htrX, hXlk]
  have hexpand : ∀ (a1 a2 b1 b2 : Fin 3),
      ((2 : ℂ)⁻¹ * ((if pk.1 = pl.1 ∧ a1 = b1 then 1 else 0) - (if pk.1 = b1 ∧ pl.1 = a1 then 1 else 0)) *
       ((2 : ℂ)⁻¹ * ((if pk.2 = pl.2 ∧ a2 = b2 then 1 else 0) - (if pk.2 = b2 ∧ pl.2 = a2 then 1 else 0)))) *
        X (e33 (a1, a2)) (e33 (b1, b2)) =
      (4 : ℂ)⁻¹ * (
        (if pk.1 = pl.1 ∧ a1 = b1 ∧ pk.2 = pl.2 ∧ a2 = b2 then X (e33 (a1, a2)) (e33 (b1, b2)) else 0)
        - (if pk.1 = pl.1 ∧ a1 = b1 ∧ pk.2 = b2 ∧ pl.2 = a2 then X (e33 (a1, a2)) (e33 (b1, b2)) else 0)
        - (if pk.1 = b1 ∧ pl.1 = a1 ∧ pk.2 = pl.2 ∧ a2 = b2 then X (e33 (a1, a2)) (e33 (b1, b2)) else 0)
        + (if pk.1 = b1 ∧ pl.1 = a1 ∧ pk.2 = b2 ∧ pl.2 = a2 then X (e33 (a1, a2)) (e33 (b1, b2)) else 0)) := by
    intro a1 a2 b1 b2
    have hA : (pk.1 = pl.1 ∧ a1 = b1 ∧ pk.2 = pl.2 ∧ a2 = b2) ↔
        (pk.1 = pl.1 ∧ a1 = b1) ∧ (pk.2 = pl.2 ∧ a2 = b2) := by tauto
    have hB : (pk.1 = pl.1 ∧ a1 = b1 ∧ pk.2 = b2 ∧ pl.2 = a2) ↔
        (pk.1 = pl.1 ∧ a1 = b1) ∧ (pk.2 = b2 ∧ pl.2 = a2) := by tauto
    have hC : (pk.1 = b1 ∧ pl.1 = a1 ∧ pk.2 = pl.2 ∧ a2 = b2) ↔
        (pk.1 = b1 ∧ pl.1 = a1) ∧ (pk.2 = pl.2 ∧ a2 = b2) := by tauto
    have hD : (pk.1 = b1 ∧ pl.1 = a1 ∧ pk.2 = b2 ∧ pl.2 = a2) ↔
        (pk.1 = b1 ∧ pl.1 = a1) ∧ (pk.2 = b2 ∧ pl.2 = a2) := by tauto
    simp only [hA, hB, hC, hD]
    have hgen : ∀ (P1 P2 P3 P4 : Prop) [Decidable P1] [Decidable P2] [Decidable P3] [Decidable P4]
        (x : ℂ),
        ((2 : ℂ)⁻¹ * ((if P1 then 1 else 0) - (if P2 then 1 else 0)) *
          ((2 : ℂ)⁻¹ * ((if P3 then 1 else 0) - (if P4 then 1 else 0)))) * x =
        (4 : ℂ)⁻¹ *
          ((if P1 ∧ P3 then x else 0) - (if P1 ∧ P4 then x else 0) -
           (if P2 ∧ P3 then x else 0) + (if P2 ∧ P4 then x else 0)) := by
      intro P1 P2 P3 P4 _ _ _ _ x
      by_cases h1 : P1 <;> by_cases h2 : P2 <;> by_cases h3 : P3 <;> by_cases h4 : P4 <;>
        simp only [h1, h2, h3, h4, and_self, and_true, and_false, ↓reduceIte] <;>
        ring
    exact hgen _ _ _ _ _
  simp_rw [hexpand]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  congr 1
  have hT1 :
      ∑ a1 : Fin 3, ∑ a2 : Fin 3, ∑ b1 : Fin 3, ∑ b2 : Fin 3,
        (if pk.1 = pl.1 ∧ a1 = b1 ∧ pk.2 = pl.2 ∧ a2 = b2 then X (e33 (a1, a2)) (e33 (b1, b2)) else 0) =
      if pk.1 = pl.1 ∧ pk.2 = pl.2 then ∑ a1 : Fin 3, ∑ a2 : Fin 3, X (e33 (a1, a2)) (e33 (a1, a2)) else 0 := by
    by_cases h1 : pk.1 = pl.1 ∧ pk.2 = pl.2
    · simp only [h1.1, h1.2, true_and, ↓reduceIte]
      refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ => ?_
      rw [Finset.sum_eq_single a1]
      · rw [Finset.sum_eq_single a2]
        · simp
        · intro b2 _ hb2; simp [Ne.symm hb2]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b1 _ hb1
        exact Finset.sum_eq_zero fun b2 _ => by simp [Ne.symm hb1]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [h1, ↓reduceIte]
      refine Finset.sum_eq_zero fun a1 _ => Finset.sum_eq_zero fun a2 _ =>
        Finset.sum_eq_zero fun b1 _ => Finset.sum_eq_zero fun b2 _ => ?_
      simp [show ¬(pk.1 = pl.1 ∧ a1 = b1 ∧ pk.2 = pl.2 ∧ a2 = b2) by tauto]
  have hT2 :
      ∑ a1 : Fin 3, ∑ a2 : Fin 3, ∑ b1 : Fin 3, ∑ b2 : Fin 3,
        (if pk.1 = pl.1 ∧ a1 = b1 ∧ pk.2 = b2 ∧ pl.2 = a2 then X (e33 (a1, a2)) (e33 (b1, b2)) else 0) =
      if pk.1 = pl.1 then ∑ a : Fin 3, X (e33 (a, pl.2)) (e33 (a, pk.2)) else 0 := by
    by_cases h1 : pk.1 = pl.1
    · simp only [h1, true_and, ↓reduceIte]
      refine Finset.sum_congr rfl fun a1 _ => ?_
      rw [Finset.sum_eq_single pl.2]
      · rw [Finset.sum_eq_single a1]
        · rw [Finset.sum_eq_single pk.2]
          · simp
          · intro b2 _ hb2; simp [Ne.symm hb2]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro b1 _ hb1
          exact Finset.sum_eq_zero fun b2 _ => by simp [Ne.symm hb1]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a2 _ ha2
        exact Finset.sum_eq_zero fun b1 _ => Finset.sum_eq_zero fun b2 _ => by simp [Ne.symm ha2]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [h1, false_and, ↓reduceIte, Finset.sum_const_zero]
  have hT3 :
      ∑ a1 : Fin 3, ∑ a2 : Fin 3, ∑ b1 : Fin 3, ∑ b2 : Fin 3,
        (if pk.1 = b1 ∧ pl.1 = a1 ∧ pk.2 = pl.2 ∧ a2 = b2 then X (e33 (a1, a2)) (e33 (b1, b2)) else 0) =
      if pk.2 = pl.2 then ∑ b : Fin 3, X (e33 (pl.1, b)) (e33 (pk.1, b)) else 0 := by
    by_cases h2 : pk.2 = pl.2
    · simp only [h2, true_and, ↓reduceIte]
      rw [Finset.sum_eq_single pl.1]
      · refine Finset.sum_congr rfl fun a2 _ => ?_
        rw [Finset.sum_eq_single pk.1]
        · rw [Finset.sum_eq_single a2]
          · simp
          · intro b2 _ hb2; simp [Ne.symm hb2]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro b1 _ hb1
          exact Finset.sum_eq_zero fun b2 _ => by simp [Ne.symm hb1]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a1 _ ha1
        exact Finset.sum_eq_zero fun a2 _ => Finset.sum_eq_zero fun b1 _ =>
          Finset.sum_eq_zero fun b2 _ => by simp [Ne.symm ha1]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [h2, ↓reduceIte]
      refine Finset.sum_eq_zero fun a1 _ => Finset.sum_eq_zero fun a2 _ =>
        Finset.sum_eq_zero fun b1 _ => Finset.sum_eq_zero fun b2 _ => by simp
  have hT4 :
      ∑ a1 : Fin 3, ∑ a2 : Fin 3, ∑ b1 : Fin 3, ∑ b2 : Fin 3,
        (if pk.1 = b1 ∧ pl.1 = a1 ∧ pk.2 = b2 ∧ pl.2 = a2 then X (e33 (a1, a2)) (e33 (b1, b2)) else 0) =
      X (e33 pl) (e33 pk) := by
    rw [Finset.sum_eq_single pl.1]
    · rw [Finset.sum_eq_single pl.2]
      · rw [Finset.sum_eq_single pk.1]
        · rw [Finset.sum_eq_single pk.2]
          · simp
          · intro b2 _ hb2; simp [Ne.symm hb2]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro b1 _ hb1
          exact Finset.sum_eq_zero fun b2 _ => by simp [Ne.symm hb1]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a2 _ ha2
        exact Finset.sum_eq_zero fun b1 _ => Finset.sum_eq_zero fun b2 _ => by simp [Ne.symm ha2]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a1 _ ha1
      exact Finset.sum_eq_zero fun a2 _ => Finset.sum_eq_zero fun b1 _ =>
        Finset.sum_eq_zero fun b2 _ => by simp [Ne.symm ha1]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hT1, hT2, hT3, hT4]

private lemma cpApply_wernerHolevo_tensor_weylBell (a b : Fin 3) :
    cpApply (cpTensorFin wernerHolevoV wernerHolevoV) (pureProj (weylBell a b)) =
      ((12 : ℂ)⁻¹) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
        ((4 : ℂ)⁻¹) • pureProj (weylBellConj a b) := by
  ext k l
  rw [cpApply_wernerHolevo_tensor]
  set pk := e33.symm k
  set pl := e33.symm l
  have htr : (pureProj (weylBell a b)).trace = 1 :=
    pureProj_trace_of_unit _ (weylBell_isUnit a b)
  have hstar_inv3 : star (((Real.sqrt 3 : ℝ)⁻¹ : ℂ)) = ((Real.sqrt 3 : ℝ)⁻¹ : ℂ) := by simp
  have hmarg1 : ∀ (j1 j2 : Fin 3),
      ∑ i : Fin 3, pureProj (weylBell a b) (e33 (i, j2)) (e33 (i, j1)) =
        if j1 = j2 then (3 : ℂ)⁻¹ else 0 := by
    intro j1 j2
    simp only [pureProj, weylBell, Equiv.symm_apply_apply]
    by_cases hj : j1 = j2
    · subst hj
      rw [Finset.sum_eq_single (j1 - a)]
      · have heq : j1 = (j1 - a) + a := (sub_add_cancel j1 a).symm
        rw [ite_eq_left heq]
        simp only [star_mul, star_pow, hstar_inv3]
        have hz : zeta3 ^ (b.val * (j1 - a).val) * (star zeta3) ^ (b.val * (j1 - a).val) = 1 := by
          rw [← mul_pow, mul_comm, star_zeta3_mul_self, one_pow]
        calc ((Real.sqrt 3 : ℝ)⁻¹ : ℂ) * zeta3 ^ (b.val * (j1 - a).val) *
              ((star zeta3) ^ (b.val * (j1 - a).val) * ((Real.sqrt 3 : ℝ)⁻¹ : ℂ))
            = (((Real.sqrt 3 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 3 : ℝ)⁻¹ : ℂ)) *
              (zeta3 ^ (b.val * (j1 - a).val) * (star zeta3) ^ (b.val * (j1 - a).val)) := by ring
          _ = (3 : ℂ)⁻¹ := by rw [inv_sqrt3_mul_self, hz, mul_one]
      · intro i _ hi
        have hne : j1 ≠ i + a := fun h => hi (by rw [h, add_sub_cancel_right])
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hj, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases h1 : j2 = i + a
      · have h2 : j1 ≠ i + a := fun h => hj (h.trans h1.symm)
        simp [h2]
      · simp [h1]
  have hmarg2 : ∀ (i1 i2 : Fin 3),
      ∑ j : Fin 3, pureProj (weylBell a b) (e33 (i2, j)) (e33 (i1, j)) =
        if i1 = i2 then (3 : ℂ)⁻¹ else 0 := by
    intro i1 i2
    simp only [pureProj, weylBell, Equiv.symm_apply_apply]
    by_cases hi : i1 = i2
    · subst hi
      rw [Finset.sum_eq_single (i1 + a)]
      · simp only [↓reduceIte, star_mul, star_pow, hstar_inv3]
        have hz : zeta3 ^ (b.val * i1.val) * (star zeta3) ^ (b.val * i1.val) = 1 := by
          rw [← mul_pow, mul_comm, star_zeta3_mul_self, one_pow]
        calc ((Real.sqrt 3 : ℝ)⁻¹ : ℂ) * zeta3 ^ (b.val * i1.val) *
              ((star zeta3) ^ (b.val * i1.val) * ((Real.sqrt 3 : ℝ)⁻¹ : ℂ))
            = (((Real.sqrt 3 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 3 : ℝ)⁻¹ : ℂ)) *
              (zeta3 ^ (b.val * i1.val) * (star zeta3) ^ (b.val * i1.val)) := by ring
          _ = (3 : ℂ)⁻¹ := by rw [inv_sqrt3_mul_self, hz, mul_one]
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hi, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases h1 : j = i2 + a
      · have h2 : j ≠ i1 + a := fun h => hi (add_right_cancel (h.symm.trans h1))
        simp [h2]
      · simp [h1]
  have htrans : pureProj (weylBell a b) l k = pureProj (weylBellConj a b) k l := by
    simp only [pureProj, weylBell, weylBellConj]
    by_cases hk : pk.2 = pk.1 + a <;> by_cases hl : pl.2 = pl.1 + a
    · simp only [pk, pl] at hk hl
      simp only [hk, hl, ↓reduceIte, star_mul, star_pow, star_star, hstar_inv3]
      ring
    · simp only [pk, pl] at hk hl; simp [hk, hl]
    · simp only [pk, pl] at hk hl; simp [hk, hl]
    · simp only [pk, pl] at hk hl; simp [hk, hl]
  rw [htr, hmarg1, hmarg2, htrans]
  have hkl : k = l ↔ pk.1 = pl.1 ∧ pk.2 = pl.2 := by
    rw [← e33.symm.injective.eq_iff, Prod.ext_iff]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hkl]
  by_cases h1 : pk.1 = pl.1 <;> by_cases h2 : pk.2 = pl.2
  · simp [h1, h2]; ring
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

private lemma twoCopy_branch_lower_bound (a b : Fin 3) :
    let M := cpApply (cpTensorFin wernerHolevoV wernerHolevoV) (pureProj (weylBell a b))
    (1 / 3 : ℝ) ≤ schattenInftyNorm M ∧
    (∀ r : ℝ, 1 ≤ r → (1 / 3 : ℝ) ≤ schattenNorm r M) := by
  intro M
  have hM_psd : M.PosSemidef := by
    rw [show M = ((12 : ℂ)⁻¹) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
        ((4 : ℂ)⁻¹) • pureProj (weylBellConj a b) from
      cpApply_wernerHolevo_tensor_weylBell a b]
    have h1 : (((12 : ℂ)⁻¹) • (1 : Matrix (Fin 9) (Fin 9) ℂ)).PosSemidef := by
      have : ((12 : ℂ)⁻¹) • (1 : Matrix (Fin 9) (Fin 9) ℂ) =
          ((12 : ℝ)⁻¹ : ℝ) • (1 : Matrix (Fin 9) (Fin 9) ℂ) := by
        ext i j; simp [Complex.real_smul]
      rw [this]
      exact Matrix.PosSemidef.one.smul (by norm_num)
    have h2 : (((4 : ℂ)⁻¹) • pureProj (weylBellConj a b)).PosSemidef := by
      have hp : (pureProj (weylBellConj a b)).PosSemidef := by
        set colV : Matrix (Fin 9) (Fin 1) ℂ := fun i _ => weylBellConj a b i
        have : pureProj (weylBellConj a b) = colV * colVᴴ := by
          ext i j
          rw [Matrix.mul_apply]
          simp only [Matrix.conjTranspose_apply, Finset.univ_unique, Fin.default_eq_zero,
            Finset.sum_singleton]
          rfl
        rw [this]
        exact posSemidef_mul_conjTranspose_self_mat colV
      have : ((4 : ℂ)⁻¹) • pureProj (weylBellConj a b) =
          ((4 : ℝ)⁻¹ : ℝ) • pureProj (weylBellConj a b) := by
        ext i j; simp [Complex.real_smul]
      rw [this]
      exact hp.smul (by norm_num)
    exact h1.add h2
  have hv := weylBellConj_isUnit a b
  have hray : (star (weylBellConj a b) ⬝ᵥ (M *ᵥ weylBellConj a b)).re = 1 / 3 := by
    have hMv : M *ᵥ weylBellConj a b = ((3 : ℂ)⁻¹) • weylBellConj a b := by
      rw [show M = ((12 : ℂ)⁻¹) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
          ((4 : ℂ)⁻¹) • pureProj (weylBellConj a b) from
        cpApply_wernerHolevo_tensor_weylBell a b]
      ext k
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      have hPv : (pureProj (weylBellConj a b) *ᵥ weylBellConj a b) k = weylBellConj a b k := by
        simp only [Matrix.mulVec, dotProduct, pureProj]
        have hsum : ∑ l : Fin 9, star (weylBellConj a b l) * weylBellConj a b l = 1 := by
          have h1 : ∀ l : Fin 9, star (weylBellConj a b l) * weylBellConj a b l =
              ((‖weylBellConj a b l‖ ^ 2 : ℝ) : ℂ) := fun l => by
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          simp_rw [h1]
          rw [← Complex.ofReal_sum, hv, Complex.ofReal_one]
        calc ∑ l : Fin 9, weylBellConj a b k * star (weylBellConj a b l) * weylBellConj a b l
            = weylBellConj a b k * ∑ l : Fin 9, star (weylBellConj a b l) * weylBellConj a b l := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
          _ = weylBellConj a b k := by rw [hsum, mul_one]
      rw [hPv]
      ring
    rw [hMv]
    simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, Complex.re_sum]
    have hterm : ∀ k : Fin 9,
        (star (weylBellConj a b k) * ((3 : ℂ)⁻¹ * weylBellConj a b k)).re =
          (1 / 3 : ℝ) * ‖weylBellConj a b k‖ ^ 2 := fun k => by
      have hc : star (weylBellConj a b k) * weylBellConj a b k =
          ((‖weylBellConj a b k‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc (star (weylBellConj a b k) * ((3 : ℂ)⁻¹ * weylBellConj a b k)).re
          = (((3 : ℂ)⁻¹) * (star (weylBellConj a b k) * weylBellConj a b k)).re := by ring_nf
        _ = (((1 / 3 : ℝ) * ‖weylBellConj a b k‖ ^ 2 : ℝ) : ℂ).re := by
            rw [hc]; push_cast; ring_nf
        _ = (1 / 3 : ℝ) * ‖weylBellConj a b k‖ ^ 2 := Complex.ofReal_re _
    simp_rw [hterm]
    rw [← Finset.mul_sum, hv, mul_one]
  have hinf : (1 / 3 : ℝ) ≤ schattenInftyNorm M := by
    rw [← hray]
    exact rayleigh_le_schattenInftyNorm M hM_psd (weylBellConj a b) hv
  exact ⟨hinf, fun r hr => le_trans hinf (schattenInftyNorm_le_schattenNorm M hM_psd r hr)⟩

private lemma cpTensorFin_wernerHolevo_isCPTP :
    IsCPTP (cpTensorFin wernerHolevoV wernerHolevoV) := by
  ext k l
  set pk := e33.symm k
  set pl := e33.symm l
  have hkl : k = l ↔ pk.1 = pl.1 ∧ pk.2 = pl.2 := by
    rw [← e33.symm.injective.eq_iff, Prod.ext_iff]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hkl,
    Fintype.sum_prod_type, cpTensorFin]
  have hfac :
      ∑ b : Fin 9, ∑ e : Fin 9,
        star (wernerHolevoV ((e33.symm b).1, (e33.symm e).1) pk.1 *
              wernerHolevoV ((e33.symm b).2, (e33.symm e).2) pk.2) *
        (wernerHolevoV ((e33.symm b).1, (e33.symm e).1) pl.1 *
         wernerHolevoV ((e33.symm b).2, (e33.symm e).2) pl.2) =
      (∑ b1 : Fin 3, ∑ e1 : Fin 3, star (wernerHolevoV (b1, e1) pk.1) * wernerHolevoV (b1, e1) pl.1) *
      (∑ b2 : Fin 3, ∑ e2 : Fin 3, star (wernerHolevoV (b2, e2) pk.2) * wernerHolevoV (b2, e2) pl.2) := by
    rw [← Equiv.sum_comp e33]
    simp_rw [← Equiv.sum_comp e33]
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, star_mul]
    conv_rhs =>
      rw [Finset.sum_mul]
      arg 2; ext b1
      rw [Finset.sum_mul]
      arg 2; ext e1
      rw [Finset.mul_sum]
      arg 2; ext b2
      rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b1 _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b2 _ => ?_
    refine Finset.sum_congr rfl fun e1 _ => ?_
    refine Finset.sum_congr rfl fun e2 _ => by ring
  change (∑ b : Fin 9, ∑ e : Fin 9,
      star (wernerHolevoV ((e33.symm b).1, (e33.symm e).1) pk.1 *
            wernerHolevoV ((e33.symm b).2, (e33.symm e).2) pk.2) *
      (wernerHolevoV ((e33.symm b).1, (e33.symm e).1) pl.1 *
       wernerHolevoV ((e33.symm b).2, (e33.symm e).2) pl.2)) = _
  rw [hfac]
  have h1 := congrFun (congrFun wernerHolevoV_isCPTP pk.1) pl.1
  have h2 := congrFun (congrFun wernerHolevoV_isCPTP pk.2) pl.2
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
    Fintype.sum_prod_type] at h1 h2
  rw [h1, h2]
  by_cases h1eq : pk.1 = pl.1 <;> by_cases h2eq : pk.2 = pl.2 <;> simp [h1eq, h2eq]

private lemma antisymmetric_twoCopy_weylDecomp :
    let V2 := cpTensorFin wernerHolevoV wernerHolevoV
    let ψ2 : Fin 9 → Fin 9 × Fin 9 → ℂ := fun idx =>
      let ab := e33.symm idx
      V2 *ᵥ weylBell ab.1 ab.2
    IsPureDecomp (bipartiteTensorFin antisymmetricState antisymmetricState)
      9 (fun _ => 1 / 9) ψ2 := by
  intro V2 ψ2
  refine ⟨fun _ => by norm_num, by simp, ?_, ?_⟩
  · intro idx
    set ab := e33.symm idx
    have hdot : (star (ψ2 idx) ⬝ᵥ ψ2 idx).re =
        (star (weylBell ab.1 ab.2) ⬝ᵥ weylBell ab.1 ab.2).re := by
      have h1 : star (ψ2 idx) ⬝ᵥ ψ2 idx =
          star (weylBell ab.1 ab.2) ⬝ᵥ ((V2ᴴ * V2) *ᵥ weylBell ab.1 ab.2) := by
        simp only [ψ2, ab, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
      rw [h1, cpTensorFin_wernerHolevo_isCPTP, Matrix.one_mulVec]
    unfold isUnitVec
    rw [← re_star_dot_self (ψ2 idx), hdot, re_star_dot_self (weylBell ab.1 ab.2)]
    exact weylBell_isUnit ab.1 ab.2
  · have hsum_proj :
        ∑ idx : Fin 9, pureProj (ψ2 idx) = V2 * V2ᴴ := by
      have h1 : ∀ idx : Fin 9,
          pureProj (ψ2 idx) =
            V2 * pureProj (weylBell (e33.symm idx).1 (e33.symm idx).2) * V2ᴴ := fun idx =>
        (matrix_mul_pureProj_mul_conjTranspose V2 _).symm
      simp_rw [h1]
      rw [← Matrix.sum_mul, ← Matrix.mul_sum]
      have hcomp :
          ∑ idx : Fin 9,
            pureProj (weylBell (e33.symm idx).1 (e33.symm idx).2) = 1 := by
        rw [← Equiv.sum_comp e33]
        simpa [Equiv.symm_apply_apply] using weylBell_completeness
      rw [hcomp, Matrix.mul_one]
    have hlhs :
        ∑ idx : Fin 9, (((1 / 9 : ℝ) : ℂ) • pureProj (ψ2 idx)) = ((9 : ℂ)⁻¹) • (V2 * V2ᴴ) := by
      rw [← Finset.smul_sum, hsum_proj]
      congr 1
      push_cast
      ring
    rw [hlhs]
    ext p q
    simp only [bipartiteTensorFin, antisymmetricState, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, smul_eq_mul, cpTensorFin, V2]
    change (9 : ℂ)⁻¹ *
        (∑ x : Fin 9,
          wernerHolevoV ((e33.symm p.1).1, (e33.symm p.2).1) (e33.symm x).1 *
            wernerHolevoV ((e33.symm p.1).2, (e33.symm p.2).2) (e33.symm x).2 *
          star (wernerHolevoV ((e33.symm q.1).1, (e33.symm q.2).1) (e33.symm x).1 *
                wernerHolevoV ((e33.symm q.1).2, (e33.symm q.2).2) (e33.symm x).2)) =
      ((3 : ℂ)⁻¹ * ∑ i : Fin 3,
          wernerHolevoV ((e33.symm p.1).1, (e33.symm p.2).1) i *
            star (wernerHolevoV ((e33.symm q.1).1, (e33.symm q.2).1) i)) *
      ((3 : ℂ)⁻¹ * ∑ j : Fin 3,
          wernerHolevoV ((e33.symm p.1).2, (e33.symm p.2).2) j *
            star (wernerHolevoV ((e33.symm q.1).2, (e33.symm q.2).2) j))
    rw [← Equiv.sum_comp e33]
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, star_mul, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

private lemma ptraceR_pureProj_psd_trace_one {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (ψ : α × β → ℂ) (hψ : isUnitVec ψ) :
    (ptraceR (pureProj ψ)).PosSemidef ∧ (ptraceR (pureProj ψ)).trace.re = 1 := by
  set M : Matrix α β ℂ := fun a b => ψ (a, b)
  have hptr : ptraceR (pureProj ψ) = M * Mᴴ := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply]
    rfl
  refine ⟨hptr ▸ posSemidef_mul_conjTranspose_self_mat M, ?_⟩
  simp only [Matrix.trace, Matrix.diag, ptraceR, pureProj, Complex.re_sum]
  have h1 : ∀ a : α, ∀ b : β, (ψ (a, b) * star (ψ (a, b))).re = ‖ψ (a, b)‖ ^ 2 := fun a b => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  simp_rw [h1]
  rw [← Fintype.sum_prod_type (fun p : α × β => ‖ψ p‖ ^ 2)]
  exact hψ

private lemma cpApply_pureProj_psd_trace_one {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (V : Matrix (β × γ) α ℂ) (hV : IsCPTP V) (ψ : α → ℂ) (hψ : isUnitVec ψ) :
    (cpApply V (pureProj ψ)).PosSemidef ∧ (cpApply V (pureProj ψ)).trace.re = 1 := by
  have hproj : V * pureProj ψ * Vᴴ = pureProj (V *ᵥ ψ) :=
    matrix_mul_pureProj_mul_conjTranspose V ψ
  have hunit : isUnitVec (V *ᵥ ψ) := by
    have hdot : (star (V *ᵥ ψ) ⬝ᵥ (V *ᵥ ψ)).re = (star ψ ⬝ᵥ ψ).re := by
      have h1 : star (V *ᵥ ψ) ⬝ᵥ (V *ᵥ ψ) = star ψ ⬝ᵥ ((Vᴴ * V) *ᵥ ψ) := by
        simp only [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
      rw [h1, hV, Matrix.one_mulVec]
    unfold isUnitVec
    rw [← re_star_dot_self (V *ᵥ ψ), hdot, re_star_dot_self ψ]
    exact hψ
  rw [cpApply, hproj]
  exact ptraceR_pureProj_psd_trace_one (V *ᵥ ψ) hunit

private lemma rpow_sharp_comparison (r : ℝ) (hr : 5 ≤ r) :
    ((2 : ℝ) ^ (1 / r - 1)) ^ 2 < (1 / 3 : ℝ) := by
  have hexp : 2 * (1 / r - 1) ≤ -(8 / 5 : ℝ) := by
    have hdiv : 1 / r ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) hr
    linarith
  have hsq : ((2 : ℝ) ^ (1 / r - 1)) ^ 2 = (2 : ℝ) ^ (2 * (1 / r - 1)) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / r - 1)) 2, ← Real.rpow_mul (by norm_num)]
    congr 1; push_cast; ring
  rw [hsq]
  have hle : (2 : ℝ) ^ (2 * (1 / r - 1)) ≤ (2 : ℝ) ^ (-(8 / 5 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  refine lt_of_le_of_lt hle ?_
  have hpow5 : ((2 : ℝ) ^ (-(8 / 5 : ℝ))) ^ (5 : ℕ) < (1 / 3 : ℝ) ^ (5 : ℕ) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(8 / 5 : ℝ))) 5, ← Real.rpow_mul (by norm_num)]
    have h1 : -(8 / 5 : ℝ) * (5 : ℕ) = -8 := by push_cast; ring
    rw [h1]
    norm_num
  exact (pow_lt_pow_iff_left₀ (Real.rpow_nonneg (by norm_num) _) (by norm_num) (by norm_num : 5 ≠ 0)).1 hpow5

/-- **4. Unconditional Theorem 1.8 (Sharpness of Dimension 2 via 3×3 Werner--Holevo Channel `W_3`
and Antisymmetric State `ρ_as`, Section 9).** -/
theorem thm8_werner_holevo_sharpness :
    IsCPTP wernerHolevoV ∧
    (∀ X : Matrix (Fin 3) (Fin 3) ℂ, cpApply wernerHolevoV X = wernerHolevoChannel X) ∧
    IsDensityMatrix antisymmetricState ∧
    (∀ r : ℝ, 1 ≤ r →
      nuR r wernerHolevoV = (2 : ℝ) ^ (1 / r - 1) ∧
      concaveRoofL r antisymmetricState = (2 : ℝ) ^ (1 / r - 1)) ∧
    nuInfty wernerHolevoV = 1 / 2 ∧
    concaveRoofLInfty antisymmetricState = 1 / 2 ∧
    (∀ r : ℝ, 5 ≤ r →
      (1 / 3 : ℝ) ≤ nuR r (cpTensorFin wernerHolevoV wernerHolevoV) ∧
      (nuR r wernerHolevoV) ^ 2 < nuR r (cpTensorFin wernerHolevoV wernerHolevoV) ∧
      (1 / 3 : ℝ) ≤ concaveRoofL r (bipartiteTensorFin antisymmetricState antisymmetricState) ∧
      (concaveRoofL r antisymmetricState) ^ 2 <
        concaveRoofL r (bipartiteTensorFin antisymmetricState antisymmetricState)) ∧
    ((1 / 3 : ℝ) ≤ nuInfty (cpTensorFin wernerHolevoV wernerHolevoV) ∧
      (nuInfty wernerHolevoV) ^ 2 < nuInfty (cpTensorFin wernerHolevoV wernerHolevoV) ∧
      (1 / 3 : ℝ) ≤ concaveRoofLInfty (bipartiteTensorFin antisymmetricState antisymmetricState) ∧
      (concaveRoofLInfty antisymmetricState) ^ 2 <
        concaveRoofLInfty (bipartiteTensorFin antisymmetricState antisymmetricState)) := by
  set V2 := cpTensorFin wernerHolevoV wernerHolevoV
  set ρ2 := bipartiteTensorFin antisymmetricState antisymmetricState
  have hV2_cptp : IsCPTP V2 := cpTensorFin_wernerHolevo_isCPTP
  have hnuR_le : ∀ r : ℝ, 1 ≤ r → (1 / 3 : ℝ) ≤ nuR r V2 := by
    intro r hr
    have hbdd : BddAbove { u : ℝ | ∃ ψ : Fin 9 → ℂ, isUnitVec ψ ∧
        u = schattenNorm r (cpApply V2 (pureProj ψ)) } := by
      refine ⟨1, ?_⟩
      rintro u ⟨ψ, hψ, rfl⟩
      have ⟨hpsd, htr⟩ := cpApply_pureProj_psd_trace_one V2 hV2_cptp ψ hψ
      exact (schatten_le_one_of_psd_trace_le_one _ hpsd htr.le).2 r hr
    have hmem : schattenNorm r (cpApply V2 (pureProj (weylBell 0 0))) ∈
        { u : ℝ | ∃ ψ : Fin 9 → ℂ, isUnitVec ψ ∧
          u = schattenNorm r (cpApply V2 (pureProj ψ)) } :=
      ⟨weylBell 0 0, weylBell_isUnit 0 0, rfl⟩
    exact le_trans ((twoCopy_branch_lower_bound 0 0).2 r hr) (le_csSup hbdd hmem)
  have hnuInf_le : (1 / 3 : ℝ) ≤ nuInfty V2 := by
    have hbdd : BddAbove { u : ℝ | ∃ ψ : Fin 9 → ℂ, isUnitVec ψ ∧
        u = schattenInftyNorm (cpApply V2 (pureProj ψ)) } := by
      refine ⟨1, ?_⟩
      rintro u ⟨ψ, hψ, rfl⟩
      have ⟨hpsd, htr⟩ := cpApply_pureProj_psd_trace_one V2 hV2_cptp ψ hψ
      exact (schatten_le_one_of_psd_trace_le_one _ hpsd htr.le).1
    have hmem : schattenInftyNorm (cpApply V2 (pureProj (weylBell 0 0))) ∈
        { u : ℝ | ∃ ψ : Fin 9 → ℂ, isUnitVec ψ ∧
          u = schattenInftyNorm (cpApply V2 (pureProj ψ)) } :=
      ⟨weylBell 0 0, weylBell_isUnit 0 0, rfl⟩
    exact le_trans (twoCopy_branch_lower_bound 0 0).1 (le_csSup hbdd hmem)
  have hptr_weyl : ∀ idx : Fin 9,
      ptraceR (pureProj (V2 *ᵥ weylBell (e33.symm idx).1 (e33.symm idx).2)) =
        cpApply V2 (pureProj (weylBell (e33.symm idx).1 (e33.symm idx).2)) := by
    intro idx
    rw [cpApply, matrix_mul_pureProj_mul_conjTranspose]
  have hLr_le : ∀ r : ℝ, 1 ≤ r → (1 / 3 : ℝ) ≤ concaveRoofL r ρ2 := by
    intro r hr
    have hbdd : BddAbove { v : ℝ | ∃ (k : ℕ) (t : Fin k → ℝ) (ψ : Fin k → Fin 9 × Fin 9 → ℂ),
        IsPureDecomp ρ2 k t ψ ∧ v = ∑ j, t j * schattenNorm r (ptraceR (pureProj (ψ j))) } := by
      refine ⟨1, ?_⟩
      rintro v ⟨k, t, ψ, hdec, rfl⟩
      calc ∑ j : Fin k, t j * schattenNorm r (ptraceR (pureProj (ψ j)))
          ≤ ∑ j : Fin k, t j * 1 := by
            refine Finset.sum_le_sum fun j _ => ?_
            have ⟨hpsd, htr⟩ := ptraceR_pureProj_psd_trace_one (ψ j) (hdec.2.2.1 j)
            exact mul_le_mul_of_nonneg_left ((schatten_le_one_of_psd_trace_le_one _ hpsd htr.le).2 r hr)
              (hdec.1 j)
        _ = 1 := by simp [hdec.2.1]
    set ψ2 : Fin 9 → Fin 9 × Fin 9 → ℂ := fun idx =>
      V2 *ᵥ weylBell (e33.symm idx).1 (e33.symm idx).2
    have hmem : (∑ idx : Fin 9, (1 / 9 : ℝ) * schattenNorm r (ptraceR (pureProj (ψ2 idx)))) ∈
        { v : ℝ | ∃ (k : ℕ) (t : Fin k → ℝ) (ψ : Fin k → Fin 9 × Fin 9 → ℂ),
          IsPureDecomp ρ2 k t ψ ∧ v = ∑ j, t j * schattenNorm r (ptraceR (pureProj (ψ j))) } :=
      ⟨9, fun _ => 1 / 9, ψ2, antisymmetric_twoCopy_weylDecomp, rfl⟩
    have hval : (1 / 3 : ℝ) ≤ ∑ idx : Fin 9, (1 / 9 : ℝ) * schattenNorm r (ptraceR (pureProj (ψ2 idx))) := by
      calc (1 / 3 : ℝ) = ∑ _ : Fin 9, (1 / 9 : ℝ) * (1 / 3 : ℝ) := by simp
        _ ≤ ∑ idx : Fin 9, (1 / 9 : ℝ) * schattenNorm r (ptraceR (pureProj (ψ2 idx))) := by
            refine Finset.sum_le_sum fun idx _ => ?_
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            rw [hptr_weyl idx]
            exact (twoCopy_branch_lower_bound _ _).2 r hr
    exact le_trans hval (le_csSup hbdd hmem)
  have hLinf_le : (1 / 3 : ℝ) ≤ concaveRoofLInfty ρ2 := by
    have hbdd : BddAbove { v : ℝ | ∃ (k : ℕ) (t : Fin k → ℝ) (ψ : Fin k → Fin 9 × Fin 9 → ℂ),
        IsPureDecomp ρ2 k t ψ ∧ v = ∑ j, t j * schattenInftyNorm (ptraceR (pureProj (ψ j))) } := by
      refine ⟨1, ?_⟩
      rintro v ⟨k, t, ψ, hdec, rfl⟩
      calc ∑ j : Fin k, t j * schattenInftyNorm (ptraceR (pureProj (ψ j)))
          ≤ ∑ j : Fin k, t j * 1 := by
            refine Finset.sum_le_sum fun j _ => ?_
            have ⟨hpsd, htr⟩ := ptraceR_pureProj_psd_trace_one (ψ j) (hdec.2.2.1 j)
            exact mul_le_mul_of_nonneg_left ((schatten_le_one_of_psd_trace_le_one _ hpsd htr.le).1)
              (hdec.1 j)
        _ = 1 := by simp [hdec.2.1]
    set ψ2 : Fin 9 → Fin 9 × Fin 9 → ℂ := fun idx =>
      V2 *ᵥ weylBell (e33.symm idx).1 (e33.symm idx).2
    have hmem : (∑ idx : Fin 9, (1 / 9 : ℝ) * schattenInftyNorm (ptraceR (pureProj (ψ2 idx)))) ∈
        { v : ℝ | ∃ (k : ℕ) (t : Fin k → ℝ) (ψ : Fin k → Fin 9 × Fin 9 → ℂ),
          IsPureDecomp ρ2 k t ψ ∧ v = ∑ j, t j * schattenInftyNorm (ptraceR (pureProj (ψ j))) } :=
      ⟨9, fun _ => 1 / 9, ψ2, antisymmetric_twoCopy_weylDecomp, rfl⟩
    have hval : (1 / 3 : ℝ) ≤ ∑ idx : Fin 9, (1 / 9 : ℝ) * schattenInftyNorm (ptraceR (pureProj (ψ2 idx))) := by
      calc (1 / 3 : ℝ) = ∑ _ : Fin 9, (1 / 9 : ℝ) * (1 / 3 : ℝ) := by simp
        _ ≤ ∑ idx : Fin 9, (1 / 9 : ℝ) * schattenInftyNorm (ptraceR (pureProj (ψ2 idx))) := by
            refine Finset.sum_le_sum fun idx _ => ?_
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            rw [hptr_weyl idx]
            exact (twoCopy_branch_lower_bound _ _).1
    exact le_trans hval (le_csSup hbdd hmem)
  refine ⟨wernerHolevoV_isCPTP, cpApply_wernerHolevoV, antisymmetricState_isDensity,
    fun r hr => ⟨nuR_wernerHolevoV r hr, concaveRoofL_antisymmetric r hr⟩,
    nuInfty_wernerHolevoV, concaveRoofLInfty_antisymmetric, ?_, ?_⟩
  · intro r hr
    have hr1 : 1 ≤ r := by linarith
    have hnu := hnuR_le r hr1
    have hLr := hLr_le r hr1
    have hcmp := rpow_sharp_comparison r hr
    refine ⟨hnu, ?_, hLr, ?_⟩
    · rw [nuR_wernerHolevoV r hr1]
      exact lt_of_lt_of_le hcmp hnu
    · rw [concaveRoofL_antisymmetric r hr1]
      exact lt_of_lt_of_le hcmp hLr
  · refine ⟨hnuInf_le, ?_, hLinf_le, ?_⟩
    · rw [nuInfty_wernerHolevoV]; linarith
    · rw [concaveRoofLInfty_antisymmetric]; linarith

end TwoCopySharpness

end QubitAdditivity
