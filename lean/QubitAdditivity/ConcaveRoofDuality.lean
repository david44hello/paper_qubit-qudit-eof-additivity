/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import QubitAdditivity.LimitFormulas
public import QubitAdditivity.Auxiliary

/-!
# Concave-Roof Duality, Separable Fidelity `F_sep = L_∞`, and Binary-Simplex Threshold (Appendix A)

Finite-dimensional proof of `sec7_concave_roof_duality_and_fidelity`:
1. Lemma A.1 (finite `1 ≤ r < ∞` and `r = ∞`): Hahn--Banach hypograph separation gives
   `L_r(ρ) = inf { Tr(H ρ) : H Hermitian, ⟨z | H | z⟩ ≥ ‖Tr_B |z⟩⟨z|‖_r ∀ z }`,
   every feasible `H` is strictly positive definite, and feasibility is equivalent to
   `ν_r(Φ_H) ≤ 1` for `Φ_H(X) = Tr_B(H^{-1/2} X H^{-1/2})`;
2. Eq. (A.7): `F_sep(ρ) = L_∞(ρ)` for every finite-dimensional bipartite density matrix `ρ`
   via direct finite-dimensional SVD and Cauchy--Schwarz;
3. Eq. (A.11): for `dA ≤ 2`, Jensen upper bound `-log L_{1/(1-t)}(ρ) ≤ t E_F(ρ)`
   (`0 < t < 1`), `-log L_∞(ρ) ≤ E_F(ρ)`, and right derivative `(-log L_{1/(1-t)}(ρ)) / t → E_F(ρ)`
   as `t ↓ 0`.
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder Pointwise

section SpectralTools

private lemma psd_mul_conj_self {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (M : Matrix α β ℂ) :
    (M * Mᴴ).PosSemidef := by
  simpa using Matrix.posSemidef_conjTranspose_mul_self Mᴴ

private lemma re_star_dot_eq_sum_norm_sq {δ : Type*} [Fintype δ] (x : δ → ℂ) :
    (star x ⬝ᵥ x).re = ∑ p : δ, ‖x p‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hmul : star (x p) * x p = ((‖x p‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hmul, Complex.ofReal_re]

private lemma herm_spectral_decomp {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix α α ℂ) *
        Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
        (hA.eigenvectorUnitary : Matrix α α ℂ)ᴴ := by
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    RCLike.ofReal_eq_complex_ofReal, Function.comp_def] using hA.spectral_theorem

private lemma herm_eigs_multiset_eq {α : Type*} [Fintype α] [DecidableEq α]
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
  have hA_spec := herm_spectral_decomp hAherm
  have hchar_e : A.charpoly = ∏ i : α, (Polynomial.X - Polynomial.C (hAherm.eigenvalues i : ℂ)) := by
    conv_lhs => rw [hA_spec]
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hV, one_mul, Matrix.charpoly_diagonal]
  have hpoly_eq := hchar_e.symm.trans hchar_d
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

private lemma le_fold_max_mem {α : Type*} [DecidableEq α] {s : Finset α} {f : α → ℝ}
    {i : α} (hi : i ∈ s) : f i ≤ s.fold max 0 f := by
  induction s using Finset.induction_on with
  | empty => simp at hi
  | @insert a t ha ih =>
    rw [Finset.fold_insert ha]
    rcases Finset.mem_insert.1 hi with rfl | ht
    · exact le_max_left _ _
    · exact le_trans (ih ht) (le_max_right _ _)

private lemma zero_le_fold_max_fn {α : Type*} [DecidableEq α] {s : Finset α} {f : α → ℝ} :
    0 ≤ s.fold max 0 f := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.fold_insert ha]
    exact le_trans ih (le_max_right _ _)

private lemma fold_max_le_iff {α : Type*} [DecidableEq α] {s : Finset α} {f : α → ℝ}
    (M : ℝ) (hM : 0 ≤ M) :
    s.fold max 0 f ≤ M ↔ ∀ i ∈ s, f i ≤ M := by
  constructor
  · intro h i hi; exact le_trans (le_fold_max_mem hi) h
  · intro h
    induction s using Finset.induction_on with
    | empty => simpa using hM
    | @insert a t ha ih =>
      rw [Finset.fold_insert ha]
      exact max_le (h a (Finset.mem_insert_self _ _))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma schattenNorm_psd_eq {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (hA : A.PosSemidef) (r : ℝ) :
    schattenNorm r A = (∑ i : α, (hA.isHermitian.eigenvalues i) ^ r) ^ (1 / r) := by
  have hAherm := hA.isHermitian
  set U : Matrix α α ℂ := (hAherm.eigenvectorUnitary : Matrix α α ℂ)
  have hU : Uᴴ * U = 1 := hAherm.eigenvectorUnitary.prop.1
  have hA_spec := herm_spectral_decomp hAherm
  have hd : ∀ i, 0 ≤ hAherm.eigenvalues i := hA.eigenvalues_nonneg
  have hAA : Aᴴ * A = U * Matrix.diagonal (fun i => ((hAherm.eigenvalues i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
    rw [hAherm.eq]
    conv_lhs => rw [hA_spec]
    calc (U * Matrix.diagonal (fun i => (hAherm.eigenvalues i : ℂ)) * Uᴴ) *
            (U * Matrix.diagonal (fun i => (hAherm.eigenvalues i : ℂ)) * Uᴴ)
        = U * Matrix.diagonal (fun i => (hAherm.eigenvalues i : ℂ)) * (Uᴴ * U) *
            Matrix.diagonal (fun i => (hAherm.eigenvalues i : ℂ)) * Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => (hAherm.eigenvalues i : ℂ)) *
            Matrix.diagonal (fun i => (hAherm.eigenvalues i : ℂ))) * Uᴴ := by
            rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => ((hAherm.eigenvalues i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
            congr 2; ext i j
            by_cases h : i = j
            · subst h; simp [sq]
            · simp [h]
  have hms := herm_eigs_multiset_eq (Aᴴ * A) U (fun i => hAherm.eigenvalues i ^ 2) hU hAA
  have hsum :
      ∑ j : α, (max 0 (hermEigenvalues (Aᴴ * A) j)) ^ (r / 2) =
        ∑ j : α, (hAherm.eigenvalues j) ^ r := by
    have h1 :
        (Finset.univ.val.map (fun j : α => (max 0 (hermEigenvalues (Aᴴ * A) j)) ^ (r / 2))).sum =
          (Finset.univ.val.map (fun j : α => (max 0 (hAherm.eigenvalues j ^ 2)) ^ (r / 2))).sum := by
      have hl :
          Finset.univ.val.map (fun j : α => (max 0 (hermEigenvalues (Aᴴ * A) j)) ^ (r / 2)) =
            (Finset.univ.val.map (hermEigenvalues (Aᴴ * A))).map (fun x => (max 0 x) ^ (r / 2)) := by
        rw [Multiset.map_map]; rfl
      have hr :
          Finset.univ.val.map (fun j : α => (max 0 (hAherm.eigenvalues j ^ 2)) ^ (r / 2)) =
            (Finset.univ.val.map (fun j => hAherm.eigenvalues j ^ 2)).map (fun x => (max 0 x) ^ (r / 2)) := by
        rw [Multiset.map_map]; rfl
      rw [hl, hr, hms]
    change (Finset.univ.val.map (fun j : α => (max 0 (hermEigenvalues (Aᴴ * A) j)) ^ (r / 2))).sum = _
    rw [h1]
    change ∑ j : α, (max 0 (hAherm.eigenvalues j ^ 2)) ^ (r / 2) = ∑ j : α, (hAherm.eigenvalues j) ^ r
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [max_eq_right (sq_nonneg _), ← Real.rpow_natCast _ 2, ← Real.rpow_mul (hd j)]
    congr 1; push_cast; ring
  unfold schattenNorm
  rw [hsum]

private lemma schattenInftyNorm_psd_eq {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (hA : A.PosSemidef) :
    schattenInftyNorm A = Finset.univ.fold max 0 hA.isHermitian.eigenvalues := by
  have hAherm := hA.isHermitian
  set U : Matrix α α ℂ := (hAherm.eigenvectorUnitary : Matrix α α ℂ)
  have hU : Uᴴ * U = 1 := hAherm.eigenvectorUnitary.prop.1
  have hA_spec := herm_spectral_decomp hAherm
  have hd : ∀ i, 0 ≤ hAherm.eigenvalues i := hA.eigenvalues_nonneg
  have hAA : Aᴴ * A = U * Matrix.diagonal (fun i => ((hAherm.eigenvalues i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
    rw [hAherm.eq]
    conv_lhs => rw [hA_spec]
    calc (U * Matrix.diagonal (fun i => (hAherm.eigenvalues i : ℂ)) * Uᴴ) *
            (U * Matrix.diagonal (fun i => (hAherm.eigenvalues i : ℂ)) * Uᴴ)
        = U * Matrix.diagonal (fun i => (hAherm.eigenvalues i : ℂ)) * (Uᴴ * U) *
            Matrix.diagonal (fun i => (hAherm.eigenvalues i : ℂ)) * Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => (hAherm.eigenvalues i : ℂ)) *
            Matrix.diagonal (fun i => (hAherm.eigenvalues i : ℂ))) * Uᴴ := by
            rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => ((hAherm.eigenvalues i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
            congr 2; ext i j
            by_cases h : i = j
            · subst h; simp [sq]
            · simp [h]
  have hms := herm_eigs_multiset_eq (Aᴴ * A) U (fun i => hAherm.eigenvalues i ^ 2) hU hAA
  have hfold :
      Finset.univ.fold max 0 (fun j : α => max 0 (hermEigenvalues (Aᴴ * A) j)) =
        Finset.univ.fold max 0 (fun j : α => hAherm.eigenvalues j ^ 2) := by
    have h1 :
        (Finset.univ.val.map (fun j : α => max 0 (hermEigenvalues (Aᴴ * A) j))).fold max 0 =
          (Finset.univ.val.map (fun j : α => max 0 (hAherm.eigenvalues j ^ 2))).fold max 0 := by
      have hl :
          Finset.univ.val.map (fun j : α => max 0 (hermEigenvalues (Aᴴ * A) j)) =
            (Finset.univ.val.map (hermEigenvalues (Aᴴ * A))).map (fun x => max 0 x) := by
        rw [Multiset.map_map]; rfl
      have hr :
          Finset.univ.val.map (fun j : α => max 0 (hAherm.eigenvalues j ^ 2)) =
            (Finset.univ.val.map (fun j => hAherm.eigenvalues j ^ 2)).map (fun x => max 0 x) := by
        rw [Multiset.map_map]; rfl
      rw [hl, hr, hms]
    change (Finset.univ.val.map (fun j : α => max 0 (hermEigenvalues (Aᴴ * A) j))).fold max 0 = _
    rw [h1]
    change Finset.univ.fold max 0 (fun j : α => max 0 (hAherm.eigenvalues j ^ 2)) = _
    apply le_antisymm
    · rw [fold_max_le_iff _ zero_le_fold_max_fn]
      intro j _
      rw [max_eq_right (sq_nonneg _)]
      exact le_fold_max_mem (f := fun i : α => hAherm.eigenvalues i ^ 2) (Finset.mem_univ j)
    · rw [fold_max_le_iff _ zero_le_fold_max_fn]
      intro j _
      have hj : hAherm.eigenvalues j ^ 2 = max 0 (hAherm.eigenvalues j ^ 2) :=
        (max_eq_right (sq_nonneg _)).symm
      rw [hj]
      exact le_fold_max_mem (f := fun i : α => max 0 (hAherm.eigenvalues i ^ 2)) (Finset.mem_univ j)
  unfold schattenInftyNorm
  rw [hfold]
  apply le_antisymm
  · rw [Real.sqrt_le_iff]
    refine ⟨zero_le_fold_max_fn, ?_⟩
    rw [fold_max_le_iff _ (sq_nonneg _)]
    intro j _
    exact pow_le_pow_left₀ (hd j) (le_fold_max_mem (f := hAherm.eigenvalues) (Finset.mem_univ j)) 2
  · rw [fold_max_le_iff _ (Real.sqrt_nonneg _)]
    intro j _
    have hle := le_fold_max_mem (s := Finset.univ) (f := fun i : α => hAherm.eigenvalues i ^ 2)
      (Finset.mem_univ j)
    rw [← Real.sqrt_sq (hd j)]
    exact Real.sqrt_le_sqrt hle

lemma herm_trace_re_eq_sum_eigs {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.IsHermitian) :
    A.trace.re = ∑ i : α, hA.eigenvalues i := by
  have hU : (hA.eigenvectorUnitary : Matrix α α ℂ)ᴴ * (hA.eigenvectorUnitary : Matrix α α ℂ) = 1 :=
    hA.eigenvectorUnitary.prop.1
  have htr : A.trace = ∑ i : α, (hA.eigenvalues i : ℂ) := by
    conv_lhs => rw [herm_spectral_decomp hA]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, one_mul, Matrix.trace_diagonal]
  have hre := congrArg Complex.re htr
  simpa [Complex.re_sum] using hre

private lemma schattenNorm_psd_smul_nonneg {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (hA : A.PosSemidef) (c r : ℝ) (hc : 0 ≤ c) (hr : 1 ≤ r) :
    schattenNorm r ((c : ℂ) • A) = c * schattenNorm r A := by
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hcA : ((c : ℂ) • A).PosSemidef := by
    have : (c : ℂ) • A = c • A := by ext i j; simp [Complex.real_smul]
    rw [this]; exact hA.smul hc
  have hU : (hA.isHermitian.eigenvectorUnitary : Matrix α α ℂ)ᴴ *
      (hA.isHermitian.eigenvectorUnitary : Matrix α α ℂ) = 1 :=
    hA.isHermitian.eigenvectorUnitary.prop.1
  have hdiag : (c : ℂ) • A =
      (hA.isHermitian.eigenvectorUnitary : Matrix α α ℂ) *
        Matrix.diagonal (fun i => ((c * hA.isHermitian.eigenvalues i : ℝ) : ℂ)) *
        (hA.isHermitian.eigenvectorUnitary : Matrix α α ℂ)ᴴ := by
    conv_lhs => rw [herm_spectral_decomp hA.isHermitian]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  have hms := herm_eigs_multiset_eq ((c : ℂ) • A) (hA.isHermitian.eigenvectorUnitary : Matrix α α ℂ)
    (fun i => c * hA.isHermitian.eigenvalues i) hU hdiag
  rw [schattenNorm_psd_eq _ hcA r, schattenNorm_psd_eq _ hA r]
  have hsum :
      ∑ i : α, (hcA.isHermitian.eigenvalues i) ^ r =
        ∑ i : α, (c * hA.isHermitian.eigenvalues i) ^ r := by
    have h1 : Finset.univ.val.map hcA.isHermitian.eigenvalues =
        Finset.univ.val.map (fun i => c * hA.isHermitian.eigenvalues i) := by
      rw [hermEigenvalues, dite_eq_left hcA.isHermitian] at hms
      exact hms
    change (Finset.univ.val.map (fun i => hcA.isHermitian.eigenvalues i ^ r)).sum =
      (Finset.univ.val.map (fun i => (c * hA.isHermitian.eigenvalues i) ^ r)).sum
    have hl : Finset.univ.val.map (fun i => hcA.isHermitian.eigenvalues i ^ r) =
        (Finset.univ.val.map hcA.isHermitian.eigenvalues).map (fun x => x ^ r) := by
      rw [Multiset.map_map]; rfl
    have hr' : Finset.univ.val.map (fun i => (c * hA.isHermitian.eigenvalues i) ^ r) =
        (Finset.univ.val.map (fun i => c * hA.isHermitian.eigenvalues i)).map (fun x => x ^ r) := by
      rw [Multiset.map_map]; rfl
    rw [hl, hr', h1]
  rw [hsum]
  have hfac : ∑ i : α, (c * hA.isHermitian.eigenvalues i) ^ r =
      c ^ r * ∑ i : α, (hA.isHermitian.eigenvalues i) ^ r := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Real.mul_rpow hc (hA.eigenvalues_nonneg i)
  rw [hfac, Real.mul_rpow (Real.rpow_nonneg hc r)
      (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hA.eigenvalues_nonneg i) r),
    ← Real.rpow_mul hc, mul_one_div_cancel hr0.ne', Real.rpow_one]

private lemma schattenInftyNorm_psd_smul_nonneg {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (hA : A.PosSemidef) (c : ℝ) (hc : 0 ≤ c) :
    schattenInftyNorm ((c : ℂ) • A) = c * schattenInftyNorm A := by
  have hcA : ((c : ℂ) • A).PosSemidef := by
    have : (c : ℂ) • A = c • A := by ext i j; simp [Complex.real_smul]
    rw [this]; exact hA.smul hc
  have hU : (hA.isHermitian.eigenvectorUnitary : Matrix α α ℂ)ᴴ *
      (hA.isHermitian.eigenvectorUnitary : Matrix α α ℂ) = 1 :=
    hA.isHermitian.eigenvectorUnitary.prop.1
  have hdiag : (c : ℂ) • A =
      (hA.isHermitian.eigenvectorUnitary : Matrix α α ℂ) *
        Matrix.diagonal (fun i => ((c * hA.isHermitian.eigenvalues i : ℝ) : ℂ)) *
        (hA.isHermitian.eigenvectorUnitary : Matrix α α ℂ)ᴴ := by
    conv_lhs => rw [herm_spectral_decomp hA.isHermitian]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  have hms := herm_eigs_multiset_eq ((c : ℂ) • A) (hA.isHermitian.eigenvectorUnitary : Matrix α α ℂ)
    (fun i => c * hA.isHermitian.eigenvalues i) hU hdiag
  rw [schattenInftyNorm_psd_eq _ hcA, schattenInftyNorm_psd_eq _ hA]
  have hfold : Finset.univ.fold max 0 hcA.isHermitian.eigenvalues =
      Finset.univ.fold max 0 (fun i => c * hA.isHermitian.eigenvalues i) := by
    have h1 : Finset.univ.val.map hcA.isHermitian.eigenvalues =
        Finset.univ.val.map (fun i => c * hA.isHermitian.eigenvalues i) := by
      rw [hermEigenvalues, dite_eq_left hcA.isHermitian] at hms
      exact hms
    change (Finset.univ.val.map hcA.isHermitian.eigenvalues).fold max 0 =
      (Finset.univ.val.map (fun i => c * hA.isHermitian.eigenvalues i)).fold max 0
    rw [h1]
  rw [hfold]
  apply le_antisymm
  · rw [fold_max_le_iff _ (mul_nonneg hc zero_le_fold_max_fn)]
    intro i _
    exact mul_le_mul_of_nonneg_left (le_fold_max_mem (Finset.mem_univ i)) hc
  · rcases eq_or_lt_of_le hc with rfl | hcpos
    · simpa using zero_le_fold_max_fn
    · rw [← le_div_iff₀' hcpos, fold_max_le_iff _ (div_nonneg zero_le_fold_max_fn hc)]
      intro i _
      rw [le_div_iff₀' hcpos]
      exact le_fold_max_mem (f := fun j => c * hA.isHermitian.eigenvalues j) (Finset.mem_univ i)

private lemma schatten_psd_bounds {d : ℕ} (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.PosSemidef) :
    (1 / (d : ℝ)) * A.trace.re ≤ schattenInftyNorm A ∧
    schattenInftyNorm A ≤ A.trace.re ∧
    (∀ r : ℝ, 1 ≤ r →
      (1 / (d : ℝ)) * A.trace.re ≤ schattenNorm r A ∧
      schattenNorm r A ≤ A.trace.re) := by
  have hAherm := hA.isHermitian
  have hnn : ∀ i, 0 ≤ hAherm.eigenvalues i := hA.eigenvalues_nonneg
  have htr : A.trace.re = ∑ i : Fin d, hAherm.eigenvalues i := herm_trace_re_eq_sum_eigs hAherm
  have htr_nn : 0 ≤ A.trace.re := htr ▸ Finset.sum_nonneg fun i _ => hnn i
  have hinf_le : schattenInftyNorm A ≤ A.trace.re := by
    rw [schattenInftyNorm_psd_eq A hA, fold_max_le_iff _ htr_nn]
    intro i _
    rw [htr]
    exact Finset.single_le_sum (f := hAherm.eigenvalues) (fun j _ => hnn j) (Finset.mem_univ i)
  have hinf_ge : (1 / (d : ℝ)) * A.trace.re ≤ schattenInftyNorm A := by
    rw [schattenInftyNorm_psd_eq A hA, htr, one_div, inv_mul_le_iff₀ (Nat.cast_pos.2 hd)]
    calc ∑ i : Fin d, hAherm.eigenvalues i
        ≤ ∑ _ : Fin d, Finset.univ.fold max 0 hAherm.eigenvalues :=
          Finset.sum_le_sum fun i _ => le_fold_max_mem (Finset.mem_univ i)
      _ = (d : ℝ) * Finset.univ.fold max 0 hAherm.eigenvalues := by simp
  refine ⟨hinf_ge, hinf_le, ?_⟩
  intro r hr
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hge_inf : schattenInftyNorm A ≤ schattenNorm r A := by
    rw [schattenInftyNorm_psd_eq A hA, schattenNorm_psd_eq A hA r,
      fold_max_le_iff _ (Real.rpow_nonneg (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hnn i) r) _)]
    intro i _
    have hle := Finset.single_le_sum (f := fun j : Fin d => (hAherm.eigenvalues j) ^ r)
      (fun j _ => Real.rpow_nonneg (hnn j) r) (Finset.mem_univ i)
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (hnn i) r) hle (one_div_nonneg.2 hr0.le)
    rw [← Real.rpow_mul (hnn i), mul_one_div_cancel hr0.ne', Real.rpow_one] at hrpow
    exact hrpow
  refine ⟨le_trans hinf_ge hge_inf, ?_⟩
  rw [schattenNorm_psd_eq A hA r]
  rcases eq_or_lt_of_le htr_nn with h0 | htr_pos
  · have hall0 : ∀ i : Fin d, hAherm.eigenvalues i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn j)).1 (htr.symm.trans h0.symm) i (Finset.mem_univ i)
    simp only [hall0, Real.zero_rpow hr0.ne', Finset.sum_const_zero,
      Real.zero_rpow (one_div_ne_zero hr0.ne'), ← h0, le_refl]
  · have hsum_le : ∑ i : Fin d, (hAherm.eigenvalues i) ^ r ≤ A.trace.re ^ r := by
      calc ∑ i : Fin d, (hAherm.eigenvalues i) ^ r
          = A.trace.re ^ r * ∑ i : Fin d, (hAherm.eigenvalues i / A.trace.re) ^ r := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Real.div_rpow (hnn i) htr_pos.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos htr_pos r).ne']
        _ ≤ A.trace.re ^ r * ∑ i : Fin d, (hAherm.eigenvalues i / A.trace.re) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (Real.rpow_nonneg htr_pos.le r)
            have hle1 : hAherm.eigenvalues i / A.trace.re ≤ 1 := by
              rw [div_le_one htr_pos, htr]
              exact Finset.single_le_sum (f := hAherm.eigenvalues) (fun j _ => hnn j) (Finset.mem_univ i)
            rcases eq_or_lt_of_le (div_nonneg (hnn i) htr_pos.le) with h0 | hpos
            · rw [← h0, Real.zero_rpow hr0.ne']
            · simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos hle1 hr
        _ = A.trace.re ^ r := by
            rw [← Finset.sum_div, ← htr, div_self htr_pos.ne', mul_one]
    have hrpow := Real.rpow_le_rpow
      (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hnn i) r) hsum_le (one_div_nonneg.2 hr0.le)
    rw [← Real.rpow_mul htr_pos.le, mul_one_div_cancel hr0.ne', Real.rpow_one] at hrpow
    exact hrpow

private lemma ptraceR_pureProj_psd_trace {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (z : α × β → ℂ) :
    (ptraceR (pureProj z)).PosSemidef ∧ (ptraceR (pureProj z)).trace.re = ∑ p : α × β, ‖z p‖ ^ 2 := by
  set M : Matrix α β ℂ := fun a b => z (a, b)
  have hptr : ptraceR (pureProj z) = M * Mᴴ := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply]
    rfl
  refine ⟨hptr ▸ psd_mul_conj_self M, ?_⟩
  simp only [Matrix.trace, Matrix.diag, ptraceR, pureProj, Complex.re_sum]
  have h1 : ∀ a : α, ∀ b : β, (z (a, b) * star (z (a, b))).re = ‖z (a, b)‖ ^ 2 := fun a b => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  simp_rw [h1]
  rw [← Fintype.sum_prod_type (fun p : α × β => ‖z p‖ ^ 2)]

end SpectralTools

section WeylContinuity

/-- Frobenius norm `‖M‖_F = √(∑_{i,j} ‖M_{ij}‖²)`. -/
noncomputable def frobNorm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  Real.sqrt (∑ i : Fin d, ∑ j : Fin d, ‖M i j‖ ^ 2)

lemma frobNorm_nonneg {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : 0 ≤ frobNorm M :=
  Real.sqrt_nonneg _

private lemma rayleigh_abs_le_frobNorm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ)
    (u : Fin d → ℂ) (hu : isUnitVec u) :
    |(star u ⬝ᵥ (M *ᵥ u)).re| ≤ frobNorm M := by
  have hle : |(star u ⬝ᵥ (M *ᵥ u)).re| ≤ ‖star u ⬝ᵥ (M *ᵥ u)‖ := Complex.abs_re_le_norm _
  refine le_trans hle ?_
  have hnorm_dot : ‖star u ⬝ᵥ (M *ᵥ u)‖ ≤
      ∑ i : Fin d, ∑ j : Fin d, ‖M i j‖ * (‖u i‖ * ‖u j‖) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    calc ‖∑ i : Fin d, ∑ j : Fin d, star (u i) * (M i j * u j)‖
        ≤ ∑ i : Fin d, ‖∑ j : Fin d, star (u i) * (M i j * u j)‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin d, ∑ j : Fin d, ‖star (u i) * (M i j * u j)‖ :=
          Finset.sum_le_sum fun i _ => norm_sum_le _ _
      _ = ∑ i : Fin d, ∑ j : Fin d, ‖M i j‖ * (‖u i‖ * ‖u j‖) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          simp only [norm_mul, norm_star]; ring
  refine le_trans hnorm_dot ?_
  have hcs :
      (∑ i : Fin d, ∑ j : Fin d, ‖M i j‖ * (‖u i‖ * ‖u j‖)) ^ 2 ≤
        (∑ i : Fin d, ∑ j : Fin d, ‖M i j‖ ^ 2) *
          (∑ i : Fin d, ∑ j : Fin d, (‖u i‖ * ‖u j‖) ^ 2) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d × Fin d))
      (fun p => ‖M p.1 p.2‖) (fun p => ‖u p.1‖ * ‖u p.2‖)
    simpa [Fintype.sum_prod_type] using h1
  have hu2 : ∑ i : Fin d, ∑ j : Fin d, (‖u i‖ * ‖u j‖) ^ 2 = 1 := by
    have : ∑ i : Fin d, ∑ j : Fin d, (‖u i‖ * ‖u j‖) ^ 2 =
        (∑ i : Fin d, ‖u i‖ ^ 2) * (∑ j : Fin d, ‖u j‖ ^ 2) := by
      simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [this, hu, mul_one]
  rw [hu2, mul_one] at hcs
  have hnn : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, ‖M i j‖ * (‖u i‖ * ‖u j‖) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  unfold frobNorm
  rw [← Real.sqrt_sq hnn]
  exact Real.sqrt_le_sqrt hcs

/-- Weyl's eigenvalue stability inequality: sorted eigenvalues of Hermitian matrices are 1-Lipschitz
in the Frobenius norm. -/
lemma weyl_sorted_eig_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (σA σB : Equiv.Perm (Fin d))
    (hσA : Antitone (hA.eigenvalues ∘ σA))
    (hσB : Antitone (hB.eigenvalues ∘ σB)) (k : Fin d) :
    hA.eigenvalues (σA k) ≤ hB.eigenvalues (σB k) + frobNorm (A - B) := by
  by_contra hlt
  push Not at hlt
  set UA : Matrix (Fin d) (Fin d) ℂ := (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  set UB : Matrix (Fin d) (Fin d) ℂ := (hB.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  have hUA : UAᴴ * UA = 1 := hA.eigenvectorUnitary.prop.1
  have hUAA : UA * UAᴴ = 1 := hA.eigenvectorUnitary.prop.2
  have hUB : UBᴴ * UB = 1 := hB.eigenvectorUnitary.prop.1
  have hUBB : UB * UBᴴ = 1 := hB.eigenvectorUnitary.prop.2
  -- Define subspaces V = {v : (UAᴴ *ᵥ v) (σA j) = 0 for j > k} and
  -- W = {v : (UBᴴ *ᵥ v) (σB j) = 0 for j < k}.
  let V : Submodule ℂ (Fin d → ℂ) :=
    LinearMap.ker (LinearMap.pi fun j : { j : Fin d // k < j } =>
      (LinearMap.proj (σA j.1)).comp (Matrix.mulVecLin UAᴴ))
  let W : Submodule ℂ (Fin d → ℂ) :=
    LinearMap.ker (LinearMap.pi fun j : { j : Fin d // j < k } =>
      (LinearMap.proj (σB j.1)).comp (Matrix.mulVecLin UBᴴ))
  have hfin_all : Module.finrank ℂ (Fin d → ℂ) = d := by simp
  have hV_dim : d - Fintype.card { j : Fin d // k < j } ≤ Module.finrank ℂ V := by
    have h1 := LinearMap.finrank_range_add_finrank_ker
      (LinearMap.pi fun j : { j : Fin d // k < j } =>
        (LinearMap.proj (σA j.1)).comp (Matrix.mulVecLin UAᴴ))
    have h2 : Module.finrank ℂ (LinearMap.range (LinearMap.pi fun j : { j : Fin d // k < j } =>
        (LinearMap.proj (σA j.1)).comp (Matrix.mulVecLin UAᴴ))) ≤
        Fintype.card { j : Fin d // k < j } := by
      simpa using Submodule.finrank_le (LinearMap.range (LinearMap.pi fun j : { j : Fin d // k < j } =>
        (LinearMap.proj (σA j.1)).comp (Matrix.mulVecLin UAᴴ)))
    rw [hfin_all] at h1
    change d - Fintype.card { j : Fin d // k < j } ≤
      Module.finrank ℂ (LinearMap.ker (LinearMap.pi fun j : { j : Fin d // k < j } =>
        (LinearMap.proj (σA j.1)).comp (Matrix.mulVecLin UAᴴ)))
    omega
  have hW_dim : d - Fintype.card { j : Fin d // j < k } ≤ Module.finrank ℂ W := by
    have h1 := LinearMap.finrank_range_add_finrank_ker
      (LinearMap.pi fun j : { j : Fin d // j < k } =>
        (LinearMap.proj (σB j.1)).comp (Matrix.mulVecLin UBᴴ))
    have h2 : Module.finrank ℂ (LinearMap.range (LinearMap.pi fun j : { j : Fin d // j < k } =>
        (LinearMap.proj (σB j.1)).comp (Matrix.mulVecLin UBᴴ))) ≤
        Fintype.card { j : Fin d // j < k } := by
      simpa using Submodule.finrank_le (LinearMap.range (LinearMap.pi fun j : { j : Fin d // j < k } =>
        (LinearMap.proj (σB j.1)).comp (Matrix.mulVecLin UBᴴ)))
    rw [hfin_all] at h1
    change d - Fintype.card { j : Fin d // j < k } ≤
      Module.finrank ℂ (LinearMap.ker (LinearMap.pi fun j : { j : Fin d // j < k } =>
        (LinearMap.proj (σB j.1)).comp (Matrix.mulVecLin UBᴴ)))
    omega
  have hcards : Fintype.card { j : Fin d // k < j } + Fintype.card { j : Fin d // j < k } = d - 1 := by
    have hdisj : Disjoint (Finset.univ.filter (fun j : Fin d => k < j))
        (Finset.univ.filter (fun j : Fin d => j < k)) := by
      rw [Finset.disjoint_filter]
      intro j _ h1 h2; exact lt_asymm h1 h2
    have hunion : Finset.univ.filter (fun j : Fin d => k < j) ∪
        Finset.univ.filter (fun j : Fin d => j < k) = Finset.univ.erase k := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, and_true]
      constructor
      · rintro (h | h); exact h.ne'; exact h.ne
      · intro hne; exact (lt_or_gt_of_ne hne).symm
    have hcard_u := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin] at hcard_u
    simpa [Fintype.card_subtype] using hcard_u.symm
  have hinf_pos : 0 < Module.finrank ℂ (V ⊓ W : Submodule ℂ (Fin d → ℂ)) := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq V W
    have hsup_le : Module.finrank ℂ (V ⊔ W : Submodule ℂ (Fin d → ℂ)) ≤ d := by
      simpa [hfin_all] using Submodule.finrank_le (V ⊔ W : Submodule ℂ (Fin d → ℂ))
    have hd_pos : 0 < d := Fin.pos k
    omega
  have hne_bot : (V ⊓ W : Submodule ℂ (Fin d → ℂ)) ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hinf_pos
    exact lt_irrefl 0 hinf_pos
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hne_bot with ⟨v, hv_mem, hv_ne⟩
  have hnorm_pos : 0 < ∑ i : Fin d, ‖v i‖ ^ 2 := by
    by_contra hle
    push Not at hle
    have h0 : ∑ i : Fin d, ‖v i‖ ^ 2 = 0 :=
      le_antisymm hle (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    apply hv_ne
    ext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1 h0 i (Finset.mem_univ i)
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 hi)
  set c : ℝ := (Real.sqrt (∑ i : Fin d, ‖v i‖ ^ 2))⁻¹
  set u : Fin d → ℂ := (c : ℂ) • v
  have hu_unit : isUnitVec u := by
    unfold isUnitVec
    simp only [u, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), ← Finset.mul_sum,
      c, inv_pow, Real.sq_sqrt hnorm_pos.le]
    exact inv_mul_cancel₀ hnorm_pos.ne'
  have huV : u ∈ V := V.smul_mem (c : ℂ) hv_mem.1
  have huW : u ∈ W := W.smul_mem (c : ℂ) hv_mem.2
  -- Compute Rayleigh quotients of u on A and B.
  have hrayA : hA.eigenvalues (σA k) ≤ (star u ⬝ᵥ (A *ᵥ u)).re := by
    set wA : Fin d → ℂ := UAᴴ *ᵥ u
    have hwA_norm : ∑ i : Fin d, ‖wA i‖ ^ 2 = 1 := by
      have hdot : (star wA ⬝ᵥ wA).re = (star u ⬝ᵥ u).re := by
        have h1 : star wA ⬝ᵥ wA = star u ⬝ᵥ ((UA * UAᴴ) *ᵥ u) := by
          simp only [wA, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
            Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
        rw [h1, hUAA, Matrix.one_mulVec]
      rw [← re_star_dot_eq_sum_norm_sq wA, hdot, re_star_dot_eq_sum_norm_sq u]
      exact hu_unit
    have hray_eq : (star u ⬝ᵥ (A *ᵥ u)).re = ∑ i : Fin d, hA.eigenvalues i * ‖wA i‖ ^ 2 := by
      have h1 : star u ⬝ᵥ (A *ᵥ u) =
          star wA ⬝ᵥ (Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *ᵥ wA) := by
        conv_lhs => rw [herm_spectral_decomp hA]
        simp only [wA, UA, Matrix.mulVec_mulVec, Matrix.star_mulVec,
          Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
        rw [Matrix.mul_assoc]
      rw [h1]
      simp only [dotProduct, Pi.star_apply, Matrix.mulVec_diagonal, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hc : star (wA i) * wA i = ((‖wA i‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc (star (wA i) * ((hA.eigenvalues i : ℂ) * wA i)).re
          = ((hA.eigenvalues i : ℂ) * (star (wA i) * wA i)).re := by ring_nf
        _ = ((hA.eigenvalues i * ‖wA i‖ ^ 2 : ℝ) : ℂ).re := by rw [hc]; push_cast; ring_nf
        _ = hA.eigenvalues i * ‖wA i‖ ^ 2 := Complex.ofReal_re _
    rw [hray_eq, ← Equiv.sum_comp σA]
    have hw_zero : ∀ j : Fin d, k < j → wA (σA j) = 0 := by
      intro j hj
      have hker := LinearMap.mem_ker.1 huV
      have hj' := congrFun hker ⟨j, hj⟩
      simpa [wA, UA] using hj'
    calc hA.eigenvalues (σA k)
        = hA.eigenvalues (σA k) * ∑ j : Fin d, ‖wA (σA j)‖ ^ 2 := by
          rw [Equiv.sum_comp σA (fun i => ‖wA i‖ ^ 2), hwA_norm, mul_one]
      _ = ∑ j : Fin d, hA.eigenvalues (σA k) * ‖wA (σA j)‖ ^ 2 := Finset.mul_sum _ _ _
      _ ≤ ∑ j : Fin d, hA.eigenvalues (σA j) * ‖wA (σA j)‖ ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          by_cases hkj : k < j
          · rw [hw_zero j hkj]; simp
          · push Not at hkj
            exact mul_le_mul_of_nonneg_right (hσA hkj) (sq_nonneg _)
  have hrayB : (star u ⬝ᵥ (B *ᵥ u)).re ≤ hB.eigenvalues (σB k) := by
    set wB : Fin d → ℂ := UBᴴ *ᵥ u
    have hwB_norm : ∑ i : Fin d, ‖wB i‖ ^ 2 = 1 := by
      have hdot : (star wB ⬝ᵥ wB).re = (star u ⬝ᵥ u).re := by
        have h1 : star wB ⬝ᵥ wB = star u ⬝ᵥ ((UB * UBᴴ) *ᵥ u) := by
          simp only [wB, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
            Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
        rw [h1, hUBB, Matrix.one_mulVec]
      rw [← re_star_dot_eq_sum_norm_sq wB, hdot, re_star_dot_eq_sum_norm_sq u]
      exact hu_unit
    have hray_eq : (star u ⬝ᵥ (B *ᵥ u)).re = ∑ i : Fin d, hB.eigenvalues i * ‖wB i‖ ^ 2 := by
      have h1 : star u ⬝ᵥ (B *ᵥ u) =
          star wB ⬝ᵥ (Matrix.diagonal (fun i => (hB.eigenvalues i : ℂ)) *ᵥ wB) := by
        conv_lhs => rw [herm_spectral_decomp hB]
        simp only [wB, UB, Matrix.mulVec_mulVec, Matrix.star_mulVec,
          Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
        rw [Matrix.mul_assoc]
      rw [h1]
      simp only [dotProduct, Pi.star_apply, Matrix.mulVec_diagonal, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hc : star (wB i) * wB i = ((‖wB i‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc (star (wB i) * ((hB.eigenvalues i : ℂ) * wB i)).re
          = ((hB.eigenvalues i : ℂ) * (star (wB i) * wB i)).re := by ring_nf
        _ = ((hB.eigenvalues i * ‖wB i‖ ^ 2 : ℝ) : ℂ).re := by rw [hc]; push_cast; ring_nf
        _ = hB.eigenvalues i * ‖wB i‖ ^ 2 := Complex.ofReal_re _
    rw [hray_eq, ← Equiv.sum_comp σB]
    have hw_zero : ∀ j : Fin d, j < k → wB (σB j) = 0 := by
      intro j hj
      have hker := LinearMap.mem_ker.1 huW
      have hj' := congrFun hker ⟨j, hj⟩
      simpa [wB, UB] using hj'
    calc ∑ j : Fin d, hB.eigenvalues (σB j) * ‖wB (σB j)‖ ^ 2
        ≤ ∑ j : Fin d, hB.eigenvalues (σB k) * ‖wB (σB j)‖ ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          by_cases hjk : j < k
          · rw [hw_zero j hjk]; simp
          · push Not at hjk
            exact mul_le_mul_of_nonneg_right (hσB hjk) (sq_nonneg _)
      _ = hB.eigenvalues (σB k) * ∑ j : Fin d, ‖wB (σB j)‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = hB.eigenvalues (σB k) := by rw [Equiv.sum_comp σB (fun i => ‖wB i‖ ^ 2), hwB_norm, mul_one]
  have hdiff : (star u ⬝ᵥ (A *ᵥ u)).re - (star u ⬝ᵥ (B *ᵥ u)).re ≤ frobNorm (A - B) := by
    have heq : (star u ⬝ᵥ (A *ᵥ u)).re - (star u ⬝ᵥ (B *ᵥ u)).re =
        (star u ⬝ᵥ ((A - B) *ᵥ u)).re := by
      rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
    rw [heq]
    exact le_trans (le_abs_self _) (rayleigh_abs_le_frobNorm (A - B) u hu_unit)
  linarith

lemma exists_antitone_perm {d : ℕ} (f : Fin d → ℝ) :
    ∃ σ : Equiv.Perm (Fin d), Antitone (f ∘ σ) := by
  let τ := Tuple.sort f
  refine ⟨(Equiv.ofBijective Fin.rev Fin.rev_bijective).trans τ, ?_⟩
  intro i j hij
  show f (τ (Fin.rev j)) ≤ f (τ (Fin.rev i))
  exact Tuple.monotone_sort f (Fin.rev_le_rev.2 hij)

private lemma continuous_ptraceR_pureProj_schattenNorm {dA dB : ℕ} (r : ℝ) (hr : 1 ≤ r) :
    Continuous (fun ψ : Fin dA × Fin dB → ℂ => schattenNorm r (ptraceR (pureProj ψ))) := by
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hmat_cont : ∀ i j : Fin dA,
      Continuous (fun ψ : Fin dA × Fin dB → ℂ => ptraceR (pureProj ψ) i j) := fun i j => by
    unfold ptraceR pureProj
    fun_prop
  rw [Metric.continuous_iff]
  intro ψ0 ε hε
  set A0 := ptraceR (pureProj ψ0)
  have hA0 : A0.PosSemidef := (ptraceR_pureProj_psd_trace ψ0).1
  rcases exists_antitone_perm hA0.isHermitian.eigenvalues with ⟨σ0, hσ0⟩
  set F : (Fin dA → ℝ) → ℝ := fun x => (∑ k : Fin dA, (max 0 (x k)) ^ r) ^ (1 / r)
  have hF_cont : Continuous F := by
    unfold F
    refine Continuous.rpow_const ?_ (fun _ => Or.inr (one_div_nonneg.2 hr0.le))
    refine continuous_finsetSum _ fun k _ => ?_
    exact (continuous_const.max (continuous_apply k)).rpow_const (fun _ => Or.inr hr0.le)
  have hF_nhds := (Metric.continuous_iff.1 hF_cont) (hA0.isHermitian.eigenvalues ∘ σ0) ε hε
  rcases hF_nhds with ⟨η, hη, hη_ball⟩
  have hfrob_cont : Continuous (fun ψ : Fin dA × Fin dB → ℂ => frobNorm (ptraceR (pureProj ψ) - A0)) := by
    unfold frobNorm
    refine Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => ?_)
    exact ((hmat_cont i j).sub continuous_const).norm.pow 2
  have hfrob0 : frobNorm (ptraceR (pureProj ψ0) - A0) = 0 := by
    simp [frobNorm, A0]
  have hfrob_nhds := (Metric.continuous_iff.1 hfrob_cont) ψ0 η hη
  rcases hfrob_nhds with ⟨δ, hδ, hδ_ball⟩
  refine ⟨δ, hδ, fun ψ hψ => ?_⟩
  have hfrob_lt : frobNorm (ptraceR (pureProj ψ) - A0) < η := by
    have h := hδ_ball ψ hψ
    rw [hfrob0, Real.dist_eq, sub_zero, abs_of_nonneg (frobNorm_nonneg _)] at h
    exact h
  set A := ptraceR (pureProj ψ)
  have hA : A.PosSemidef := (ptraceR_pureProj_psd_trace ψ).1
  rcases exists_antitone_perm hA.isHermitian.eigenvalues with ⟨σ, hσ⟩
  have hdist_eig : dist (hA.isHermitian.eigenvalues ∘ σ) (hA0.isHermitian.eigenvalues ∘ σ0) < η := by
    rw [dist_pi_lt_iff hη]
    intro k
    rw [Real.dist_eq, abs_lt]
    have h1 := weyl_sorted_eig_le A A0 hA.isHermitian hA0.isHermitian σ σ0 hσ hσ0 k
    have h2 := weyl_sorted_eig_le A0 A hA0.isHermitian hA.isHermitian σ0 σ hσ0 hσ k
    have hsym : frobNorm (A0 - A) = frobNorm (A - A0) := by
      unfold frobNorm
      congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      change ‖A0 i j - A i j‖ ^ 2 = ‖A i j - A0 i j‖ ^ 2
      rw [← neg_sub (A i j) (A0 i j), norm_neg]
    rw [hsym] at h2
    simp only [Function.comp_apply]
    constructor <;> linarith
  have hF_lt := hη_ball (hA.isHermitian.eigenvalues ∘ σ) hdist_eig
  have hFA : F (hA.isHermitian.eigenvalues ∘ σ) = schattenNorm r A := by
    rw [schattenNorm_psd_eq A hA r]
    unfold F
    congr 1
    simp only [Function.comp_apply]
    rw [Equiv.sum_comp σ (fun i => (max 0 (hA.isHermitian.eigenvalues i)) ^ r)]
    refine Finset.sum_congr rfl fun k _ => by
      simp [max_eq_right (hA.eigenvalues_nonneg _)]
  have hFA0 : F (hA0.isHermitian.eigenvalues ∘ σ0) = schattenNorm r A0 := by
    rw [schattenNorm_psd_eq A0 hA0 r]
    unfold F
    congr 1
    simp only [Function.comp_apply]
    rw [Equiv.sum_comp σ0 (fun i => (max 0 (hA0.isHermitian.eigenvalues i)) ^ r)]
    refine Finset.sum_congr rfl fun k _ => by
      simp [max_eq_right (hA0.eigenvalues_nonneg _)]
  rw [hFA, hFA0] at hF_lt
  exact hF_lt

private lemma continuous_ptraceR_pureProj_schattenInftyNorm {dA dB : ℕ} :
    Continuous (fun ψ : Fin dA × Fin dB → ℂ => schattenInftyNorm (ptraceR (pureProj ψ))) := by
  have hmat_cont : ∀ i j : Fin dA,
      Continuous (fun ψ : Fin dA × Fin dB → ℂ => ptraceR (pureProj ψ) i j) := fun i j => by
    unfold ptraceR pureProj
    fun_prop
  rw [Metric.continuous_iff]
  intro ψ0 ε hε
  set A0 := ptraceR (pureProj ψ0)
  have hA0 : A0.PosSemidef := (ptraceR_pureProj_psd_trace ψ0).1
  rcases exists_antitone_perm hA0.isHermitian.eigenvalues with ⟨σ0, hσ0⟩
  have hfrob_cont : Continuous (fun ψ : Fin dA × Fin dB → ℂ => frobNorm (ptraceR (pureProj ψ) - A0)) := by
    unfold frobNorm
    refine Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => ?_)
    exact ((hmat_cont i j).sub continuous_const).norm.pow 2
  have hfrob0 : frobNorm (ptraceR (pureProj ψ0) - A0) = 0 := by
    simp [frobNorm, A0]
  rcases (Metric.continuous_iff.1 hfrob_cont) ψ0 ε hε with ⟨δ, hδ, hδ_ball⟩
  refine ⟨δ, hδ, fun ψ hψ => ?_⟩
  have hfrob_lt : frobNorm (ptraceR (pureProj ψ) - A0) < ε := by
    have h := hδ_ball ψ hψ
    rw [hfrob0, Real.dist_eq, sub_zero, abs_of_nonneg (frobNorm_nonneg _)] at h
    exact h
  set A := ptraceR (pureProj ψ)
  have hA : A.PosSemidef := (ptraceR_pureProj_psd_trace ψ).1
  rcases exists_antitone_perm hA.isHermitian.eigenvalues with ⟨σ, hσ⟩
  rw [Real.dist_eq, abs_lt]
  have h1 : schattenInftyNorm A ≤ schattenInftyNorm A0 + frobNorm (A - A0) := by
    rw [schattenInftyNorm_psd_eq A hA, schattenInftyNorm_psd_eq A0 hA0,
      fold_max_le_iff _ (add_nonneg zero_le_fold_max_fn (frobNorm_nonneg _))]
    intro i _
    set k := σ.symm i
    have hik : σ k = i := σ.apply_symm_apply i
    rw [← hik]
    calc hA.isHermitian.eigenvalues (σ k)
        ≤ hA0.isHermitian.eigenvalues (σ0 k) + frobNorm (A - A0) :=
          weyl_sorted_eig_le A A0 hA.isHermitian hA0.isHermitian σ σ0 hσ hσ0 k
      _ ≤ Finset.univ.fold max 0 hA0.isHermitian.eigenvalues + frobNorm (A - A0) :=
          add_le_add (le_fold_max_mem (Finset.mem_univ _)) le_rfl
  have h2 : schattenInftyNorm A0 ≤ schattenInftyNorm A + frobNorm (A - A0) := by
    have hsym : frobNorm (A0 - A) = frobNorm (A - A0) := by
      unfold frobNorm; congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      change ‖A0 i j - A i j‖ ^ 2 = ‖A i j - A0 i j‖ ^ 2
      rw [← neg_sub (A i j) (A0 i j), norm_neg]
    rw [schattenInftyNorm_psd_eq A hA, schattenInftyNorm_psd_eq A0 hA0, ← hsym,
      fold_max_le_iff _ (add_nonneg zero_le_fold_max_fn (frobNorm_nonneg _))]
    intro i _
    set k := σ0.symm i
    have hik : σ0 k = i := σ0.apply_symm_apply i
    rw [← hik]
    calc hA0.isHermitian.eigenvalues (σ0 k)
        ≤ hA.isHermitian.eigenvalues (σ k) + frobNorm (A0 - A) :=
          weyl_sorted_eig_le A0 A hA0.isHermitian hA.isHermitian σ0 σ hσ0 hσ k
      _ ≤ Finset.univ.fold max 0 hA.isHermitian.eigenvalues + frobNorm (A0 - A) :=
          add_le_add (le_fold_max_mem (Finset.mem_univ _)) le_rfl
  constructor <;> linarith

end WeylContinuity

section HahnBanachDuality

/-- Flatten a matrix into a vector in `(ι × ι → ℂ)` so standard `NormedSpace ℝ` and
`FiniteDimensional ℝ` instances apply automatically. -/
private def matToVec {ι : Type*} (A : Matrix ι ι ℂ) : ι × ι → ℂ :=
  fun p => A p.1 p.2

private def vecToMat {ι : Type*} (v : ι × ι → ℂ) : Matrix ι ι ℂ :=
  fun i j => v (i, j)

private lemma matToVec_add {ι : Type*} (A B : Matrix ι ι ℂ) :
    matToVec (A + B) = matToVec A + matToVec B := rfl

private lemma matToVec_smul {ι : Type*} (c : ℝ) (A : Matrix ι ι ℂ) :
    matToVec (c • A) = c • matToVec A := rfl

private lemma matToVec_real_smul {ι : Type*} (c : ℝ) (A : Matrix ι ι ℂ) :
    matToVec ((c : ℂ) • A) = c • matToVec A := by
  ext ⟨i, j⟩; simp [matToVec, Complex.real_smul]

private lemma matToVec_sum {ι κ : Type*} (s : Finset κ) (f : κ → Matrix ι ι ℂ) :
    matToVec (∑ k ∈ s, f k) = ∑ k ∈ s, matToVec (f k) := by
  ext ⟨i, j⟩; simp [matToVec, Matrix.sum_apply]

/-- Every `ℝ`-linear functional on `(ι × ι → ℂ)` restricts on Hermitian matrices to
`A ↦ (M * A).trace.re` for an explicit Hermitian matrix `M`. -/
private noncomputable def rieszHermMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : (ι × ι → ℂ) →ₗ[ℝ] ℝ) : Matrix ι ι ℂ :=
  let M0 : Matrix ι ι ℂ := fun i j =>
    (L (Pi.single (j, i) (1 : ℂ)) : ℂ) - Complex.I * (L (Pi.single (j, i) Complex.I) : ℂ)
  ((2 : ℂ)⁻¹) • (M0 + M0ᴴ)

private lemma rieszHermMatrix_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : (ι × ι → ℂ) →ₗ[ℝ] ℝ) : (rieszHermMatrix L).IsHermitian := by
  unfold rieszHermMatrix
  set M0 : Matrix ι ι ℂ := fun i j =>
    (L (Pi.single (j, i) (1 : ℂ)) : ℂ) - Complex.I * (L (Pi.single (j, i) Complex.I) : ℂ)
  change (((2 : ℂ)⁻¹) • (M0 + M0ᴴ))ᴴ = ((2 : ℂ)⁻¹) • (M0 + M0ᴴ)
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
    add_comm]
  simp

private lemma rieszHermMatrix_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : (ι × ι → ℂ) →ₗ[ℝ] ℝ) (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    ((rieszHermMatrix L) * A).trace.re = L (matToVec A) := by
  set M0 : Matrix ι ι ℂ := fun i j =>
    (L (Pi.single (j, i) (1 : ℂ)) : ℂ) - Complex.I * (L (Pi.single (j, i) Complex.I) : ℂ)
  have hM0 : (M0 * A).trace.re = L (matToVec A) := by
    have hdecomp : matToVec A = ∑ p : ι × ι,
        ((A p.1 p.2).re • (Pi.single p (1 : ℂ) : ι × ι → ℂ) +
         (A p.1 p.2).im • (Pi.single p Complex.I : ι × ι → ℂ)) := by
      ext ⟨i, j⟩
      simp only [matToVec, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Complex.real_smul]
      rw [Finset.sum_eq_single (i, j)]
      · simp [Complex.re_add_im]
      · intro p _ hp
        have h1 : (Pi.single p (1 : ℂ) : ι × ι → ℂ) (i, j) = 0 := by simp [Ne.symm hp]
        have h2 : (Pi.single p Complex.I : ι × ι → ℂ) (i, j) = 0 := by simp [Ne.symm hp]
        simp [h1, h2]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hdecomp, map_sum]
    simp only [map_add, map_smul, smul_eq_mul, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Complex.re_sum, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    simp only [M0, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, sub_zero, zero_sub]
    ring
  have hM0H : (M0ᴴ * A).trace.re = (M0 * A).trace.re := by
    have h1 : (M0ᴴ * A).trace = star (M0 * A).trace := by
      have : (M0 * A)ᴴ = A * M0ᴴ := by rw [Matrix.conjTranspose_mul, hA.eq]
      rw [← Matrix.trace_conjTranspose, this, Matrix.trace_mul_comm]
    rw [h1, Complex.star_def, Complex.conj_re]
  unfold rieszHermMatrix
  change (((2 : ℂ)⁻¹ • (M0 + M0ᴴ)) * A).trace.re = _
  rw [Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add, smul_eq_mul]
  simp only [Complex.mul_re, Complex.add_re, Complex.inv_re, Complex.re_ofNat, Complex.im_ofNat,
    Complex.inv_im, Complex.normSq_ofNat, neg_zero, zero_div, zero_mul, sub_zero]
  rw [hM0H, hM0]
  ring

private lemma densityMatrix_spectral_decomp {α : Type*} [Fintype α] [DecidableEq α]
    (ρ : Matrix α α ℂ) (hρ : IsDensityMatrix ρ) :
    ∃ (k : ℕ) (t : Fin k → ℝ) (ψ : Fin k → α → ℂ), IsPureDecomp ρ k t ψ := by
  have hAherm := hρ.1.isHermitian
  set U : Matrix α α ℂ := (hAherm.eigenvectorUnitary : Matrix α α ℂ)
  have hU : Uᴴ * U = 1 := hAherm.eigenvectorUnitary.prop.1
  let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  refine ⟨Fintype.card α, fun j => hAherm.eigenvalues (e j), fun j p => U p (e j),
    fun j => hρ.1.eigenvalues_nonneg (e j), ?_, ?_, ?_⟩
  · rw [Equiv.sum_comp e]
    have htr := herm_trace_re_eq_sum_eigs hAherm
    rw [hρ.2, Complex.one_re] at htr
    exact htr.symm
  · intro j
    have hu := congrFun (congrFun hU (e j)) (e j)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hu
    have hre := congrArg Complex.re hu
    simp only [Complex.re_sum, Complex.one_re] at hre
    unfold isUnitVec
    rw [← hre]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hc : star (U p (e j)) * U p (e j) = ((‖U p (e j)‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hc, Complex.ofReal_re]
  · rw [Equiv.sum_comp e (fun a => ((hAherm.eigenvalues a : ℂ) • pureProj (fun p => U p a)))]
    conv_rhs => rw [herm_spectral_decomp hAherm]
    ext p q
    simp only [Matrix.sum_apply, Matrix.smul_apply, pureProj, Matrix.mul_apply,
      Matrix.diagonal_apply, Matrix.conjTranspose_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · simp only [↓reduceIte]; ring
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Carathéodory compactness: in a finite-dimensional real normed space, the convex hull of a
compact set is compact. -/
lemma isCompact_convexHull_finDim {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hK : IsCompact K) :
    IsCompact (convexHull ℝ K) := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨k0, hk0⟩
  · simp
  · let N := Module.finrank ℝ E + 1
    let f : (Fin N → ℝ) × (Fin N → E) → E := fun p => ∑ i : Fin N, p.1 i • p.2 i
    have hf_cont : Continuous f :=
      continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_fst).smul
        ((continuous_apply i).comp continuous_snd)
    let S_simp : Set (Fin N → ℝ) := { w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 }
    have hS_simp_comp : IsCompact S_simp := by
      have hS_eq : S_simp = (⋂ i : Fin N, { w : Fin N → ℝ | 0 ≤ w i }) ∩
          { w : Fin N → ℝ | ∑ i : Fin N, w i = 1 } := by
        ext w; simp [S_simp]
      have hcl : IsClosed S_simp := by
        rw [hS_eq]
        exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
          (isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i) continuous_const)
      have hbd : Bornology.IsBounded S_simp := by
        rw [Metric.isBounded_iff_subset_closedBall (0 : Fin N → ℝ)]
        refine ⟨1, fun w ⟨hw0, hw1⟩ => ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
        intro i
        rw [Real.norm_eq_abs, abs_of_nonneg (hw0 i), ← hw1]
        exact Finset.single_le_sum (fun j _ => hw0 j) (Finset.mem_univ i)
      exact Metric.isCompact_of_isClosed_isBounded hcl hbd
    have hdom_comp : IsCompact (S_simp ×ˢ Set.pi Set.univ (fun _ : Fin N => K)) :=
      IsCompact.prod hS_simp_comp (isCompact_univ_pi fun _ => hK)
    have heq : convexHull ℝ K = f '' (S_simp ×ˢ Set.pi Set.univ (fun _ : Fin N => K)) := by
      apply Set.Subset.antisymm
      · intro x hx
        rcases eq_pos_convex_span_of_mem_convexHull hx with
          ⟨κ, hκ, z, w, hzK, hind, hwpos, hwsum, hwx⟩
        have hcard : Fintype.card κ ≤ N :=
          le_trans hind.card_le_finrank_succ (Nat.add_le_add_right (Submodule.finrank_le _) 1)
        let e : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
        let w' : Fin N → ℝ := fun i => if h : i.val < Fintype.card κ then w (e ⟨i.val, h⟩) else 0
        let x' : Fin N → E := fun i => if h : i.val < Fintype.card κ then z (e ⟨i.val, h⟩) else k0
        refine ⟨(w', x'), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
        · intro i
          by_cases h : i.val < Fintype.card κ
          · simp [w', h, (hwpos (e ⟨i.val, h⟩)).le]
          · simp [w', h]
        · have hsum_eq : ∑ i : Fin N, w' i = ∑ j : Fin (Fintype.card κ), w (e j) := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N => i.val < Fintype.card κ)]
            have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin N => ¬ i.val < Fintype.card κ), w' i = 0 :=
              Finset.sum_eq_zero fun i hi => by simp [w', (Finset.mem_filter.1 hi).2]
            rw [h2, add_zero]
            refine Finset.sum_bij (fun (i : Fin N) hi => ⟨i.val, (Finset.mem_filter.1 hi).2⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun a _ b _ hab => Fin.ext (by simpa using congrArg Fin.val hab))
              (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hcard⟩,
                Finset.mem_filter.2 ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
              (fun i hi => by simp [w', (Finset.mem_filter.1 hi).2])
          rw [hsum_eq, Equiv.sum_comp e w]
          exact hwsum
        · intro i _
          by_cases h : i.val < Fintype.card κ
          · simp only [x', dite_eq_left h]; exact hzK (Set.mem_range_self _)
          · simp only [x', dite_eq_right h]; exact hk0
        · change ∑ i : Fin N, w' i • x' i = x
          have hsum_eq : ∑ i : Fin N, w' i • x' i = ∑ j : Fin (Fintype.card κ), w (e j) • z (e j) := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N => i.val < Fintype.card κ)]
            have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin N => ¬ i.val < Fintype.card κ), w' i • x' i = 0 :=
              Finset.sum_eq_zero fun i hi => by simp [w', (Finset.mem_filter.1 hi).2]
            rw [h2, add_zero]
            refine Finset.sum_bij (fun (i : Fin N) hi => ⟨i.val, (Finset.mem_filter.1 hi).2⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun a _ b _ hab => Fin.ext (by simpa using congrArg Fin.val hab))
              (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hcard⟩,
                Finset.mem_filter.2 ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
              (fun i hi => by simp [w', x', (Finset.mem_filter.1 hi).2])
          rw [hsum_eq, Equiv.sum_comp e (fun q => w q • z q)]
          exact hwx
      · rintro _ ⟨⟨w', x'⟩, ⟨⟨hw0, hw1⟩, hxK⟩, rfl⟩
        exact (convex_convexHull ℝ K).sum_mem (fun i _ => hw0 i) hw1
          (fun i _ => subset_convexHull ℝ K (hxK i (Set.mem_univ i)))
    rw [heq]
    exact hdom_comp.image hf_cont

/-- Sum of a compact set and a closed set in a normed space is closed. -/
private lemma isClosed_add_of_isCompact_isClosed {E : Type*} [NormedAddCommGroup E]
    {C R : Set E} (hC : IsCompact C) (hR : IsClosed R) :
    IsClosed (C + R) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u z hu hz
  have hchoice : ∀ n, ∃ x ∈ C, ∃ y ∈ R, x + y = u n := fun n => Set.mem_add.1 (hu n)
  choose x hx y hy hxy using hchoice
  rcases hC.isSeqCompact hx with ⟨x0, hx0C, φ, hφ_mono, hx_lim⟩
  have hy_lim : Filter.Tendsto (fun n => y (φ n)) Filter.atTop (nhds (z - x0)) := by
    have hsub : (fun n => y (φ n)) = fun n => u (φ n) - x (φ n) := by
      funext n; rw [← hxy (φ n)]; abel
    rw [hsub]
    exact (hz.comp hφ_mono.tendsto_atTop).sub hx_lim
  have hy0R : z - x0 ∈ R := hR.mem_of_tendsto hy_lim (Filter.Eventually.of_forall fun n => hy (φ n))
  exact Set.mem_add.2 ⟨x0, hx0C, z - x0, hy0R, by abel⟩

/-- Unified Hahn--Banach dual witness theorem (Lemma A.1) parameterized by any continuous
degree-2 homogeneous functional `g` on bipartite vectors `Fin dA × Fin dB → ℂ`. -/
private lemma hahn_banach_concave_roof_duality {dA dB : ℕ}
    (g : (Fin dA × Fin dB → ℂ) → ℝ)
    (hg_cont : Continuous g)
    (hg_nonneg : ∀ z, 0 ≤ g z)
    (hg_le_one : ∀ ψ, isUnitVec ψ → g ψ ≤ 1)
    (hg_homog : ∀ (c : ℝ) (z : Fin dA × Fin dB → ℂ), 0 ≤ c →
      g ((Real.sqrt c : ℂ) • z) = c * g z)
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) (hρ : IsDensityMatrix ρ) :
    sSup { v : ℝ | ∃ (k : ℕ) (t : Fin k → ℝ) (ψ : Fin k → Fin dA × Fin dB → ℂ),
        IsPureDecomp ρ k t ψ ∧ v = ∑ j, t j * g (ψ j) } =
      sInf { u : ℝ | ∃ H : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ,
        H.IsHermitian ∧
        (∀ z : Fin dA × Fin dB → ℂ, g z ≤ (star z ⬝ᵥ (H *ᵥ z)).re) ∧
        u = (H * ρ).trace.re } := by
  let ι := Fin dA × Fin dB
  let Pset : Set ℝ := { v : ℝ | ∃ (k : ℕ) (t : Fin k → ℝ) (ψ : Fin k → ι → ℂ),
      IsPureDecomp ρ k t ψ ∧ v = ∑ j, t j * g (ψ j) }
  let Dset : Set ℝ := { u : ℝ | ∃ H : Matrix ι ι ℂ,
      H.IsHermitian ∧ (∀ z : ι → ℂ, g z ≤ (star z ⬝ᵥ (H *ᵥ z)).re) ∧ u = (H * ρ).trace.re }
  have hP_ne : Pset.Nonempty := by
    rcases densityMatrix_spectral_decomp ρ hρ with ⟨k, t, ψ, hdec⟩
    exact ⟨∑ j, t j * g (ψ j), k, t, ψ, hdec, rfl⟩
  have hP_bdd : BddAbove Pset := by
    refine ⟨1, ?_⟩
    rintro v ⟨k, t, ψ, hdec, rfl⟩
    calc ∑ j : Fin k, t j * g (ψ j)
        ≤ ∑ j : Fin k, t j * 1 :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hg_le_one (ψ j) (hdec.2.2.1 j)) (hdec.1 j)
      _ = 1 := by simp [hdec.2.1]
  have hD_ne : Dset.Nonempty := by
    refine ⟨((1 : Matrix ι ι ℂ) * ρ).trace.re, 1, Matrix.isHermitian_one, ?_, rfl⟩
    intro z
    by_cases hz : z = 0
    · subst hz
      have hg0 : g 0 = 0 := by
        have h := hg_homog 0 0 le_rfl
        simpa using h
      simp [hg0]
    · have hnorm_pos : 0 < ∑ p : ι, ‖z p‖ ^ 2 := by
        by_contra hle; push Not at hle
        have h0 : ∑ p : ι, ‖z p‖ ^ 2 = 0 := le_antisymm hle (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        apply hz; ext p
        exact norm_eq_zero.1 (sq_eq_zero_iff.1
          ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1 h0 p (Finset.mem_univ p)))
      set c : ℝ := ∑ p : ι, ‖z p‖ ^ 2
      set ψ : ι → ℂ := ((Real.sqrt c)⁻¹ : ℂ) • z
      have hψ : isUnitVec ψ := by
        unfold isUnitVec
        simp only [ψ, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, norm_inv, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg c), ← Finset.mul_sum, inv_pow,
          Real.sq_sqrt hnorm_pos.le]
        exact inv_mul_cancel₀ hnorm_pos.ne'
      have hz_eq : z = (Real.sqrt c : ℂ) • ψ := by
        ext p; simp only [ψ, Pi.smul_apply, smul_eq_mul]
        have hs : (Real.sqrt c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hnorm_pos).ne'
        field_simp [hs]
      rw [hz_eq, hg_homog c ψ hnorm_pos.le, ← hz_eq, Matrix.one_mulVec, re_star_dot_eq_sum_norm_sq]
      calc c * g ψ ≤ c * 1 := mul_le_mul_of_nonneg_left (hg_le_one ψ hψ) hnorm_pos.le
        _ = c := mul_one c
  have hweak : ∀ v ∈ Pset, ∀ u ∈ Dset, v ≤ u := by
    rintro v ⟨k, t, ψ, hdec, rfl⟩ u ⟨H, _, hH_feas, rfl⟩
    have htr : (H * ρ).trace.re = ∑ j : Fin k, t j * (star (ψ j) ⬝ᵥ (H *ᵥ ψ j)).re := by
      rw [← hdec.2.2.2, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      congr 1
      have h1 : (H * pureProj (ψ j)).trace = star (ψ j) ⬝ᵥ (H *ᵥ ψ j) := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pureProj, dotProduct, Matrix.mulVec,
          Pi.star_apply]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
      rw [h1]
    rw [htr]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hH_feas (ψ j)) (hdec.1 j)
  have hD_bdd : BddBelow Dset := by
    rcases hP_ne with ⟨v0, hv0⟩
    exact ⟨v0, fun u hu => hweak v0 hv0 u hu⟩
  apply le_antisymm
  · exact csSup_le hP_ne fun v hv => le_csInf hD_ne fun u hu => hweak v hv u hu
  · -- Strict separation via geometric_hahn_banach_point_closed in E = (ι × ι → ℂ) × ℝ
    let E := (ι × ι → ℂ) × ℝ
    let L := sSup Pset
    have hS_unit_compact : IsCompact { ψ : ι → ℂ | isUnitVec ψ } := by
      have hclosed : IsClosed { ψ : ι → ℂ | isUnitVec ψ } := by
        have hcont : Continuous (fun ψ : ι → ℂ => ∑ p : ι, ‖ψ p‖ ^ 2) :=
          continuous_finsetSum _ fun p _ => (continuous_apply p).norm.pow 2
        exact isClosed_eq hcont continuous_const
      have hbdd : Bornology.IsBounded { ψ : ι → ℂ | isUnitVec ψ } := by
        rw [Metric.isBounded_iff_subset_closedBall (0 : ι → ℂ)]
        refine ⟨1, fun ψ hψ => ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
        intro p
        have hsq : ‖ψ p‖ ^ 2 ≤ 1 := by
          rw [← hψ]
          exact Finset.single_le_sum (f := fun q => ‖ψ q‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ p)
        nlinarith [norm_nonneg (ψ p)]
      exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd
    let φ : (ι → ℂ) × ℝ → E := fun p => (matToVec (pureProj p.1), p.2 * g p.1)
    have hφ_cont : Continuous φ := by
      refine Continuous.prodMk ?_ ?_
      · rw [continuous_pi_iff]
        intro ⟨i, j⟩
        simp only [matToVec, pureProj]
        fun_prop
      · exact continuous_snd.mul (hg_cont.comp continuous_fst)
    let K : Set E := φ '' ({ ψ : ι → ℂ | isUnitVec ψ } ×ˢ Set.Icc (0 : ℝ) 1)
    have hK_compact : IsCompact K :=
      (hS_unit_compact.prod isCompact_Icc).image hφ_cont
    let C : Set E := convexHull ℝ K
    have hC_compact : IsCompact C := isCompact_convexHull_finDim hK_compact
    have hC_convex : Convex ℝ C := convex_convexHull ℝ K
    let Ray : Set E := ({(0 : ι × ι → ℂ)} ×ˢ Set.Iic (0 : ℝ))
    have hRay_closed : IsClosed Ray := isClosed_singleton.prod isClosed_Iic
    have hRay_convex : Convex ℝ Ray := (convex_singleton _).prod (convex_Iic 0)
    let Hyp : Set E := C + Ray
    have hHyp_convex : Convex ℝ Hyp := hC_convex.add hRay_convex
    have hHyp_closed : IsClosed Hyp := isClosed_add_of_isCompact_isClosed hC_compact hRay_closed
    -- Any (matToVec ρ, t) ∈ Hyp satisfies t ≤ L
    have hHyp_le_L : ∀ t : ℝ, (matToVec ρ, t) ∈ Hyp → t ≤ L := by
      intro t ht
      rcases Set.mem_add.1 ht with ⟨x, hxC, y, hyR, hxy⟩
      rcases hyR with ⟨hy1, hy2⟩
      rw [Set.mem_singleton_iff] at hy1
      rw [Set.mem_Iic] at hy2
      have hx1 : x.1 = matToVec ρ := by
        have := congrArg Prod.fst hxy
        simpa [hy1] using this
      have hxt : t = x.2 + y.2 := by
        have := congrArg Prod.snd hxy
        exact this.symm
      -- Expand x ∈ convexHull ℝ K as finite convex combination
      change x ∈ convexHull ℝ K at hxC
      rw [convexHull_eq] at hxC
      rcases hxC with ⟨κ, s, w, z, hw0, hw1, hzK, hcomb⟩
      -- Convert Finset s into Fin s.card
      let e : Fin s.card ≃ s := s.equivFin.symm
      have hchoice : ∀ j : Fin s.card, ∃ ψ : ι → ℂ, ∃ a : ℝ,
          isUnitVec ψ ∧ 0 ≤ a ∧ a ≤ 1 ∧ z (e j).1 = (matToVec (pureProj ψ), a * g ψ) := by
        intro j
        rcases hzK (e j).1 (e j).2 with ⟨⟨ψ, a⟩, ⟨hψ, ha0, ha1⟩, hzeq⟩
        exact ⟨ψ, a, hψ, ha0, ha1, hzeq.symm⟩
      choose ψ a hψ ha0 ha1 hz_eq using hchoice
      have hw_sum : ∑ j : Fin s.card, w (e j).1 = 1 := by
        rw [Equiv.sum_comp e (fun q : s => w q.1)]
        rw [Finset.univ_eq_attach, Finset.sum_attach s w]
        exact hw1
      have hmat_eq : ∑ j : Fin s.card, ((w (e j).1 : ℂ) • pureProj (ψ j)) = ρ := by
        have h1 : x.1 = ∑ j : Fin s.card, w (e j).1 • matToVec (pureProj (ψ j)) := by
          have hfst := congrArg Prod.fst hcomb
          rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hfst
          have hsum_fst : (∑ q ∈ s, w q • z q).1 = ∑ q ∈ s, w q • (z q).1 := by
            rw [Prod.fst_sum]; refine Finset.sum_congr rfl fun q _ => rfl
          rw [← hfst, hsum_fst, ← Finset.sum_attach s (fun q => w q • (z q).1),
            ← Finset.univ_eq_attach, ← Equiv.sum_comp e (fun q : s => w q.1 • (z q.1).1)]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hz_eq j]
        rw [hx1] at h1
        ext p q
        have hpq := congrFun h1 (p, q)
        simp only [matToVec, Finset.sum_apply, Pi.smul_apply, Complex.real_smul,
          Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hpq ⊢
        exact hpq.symm
      have hdec : IsPureDecomp ρ s.card (fun j => w (e j).1) ψ :=
        ⟨fun j => hw0 (e j).1 (e j).2, hw_sum, hψ, hmat_eq⟩
      have hx2_eq : x.2 = ∑ j : Fin s.card, w (e j).1 * (a j * g (ψ j)) := by
        have hsnd := congrArg Prod.snd hcomb
        rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hsnd
        have hsum_snd : (∑ q ∈ s, w q • z q).2 = ∑ q ∈ s, w q * (z q).2 := by
          rw [Prod.snd_sum]; refine Finset.sum_congr rfl fun q _ => rfl
        rw [← hsnd, hsum_snd, ← Finset.sum_attach s (fun q => w q * (z q).2),
          ← Finset.univ_eq_attach, ← Equiv.sum_comp e (fun q : s => w q.1 * (z q.1).2)]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hz_eq j]
      have hx2_le : x.2 ≤ L := by
        rw [hx2_eq]
        have hle_sum : ∑ j : Fin s.card, w (e j).1 * (a j * g (ψ j)) ≤
            ∑ j : Fin s.card, w (e j).1 * g (ψ j) := by
          refine Finset.sum_le_sum fun j _ => ?_
          refine mul_le_mul_of_nonneg_left ?_ (hw0 (e j).1 (e j).2)
          calc a j * g (ψ j) ≤ 1 * g (ψ j) := mul_le_mul_of_nonneg_right (ha1 j) (hg_nonneg _)
            _ = g (ψ j) := one_mul _
        exact le_trans hle_sum (le_csSup hP_bdd ⟨s.card, _, ψ, hdec, rfl⟩)
      linarith
    -- Also (matToVec ρ, L) ∈ Hyp (since Pset ⊆ {u | (matToVec ρ, u) ∈ Hyp} and Hyp is closed)
    have hρL_mem : (matToVec ρ, L) ∈ Hyp := by
      have hsub : ∀ v ∈ Pset, (matToVec ρ, v) ∈ Hyp := by
        rintro v ⟨k, t, ψ, hdec, rfl⟩
        have hCmem : (matToVec ρ, ∑ j : Fin k, t j * g (ψ j)) ∈ C := by
          have hmem : ∀ j ∈ (Finset.univ : Finset (Fin k)),
              (matToVec (pureProj (ψ j)), g (ψ j)) ∈ K := fun j _ =>
            ⟨(ψ j, 1), ⟨hdec.2.2.1 j, zero_le_one, le_rfl⟩, by simp [φ]⟩
          have hcomb := hC_convex.sum_mem (t := Finset.univ) (w := t)
            (z := fun j => (matToVec (pureProj (ψ j)), g (ψ j)))
            (fun j _ => hdec.1 j) hdec.2.1 (fun j hj => subset_convexHull ℝ K (hmem j hj))
          convert hcomb using 1
          ext
          · simp only [Prod.fst_sum, Prod.smul_fst, ← matToVec_real_smul, ← matToVec_sum,
              hdec.2.2.2]
          · simp [Prod.snd_sum]
        refine Set.mem_add.2 ⟨(matToVec ρ, ∑ j, t j * g (ψ j)), hCmem, (0, 0),
          ⟨Set.mem_singleton 0, le_rfl⟩, ?_⟩
        simp
      have hclosure : (matToVec ρ, L) ∈ closure Hyp := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        rcases exists_lt_of_lt_csSup hP_ne (sub_lt_self L hε) with ⟨v, hvP, hv_lt⟩
        have hv_le : v ≤ L := le_csSup hP_bdd hvP
        refine ⟨(matToVec ρ, v), hsub v hvP, ?_⟩
        rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _)]
        dsimp
        rw [abs_lt]
        constructor <;> linarith
      exact hHyp_closed.closure_eq ▸ hclosure
    -- Now separate (matToVec ρ, L + ε) from Hyp for arbitrary ε > 0
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hnotmem : (matToVec ρ, L + ε) ∉ Hyp := fun hmem => by
      have := hHyp_le_L (L + ε) hmem
      linarith
    rcases geometric_hahn_banach_point_closed hHyp_convex hHyp_closed hnotmem with
      ⟨f0, c0, hf0_x, hf0_s⟩
    -- Negate so f p < c for all p ∈ Hyp and c < f (matToVec ρ, L + ε)
    let f : E →L[ℝ] ℝ := -f0
    let c : ℝ := -c0
    have hf_lt : ∀ b ∈ Hyp, f b < c := fun b hb => neg_lt_neg (hf0_s b hb)
    have hc_lt : c < f (matToVec ρ, L + ε) := neg_lt_neg hf0_x
    -- Extract γ = f (0, 1) and L1 A = - f (matToVec A, 0)
    set γ : ℝ := f ((0 : ι × ι → ℂ), (1 : ℝ))
    set L1 : (ι × ι → ℂ) →ₗ[ℝ] ℝ :=
      - ((f.toLinearMap).comp (LinearMap.inl ℝ (ι × ι → ℂ) ℝ))
    have hf_split : ∀ (v : ι × ι → ℂ) (t : ℝ), f (v, t) = - L1 v + γ * t := by
      intro v t
      have h1 : (v, t) = (v, (0 : ℝ)) + t • ((0 : ι × ι → ℂ), (1 : ℝ)) := by
        apply Prod.ext
        · simp
        · simp
      rw [h1, map_add, map_smul, smul_eq_mul]
      simp only [L1, γ, LinearMap.neg_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
        neg_neg]
      change f (v, 0) + t * f (0, 1) = f (v, 0) + f (0, 1) * t
      ring
    have hγ_pos : 0 < γ := by
      have hγ_nn : 0 ≤ γ := by
        by_contra hneg
        push Not at hneg
        -- Take t = L - N → -∞ in Hyp
        let N : ℝ := (c - f (matToVec ρ, L)) / (-γ) + 1
        have hN_pos : 0 < N := by
          have hnum : 0 < c - f (matToVec ρ, L) := sub_pos.2 (hf_lt _ hρL_mem)
          have hden : 0 < -γ := neg_pos.2 hneg
          have := div_pos hnum hden
          dsimp [N]; linarith
        have hmemN : (matToVec ρ, L - N) ∈ Hyp := by
          rcases Set.mem_add.1 hρL_mem with ⟨x, hxC, y, ⟨hy1, hy2⟩, hxy⟩
          refine Set.mem_add.2 ⟨x, hxC, (y.1, y.2 - N), ⟨hy1, by
            have hy2' : y.2 ≤ 0 := Set.mem_Iic.1 hy2
            exact Set.mem_Iic.2 (by linarith)⟩, ?_⟩
          apply Prod.ext
          · simpa using congrArg Prod.fst hxy
          · have := congrArg Prod.snd hxy; dsimp at this ⊢; linarith
        have hltN := hf_lt _ hmemN
        have hval : f (matToVec ρ, L - N) = f (matToVec ρ, L) + (-γ) * N := by
          rw [hf_split, hf_split]; ring
        rw [hval] at hltN
        have hmul : (-γ) * N = (c - f (matToVec ρ, L)) + (-γ) := by
          have hden : -γ ≠ 0 := (neg_pos.2 hneg).ne'
          dsimp [N]
          rw [mul_add, mul_div_cancel₀ _ hden, mul_one]
        linarith
      rcases eq_or_lt_of_le hγ_nn with h0 | hpos
      · have h1 := hf_lt _ hρL_mem
        rw [hf_split, ← h0, zero_mul, add_zero] at h1
        rw [hf_split, ← h0, zero_mul, add_zero] at hc_lt
        linarith
      · exact hpos
    set M : Matrix ι ι ℂ := rieszHermMatrix L1
    have hM_herm : M.IsHermitian := rieszHermMatrix_isHermitian L1
    let H : Matrix ι ι ℂ := ((γ⁻¹ : ℝ) : ℂ) • (M + (c : ℂ) • (1 : Matrix ι ι ℂ))
    have hH_herm : H.IsHermitian := by
      have h1 : (M + (c : ℂ) • (1 : Matrix ι ι ℂ)).IsHermitian := by
        change (M + (c : ℂ) • 1)ᴴ = M + (c : ℂ) • 1
        rw [Matrix.conjTranspose_add, hM_herm.eq, Matrix.conjTranspose_smul,
          Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
      change (((γ⁻¹ : ℝ) : ℂ) • (M + (c : ℂ) • 1))ᴴ = ((γ⁻¹ : ℝ) : ℂ) • (M + (c : ℂ) • 1)
      rw [Matrix.conjTranspose_smul, h1.eq, Complex.star_def, Complex.conj_ofReal]
    have hH_tr_eq : ∀ (A : Matrix ι ι ℂ), A.IsHermitian →
        (H * A).trace.re = γ⁻¹ * (L1 (matToVec A) + c * A.trace.re) := by
      intro A hA
      change ((((γ⁻¹ : ℝ) : ℂ) • (M + (c : ℂ) • (1 : Matrix ι ι ℂ))) * A).trace.re = _
      rw [Matrix.smul_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
        Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
      simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      dsimp [M]
      rw [rieszHermMatrix_apply L1 A hA]
    have hH_feas : ∀ z : ι → ℂ, g z ≤ (star z ⬝ᵥ (H *ᵥ z)).re := by
      intro z
      by_cases hz : z = 0
      · subst hz
        have hg0 : g 0 = 0 := by simpa using hg_homog 0 0 le_rfl
        simp [hg0]
      · have hnorm_pos : 0 < ∑ p : ι, ‖z p‖ ^ 2 := by
          by_contra hle; push Not at hle
          have h0 : ∑ p : ι, ‖z p‖ ^ 2 = 0 := le_antisymm hle (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          apply hz; ext p
          exact norm_eq_zero.1 (sq_eq_zero_iff.1
            ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1 h0 p (Finset.mem_univ p)))
        set s : ℝ := ∑ p : ι, ‖z p‖ ^ 2
        set ψ : ι → ℂ := ((Real.sqrt s)⁻¹ : ℂ) • z
        have hψ : isUnitVec ψ := by
          unfold isUnitVec
          simp only [ψ, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, norm_inv, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg s), ← Finset.mul_sum, inv_pow,
            Real.sq_sqrt hnorm_pos.le]
          exact inv_mul_cancel₀ hnorm_pos.ne'
        have hz_eq : z = (Real.sqrt s : ℂ) • ψ := by
          ext p; simp only [ψ, Pi.smul_apply, smul_eq_mul]
          have hs : (Real.sqrt s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hnorm_pos).ne'
          field_simp [hs]
        have hψ_mem : (matToVec (pureProj ψ), g ψ) ∈ Hyp := by
          have hKmem : (matToVec (pureProj ψ), g ψ) ∈ K :=
            ⟨(ψ, 1), ⟨hψ, zero_le_one, le_rfl⟩, by simp [φ]⟩
          refine Set.mem_add.2 ⟨(matToVec (pureProj ψ), g ψ), subset_convexHull ℝ K hKmem,
            (0, 0), ⟨Set.mem_singleton 0, le_rfl⟩, by simp⟩
        have hlt_ψ := hf_lt _ hψ_mem
        rw [hf_split] at hlt_ψ
        have hP_herm : (pureProj ψ).IsHermitian := by
          ext a b; simp [pureProj, Matrix.conjTranspose_apply, mul_comm]
        have hP_tr : (pureProj ψ).trace.re = 1 := by
          simp only [Matrix.trace, Matrix.diag, pureProj, Complex.re_sum]
          have h1 : ∀ p : ι, (ψ p * star (ψ p)).re = ‖ψ p‖ ^ 2 := fun p => by
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
          simp_rw [h1]; exact hψ
        have hψ_bound : g ψ ≤ (star ψ ⬝ᵥ (H *ᵥ ψ)).re := by
          have htr_dot : (H * pureProj ψ).trace = star ψ ⬝ᵥ (H *ᵥ ψ) := by
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pureProj, dotProduct,
              Matrix.mulVec, Pi.star_apply]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => by ring
          rw [← htr_dot, hH_tr_eq _ hP_herm, hP_tr, mul_one, le_inv_mul_iff₀' hγ_pos]
          linarith
        have hdot_scale : (star z ⬝ᵥ (H *ᵥ z)).re = s * (star ψ ⬝ᵥ (H *ᵥ ψ)).re := by
          rw [hz_eq, Matrix.mulVec_smul]
          have h1 : star ((Real.sqrt s : ℂ) • ψ) ⬝ᵥ ((Real.sqrt s : ℂ) • (H *ᵥ ψ)) =
              ((s : ℂ) * (star ψ ⬝ᵥ (H *ᵥ ψ))) := by
            simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul,
              Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            have hsq : (Real.sqrt s : ℂ) * (Real.sqrt s : ℂ) = (s : ℂ) := by
              rw [← Complex.ofReal_mul, Real.mul_self_sqrt hnorm_pos.le]
            calc (starRingEnd ℂ) (ψ p) * (Real.sqrt s : ℂ) * ((Real.sqrt s : ℂ) * (H *ᵥ ψ) p)
                = ((Real.sqrt s : ℂ) * (Real.sqrt s : ℂ)) * ((starRingEnd ℂ) (ψ p) * (H *ᵥ ψ) p) := by ring
              _ = (s : ℂ) * ((starRingEnd ℂ) (ψ p) * (H *ᵥ ψ) p) := by rw [hsq]
          rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rw [hz_eq, hg_homog s ψ hnorm_pos.le, ← hz_eq, hdot_scale]
        exact mul_le_mul_of_nonneg_left hψ_bound hnorm_pos.le
    have hH_val : (H * ρ).trace.re < L + ε := by
      rw [hH_tr_eq ρ hρ.1.isHermitian, hρ.2, Complex.one_re, mul_one, inv_mul_lt_iff₀ hγ_pos]
      rw [hf_split] at hc_lt
      linarith
    exact le_trans (csInf_le hD_bdd ⟨H, hH_herm, hH_feas, rfl⟩) hH_val.le

private lemma psdPower_posDef_props {α : Type*} [Fintype α] [DecidableEq α]
    (H : Matrix α α ℂ) (hH : H.PosDef) (s : ℝ) :
    (psdPower s H).IsHermitian ∧
    psdPower s H * psdPower (-s) H = 1 ∧
    psdPower (-s) H * psdPower s H = 1 ∧
    psdPower (-(1 / 2 : ℝ)) H * H * psdPower (-(1 / 2 : ℝ)) H = 1 ∧
    psdPower (1 / 2 : ℝ) H * psdPower (1 / 2 : ℝ) H = H := by
  have hHherm := hH.isHermitian
  set U : Matrix α α ℂ := (hHherm.eigenvectorUnitary : Matrix α α ℂ)
  have hU : Uᴴ * U = 1 := hHherm.eigenvectorUnitary.prop.1
  have hUU : U * Uᴴ = 1 := hHherm.eigenvectorUnitary.prop.2
  have heig_pos : ∀ i, 0 < hHherm.eigenvalues i := hH.eigenvalues_pos
  have hpow_eq : ∀ t : ℝ, psdPower t H =
      U * Matrix.diagonal (fun i => ((hHherm.eigenvalues i ^ t : ℝ) : ℂ)) * Uᴴ := by
    intro t
    unfold psdPower
    rw [dite_eq_left hHherm]
    simp only [U, Matrix.star_eq_conjTranspose]
    congr 2; ext i j
    by_cases h : i = j
    · subst h; simp [heig_pos i]
    · simp [h]
  have hmul_pow : ∀ t1 t2 : ℝ, psdPower t1 H * psdPower t2 H = psdPower (t1 + t2) H := by
    intro t1 t2
    rw [hpow_eq t1, hpow_eq t2, hpow_eq (t1 + t2)]
    calc (U * Matrix.diagonal (fun i => ((hHherm.eigenvalues i ^ t1 : ℝ) : ℂ)) * Uᴴ) *
            (U * Matrix.diagonal (fun i => ((hHherm.eigenvalues i ^ t2 : ℝ) : ℂ)) * Uᴴ)
        = U * (Matrix.diagonal (fun i => ((hHherm.eigenvalues i ^ t1 : ℝ) : ℂ)) * (Uᴴ * U) *
            Matrix.diagonal (fun i => ((hHherm.eigenvalues i ^ t2 : ℝ) : ℂ))) * Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => ((hHherm.eigenvalues i ^ t1 : ℝ) : ℂ)) *
            Matrix.diagonal (fun i => ((hHherm.eigenvalues i ^ t2 : ℝ) : ℂ))) * Uᴴ := by
            rw [hU, Matrix.mul_one]
      _ = U * Matrix.diagonal (fun i => ((hHherm.eigenvalues i ^ (t1 + t2) : ℝ) : ℂ)) * Uᴴ := by
            congr 2; ext i j
            by_cases h : i = j
            · subst h; simp [← Complex.ofReal_mul, ← Real.rpow_add (heig_pos i)]
            · simp [h]
  have hpow0 : psdPower 0 H = 1 := by
    rw [hpow_eq 0]
    have : Matrix.diagonal (fun i : α => ((hHherm.eigenvalues i ^ (0 : ℝ) : ℝ) : ℂ)) = 1 := by
      ext i j
      by_cases h : i = j
      · subst h; simp [Matrix.one_apply_eq]
      · simp [h, Matrix.one_apply_ne]
    rw [this, Matrix.mul_one, hUU]
  have hpow1 : psdPower 1 H = H := by
    rw [hpow_eq 1]
    have : Matrix.diagonal (fun i : α => ((hHherm.eigenvalues i ^ (1 : ℝ) : ℝ) : ℂ)) =
        Matrix.diagonal (fun i : α => (hHherm.eigenvalues i : ℂ)) := by
      ext i j; by_cases h : i = j <;> simp [h]
    rw [this]
    exact (herm_spectral_decomp hHherm).symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hpow_eq s]
    change (U * Matrix.diagonal (fun i => ((hHherm.eigenvalues i ^ s : ℝ) : ℂ)) * Uᴴ)ᴴ = _
    have hD : (Matrix.diagonal (fun i => ((hHherm.eigenvalues i ^ s : ℝ) : ℂ)))ᴴ =
        Matrix.diagonal (fun i => ((hHherm.eigenvalues i ^ s : ℝ) : ℂ)) := by
      ext i j
      by_cases h : i = j
      · subst h; simp [Matrix.conjTranspose_apply, Complex.conj_ofReal]
      · simp [Matrix.conjTranspose_apply, h, Ne.symm h]
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc, hD]
  · rw [hmul_pow, add_neg_cancel, hpow0]
  · rw [hmul_pow, neg_add_cancel, hpow0]
  · conv_lhs => arg 1; arg 2; rw [← hpow1]
    rw [hmul_pow, hmul_pow]
    norm_num
    exact hpow0
  · rw [hmul_pow]
    norm_num
    exact hpow1

private lemma matrix_mul_pureProj_conj {α β : Type*} [Fintype α] [Fintype β]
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

private lemma lemma71_finite {dA dB : ℕ} (r : ℝ)
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) (hr : 1 ≤ r) (hρ : IsDensityMatrix ρ) :
    concaveRoofL r ρ =
      sInf { u : ℝ | ∃ H : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ,
        H.IsHermitian ∧
        (∀ z : Fin dA × Fin dB → ℂ,
          schattenNorm r (ptraceR (pureProj z)) ≤ (star z ⬝ᵥ (H *ᵥ z)).re) ∧
        u = (H * ρ).trace.re } ∧
    (∀ H : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ,
      H.IsHermitian →
      (∀ z : Fin dA × Fin dB → ℂ,
        schattenNorm r (ptraceR (pureProj z)) ≤ (star z ⬝ᵥ (H *ᵥ z)).re) →
      H.PosDef ∧ nuR r (dualFilterStinespring H) ≤ 1) ∧
    (∀ H : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ,
      H.PosDef → nuR r (dualFilterStinespring H) ≤ 1 →
      ∀ z : Fin dA × Fin dB → ℂ,
        schattenNorm r (ptraceR (pureProj z)) ≤ (star z ⬝ᵥ (H *ᵥ z)).re) := by
  have hdA : 0 < dA := by
    by_contra h0
    have hd0 : dA = 0 := Nat.eq_zero_of_not_pos h0
    subst hd0
    have htr0 : ρ.trace = 0 := by simp [Matrix.trace]
    rw [hρ.2] at htr0; exact one_ne_zero htr0
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hg_homog : ∀ (c : ℝ) (z : Fin dA × Fin dB → ℂ), 0 ≤ c →
      schattenNorm r (ptraceR (pureProj ((Real.sqrt c : ℂ) • z))) =
        c * schattenNorm r (ptraceR (pureProj z)) := by
    intro c z hc
    have hptr : ptraceR (pureProj ((Real.sqrt c : ℂ) • z)) = (c : ℂ) • ptraceR (pureProj z) := by
      ext i j
      simp only [ptraceR, pureProj, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply, star_mul,
        Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hsq : (Real.sqrt c : ℂ) * (Real.sqrt c : ℂ) = (c : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hc]
      calc (Real.sqrt c : ℂ) * z (i, b) * ((starRingEnd ℂ) (z (j, b)) * (Real.sqrt c : ℂ))
          = ((Real.sqrt c : ℂ) * (Real.sqrt c : ℂ)) * (z (i, b) * (starRingEnd ℂ) (z (j, b))) := by ring
        _ = (c : ℂ) * (z (i, b) * (starRingEnd ℂ) (z (j, b))) := by rw [hsq]
    rw [hptr]
    exact schattenNorm_psd_smul_nonneg _ (ptraceR_pureProj_psd_trace z).1 c r hc hr
  have hdual : concaveRoofL r ρ = _ :=
    hahn_banach_concave_roof_duality (fun z => schattenNorm r (ptraceR (pureProj z)))
      (continuous_ptraceR_pureProj_schattenNorm r hr)
      (fun z => by
        rw [schattenNorm_psd_eq _ (ptraceR_pureProj_psd_trace z).1 r]
        exact Real.rpow_nonneg (Finset.sum_nonneg fun i _ =>
          Real.rpow_nonneg ((ptraceR_pureProj_psd_trace z).1.eigenvalues_nonneg i) r) _)
      (fun ψ hψ => by
        have ⟨hpsd, htr⟩ := ptraceR_pureProj_psd_trace ψ
        have htr1 : (ptraceR (pureProj ψ)).trace.re = 1 := htr.trans hψ
        simpa [htr1] using ((schatten_psd_bounds hdA _ hpsd).2.2 r hr).2)
      hg_homog ρ hρ
  refine ⟨hdual, ?_, ?_⟩
  · intro H hHherm hfeas
    have hHpd : H.PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨hHherm, fun z hz => ?_⟩
      have hnorm_pos : 0 < ∑ p : Fin dA × Fin dB, ‖z p‖ ^ 2 := by
        by_contra hle; push Not at hle
        have h0 : ∑ p, ‖z p‖ ^ 2 = 0 := le_antisymm hle (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        apply hz; ext p
        exact norm_eq_zero.1 (sq_eq_zero_iff.1
          ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1 h0 p (Finset.mem_univ p)))
      have ⟨hpsd, htr⟩ := ptraceR_pureProj_psd_trace z
      have hlb := ((schatten_psd_bounds hdA _ hpsd).2.2 r hr).1
      have hpos_lb : 0 < (1 / (dA : ℝ)) * (ptraceR (pureProj z)).trace.re := by
        rw [htr]; exact mul_pos (one_div_pos.2 (Nat.cast_pos.2 hdA)) hnorm_pos
      have hre_pos : 0 < (star z ⬝ᵥ (H *ᵥ z)).re := lt_of_lt_of_le hpos_lb (le_trans hlb (hfeas z))
      have him_zero : (star z ⬝ᵥ (H *ᵥ z)).im = 0 := by
        have hconj : star (star z ⬝ᵥ (H *ᵥ z)) = star z ⬝ᵥ (H *ᵥ z) := by
          have h1 : star (star z ⬝ᵥ (H *ᵥ z)) = star z ⬝ᵥ (Hᴴ *ᵥ z) := by
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply,
              star_sum, star_mul, star_star, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
          rw [h1, hHherm.eq]
        have := congrArg Complex.im hconj
        simp only [Complex.star_def, Complex.conj_im] at this
        linarith
      rw [Complex.lt_def]
      exact ⟨hre_pos, him_zero.symm⟩
    refine ⟨hHpd, ?_⟩
    unfold nuR
    have hV_props := psdPower_posDef_props H hHpd (-(1 / 2 : ℝ))
    have hV_herm : (dualFilterStinespring H).IsHermitian := hV_props.1
    have hVHV : dualFilterStinespring H * H * dualFilterStinespring H = 1 := hV_props.2.2.2.1
    have hne : { u : ℝ | ∃ ψ : Fin dA × Fin dB → ℂ, isUnitVec ψ ∧
        u = schattenNorm r (cpApply (dualFilterStinespring H) (pureProj ψ)) }.Nonempty := by
      have hdB : 0 < dB := by
        by_contra h0
        have hd0 : dB = 0 := Nat.eq_zero_of_not_pos h0
        subst hd0
        have htr0 : ρ.trace = 0 := by simp [Matrix.trace]
        rw [hρ.2] at htr0; exact one_ne_zero htr0
      let p0 : Fin dA × Fin dB := (⟨0, hdA⟩, ⟨0, hdB⟩)
      refine ⟨_, fun p => if p = p0 then 1 else 0, ?_, rfl⟩
      unfold isUnitVec
      rw [Finset.sum_eq_single p0] <;> simp
    refine csSup_le hne ?_
    rintro u ⟨w, hw, rfl⟩
    rw [cpApply, matrix_mul_pureProj_conj]
    set z := dualFilterStinespring H *ᵥ w
    refine le_trans (hfeas z) ?_
    have hdot : star z ⬝ᵥ (H *ᵥ z) = star w ⬝ᵥ w := by
      have h1 : star z ⬝ᵥ (H *ᵥ z) =
          star w ⬝ᵥ (((dualFilterStinespring H)ᴴ * H * dualFilterStinespring H) *ᵥ w) := by
        simp only [z, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
          Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [h1, hV_herm.eq, hVHV, Matrix.one_mulVec]
    rw [hdot, re_star_dot_eq_sum_norm_sq, hw]
  · intro H hHpd hnu z
    have hprops := psdPower_posDef_props H hHpd (1 / 2 : ℝ)
    have hHhalf_herm : (psdPower (1 / 2 : ℝ) H).IsHermitian := hprops.1
    have hinv : dualFilterStinespring H * psdPower (1 / 2 : ℝ) H = 1 := hprops.2.2.1
    have hsq : psdPower (1 / 2 : ℝ) H * psdPower (1 / 2 : ℝ) H = H := hprops.2.2.2.2
    by_cases hz : z = 0
    · subst hz
      have h0 : ptraceR (pureProj (0 : Fin dA × Fin dB → ℂ)) = 0 := by
        ext i j; simp [ptraceR, pureProj]
      rw [h0]
      have hs0 : schattenNorm r (0 : Matrix (Fin dA) (Fin dA) ℂ) = 0 := by
        rw [schattenNorm_psd_eq _ Matrix.PosSemidef.zero r]
        have hzero : ∀ i : Fin dA, (Matrix.PosSemidef.zero : (0 : Matrix (Fin dA) (Fin dA) ℂ).PosSemidef).isHermitian.eigenvalues i = 0 := by
          intro i
          have h1 := herm_eigs_multiset_eq (0 : Matrix (Fin dA) (Fin dA) ℂ) 1 (fun _ => (0 : ℝ)) (by simp) (by simp)
          have hmem : (Matrix.PosSemidef.zero : (0 : Matrix (Fin dA) (Fin dA) ℂ).PosSemidef).isHermitian.eigenvalues i ∈
              Finset.univ.val.map (fun _ : Fin dA => (0 : ℝ)) := by
            rw [← h1]
            simp only [hermEigenvalues, Matrix.isHermitian_zero, ↓reduceDIte]
            exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
          rcases Multiset.mem_map.1 hmem with ⟨_, _, heq⟩
          exact heq.symm
        simp [hzero, Real.zero_rpow hr0.ne', Real.zero_rpow (inv_ne_zero hr0.ne')]
      simp [hs0]
    · set u := psdPower (1 / 2 : ℝ) H *ᵥ z
      have hu_norm_eq : ∑ p : Fin dA × Fin dB, ‖u p‖ ^ 2 = (star z ⬝ᵥ (H *ᵥ z)).re := by
        rw [← re_star_dot_eq_sum_norm_sq]
        congr 1
        have h1 : star u ⬝ᵥ u =
            star z ⬝ᵥ (((psdPower (1 / 2 : ℝ) H)ᴴ * psdPower (1 / 2 : ℝ) H) *ᵥ z) := by
          simp only [u, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
        rw [h1, hHhalf_herm.eq, hsq]
      have hu_pos : 0 < ∑ p : Fin dA × Fin dB, ‖u p‖ ^ 2 := by
        rw [hu_norm_eq]
        exact (Complex.lt_def.1 ((Matrix.posDef_iff_dotProduct_mulVec.1 hHpd).2 hz)).1
      set c : ℝ := ∑ p : Fin dA × Fin dB, ‖u p‖ ^ 2
      set w : Fin dA × Fin dB → ℂ := ((Real.sqrt c)⁻¹ : ℂ) • u
      have hw_unit : isUnitVec w := by
        unfold isUnitVec
        simp only [w, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, norm_inv, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg c), ← Finset.mul_sum, inv_pow,
          Real.sq_sqrt hu_pos.le]
        exact inv_mul_cancel₀ hu_pos.ne'
      have hz_eq : z = (Real.sqrt c : ℂ) • (dualFilterStinespring H *ᵥ w) := by
        have h1 : dualFilterStinespring H *ᵥ u = z := by
          simp only [u, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
        simp only [w, Matrix.mulVec_smul, h1, smul_smul]
        have hs : (Real.sqrt c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hu_pos).ne'
        rw [mul_inv_cancel₀ hs, one_smul]
      have hbdd : BddAbove { v : ℝ | ∃ ψ : Fin dA × Fin dB → ℂ, isUnitVec ψ ∧
          v = schattenNorm r (cpApply (dualFilterStinespring H) (pureProj ψ)) } := by
        have hcont : Continuous (fun ψ : Fin dA × Fin dB → ℂ =>
            schattenNorm r (cpApply (dualFilterStinespring H) (pureProj ψ))) := by
          have : (fun ψ : Fin dA × Fin dB → ℂ =>
              schattenNorm r (cpApply (dualFilterStinespring H) (pureProj ψ))) =
              (fun ψ => schattenNorm r (ptraceR (pureProj (dualFilterStinespring H *ᵥ ψ)))) := by
            funext ψ; rw [cpApply, matrix_mul_pureProj_conj]
          rw [this]
          refine (continuous_ptraceR_pureProj_schattenNorm r hr).comp ?_
          rw [continuous_pi_iff]; intro p
          simp only [Matrix.mulVec, dotProduct]; fun_prop
        have hcomp : IsCompact { ψ : Fin dA × Fin dB → ℂ | isUnitVec ψ } := by
          have hcl : IsClosed { ψ : Fin dA × Fin dB → ℂ | isUnitVec ψ } :=
            isClosed_eq (continuous_finsetSum _ fun p _ => (continuous_apply p).norm.pow 2) continuous_const
          have hbd : Bornology.IsBounded { ψ : Fin dA × Fin dB → ℂ | isUnitVec ψ } := by
            rw [Metric.isBounded_iff_subset_closedBall 0]
            refine ⟨1, fun ψ hψ => ?_⟩
            rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
            intro p
            have hsq : ‖ψ p‖ ^ 2 ≤ 1 := by
              rw [← hψ]
              exact Finset.single_le_sum (f := fun q => ‖ψ q‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ p)
            nlinarith [norm_nonneg (ψ p)]
          exact Metric.isCompact_of_isClosed_isBounded hcl hbd
        have himg := (hcomp.image hcont).bddAbove
        refine himg.mono ?_
        rintro v ⟨ψ, hψ, rfl⟩
        exact ⟨ψ, hψ, rfl⟩
      have hw_le : schattenNorm r (ptraceR (pureProj (dualFilterStinespring H *ᵥ w))) ≤ 1 := by
        rw [← matrix_mul_pureProj_conj, ← cpApply]
        exact le_trans (le_csSup hbdd ⟨w, hw_unit, rfl⟩) hnu
      rw [← hu_norm_eq]
      conv_lhs => rw [hz_eq]
      rw [hg_homog c _ hu_pos.le]
      calc c * schattenNorm r (ptraceR (pureProj (dualFilterStinespring H *ᵥ w)))
          ≤ c * 1 := mul_le_mul_of_nonneg_left hw_le hu_pos.le
        _ = c := mul_one c

private lemma lemma71_infty {dA dB : ℕ}
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) (hρ : IsDensityMatrix ρ) :
    concaveRoofLInfty ρ =
      sInf { u : ℝ | ∃ H : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ,
        H.IsHermitian ∧
        (∀ z : Fin dA × Fin dB → ℂ,
          schattenInftyNorm (ptraceR (pureProj z)) ≤ (star z ⬝ᵥ (H *ᵥ z)).re) ∧
        u = (H * ρ).trace.re } ∧
    (∀ H : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ,
      H.IsHermitian →
      (∀ z : Fin dA × Fin dB → ℂ,
        schattenInftyNorm (ptraceR (pureProj z)) ≤ (star z ⬝ᵥ (H *ᵥ z)).re) →
      H.PosDef ∧ nuInfty (dualFilterStinespring H) ≤ 1) ∧
    (∀ H : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ,
      H.PosDef → nuInfty (dualFilterStinespring H) ≤ 1 →
      ∀ z : Fin dA × Fin dB → ℂ,
        schattenInftyNorm (ptraceR (pureProj z)) ≤ (star z ⬝ᵥ (H *ᵥ z)).re) := by
  have hdA : 0 < dA := by
    by_contra h0
    have hd0 : dA = 0 := Nat.eq_zero_of_not_pos h0
    subst hd0
    have htr0 : ρ.trace = 0 := by simp [Matrix.trace]
    rw [hρ.2] at htr0; exact one_ne_zero htr0
  have hg_homog : ∀ (c : ℝ) (z : Fin dA × Fin dB → ℂ), 0 ≤ c →
      schattenInftyNorm (ptraceR (pureProj ((Real.sqrt c : ℂ) • z))) =
        c * schattenInftyNorm (ptraceR (pureProj z)) := by
    intro c z hc
    have hptr : ptraceR (pureProj ((Real.sqrt c : ℂ) • z)) = (c : ℂ) • ptraceR (pureProj z) := by
      ext i j
      simp only [ptraceR, pureProj, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply, star_mul,
        Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hsq : (Real.sqrt c : ℂ) * (Real.sqrt c : ℂ) = (c : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hc]
      calc (Real.sqrt c : ℂ) * z (i, b) * ((starRingEnd ℂ) (z (j, b)) * (Real.sqrt c : ℂ))
          = ((Real.sqrt c : ℂ) * (Real.sqrt c : ℂ)) * (z (i, b) * (starRingEnd ℂ) (z (j, b))) := by ring
        _ = (c : ℂ) * (z (i, b) * (starRingEnd ℂ) (z (j, b))) := by rw [hsq]
    rw [hptr]
    exact schattenInftyNorm_psd_smul_nonneg _ (ptraceR_pureProj_psd_trace z).1 c hc
  have hdual : concaveRoofLInfty ρ = _ :=
    hahn_banach_concave_roof_duality (fun z => schattenInftyNorm (ptraceR (pureProj z)))
      continuous_ptraceR_pureProj_schattenInftyNorm
      (fun z => Real.sqrt_nonneg _)
      (fun ψ hψ => by
        have ⟨hpsd, htr⟩ := ptraceR_pureProj_psd_trace ψ
        have htr1 : (ptraceR (pureProj ψ)).trace.re = 1 := htr.trans hψ
        simpa [htr1] using (schatten_psd_bounds hdA _ hpsd).2.1)
      hg_homog ρ hρ
  refine ⟨hdual, ?_, ?_⟩
  · intro H hHherm hfeas
    have hHpd : H.PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨hHherm, fun z hz => ?_⟩
      have hnorm_pos : 0 < ∑ p : Fin dA × Fin dB, ‖z p‖ ^ 2 := by
        by_contra hle; push Not at hle
        have h0 : ∑ p, ‖z p‖ ^ 2 = 0 := le_antisymm hle (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        apply hz; ext p
        exact norm_eq_zero.1 (sq_eq_zero_iff.1
          ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1 h0 p (Finset.mem_univ p)))
      have ⟨hpsd, htr⟩ := ptraceR_pureProj_psd_trace z
      have hlb := (schatten_psd_bounds hdA _ hpsd).1
      have hpos_lb : 0 < (1 / (dA : ℝ)) * (ptraceR (pureProj z)).trace.re := by
        rw [htr]; exact mul_pos (one_div_pos.2 (Nat.cast_pos.2 hdA)) hnorm_pos
      have hre_pos : 0 < (star z ⬝ᵥ (H *ᵥ z)).re := lt_of_lt_of_le hpos_lb (le_trans hlb (hfeas z))
      have him_zero : (star z ⬝ᵥ (H *ᵥ z)).im = 0 := by
        have hconj : star (star z ⬝ᵥ (H *ᵥ z)) = star z ⬝ᵥ (H *ᵥ z) := by
          have h1 : star (star z ⬝ᵥ (H *ᵥ z)) = star z ⬝ᵥ (Hᴴ *ᵥ z) := by
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply,
              star_sum, star_mul, star_star, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
          rw [h1, hHherm.eq]
        have := congrArg Complex.im hconj
        simp only [Complex.star_def, Complex.conj_im] at this
        linarith
      rw [Complex.lt_def]
      exact ⟨hre_pos, him_zero.symm⟩
    refine ⟨hHpd, ?_⟩
    unfold nuInfty
    have hV_props := psdPower_posDef_props H hHpd (-(1 / 2 : ℝ))
    have hV_herm : (dualFilterStinespring H).IsHermitian := hV_props.1
    have hVHV : dualFilterStinespring H * H * dualFilterStinespring H = 1 := hV_props.2.2.2.1
    have hne : { u : ℝ | ∃ ψ : Fin dA × Fin dB → ℂ, isUnitVec ψ ∧
        u = schattenInftyNorm (cpApply (dualFilterStinespring H) (pureProj ψ)) }.Nonempty := by
      have hdB : 0 < dB := by
        by_contra h0
        have hd0 : dB = 0 := Nat.eq_zero_of_not_pos h0
        subst hd0
        have htr0 : ρ.trace = 0 := by simp [Matrix.trace]
        rw [hρ.2] at htr0; exact one_ne_zero htr0
      let p0 : Fin dA × Fin dB := (⟨0, hdA⟩, ⟨0, hdB⟩)
      refine ⟨_, fun p => if p = p0 then 1 else 0, ?_, rfl⟩
      unfold isUnitVec
      rw [Finset.sum_eq_single p0] <;> simp
    refine csSup_le hne ?_
    rintro u ⟨w, hw, rfl⟩
    rw [cpApply, matrix_mul_pureProj_conj]
    set z := dualFilterStinespring H *ᵥ w
    refine le_trans (hfeas z) ?_
    have hdot : star z ⬝ᵥ (H *ᵥ z) = star w ⬝ᵥ w := by
      have h1 : star z ⬝ᵥ (H *ᵥ z) =
          star w ⬝ᵥ (((dualFilterStinespring H)ᴴ * H * dualFilterStinespring H) *ᵥ w) := by
        simp only [z, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
          Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [h1, hV_herm.eq, hVHV, Matrix.one_mulVec]
    rw [hdot, re_star_dot_eq_sum_norm_sq, hw]
  · intro H hHpd hnu z
    have hprops := psdPower_posDef_props H hHpd (1 / 2 : ℝ)
    have hHhalf_herm : (psdPower (1 / 2 : ℝ) H).IsHermitian := hprops.1
    have hinv : dualFilterStinespring H * psdPower (1 / 2 : ℝ) H = 1 := hprops.2.2.1
    have hsq : psdPower (1 / 2 : ℝ) H * psdPower (1 / 2 : ℝ) H = H := hprops.2.2.2.2
    by_cases hz : z = 0
    · subst hz
      have h0 : ptraceR (pureProj (0 : Fin dA × Fin dB → ℂ)) = 0 := by
        ext i j; simp [ptraceR, pureProj]
      rw [h0]
      have hs0 : schattenInftyNorm (0 : Matrix (Fin dA) (Fin dA) ℂ) = 0 := by
        rw [schattenInftyNorm_psd_eq _ Matrix.PosSemidef.zero]
        apply le_antisymm _ zero_le_fold_max_fn
        rw [fold_max_le_iff _ le_rfl]
        intro i _
        have h1 := herm_eigs_multiset_eq (0 : Matrix (Fin dA) (Fin dA) ℂ) 1 (fun _ => (0 : ℝ)) (by simp) (by simp)
        have hmem : (Matrix.PosSemidef.zero : (0 : Matrix (Fin dA) (Fin dA) ℂ).PosSemidef).isHermitian.eigenvalues i ∈
            Finset.univ.val.map (fun _ : Fin dA => (0 : ℝ)) := by
          rw [← h1]
          simp only [hermEigenvalues, Matrix.isHermitian_zero, ↓reduceDIte]
          exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
        rcases Multiset.mem_map.1 hmem with ⟨_, _, heq⟩
        exact heq.symm.le
      simp [hs0]
    · set u := psdPower (1 / 2 : ℝ) H *ᵥ z
      have hu_norm_eq : ∑ p : Fin dA × Fin dB, ‖u p‖ ^ 2 = (star z ⬝ᵥ (H *ᵥ z)).re := by
        rw [← re_star_dot_eq_sum_norm_sq]
        congr 1
        have h1 : star u ⬝ᵥ u =
            star z ⬝ᵥ (((psdPower (1 / 2 : ℝ) H)ᴴ * psdPower (1 / 2 : ℝ) H) *ᵥ z) := by
          simp only [u, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
        rw [h1, hHhalf_herm.eq, hsq]
      have hu_pos : 0 < ∑ p : Fin dA × Fin dB, ‖u p‖ ^ 2 := by
        rw [hu_norm_eq]
        exact (Complex.lt_def.1 ((Matrix.posDef_iff_dotProduct_mulVec.1 hHpd).2 hz)).1
      set c : ℝ := ∑ p : Fin dA × Fin dB, ‖u p‖ ^ 2
      set w : Fin dA × Fin dB → ℂ := ((Real.sqrt c)⁻¹ : ℂ) • u
      have hw_unit : isUnitVec w := by
        unfold isUnitVec
        simp only [w, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, norm_inv, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg c), ← Finset.mul_sum, inv_pow,
          Real.sq_sqrt hu_pos.le]
        exact inv_mul_cancel₀ hu_pos.ne'
      have hz_eq : z = (Real.sqrt c : ℂ) • (dualFilterStinespring H *ᵥ w) := by
        have h1 : dualFilterStinespring H *ᵥ u = z := by
          simp only [u, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
        simp only [w, Matrix.mulVec_smul, h1, smul_smul]
        have hs : (Real.sqrt c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hu_pos).ne'
        rw [mul_inv_cancel₀ hs, one_smul]
      have hbdd : BddAbove { v : ℝ | ∃ ψ : Fin dA × Fin dB → ℂ, isUnitVec ψ ∧
          v = schattenInftyNorm (cpApply (dualFilterStinespring H) (pureProj ψ)) } := by
        have hcont : Continuous (fun ψ : Fin dA × Fin dB → ℂ =>
            schattenInftyNorm (cpApply (dualFilterStinespring H) (pureProj ψ))) := by
          have : (fun ψ : Fin dA × Fin dB → ℂ =>
              schattenInftyNorm (cpApply (dualFilterStinespring H) (pureProj ψ))) =
              (fun ψ => schattenInftyNorm (ptraceR (pureProj (dualFilterStinespring H *ᵥ ψ)))) := by
            funext ψ; rw [cpApply, matrix_mul_pureProj_conj]
          rw [this]
          refine continuous_ptraceR_pureProj_schattenInftyNorm.comp ?_
          rw [continuous_pi_iff]; intro p
          simp only [Matrix.mulVec, dotProduct]; fun_prop
        have hcomp : IsCompact { ψ : Fin dA × Fin dB → ℂ | isUnitVec ψ } := by
          have hcl : IsClosed { ψ : Fin dA × Fin dB → ℂ | isUnitVec ψ } :=
            isClosed_eq (continuous_finsetSum _ fun p _ => (continuous_apply p).norm.pow 2) continuous_const
          have hbd : Bornology.IsBounded { ψ : Fin dA × Fin dB → ℂ | isUnitVec ψ } := by
            rw [Metric.isBounded_iff_subset_closedBall 0]
            refine ⟨1, fun ψ hψ => ?_⟩
            rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
            intro p
            have hsq : ‖ψ p‖ ^ 2 ≤ 1 := by
              rw [← hψ]
              exact Finset.single_le_sum (f := fun q => ‖ψ q‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ p)
            nlinarith [norm_nonneg (ψ p)]
          exact Metric.isCompact_of_isClosed_isBounded hcl hbd
        have himg := (hcomp.image hcont).bddAbove
        refine himg.mono ?_
        rintro v ⟨ψ, hψ, rfl⟩
        exact ⟨ψ, hψ, rfl⟩
      have hw_le : schattenInftyNorm (ptraceR (pureProj (dualFilterStinespring H *ᵥ w))) ≤ 1 := by
        rw [← matrix_mul_pureProj_conj, ← cpApply]
        exact le_trans (le_csSup hbdd ⟨w, hw_unit, rfl⟩) hnu
      rw [← hu_norm_eq]
      conv_lhs => rw [hz_eq]
      rw [hg_homog c _ hu_pos.le]
      calc c * schattenInftyNorm (ptraceR (pureProj (dualFilterStinespring H *ᵥ w)))
          ≤ c * 1 := mul_le_mul_of_nonneg_left hw_le hu_pos.le
        _ = c := mul_one c

end HahnBanachDuality

section SeparableFidelity

private lemma psdPower_half_props {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (hA : A.PosSemidef) :
    (psdPower (1 / 2 : ℝ) A).IsHermitian ∧
    psdPower (1 / 2 : ℝ) A * psdPower (1 / 2 : ℝ) A = A ∧
    (psdPower (1 / 2 : ℝ) A).PosSemidef := by
  have hAherm := hA.isHermitian
  set U : Matrix α α ℂ := (hAherm.eigenvectorUnitary : Matrix α α ℂ)
  have hU : Uᴴ * U = 1 := hAherm.eigenvectorUnitary.prop.1
  have hnn : ∀ i, 0 ≤ hAherm.eigenvalues i := hA.eigenvalues_nonneg
  have hpow : psdPower (1 / 2 : ℝ) A =
      U * Matrix.diagonal (fun i => ((Real.sqrt (hAherm.eigenvalues i) : ℝ) : ℂ)) * Uᴴ := by
    unfold psdPower
    rw [dite_eq_left hAherm]
    simp only [U, Matrix.star_eq_conjTranspose]
    congr 2; ext i j
    by_cases h : i = j
    · subst h
      simp only [Matrix.diagonal_apply_eq]
      congr 1
      by_cases hpos : 0 < hAherm.eigenvalues i
      · rw [ite_eq_left hpos, Real.sqrt_eq_rpow]
      · have h0 : hAherm.eigenvalues i = 0 := le_antisymm (not_lt.1 hpos) (hnn i)
        simp [h0]
    · simp [h]
  have hherm : (psdPower (1 / 2 : ℝ) A).IsHermitian := by
    rw [hpow]
    change (U * Matrix.diagonal (fun i => ((Real.sqrt (hAherm.eigenvalues i) : ℝ) : ℂ)) * Uᴴ)ᴴ = _
    have hD : (Matrix.diagonal (fun i => ((Real.sqrt (hAherm.eigenvalues i) : ℝ) : ℂ)))ᴴ =
        Matrix.diagonal (fun i => ((Real.sqrt (hAherm.eigenvalues i) : ℝ) : ℂ)) := by
      ext i j
      by_cases h : i = j
      · subst h; simp [Matrix.conjTranspose_apply, Complex.conj_ofReal]
      · simp [Matrix.conjTranspose_apply, h, Ne.symm h]
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc, hD]
  have hsq : psdPower (1 / 2 : ℝ) A * psdPower (1 / 2 : ℝ) A = A := by
    rw [hpow]
    calc (U * Matrix.diagonal (fun i => ((Real.sqrt (hAherm.eigenvalues i) : ℝ) : ℂ)) * Uᴴ) *
            (U * Matrix.diagonal (fun i => ((Real.sqrt (hAherm.eigenvalues i) : ℝ) : ℂ)) * Uᴴ)
        = U * (Matrix.diagonal (fun i => ((Real.sqrt (hAherm.eigenvalues i) : ℝ) : ℂ)) *
            (Uᴴ * U) *
            Matrix.diagonal (fun i => ((Real.sqrt (hAherm.eigenvalues i) : ℝ) : ℂ))) * Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => (hAherm.eigenvalues i : ℂ)) * Uᴴ := by
            rw [hU, Matrix.mul_one]
            congr 2; ext i j
            by_cases h : i = j
            · subst h
              simp [← Complex.ofReal_mul, Real.mul_self_sqrt (hnn i)]
            · simp [h]
      _ = A := (herm_spectral_decomp hAherm).symm
  have hpsd : (psdPower (1 / 2 : ℝ) A).PosSemidef := by
    set R : Matrix α α ℂ :=
      U * Matrix.diagonal (fun i => ((Real.sqrt (Real.sqrt (hAherm.eigenvalues i)) : ℝ) : ℂ)) * Uᴴ
    have hR_herm : R.IsHermitian := by
      change (U * _ * Uᴴ)ᴴ = _
      have hD : (Matrix.diagonal (fun i => ((Real.sqrt (Real.sqrt (hAherm.eigenvalues i)) : ℝ) : ℂ)))ᴴ =
          Matrix.diagonal (fun i => ((Real.sqrt (Real.sqrt (hAherm.eigenvalues i)) : ℝ) : ℂ)) := by
        ext i j
        by_cases h : i = j
        · subst h; simp
        · simp [Matrix.conjTranspose_apply, h, Ne.symm h]
      simp [Matrix.conjTranspose_mul, Matrix.mul_assoc, hD]
      rw [← Matrix.mul_assoc]
    have hRR : R * Rᴴ = psdPower (1 / 2 : ℝ) A := by
      rw [hR_herm.eq, hpow]
      calc (U * Matrix.diagonal (fun i => ((Real.sqrt (Real.sqrt (hAherm.eigenvalues i)) : ℝ) : ℂ)) * Uᴴ) *
              (U * Matrix.diagonal (fun i => ((Real.sqrt (Real.sqrt (hAherm.eigenvalues i)) : ℝ) : ℂ)) * Uᴴ)
          = U * (Matrix.diagonal (fun i => ((Real.sqrt (Real.sqrt (hAherm.eigenvalues i)) : ℝ) : ℂ)) *
              (Uᴴ * U) *
              Matrix.diagonal (fun i => ((Real.sqrt (Real.sqrt (hAherm.eigenvalues i)) : ℝ) : ℂ))) * Uᴴ := by
              simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => ((Real.sqrt (hAherm.eigenvalues i) : ℝ) : ℂ)) * Uᴴ := by
              rw [hU, Matrix.mul_one]
              congr 2; ext i j
              by_cases h : i = j
              · subst h; simp [← Complex.ofReal_mul, Real.mul_self_sqrt (Real.sqrt_nonneg _)]
              · simp [h]
    rw [← hRR]
    exact psd_mul_conj_self R
  exact ⟨hherm, hsq, hpsd⟩

/-- SVD trace-norm characterization: for any rectangular matrix `A : Matrix α β ℂ`,
1. `‖A‖_1 = ∑_j √λ_j(Aᴴ A)`;
2. There exist orthonormal vectors `u_j` (on `{j | λ_j > 0}`) and `v_j` (columns of `U_B`) such that
   `A = ∑_{λ_j > 0} √λ_j |u_j⟩⟨v_j|` and `‖A‖_1 = Tr(V_isoᴴ * A)` where `V_iso * V_isoᴴ = ∑_{λ_j > 0} |u_j⟩⟨u_j|`;
3. For any `W : Matrix α β ℂ` with `Wᴴ * W ≤ 1` (i.e. `∀ v, ‖W v‖² ≤ ‖v‖²`), `‖(Wᴴ * A).trace‖ ≤ ‖A‖_1`;
4. `‖A‖_1 = ‖Aᴴ‖_1`, so `X * Xᴴ = Y * Yᴴ → ‖X‖_1 = ‖Y‖_1`. -/
lemma svd_trace_norm_repr {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Matrix α β ℂ) :
    let hAA := (Matrix.posSemidef_conjTranspose_mul_self A)
    let U : Matrix β β ℂ := (hAA.isHermitian.eigenvectorUnitary : Matrix β β ℂ)
    let lam : β → ℝ := hAA.isHermitian.eigenvalues
    let v : β → β → ℂ := fun j k => U k j
    let u : β → α → ℂ := fun j =>
      if 0 < lam j then ((Real.sqrt (lam j))⁻¹ : ℂ) • (A *ᵥ v j) else 0
    schattenNorm 1 A = ∑ j : β, Real.sqrt (lam j) ∧
    (∀ j1 j2 : β, 0 < lam j1 → 0 < lam j2 →
      star (u j1) ⬝ᵥ u j2 = if j1 = j2 then 1 else 0) ∧
    (∀ p : α, ∀ k : β,
      A p k = ∑ j : β, ((Real.sqrt (lam j) : ℝ) : ℂ) * u j p * star (v j k)) ∧
    (∀ W : Matrix α β ℂ,
      (∀ x : β → ℂ, (star (W *ᵥ x) ⬝ᵥ (W *ᵥ x)).re ≤ (star x ⬝ᵥ x).re) →
      ‖(Wᴴ * A).trace‖ ≤ schattenNorm 1 A) := by
  intro hAA U lam v u
  have hU : Uᴴ * U = 1 := hAA.isHermitian.eigenvectorUnitary.prop.1
  have hUU : U * Uᴴ = 1 := hAA.isHermitian.eigenvectorUnitary.prop.2
  have hnn : ∀ j, 0 ≤ lam j := hAA.eigenvalues_nonneg
  have hnorm1 : schattenNorm 1 A = ∑ j : β, Real.sqrt (lam j) := by
    unfold schattenNorm
    simp only [hermEigenvalues, hAA.isHermitian, ↓reduceDIte, div_one, Real.rpow_one]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [max_eq_right (hnn j), ← Real.sqrt_eq_rpow]
  have hv_eig : ∀ j : β, (Aᴴ * A) *ᵥ v j = (lam j : ℂ) • v j := by
    intro j
    have hspec := herm_spectral_decomp hAA.isHermitian
    have h1 : (Aᴴ * A) *ᵥ v j =
        (U * Matrix.diagonal (fun i => (lam i : ℂ)) * (Uᴴ * U)) *ᵥ (Pi.single j 1) := by
      have hv_col : v j = U *ᵥ Pi.single j 1 := by
        ext k; simp [v, Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hv_col]
      conv_lhs => rw [hspec]
      simp only [U, lam, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [h1, hU, Matrix.mul_one]
    ext k
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Pi.single_apply,
      Pi.smul_apply, smul_eq_mul, v]
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte, mul_one]
      rw [Finset.sum_eq_single j]
      · simp [mul_comm]
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hv_ortho : ∀ j1 j2 : β, star (v j1) ⬝ᵥ v j2 = if j1 = j2 then 1 else 0 := by
    intro j1 j2
    have h := congrFun (congrFun hU j1) j2
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, dotProduct, v] using h
  have hAv_ortho : ∀ j1 j2 : β,
      star (A *ᵥ v j1) ⬝ᵥ (A *ᵥ v j2) = if j1 = j2 then (lam j2 : ℂ) else 0 := by
    intro j1 j2
    have h1 : star (A *ᵥ v j1) ⬝ᵥ (A *ᵥ v j2) = star (v j1) ⬝ᵥ ((Aᴴ * A) *ᵥ v j2) := by
      simp only [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
    rw [h1, hv_eig j2, dotProduct_smul, smul_eq_mul, hv_ortho j1 j2]
    by_cases h : j1 = j2 <;> simp [h]
  have hu_ortho : ∀ j1 j2 : β, 0 < lam j1 → 0 < lam j2 →
      star (u j1) ⬝ᵥ u j2 = if j1 = j2 then 1 else 0 := by
    intro j1 j2 h1 h2
    simp only [u, ite_eq_left h1, ite_eq_left h2]
    have hdot :
        star (((Real.sqrt (lam j1))⁻¹ : ℂ) • (A *ᵥ v j1)) ⬝ᵥ
          (((Real.sqrt (lam j2))⁻¹ : ℂ) • (A *ᵥ v j2)) =
        ((Real.sqrt (lam j1))⁻¹ : ℂ) * ((Real.sqrt (lam j2))⁻¹ : ℂ) *
          (star (A *ᵥ v j1) ⬝ᵥ (A *ᵥ v j2)) := by
      simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul,
        star_inv₀, Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hdot, hAv_ortho j1 j2]
    by_cases h : j1 = j2
    · subst h
      simp only [↓reduceIte]
      have hs : (Real.sqrt (lam j1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 h1).ne'
      have hsq : (Real.sqrt (lam j1) : ℂ) * (Real.sqrt (lam j1) : ℂ) = (lam j1 : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt h1.le]
      rw [← hsq]; field_simp [hs]
    · simp [h]
  have hAv_zero : ∀ j : β, lam j = 0 → A *ᵥ v j = 0 := by
    intro j h0
    have hsum : ∑ p : α, ‖(A *ᵥ v j) p‖ ^ 2 = 0 := by
      rw [← re_star_dot_eq_sum_norm_sq, hAv_ortho j j]
      simp [h0]
    ext p
    have hp := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1 hsum p (Finset.mem_univ p)
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 hp)
  have hA_svd : ∀ p : α, ∀ k : β,
      A p k = ∑ j : β, ((Real.sqrt (lam j) : ℝ) : ℂ) * u j p * star (v j k) := by
    intro p k
    have h1 : A p k = ∑ j : β, (A *ᵥ v j) p * star (v j k) := by
      simp only [Matrix.mulVec, dotProduct, v, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hcomp : ∀ l : β, ∑ j : β, A p l * U l j * star (U k j) =
          if l = k then A p l else 0 := by
        intro l
        have hUU_lk := congrFun (congrFun hUU l) k
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hUU_lk
        calc ∑ j : β, A p l * U l j * star (U k j)
            = A p l * ∑ j : β, U l j * star (U k j) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          _ = A p l * (if l = k then 1 else 0) := by rw [hUU_lk]
          _ = if l = k then A p l else 0 := by by_cases h : l = k <;> simp [h]
      simp_rw [hcomp]
      simp
    rw [h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases eq_or_lt_of_le (hnn j) with h0 | hpos
    · rw [hAv_zero j h0.symm]; simp [← h0]
    · simp only [u, ite_eq_left hpos, Pi.smul_apply, smul_eq_mul]
      have hs : (Real.sqrt (lam j) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hpos).ne'
      field_simp [hs]
  refine ⟨hnorm1, hu_ortho, hA_svd, ?_⟩
  intro W hW
  rw [hnorm1]
  have htr : (Wᴴ * A).trace =
      ∑ j : β, ((Real.sqrt (lam j) : ℝ) : ℂ) * (star (W *ᵥ v j) ⬝ᵥ u j) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul]
    simp_rw [hA_svd]
    calc ∑ k : β, ∑ p : α, star (W p k) * ∑ j : β, (Real.sqrt (lam j) : ℂ) * u j p * star (v j k)
        = ∑ j : β, (Real.sqrt (lam j) : ℂ) *
            ∑ p : α, (∑ k : β, star (W p k) * star (v j k)) * u j p := by
          conv_lhs =>
            arg 2; ext k; arg 2; ext p; rw [Finset.mul_sum]
          conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = _ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          congr 1
          refine Finset.sum_congr rfl fun p _ => ?_
          congr 1
          refine Finset.sum_congr rfl fun k _ => by ring
  rw [htr]
  calc ‖∑ j : β, ((Real.sqrt (lam j) : ℝ) : ℂ) * (star (W *ᵥ v j) ⬝ᵥ u j)‖
      ≤ ∑ j : β, ‖((Real.sqrt (lam j) : ℝ) : ℂ) * (star (W *ᵥ v j) ⬝ᵥ u j)‖ := norm_sum_le _ _
    _ ≤ ∑ j : β, Real.sqrt (lam j) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        rcases eq_or_lt_of_le (hnn j) with h0 | hpos
        · simp [← h0]
        · have hcs : ‖star (W *ᵥ v j) ⬝ᵥ u j‖ ≤ 1 := by
            have h1 : ‖star (W *ᵥ v j) ⬝ᵥ u j‖ ^ 2 ≤
                (∑ p : α, ‖(W *ᵥ v j) p‖ ^ 2) * (∑ p : α, ‖u j p‖ ^ 2) := by
              have hle : ‖star (W *ᵥ v j) ⬝ᵥ u j‖ ≤ ∑ p : α, ‖(W *ᵥ v j) p‖ * ‖u j p‖ := by
                calc ‖∑ p : α, star ((W *ᵥ v j) p) * u j p‖
                    ≤ ∑ p : α, ‖star ((W *ᵥ v j) p) * u j p‖ := norm_sum_le _ _
                  _ = ∑ p : α, ‖(W *ᵥ v j) p‖ * ‖u j p‖ := by
                      refine Finset.sum_congr rfl fun p _ => by rw [norm_mul, norm_star]
              have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
              exact le_trans hsq (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _)
            have hu1 : ∑ p : α, ‖u j p‖ ^ 2 = 1 := by
              rw [← re_star_dot_eq_sum_norm_sq, hu_ortho j j hpos hpos]; simp
            have hW1 : ∑ p : α, ‖(W *ᵥ v j) p‖ ^ 2 ≤ 1 := by
              rw [← re_star_dot_eq_sum_norm_sq]
              refine le_trans (hW (v j)) ?_
              rw [hv_ortho j j]; simp
            rw [hu1, mul_one] at h1
            nlinarith [norm_nonneg (star (W *ᵥ v j) ⬝ᵥ u j)]
          calc Real.sqrt (lam j) * ‖star (W *ᵥ v j) ⬝ᵥ u j‖
              ≤ Real.sqrt (lam j) * 1 := mul_le_mul_of_nonneg_left hcs (Real.sqrt_nonneg _)
            _ = Real.sqrt (lam j) := mul_one _

private lemma posSemidef_finset_sum {α κ : Type*} [Fintype α] [DecidableEq α] [DecidableEq κ]
    (s : Finset κ) (f : κ → Matrix α α ℂ) (hf : ∀ k ∈ s, (f k).PosSemidef) :
    (∑ k ∈ s, f k).PosSemidef := by
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

private lemma schattenNorm_one_le_conjTranspose {γ δ : Type*} [Fintype γ] [Fintype δ]
    [DecidableEq γ] [DecidableEq δ] (X : Matrix γ δ ℂ) :
    schattenNorm 1 X ≤ schattenNorm 1 Xᴴ := by
  have hsvd := svd_trace_norm_repr X
  set hXX := Matrix.posSemidef_conjTranspose_mul_self X
  set U : Matrix δ δ ℂ := (hXX.isHermitian.eigenvectorUnitary : Matrix δ δ ℂ)
  have hU_ortho : Uᴴ * U = 1 := hXX.isHermitian.eigenvectorUnitary.prop.1
  set lam : δ → ℝ := hXX.isHermitian.eigenvalues
  set v : δ → δ → ℂ := fun j k => U k j
  set u : δ → γ → ℂ := fun j =>
    if 0 < lam j then ((Real.sqrt (lam j))⁻¹ : ℂ) • (X *ᵥ v j) else 0
  set Viso : Matrix δ γ ℂ := fun k p => ∑ j : δ, if 0 < lam j then v j k * star (u j p) else 0
  have hv_dot : ∀ j1 j2 : δ, ∑ k : δ, star (v j1 k) * v j2 k = if j1 = j2 then 1 else 0 := by
    intro j1 j2
    have h := congrFun (congrFun hU_ortho j1) j2
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, v] using h
  have hV_contr : ∀ x : γ → ℂ, (star (Viso *ᵥ x) ⬝ᵥ (Viso *ᵥ x)).re ≤ (star x ⬝ᵥ x).re := by
    intro x
    have hVV : Visoᴴ * Viso = ∑ j : δ, if 0 < lam j then pureProj (u j) else 0 := by
      ext p q
      rw [Matrix.mul_apply]
      simp only [Matrix.conjTranspose_apply, Matrix.sum_apply]
      simp only [Viso, star_sum, Finset.sum_mul, Finset.mul_sum]
      conv_lhs =>
        arg 2; ext k
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j1 _ => ?_
      rw [Finset.sum_comm]
      by_cases h1 : 0 < lam j1
      · rw [ite_eq_left h1]
        rw [Finset.sum_eq_single j1]
        · calc ∑ k : δ,
                star (if 0 < lam j1 then v j1 k * star (u j1 p) else 0) *
                  (if 0 < lam j1 then v j1 k * star (u j1 q) else 0)
              = (∑ k : δ, star (v j1 k) * v j1 k) * (u j1 p * star (u j1 q)) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun k _ => by
                  simp only [ite_eq_left h1, star_mul, star_star]; ring
            _ = pureProj (u j1) p q := by rw [hv_dot j1 j1, ite_eq_left rfl, one_mul]; rfl
        · intro j2 _ hj2
          by_cases h2 : 0 < lam j2
          · calc ∑ k : δ,
                  star (if 0 < lam j1 then v j1 k * star (u j1 p) else 0) *
                    (if 0 < lam j2 then v j2 k * star (u j2 q) else 0)
                = (∑ k : δ, star (v j1 k) * v j2 k) * (u j1 p * star (u j2 q)) := by
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun k _ => by
                    simp only [ite_eq_left h1, ite_eq_left h2, star_mul, star_star]; ring
              _ = 0 := by rw [hv_dot j1 j2, ite_eq_right (Ne.symm hj2), zero_mul]
          · refine Finset.sum_eq_zero fun k _ => by rw [ite_eq_right h2, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_right h1]
        exact Finset.sum_eq_zero fun j2 _ => Finset.sum_eq_zero fun k _ => by
          rw [ite_eq_right h1, star_zero, zero_mul]
    have hP_herm : (Visoᴴ * Viso).IsHermitian := by
      change (Visoᴴ * Viso)ᴴ = _; simp [Matrix.conjTranspose_mul]
    have hP_sq : (Visoᴴ * Viso) * (Visoᴴ * Viso) = Visoᴴ * Viso := by
      rw [hVV, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j1 _ => ?_
      rw [Finset.mul_sum]
      by_cases h1 : 0 < lam j1
      · rw [ite_eq_left h1]
        rw [Finset.sum_eq_single j1]
        · rw [ite_eq_left h1]
          ext p q; simp only [Matrix.mul_apply, pureProj]
          calc ∑ r : γ, u j1 p * star (u j1 r) * (u j1 r * star (u j1 q))
              = u j1 p * (star (u j1) ⬝ᵥ u j1) * star (u j1 q) := by
                simp only [dotProduct, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun r _ => by ring
            _ = u j1 p * star (u j1 q) := by rw [hsvd.2.1 j1 j1 h1 h1]; simp
        · intro j2 _ hj2
          by_cases h2 : 0 < lam j2
          · rw [ite_eq_left h2]
            ext p q; simp only [Matrix.mul_apply, pureProj, Matrix.zero_apply]
            calc ∑ r : γ, u j1 p * star (u j1 r) * (u j2 r * star (u j2 q))
                = u j1 p * (star (u j1) ⬝ᵥ u j2) * star (u j2 q) := by
                  simp only [dotProduct, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun r _ => by ring
              _ = 0 := by rw [hsvd.2.1 j1 j2 h1 h2, ite_eq_right (Ne.symm hj2)]; simp
          · rw [ite_eq_right h2, Matrix.mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_right h1]; simp
    have hdiff : (star x ⬝ᵥ x).re - (star (Viso *ᵥ x) ⬝ᵥ (Viso *ᵥ x)).re =
        ∑ p : γ, ‖((1 - Visoᴴ * Viso) *ᵥ x) p‖ ^ 2 := by
      rw [← re_star_dot_eq_sum_norm_sq]
      have h1 : star ((1 - Visoᴴ * Viso) *ᵥ x) ⬝ᵥ ((1 - Visoᴴ * Viso) *ᵥ x) =
          star x ⬝ᵥ (((1 - Visoᴴ * Viso)ᴴ * (1 - Visoᴴ * Viso)) *ᵥ x) := by
        simp only [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
      have hQ_herm : (1 - Visoᴴ * Viso).IsHermitian := by
        change (1 - Visoᴴ * Viso)ᴴ = _; rw [Matrix.conjTranspose_sub, hP_herm.eq]; simp
      have hQ_sq : (1 - Visoᴴ * Viso) * (1 - Visoᴴ * Viso) = 1 - Visoᴴ * Viso := by
        rw [sub_mul, one_mul, mul_sub, mul_one, hP_sq]; abel
      rw [h1, hQ_herm.eq, hQ_sq, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re]
      congr 2
      simp only [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
    have hnn : 0 ≤ ∑ p : γ, ‖((1 - Visoᴴ * Viso) *ᵥ x) p‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have htr_eq : (Visoᴴ * Xᴴ).trace = ((schattenNorm 1 X : ℝ) : ℂ) := by
    rw [hsvd.1]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp only [Viso, star_sum]
    have hstep : ∀ p : γ, ∀ k : δ,
        star (X p k) = ∑ j : δ, ((Real.sqrt (lam j) : ℝ) : ℂ) * star (u j p) * v j k := by
      intro p k
      rw [hsvd.2.2.1 p k, star_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change star (((Real.sqrt (lam j) : ℝ) : ℂ) * u j p * star (v j k)) = _
      simp only [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
      ring
    simp_rw [hstep]
    have hre :
        ∑ p : γ, ∑ k : δ,
          (∑ j : δ, star (if 0 < lam j then v j k * star (u j p) else 0)) *
            (∑ j' : δ, (Real.sqrt (lam j') : ℂ) * star (u j' p) * v j' k) =
        ∑ j : δ, ∑ j' : δ,
          (Real.sqrt (lam j') : ℂ) *
            (if 0 < lam j then (star (u j') ⬝ᵥ u j) * (star (v j) ⬝ᵥ v j') else 0) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      have hswap : ∀ f : γ → δ → δ → δ → ℂ,
          ∑ p, ∑ k, ∑ j, ∑ j', f p k j j' = ∑ j, ∑ j', ∑ p, ∑ k, f p k j j' := by
        intro f
        have h1 : ∀ g : δ → δ → δ → ℂ, ∑ k, ∑ j, ∑ j', g k j j' = ∑ j, ∑ j', ∑ k, g k j j' := fun g => by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
        conv_lhs => arg 2; ext p; rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
      rw [hswap]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
      by_cases hj : 0 < lam j
      · rw [ite_eq_left hj]
        simp only [dotProduct, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun k _ => ?_
        simp only [ite_eq_left hj, star_mul, star_star]; ring
      · rw [ite_eq_right hj, mul_zero]
        exact Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun k _ => by
          rw [ite_eq_right hj, star_zero, zero_mul]
    rw [hre, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : 0 < lam j
    · rw [Finset.sum_eq_single j]
      · rw [ite_eq_left hj, hsvd.2.1 j j hj hj]
        have hv1 : star (v j) ⬝ᵥ v j = 1 := by
          simpa [dotProduct, Pi.star_apply] using hv_dot j j
        rw [hv1, ite_eq_left rfl]; simp [lam]
      · intro j' _ hj'
        rw [ite_eq_left hj]
        have hv0 : star (v j) ⬝ᵥ v j' = 0 := by
          simpa [dotProduct, Pi.star_apply, Ne.symm hj'] using hv_dot j j'
        rw [hv0]; simp
      · intro h; exact absurd (Finset.mem_univ _) h
    · have h0 : lam j = 0 := le_antisymm (not_lt.1 hj) (hXX.eigenvalues_nonneg j)
      have hterm0 : ∀ j' : δ, (Real.sqrt (lam j') : ℂ) *
          (if 0 < lam j then (star (u j') ⬝ᵥ u j) * (star (v j) ⬝ᵥ v j') else 0) = 0 := fun j' => by
        rw [ite_eq_right hj, mul_zero]
      simp_rw [hterm0]
      rw [Finset.sum_const_zero]
      change 0 = (Real.sqrt (lam j) : ℂ)
      simp [h0]
  have hbound := (svd_trace_norm_repr Xᴴ).2.2.2 Viso hV_contr
  rw [htr_eq, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by rw [hsvd.1]; exact Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)] at hbound
  exact hbound

private lemma schattenNorm_one_conjTranspose {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Matrix α β ℂ) :
    schattenNorm 1 A = schattenNorm 1 Aᴴ :=
  le_antisymm (schattenNorm_one_le_conjTranspose A)
    (by simpa using schattenNorm_one_le_conjTranspose Aᴴ)

private lemma schattenNorm_one_eq_of_mul_conj_eq {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (X : Matrix α β ℂ) (Y : Matrix α γ ℂ) (h : X * Xᴴ = Y * Yᴴ) :
    schattenNorm 1 X = schattenNorm 1 Y := by
  rw [schattenNorm_one_conjTranspose X, schattenNorm_one_conjTranspose Y]
  unfold schattenNorm
  simp only [Matrix.conjTranspose_conjTranspose, h]

private lemma prodVec_inner_le_schattenInfty {dA dB : ℕ}
    (ψ : Fin dA × Fin dB → ℂ) (a : Fin dA → ℂ) (b : Fin dB → ℂ)
    (ha : isUnitVec a) (hb : isUnitVec b) :
    ‖star ψ ⬝ᵥ (fun p => a p.1 * b p.2)‖ ^ 2 ≤ schattenInftyNorm (ptraceR (pureProj ψ)) := by
  -- Define vector w : Fin dB → ℂ := fun j => ∑ i, star (ψ (i, j)) * a i
  -- Wait: ⟨ψ | a ⊗ b⟩ = ∑_j b j * (∑_i star (ψ (i, j)) * a i)
  -- By Cauchy-Schwarz in j: |⟨ψ | a ⊗ b⟩|^2 ≤ (∑_j |b j|^2) * ∑_j |∑_i star (ψ (i, j)) * a i|^2
  -- And ∑_j |∑_i star (ψ (i, j)) * a i|^2 = ⟨a | ptraceR (pureProj ψ) | a⟩ ≤ ‖ptraceR (pureProj ψ)‖_∞!
  set w : Fin dB → ℂ := fun j => ∑ i : Fin dA, star (ψ (i, j)) * a i
  have hdot : star ψ ⬝ᵥ (fun p => a p.1 * b p.2) = ∑ j : Fin dB, w j * b j := by
    simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, w, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have hcs : ‖star ψ ⬝ᵥ (fun p => a p.1 * b p.2)‖ ^ 2 ≤ ∑ j : Fin dB, ‖w j‖ ^ 2 := by
    rw [hdot]
    have h1 : ‖∑ j : Fin dB, w j * b j‖ ≤ ∑ j : Fin dB, ‖w j‖ * ‖b j‖ :=
      le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j _ => (norm_mul _ _).le)
    have h2 := le_trans (pow_le_pow_left₀ (norm_nonneg _) h1 2)
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖w j‖) (fun j => ‖b j‖))
    rwa [hb, mul_one] at h2
  have hray : ∑ j : Fin dB, ‖w j‖ ^ 2 = (star a ⬝ᵥ (ptraceR (pureProj ψ) *ᵥ a)).re := by
    rw [← re_star_dot_eq_sum_norm_sq w]
    congr 1
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, ptraceR, pureProj, w, star_sum, star_mul,
      star_star, Finset.sum_mul, Finset.mul_sum]
    conv_rhs =>
      arg 2; ext i1
      rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i1 _ => Finset.sum_congr rfl fun i2 _ => by ring
  refine le_trans hcs ?_
  rw [hray]
  have hpsd := (ptraceR_pureProj_psd_trace ψ).1
  have hAherm := hpsd.isHermitian
  set U : Matrix (Fin dA) (Fin dA) ℂ := (hAherm.eigenvectorUnitary : Matrix (Fin dA) (Fin dA) ℂ)
  have hUU : U * Uᴴ = 1 := hAherm.eigenvectorUnitary.prop.2
  rw [schattenInftyNorm_psd_eq _ hpsd]
  set wa : Fin dA → ℂ := Uᴴ *ᵥ a
  have hwa : ∑ i : Fin dA, ‖wa i‖ ^ 2 = 1 := by
    have hdot' : (star wa ⬝ᵥ wa).re = (star a ⬝ᵥ a).re := by
      have h1 : star wa ⬝ᵥ wa = star a ⬝ᵥ ((U * Uᴴ) *ᵥ a) := by
        simp only [wa, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
          Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
      rw [h1, hUU, Matrix.one_mulVec]
    rw [← re_star_dot_eq_sum_norm_sq wa, hdot', re_star_dot_eq_sum_norm_sq a]
    exact ha
  have hray_eq : (star a ⬝ᵥ (ptraceR (pureProj ψ) *ᵥ a)).re =
      ∑ i : Fin dA, hAherm.eigenvalues i * ‖wa i‖ ^ 2 := by
    have h1 : star a ⬝ᵥ (ptraceR (pureProj ψ) *ᵥ a) =
        star wa ⬝ᵥ (Matrix.diagonal (fun i => (hAherm.eigenvalues i : ℂ)) *ᵥ wa) := by
      conv_lhs => rw [herm_spectral_decomp hAherm]
      simp only [wa, U, Matrix.mulVec_mulVec, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
        Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
      rw [Matrix.mul_assoc]
    rw [h1]
    simp only [dotProduct, Pi.star_apply, Matrix.mulVec_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hc : star (wa i) * wa i = ((‖wa i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc (star (wa i) * ((hAherm.eigenvalues i : ℂ) * wa i)).re
        = ((hAherm.eigenvalues i : ℂ) * (star (wa i) * wa i)).re := by ring_nf
      _ = ((hAherm.eigenvalues i * ‖wa i‖ ^ 2 : ℝ) : ℂ).re := by rw [hc]; push_cast; ring_nf
      _ = hAherm.eigenvalues i * ‖wa i‖ ^ 2 := Complex.ofReal_re _
  rw [hray_eq]
  calc ∑ i : Fin dA, hAherm.eigenvalues i * ‖wa i‖ ^ 2
      ≤ ∑ i : Fin dA, Finset.univ.fold max 0 hAherm.eigenvalues * ‖wa i‖ ^ 2 :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (le_fold_max_mem (Finset.mem_univ i)) (sq_nonneg _)
    _ = Finset.univ.fold max 0 hAherm.eigenvalues := by rw [← Finset.mul_sum, hwa, mul_one]

/-- Helper: a matrix built from columns `√w_j * v_j` has `B * Bᴴ = ∑_j w_j |v_j⟩⟨v_j|`. -/
private lemma col_weighted_mul_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (w : Fin m → ℝ) (hw : ∀ j, 0 ≤ w j) (v : Fin m → ι → ℂ) :
    let B : Matrix ι (Fin m) ℂ := fun p j => (Real.sqrt (w j) : ℂ) * v j p
    B * Bᴴ = ∑ j : Fin m, (w j : ℂ) • pureProj (v j) := by
  intro B
  ext p r
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply, pureProj,
    smul_eq_mul, B, star_mul, Complex.star_def, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsq : (Real.sqrt (w j) : ℂ) * (Real.sqrt (w j) : ℂ) = (w j : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hw j)]
  calc (Real.sqrt (w j) : ℂ) * v j p * ((starRingEnd ℂ) (v j r) * (Real.sqrt (w j) : ℂ))
      = ((Real.sqrt (w j) : ℂ) * (Real.sqrt (w j) : ℂ)) * (v j p * (starRingEnd ℂ) (v j r)) := by ring
    _ = (w j : ℂ) * (v j p * (starRingEnd ℂ) (v j r)) := by rw [hsq]

private lemma pureProj_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℂ) :
    (pureProj v).PosSemidef := by
  set colV : Matrix ι (Fin 1) ℂ := fun p _ => v p
  have h : pureProj v = colV * colVᴴ := by
    ext p r
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    rfl
  rw [h]
  exact psd_mul_conj_self colV

private lemma separable_posSemidef {dA dB : ℕ}
    {τ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ} (hτ : IsSeparable τ) :
    τ.PosSemidef := by
  rcases hτ with ⟨m, q, a, b, hq0, _, _, _, hτ_eq⟩
  rw [← hτ_eq]
  refine posSemidef_finset_sum Finset.univ _ fun j _ => ?_
  have h1 : (q j : ℂ) • pureProj (fun (p : Fin dA × Fin dB) => a j p.1 * b j p.2) =
      q j • pureProj (fun (p : Fin dA × Fin dB) => a j p.1 * b j p.2) := by ext p r; simp [Complex.real_smul]
  rw [h1]
  exact (pureProj_posSemidef _).smul (hq0 j)

lemma sepFidelity_le_concaveRoofLInfty {dA dB : ℕ}
    (ρ τ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
    (hρ : IsDensityMatrix ρ) (hτ : IsSeparable τ) :
    uhlmannSqFidelity ρ τ ≤ concaveRoofLInfty ρ := by
  let ι := Fin dA × Fin dB
  have hdA : 0 < dA := by
    by_contra h0; have hd0 : dA = 0 := Nat.eq_zero_of_not_pos h0; subst hd0
    have htr0 : ρ.trace = 0 := by simp [Matrix.trace]
    rw [hρ.2] at htr0; exact one_ne_zero htr0
  have hdB : 0 < dB := by
    by_contra h0; have hd0 : dB = 0 := Nat.eq_zero_of_not_pos h0; subst hd0
    have htr0 : ρ.trace = 0 := by simp [Matrix.trace]
    rw [hρ.2] at htr0; exact one_ne_zero htr0
  have hL_bdd : BddAbove { v : ℝ | ∃ (k : ℕ) (t : Fin k → ℝ) (ψ : Fin k → ι → ℂ),
      IsPureDecomp ρ k t ψ ∧ v = ∑ j, t j * schattenInftyNorm (ptraceR (pureProj (ψ j))) } := by
    refine ⟨1, ?_⟩
    rintro v ⟨k, t, ψ, hdec, rfl⟩
    calc ∑ j : Fin k, t j * schattenInftyNorm (ptraceR (pureProj (ψ j)))
        ≤ ∑ j : Fin k, t j * 1 := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hdec.1 j)
          have ⟨hpsd, htr⟩ := ptraceR_pureProj_psd_trace (ψ j)
          have htr1 : (ptraceR (pureProj (ψ j))).trace.re = 1 := htr.trans (hdec.2.2.1 j)
          simpa [htr1] using (schatten_psd_bounds hdA _ hpsd).2.1
      _ = 1 := by simp [hdec.2.1]
  have hτ_psd : τ.PosSemidef := separable_posSemidef hτ
  rcases hτ with ⟨m, q, a, b, hq0, hq1, ha, hb, hτ_eq⟩
  have hR_props := psdPower_half_props ρ hρ.1
  have hT_props := psdPower_half_props τ hτ_psd
  set R : Matrix ι ι ℂ := psdPower (1 / 2 : ℝ) ρ
  set B : Matrix ι (Fin m) ℂ := fun p k => (Real.sqrt (q k) : ℂ) * (a k p.1 * b k p.2)
  have hBB : B * Bᴴ = τ := (col_weighted_mul_conj q hq0 (fun k (p : Fin dA × Fin dB) => a k p.1 * b k p.2)).trans hτ_eq
  set A : Matrix ι (Fin m) ℂ := R * B
  have hXX_eq : (R * psdPower (1 / 2 : ℝ) τ) * (R * psdPower (1 / 2 : ℝ) τ)ᴴ = A * Aᴴ := by
    simp only [A, Matrix.conjTranspose_mul, hT_props.1.eq, hR_props.1.eq]
    calc R * psdPower (1 / 2 : ℝ) τ * (psdPower (1 / 2 : ℝ) τ * R)
        = R * (psdPower (1 / 2 : ℝ) τ * psdPower (1 / 2 : ℝ) τ) * R := by simp only [Matrix.mul_assoc]
      _ = R * τ * R := by rw [hT_props.2.1]
      _ = R * (B * Bᴴ) * R := by rw [hBB]
      _ = R * B * (Bᴴ * R) := by simp only [Matrix.mul_assoc]
  unfold uhlmannSqFidelity
  rw [schattenNorm_one_eq_of_mul_conj_eq _ _ hXX_eq]
  have hsvd := svd_trace_norm_repr A
  set hAA := Matrix.posSemidef_conjTranspose_mul_self A
  set U : Matrix (Fin m) (Fin m) ℂ := (hAA.isHermitian.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)
  have hU_ortho : Uᴴ * U = 1 := hAA.isHermitian.eigenvectorUnitary.prop.1
  set lam : Fin m → ℝ := hAA.isHermitian.eigenvalues
  set v : Fin m → Fin m → ℂ := fun j k => U k j
  set u : Fin m → ι → ℂ := fun j =>
    if 0 < lam j then ((Real.sqrt (lam j))⁻¹ : ℂ) • (A *ᵥ v j) else 0
  set Viso : Matrix ι (Fin m) ℂ := fun p k => ∑ j : Fin m, if 0 < lam j then u j p * star (v j k) else 0
  have hv_dot : ∀ j1 j2 : Fin m, ∑ k : Fin m, star (v j1 k) * v j2 k = if j1 = j2 then 1 else 0 := by
    intro j1 j2
    have h := congrFun (congrFun hU_ortho j1) j2
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, v] using h
  have hVV : Viso * Visoᴴ = ∑ j : Fin m, if 0 < lam j then pureProj (u j) else 0 := by
    ext p r
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, Matrix.sum_apply]
    simp only [Viso, star_sum, Finset.sum_mul, Finset.mul_sum]
    conv_lhs =>
      arg 2; ext k
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j1 _ => ?_
    rw [Finset.sum_comm]
    by_cases h1 : 0 < lam j1
    · rw [ite_eq_left h1]
      rw [Finset.sum_eq_single j1]
      · calc ∑ k : Fin m,
              (if 0 < lam j1 then u j1 p * star (v j1 k) else 0) *
                star (if 0 < lam j1 then u j1 r * star (v j1 k) else 0)
            = (∑ k : Fin m, star (v j1 k) * v j1 k) * (u j1 p * star (u j1 r)) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => by
                simp only [ite_eq_left h1, star_mul, star_star]; ring
          _ = pureProj (u j1) p r := by rw [hv_dot j1 j1, ite_eq_left rfl, one_mul]; rfl
      · intro j2 _ hj2
        by_cases h2 : 0 < lam j2
        · calc ∑ k : Fin m,
                (if 0 < lam j1 then u j1 p * star (v j1 k) else 0) *
                  star (if 0 < lam j2 then u j2 r * star (v j2 k) else 0)
              = (∑ k : Fin m, star (v j1 k) * v j2 k) * (u j1 p * star (u j2 r)) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun k _ => by
                  simp only [ite_eq_left h1, ite_eq_left h2, star_mul, star_star]; ring
            _ = 0 := by rw [hv_dot j1 j2, ite_eq_right (Ne.symm hj2), zero_mul]
        · refine Finset.sum_eq_zero fun k _ => by rw [ite_eq_right h2, star_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right h1]
      exact Finset.sum_eq_zero fun j2 _ => Finset.sum_eq_zero fun k _ => by
        rw [ite_eq_right h1, zero_mul]
  have hP_herm : (Viso * Visoᴴ).IsHermitian := by
    change (Viso * Visoᴴ)ᴴ = _; simp [Matrix.conjTranspose_mul]
  have hP_sq : (Viso * Visoᴴ) * (Viso * Visoᴴ) = Viso * Visoᴴ := by
    rw [hVV, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j1 _ => ?_
    rw [Finset.mul_sum]
    by_cases h1 : 0 < lam j1
    · rw [ite_eq_left h1]
      rw [Finset.sum_eq_single j1]
      · rw [ite_eq_left h1]
        ext p r; simp only [Matrix.mul_apply, pureProj]
        calc ∑ s : ι, u j1 p * star (u j1 s) * (u j1 s * star (u j1 r))
            = u j1 p * (star (u j1) ⬝ᵥ u j1) * star (u j1 r) := by
              simp only [dotProduct, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun s _ => by ring
          _ = u j1 p * star (u j1 r) := by rw [hsvd.2.1 j1 j1 h1 h1]; simp
      · intro j2 _ hj2
        by_cases h2 : 0 < lam j2
        · rw [ite_eq_left h2]
          ext p r; simp only [Matrix.mul_apply, pureProj, Matrix.zero_apply]
          calc ∑ s : ι, u j1 p * star (u j1 s) * (u j2 s * star (u j2 r))
              = u j1 p * (star (u j1) ⬝ᵥ u j2) * star (u j2 r) := by
                simp only [dotProduct, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun s _ => by ring
            _ = 0 := by rw [hsvd.2.1 j1 j2 h1 h2, ite_eq_right (Ne.symm hj2)]; simp
        · rw [ite_eq_right h2, Matrix.mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right h1]; simp
  set Q : Matrix ι ι ℂ := 1 - Viso * Visoᴴ
  have hQ_herm : Q.IsHermitian := by
    change (1 - Viso * Visoᴴ)ᴴ = 1 - Viso * Visoᴴ
    rw [Matrix.conjTranspose_sub, hP_herm.eq, Matrix.conjTranspose_one]
  have hQ_sq : Q * Q = Q := by
    simp only [Q]; rw [sub_mul, one_mul, mul_sub, mul_one, hP_sq]; abel
  set w1 : Fin m → ι → ℂ := fun k p => (R * Viso) p k
  set w2 : ι → ι → ℂ := fun r p => (R * Q) p r
  have hsum_w : (∑ k : Fin m, pureProj (w1 k)) + (∑ r : ι, pureProj (w2 r)) = ρ := by
    have h1 : ∑ k : Fin m, pureProj (w1 k) = R * (Viso * Visoᴴ) * R := by
      ext p s
      simp only [Matrix.sum_apply, pureProj, w1]
      have : (R * Viso * (R * Viso)ᴴ) p s = ∑ k : Fin m, (R * Viso) p k * star ((R * Viso) s k) := by
        rw [Matrix.mul_apply]; simp [Matrix.conjTranspose_apply]
      rw [← this, Matrix.conjTranspose_mul, hR_props.1.eq]
      simp only [Matrix.mul_assoc]
    have h2 : ∑ r : ι, pureProj (w2 r) = R * Q * R := by
      ext p s
      simp only [Matrix.sum_apply, pureProj, w2]
      have : (R * Q * (R * Q)ᴴ) p s = ∑ r : ι, (R * Q) p r * star ((R * Q) s r) := by
        rw [Matrix.mul_apply]; simp [Matrix.conjTranspose_apply]
      rw [← this, Matrix.conjTranspose_mul, hR_props.1.eq, hQ_herm.eq]
      have hm : R * Q * (Q * R) = R * Q * R := by
        calc R * Q * (Q * R) = R * (Q * Q) * R := by simp only [Matrix.mul_assoc]
          _ = R * Q * R := by rw [hQ_sq]
      exact congrFun (congrFun hm p) s
    rw [h1, h2, ← Matrix.add_mul, ← Matrix.mul_add]
    have : Viso * Visoᴴ + Q = 1 := by simp [Q]
    rw [this, Matrix.mul_one, hR_props.2.1]
  have htr_A : (Visoᴴ * A).trace = ((schattenNorm 1 A : ℝ) : ℂ) := by
    rw [hsvd.1]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp only [Viso, star_sum]
    simp_rw [hsvd.2.2.1]
    have hre :
        ∑ k : Fin m, ∑ p : ι,
          (∑ j : Fin m, star (if 0 < lam j then u j p * star (v j k) else 0)) *
            (∑ j' : Fin m, (Real.sqrt (lam j') : ℂ) * u j' p * star (v j' k)) =
        ∑ j : Fin m, ∑ j' : Fin m,
          (Real.sqrt (lam j') : ℂ) *
            (if 0 < lam j then (star (u j) ⬝ᵥ u j') * (star (v j') ⬝ᵥ v j) else 0) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      have hswap : ∀ f : Fin m → ι → Fin m → Fin m → ℂ,
          ∑ k, ∑ p, ∑ j, ∑ j', f k p j j' = ∑ j, ∑ j', ∑ k, ∑ p, f k p j j' := by
        intro f
        have h1 : ∀ g : ι → Fin m → Fin m → ℂ, ∑ p, ∑ j, ∑ j', g p j j' = ∑ j, ∑ j', ∑ p, g p j j' := fun g => by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
        conv_lhs => arg 2; ext k; rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
      rw [hswap]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
      by_cases hj : 0 < lam j
      · rw [ite_eq_left hj]
        simp only [dotProduct, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p _ => ?_
        rw [ite_eq_left hj]; simp only [star_mul, star_star]; ring
      · rw [ite_eq_right hj, mul_zero]
        exact Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun p _ => by
          rw [ite_eq_right hj, star_zero, zero_mul]
    rw [hre, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : 0 < lam j
    · rw [Finset.sum_eq_single j]
      · rw [ite_eq_left hj, hsvd.2.1 j j hj hj]
        have hv1 : star (v j) ⬝ᵥ v j = 1 := by simpa [dotProduct, Pi.star_apply] using hv_dot j j
        rw [hv1, ite_eq_left rfl]; simp [lam]
      · intro j' _ hj'
        rw [ite_eq_left hj]
        have hv0 : star (v j') ⬝ᵥ v j = 0 := by
          simpa [dotProduct, Pi.star_apply, hj'] using hv_dot j' j
        rw [hv0]; simp
      · intro h; exact absurd (Finset.mem_univ _) h
    · have h0 : lam j = 0 := le_antisymm (not_lt.1 hj) (hAA.eigenvalues_nonneg j)
      have hterm0 : ∀ j' : Fin m, (Real.sqrt (lam j') : ℂ) *
          (if 0 < lam j then (star (u j) ⬝ᵥ u j') * (star (v j') ⬝ᵥ v j) else 0) = 0 := fun j' => by
        rw [ite_eq_right hj, mul_zero]
      simp_rw [hterm0]
      rw [Finset.sum_const_zero]
      change 0 = (Real.sqrt (lam j) : ℂ)
      simp [h0]
  have hnorm_sum_w1 : schattenNorm 1 A ≤
      ∑ k : Fin m, Real.sqrt (q k) * ‖star (w1 k) ⬝ᵥ (fun p => a k p.1 * b k p.2)‖ := by
    have h1 : (Visoᴴ * A).trace =
        ∑ k : Fin m, (Real.sqrt (q k) : ℂ) * (star (w1 k) ⬝ᵥ (fun p => a k p.1 * b k p.2)) := by
      have hVA : Visoᴴ * A = (R * Viso)ᴴ * B := by
        simp only [A, Matrix.conjTranspose_mul, hR_props.1.eq, Matrix.mul_assoc]
      rw [hVA]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        dotProduct, Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p _ => by
        change star ((R * Viso) p k) * B p k = _
        simp only [w1, B]; ring
    have hre : schattenNorm 1 A = ‖(Visoᴴ * A).trace‖ := by
      rw [htr_A, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by rw [hsvd.1]; exact Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)]
    rw [hre, h1]
    calc ‖∑ k : Fin m, (Real.sqrt (q k) : ℂ) * (star (w1 k) ⬝ᵥ (fun p => a k p.1 * b k p.2))‖
        ≤ ∑ k : Fin m, ‖(Real.sqrt (q k) : ℂ) * (star (w1 k) ⬝ᵥ (fun p => a k p.1 * b k p.2))‖ :=
          norm_sum_le _ _
      _ = _ := by
          refine Finset.sum_congr rfl fun k _ => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hcs_main : (schattenNorm 1 A) ^ 2 ≤
      ∑ k : Fin m, schattenInftyNorm (ptraceR (pureProj (w1 k))) := by
    have hnnA : 0 ≤ schattenNorm 1 A := by
      rw [hsvd.1]; exact Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
    have hsq := pow_le_pow_left₀ hnnA hnorm_sum_w1 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun k : Fin m => Real.sqrt (q k))
      (fun k : Fin m => ‖star (w1 k) ⬝ᵥ (fun p => a k p.1 * b k p.2)‖)
    have hq_sq : ∑ k : Fin m, (Real.sqrt (q k)) ^ 2 = 1 := by
      simp_rw [Real.sq_sqrt (hq0 _)]; exact hq1
    rw [hq_sq, one_mul] at hcs
    refine le_trans (le_trans hsq hcs) ?_
    exact Finset.sum_le_sum fun k _ => prodVec_inner_le_schattenInfty (w1 k) (a k) (b k) (ha k) (hb k)
  let eι : Fin (dA * dB) ≃ ι := (finProdFinEquiv (m := dA) (n := dB)).symm
  let wAll : Fin (m + dA * dB) → ι → ℂ := fun idx =>
    if h : idx.val < m then w1 ⟨idx.val, h⟩
    else w2 (eι ⟨idx.val - m, by omega⟩)
  let tAll : Fin (m + dA * dB) → ℝ := fun idx => ∑ p : ι, ‖wAll idx p‖ ^ 2
  let p0 : ι := (⟨0, hdA⟩, ⟨0, hdB⟩)
  let ψ0 : ι → ℂ := fun p => if p = p0 then 1 else 0
  have hψ0_unit : isUnitVec ψ0 := by
    unfold isUnitVec; rw [Finset.sum_eq_single p0] <;> simp [ψ0]
  let ψAll : Fin (m + dA * dB) → ι → ℂ := fun idx =>
    if 0 < tAll idx then ((Real.sqrt (tAll idx))⁻¹ : ℂ) • wAll idx else ψ0
  have ht_nn : ∀ idx, 0 ≤ tAll idx := fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hproj_eq : ∀ idx, (tAll idx : ℂ) • pureProj (ψAll idx) = pureProj (wAll idx) := by
    intro idx
    by_cases hpos : 0 < tAll idx
    · simp only [ψAll, ite_eq_left hpos]
      ext p r
      simp only [Matrix.smul_apply, pureProj, Pi.smul_apply, smul_eq_mul, star_mul,
        star_inv₀, Complex.star_def, Complex.conj_ofReal]
      have hs : (Real.sqrt (tAll idx) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hpos).ne'
      have hsq : (Real.sqrt (tAll idx) : ℂ) * (Real.sqrt (tAll idx) : ℂ) = (tAll idx : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]
      rw [← hsq]; field_simp [hs]
    · have h0 : tAll idx = 0 := le_antisymm (not_lt.1 hpos) (ht_nn idx)
      have hw0 : wAll idx = 0 := by
        ext p
        exact norm_eq_zero.1 (sq_eq_zero_iff.1
          ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1 h0 p (Finset.mem_univ p)))
      ext p r; simp [h0, hw0, pureProj]
  have hsum_all : ∑ idx : Fin (m + dA * dB), pureProj (wAll idx) = ρ := by
    rw [Fin.sum_univ_add, ← hsum_w]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp only [wAll, Fin.val_castAdd, dite_eq_left k.isLt]
    · rw [← Equiv.sum_comp eι]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hnot : ¬ (m + j.val < m) := by omega
      simp only [wAll, Fin.val_natAdd, dite_eq_right hnot, add_tsub_cancel_left]
  have hdec : IsPureDecomp ρ (m + dA * dB) tAll ψAll := by
    refine ⟨ht_nn, ?_, ?_, ?_⟩
    · have htr_sum : (∑ idx : Fin (m + dA * dB), pureProj (wAll idx)).trace.re =
          ∑ idx : Fin (m + dA * dB), tAll idx := by
        rw [Matrix.trace_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun idx _ => ?_
        simp only [Matrix.trace, Matrix.diag, pureProj, Complex.re_sum, tAll]
        refine Finset.sum_congr rfl fun p _ => by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      rw [← htr_sum, hsum_all, hρ.2, Complex.one_re]
    · intro idx
      by_cases hpos : 0 < tAll idx
      · simp only [ψAll, ite_eq_left hpos, isUnitVec, Pi.smul_apply, smul_eq_mul, norm_mul,
          mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), ← Finset.mul_sum, inv_pow, Real.sq_sqrt hpos.le]
        exact inv_mul_cancel₀ hpos.ne'
      · simp only [ψAll, ite_eq_right hpos]; exact hψ0_unit
    · simp_rw [hproj_eq]; exact hsum_all
  have hval_le : ∑ k : Fin m, schattenInftyNorm (ptraceR (pureProj (w1 k))) ≤
      ∑ idx : Fin (m + dA * dB), tAll idx * schattenInftyNorm (ptraceR (pureProj (ψAll idx))) := by
    have hterm_eq : ∀ idx,
        tAll idx * schattenInftyNorm (ptraceR (pureProj (ψAll idx))) =
          schattenInftyNorm (ptraceR (pureProj (wAll idx))) := by
      intro idx
      rw [← schattenInftyNorm_psd_smul_nonneg _ (ptraceR_pureProj_psd_trace _).1 _ (ht_nn idx)]
      have hptr_smul : (tAll idx : ℂ) • ptraceR (pureProj (ψAll idx)) =
          ptraceR ((tAll idx : ℂ) • pureProj (ψAll idx)) := by
        ext i j; simp [ptraceR, Finset.mul_sum]
      rw [hptr_smul, hproj_eq idx]
    simp_rw [hterm_eq]
    rw [Fin.sum_univ_add]
    have h1 : ∑ k : Fin m, schattenInftyNorm (ptraceR (pureProj (wAll (Fin.castAdd (dA * dB) k)))) =
        ∑ k : Fin m, schattenInftyNorm (ptraceR (pureProj (w1 k))) := by
      refine Finset.sum_congr rfl fun k _ => by
        simp only [wAll, Fin.val_castAdd, dite_eq_left k.isLt]
    rw [h1]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
  exact le_trans hcs_main (le_trans hval_le (le_csSup hL_bdd ⟨_, tAll, ψAll, hdec, rfl⟩))

/-- Range-projection contraction for `W = ρ^{-1/2} C` when `C * Cᴴ = ρ`. -/
private lemma psdPower_half_range_contraction {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} (ρ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (C : Matrix ι (Fin k) ℂ) (hCC : C * Cᴴ = ρ) :
    let W : Matrix ι (Fin k) ℂ := psdPower (-(1 / 2 : ℝ)) ρ * C
    Wᴴ * psdPower (1 / 2 : ℝ) ρ = Cᴴ ∧
    (∀ x : Fin k → ℂ, (star (W *ᵥ x) ⬝ᵥ (W *ᵥ x)).re ≤ (star x ⬝ᵥ x).re) := by
  intro W
  have hρherm := hρ.isHermitian
  set Uρ : Matrix ι ι ℂ := (hρherm.eigenvectorUnitary : Matrix ι ι ℂ)
  have hUρ : Uρᴴ * Uρ = 1 := hρherm.eigenvectorUnitary.prop.1
  have hnnρ : ∀ i, 0 ≤ hρherm.eigenvalues i := hρ.eigenvalues_nonneg
  have hR_props := psdPower_half_props ρ hρ
  set R : Matrix ι ι ℂ := psdPower (1 / 2 : ℝ) ρ
  have hR_diag : R = Uρ * Matrix.diagonal (fun i => ((if 0 < hρherm.eigenvalues i then
      hρherm.eigenvalues i ^ (1 / 2 : ℝ) else 0 : ℝ) : ℂ)) * Uρᴴ := by
    unfold R psdPower; rw [dite_eq_left hρherm]; simp [Uρ, Matrix.star_eq_conjTranspose]
  have hRm_diag : psdPower (-(1 / 2 : ℝ)) ρ =
      Uρ * Matrix.diagonal (fun i => ((if 0 < hρherm.eigenvalues i then
        hρherm.eigenvalues i ^ (-(1 / 2 : ℝ)) else 0 : ℝ) : ℂ)) * Uρᴴ := by
    unfold psdPower; rw [dite_eq_left hρherm]; simp [Uρ, Matrix.star_eq_conjTranspose]
  have hdiag_herm : ∀ f : ι → ℝ, (Matrix.diagonal (fun i => (f i : ℂ)))ᴴ =
      Matrix.diagonal (fun i => (f i : ℂ)) := fun f => by
    ext i j
    by_cases h : i = j
    · subst h; simp [Matrix.conjTranspose_apply]
    · simp [Matrix.conjTranspose_apply, h, Ne.symm h]
  have hdiag_mul : ∀ f g : ι → ℝ,
      (Uρ * Matrix.diagonal (fun i => (f i : ℂ)) * Uρᴴ) *
      (Uρ * Matrix.diagonal (fun i => (g i : ℂ)) * Uρᴴ) =
      Uρ * Matrix.diagonal (fun i => ((f i * g i : ℝ) : ℂ)) * Uρᴴ := fun f g => by
    calc (Uρ * Matrix.diagonal (fun i => (f i : ℂ)) * Uρᴴ) *
            (Uρ * Matrix.diagonal (fun i => (g i : ℂ)) * Uρᴴ)
        = Uρ * (Matrix.diagonal (fun i => (f i : ℂ)) * (Uρᴴ * Uρ) *
            Matrix.diagonal (fun i => (g i : ℂ))) * Uρᴴ := by simp only [Matrix.mul_assoc]
      _ = Uρ * Matrix.diagonal (fun i => ((f i * g i : ℝ) : ℂ)) * Uρᴴ := by
          rw [hUρ, Matrix.mul_one]
          congr 2; ext i j
          by_cases h : i = j
          · subst h; simp [Matrix.mul_apply, Matrix.diagonal_apply]
          · simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_eq_right h]
            exact Finset.sum_eq_zero fun b _ => by
              by_cases hbi : i = b
              · subst hbi; simp [h]
              · simp [hbi]
  have hRm_herm : (psdPower (-(1 / 2 : ℝ)) ρ).IsHermitian := by
    rw [hRm_diag]
    change (Uρ * _ * Uρᴴ)ᴴ = _
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc, hdiag_herm]
  set Psupp : Matrix ι ι ℂ :=
    Uρ * Matrix.diagonal (fun i => ((if 0 < hρherm.eigenvalues i then (1 : ℝ) else 0 : ℝ) : ℂ)) * Uρᴴ
  have hPsupp_herm : Psupp.IsHermitian := by
    change (Uρ * _ * Uρᴴ)ᴴ = _
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc, hdiag_herm]
    rw [← Matrix.mul_assoc]
  have hRP : R * psdPower (-(1 / 2 : ℝ)) ρ = Psupp := by
    rw [hR_diag, hRm_diag, hdiag_mul]
    congr 2; ext i j
    by_cases h : i = j
    · subst h
      simp only [Matrix.diagonal_apply_eq]
      congr 1
      by_cases hpos : 0 < hρherm.eigenvalues i
      · simp only [ite_eq_left hpos, ← Real.rpow_add hpos]; norm_num
      · simp [ite_eq_right hpos]
    · simp [h]
  have hPsupp_ρ : Psupp * ρ = ρ := by
    conv_lhs => arg 2; rw [herm_spectral_decomp hρherm]
    rw [show Psupp * (Uρ * Matrix.diagonal (fun i => (hρherm.eigenvalues i : ℂ)) * Uρᴴ) =
        Uρ * Matrix.diagonal (fun i => (((if 0 < hρherm.eigenvalues i then (1 : ℝ) else 0) *
          hρherm.eigenvalues i : ℝ) : ℂ)) * Uρᴴ from hdiag_mul _ _]
    have hfun : (fun i => (((if 0 < hρherm.eigenvalues i then (1 : ℝ) else 0) *
        hρherm.eigenvalues i : ℝ) : ℂ)) = fun i => (hρherm.eigenvalues i : ℂ) := by
      funext i
      by_cases hpos : 0 < hρherm.eigenvalues i
      · simp [ite_eq_left hpos]
      · have h0 : hρherm.eigenvalues i = 0 := le_antisymm (not_lt.1 hpos) (hnnρ i)
        simp [h0]
    rw [hfun]
    exact (herm_spectral_decomp hρherm).symm
  have hPC : Psupp * C = C := by
    have hzero : ((1 - Psupp) * C) * ((1 - Psupp) * C)ᴴ = 0 := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
        hPsupp_herm.eq]
      calc (1 - Psupp) * C * (Cᴴ * (1 - Psupp))
          = (1 - Psupp) * (C * Cᴴ) * (1 - Psupp) := by simp only [Matrix.mul_assoc]
        _ = (1 - Psupp) * ρ * (1 - Psupp) := by rw [hCC]
        _ = 0 := by rw [sub_mul, one_mul, hPsupp_ρ, sub_self, Matrix.zero_mul]
    have h1C : (1 - Psupp) * C = 0 := by
      set D : Matrix ι (Fin k) ℂ := (1 - Psupp) * C
      ext p j
      have hdiag := congrFun (congrFun hzero p) p
      change (D * Dᴴ) p p = 0 at hdiag
      rw [Matrix.mul_apply] at hdiag
      simp only [Matrix.conjTranspose_apply] at hdiag
      have hre := congrArg Complex.re hdiag
      simp only [Complex.re_sum, Complex.zero_re] at hre
      have hterm : ∀ l : Fin k, (D p l * star (D p l)).re = ‖D p l‖ ^ 2 := fun l => by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      simp_rw [hterm] at hre
      have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1 hre j (Finset.mem_univ j)
      exact norm_eq_zero.1 (sq_eq_zero_iff.1 hj)
    have hsub : C - Psupp * C = 0 := by
      simpa [Matrix.sub_mul, Matrix.one_mul] using h1C
    exact (sub_eq_zero.1 hsub).symm
  have hWR : Wᴴ * R = Cᴴ := by
    have h1 : (R * W)ᴴ = Cᴴ := by
      have : R * W = C := by simp only [W, ← Matrix.mul_assoc, hRP, hPC]
      rw [this]
    simpa [Matrix.conjTranspose_mul, hR_props.1.eq] using h1
  refine ⟨hWR, ?_⟩
  have hPsupp_sq : Psupp * Psupp = Psupp := by
    rw [hdiag_mul]
    congr 2; ext i j
    by_cases h : i = j
    · subst h
      simp only [Matrix.diagonal_apply_eq]
      by_cases hpos : 0 < hρherm.eigenvalues i <;> simp [hpos]
    · simp [h]
  have hPsupp_Rm : Psupp * psdPower (-(1 / 2 : ℝ)) ρ = psdPower (-(1 / 2 : ℝ)) ρ := by
    rw [hRm_diag, hdiag_mul]
    congr 2; ext i j
    by_cases h : i = j
    · subst h
      simp only [Matrix.diagonal_apply_eq]
      by_cases hpos : 0 < hρherm.eigenvalues i <;> simp [hpos]
    · simp [h]
  have hWW : W * Wᴴ = Psupp := by
    have hcomm : psdPower (-(1 / 2 : ℝ)) ρ * R = Psupp := by
      have := congrArg Matrix.conjTranspose hRP
      rw [Matrix.conjTranspose_mul, hRm_herm.eq, hR_props.1.eq, hPsupp_herm.eq] at this
      exact this
    simp only [W, Matrix.conjTranspose_mul, hRm_herm.eq]
    calc psdPower (-(1 / 2 : ℝ)) ρ * C * (Cᴴ * psdPower (-(1 / 2 : ℝ)) ρ)
        = psdPower (-(1 / 2 : ℝ)) ρ * (C * Cᴴ) * psdPower (-(1 / 2 : ℝ)) ρ := by
          simp only [Matrix.mul_assoc]
      _ = psdPower (-(1 / 2 : ℝ)) ρ * ρ * psdPower (-(1 / 2 : ℝ)) ρ := by rw [hCC]
      _ = (psdPower (-(1 / 2 : ℝ)) ρ * R) * (R * psdPower (-(1 / 2 : ℝ)) ρ) := by
          rw [← hR_props.2.1]; simp only [Matrix.mul_assoc]
      _ = Psupp * Psupp := by rw [hcomm, hRP]
      _ = Psupp := hPsupp_sq
  have hWW_sq : (Wᴴ * W) * (Wᴴ * W) = Wᴴ * W := by
    have hPW : Psupp * W = W := by simp only [W, ← Matrix.mul_assoc, hPsupp_Rm]
    calc (Wᴴ * W) * (Wᴴ * W) = Wᴴ * (W * Wᴴ) * W := by simp only [Matrix.mul_assoc]
      _ = Wᴴ * (Psupp * W) := by rw [hWW, Matrix.mul_assoc]
      _ = Wᴴ * W := by rw [hPW]
  intro x
  have hQ_herm : (1 - Wᴴ * W).IsHermitian := by
    change (1 - Wᴴ * W)ᴴ = _; simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul]
  have hQ_sq : (1 - Wᴴ * W) * (1 - Wᴴ * W) = 1 - Wᴴ * W := by
    rw [sub_mul, one_mul, mul_sub, mul_one, hWW_sq]; abel
  have hdiff : (star x ⬝ᵥ x).re - (star (W *ᵥ x) ⬝ᵥ (W *ᵥ x)).re =
      ∑ j : Fin k, ‖((1 - Wᴴ * W) *ᵥ x) j‖ ^ 2 := by
    rw [← re_star_dot_eq_sum_norm_sq]
    have h1 : star ((1 - Wᴴ * W) *ᵥ x) ⬝ᵥ ((1 - Wᴴ * W) *ᵥ x) =
        star x ⬝ᵥ (((1 - Wᴴ * W)ᴴ * (1 - Wᴴ * W)) *ᵥ x) := by
      simp only [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
    rw [h1, hQ_herm.eq, hQ_sq, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re]
    congr 2
    simp only [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
  have hnn : 0 ≤ ∑ j : Fin k, ‖((1 - Wᴴ * W) *ᵥ x) j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

private lemma leading_schmidt_product {dA dB : ℕ} (hdA : 0 < dA)
    (ψ : Fin dA × Fin dB → ℂ) (hψ : isUnitVec ψ) :
    ∃ (a : Fin dA → ℂ) (b : Fin dB → ℂ),
      isUnitVec a ∧ isUnitVec b ∧
      star ψ ⬝ᵥ (fun p => a p.1 * b p.2) =
        (Real.sqrt (schattenInftyNorm (ptraceR (pureProj ψ))) : ℂ) := by
  let ω := ptraceR (pureProj ψ)
  have ⟨hω_psd, hω_tr⟩ := ptraceR_pureProj_psd_trace ψ
  have hω_tr1 : ω.trace.re = 1 := hω_tr.trans hψ
  have hω_herm := hω_psd.isHermitian
  set s := schattenInftyNorm ω
  have hs_pos : 0 < s := by
    have hlb := (schatten_psd_bounds hdA ω hω_psd).1
    rw [hω_tr1, mul_one] at hlb
    exact lt_of_lt_of_le (one_div_pos.2 (Nat.cast_pos.2 hdA)) hlb
  have hex_i0 : ∃ i0 : Fin dA, hω_herm.eigenvalues i0 = s := by
    rw [show s = Finset.univ.fold max 0 hω_herm.eigenvalues from schattenInftyNorm_psd_eq ω hω_psd]
    have hne_dA : (Finset.univ : Finset (Fin dA)).Nonempty := ⟨⟨0, hdA⟩, Finset.mem_univ _⟩
    rcases Finset.exists_max_image Finset.univ hω_herm.eigenvalues hne_dA with ⟨i0, _, hi0⟩
    refine ⟨i0, le_antisymm (le_fold_max_mem (Finset.mem_univ i0)) ?_⟩
    rw [fold_max_le_iff _ (hω_psd.eigenvalues_nonneg i0)]
    intro i _; exact hi0 i (Finset.mem_univ i)
  rcases hex_i0 with ⟨i0, hi0⟩
  set U : Matrix (Fin dA) (Fin dA) ℂ := (hω_herm.eigenvectorUnitary : Matrix (Fin dA) (Fin dA) ℂ)
  set a : Fin dA → ℂ := fun i => U i i0
  have ha_unit : isUnitVec a := by
    have hU1 : Uᴴ * U = 1 := hω_herm.eigenvectorUnitary.prop.1
    have hu := congrFun (congrFun hU1 i0) i0
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hu
    have hre := congrArg Complex.re hu
    simp only [Complex.re_sum, Complex.one_re] at hre
    unfold isUnitVec; rw [← hre]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hc : star (a i) * a i = ((‖a i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    change ‖a i‖ ^ 2 = (star (a i) * a i).re
    rw [hc, Complex.ofReal_re]
  set wraw : Fin dB → ℂ := fun r => ∑ i : Fin dA, star (a i) * ψ (i, r)
  have hwraw_norm : ∑ r : Fin dB, ‖wraw r‖ ^ 2 = s := by
    have hray : (star a ⬝ᵥ (ω *ᵥ a)).re = s := by
      have h1 : ω *ᵥ a = (s : ℂ) • a := by
        rw [← hi0]
        have ha_col : a = U *ᵥ Pi.single i0 1 := by
          ext i; simp [a, Matrix.mulVec, dotProduct, Pi.single_apply]
        rw [ha_col]
        have hU1 : Uᴴ * U = 1 := hω_herm.eigenvectorUnitary.prop.1
        change (ptraceR (pureProj ψ)) *ᵥ (U *ᵥ Pi.single i0 1) = _
        conv_lhs => rw [herm_spectral_decomp hω_herm]
        simp only [U, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [show (hω_herm.eigenvectorUnitary : Matrix (Fin dA) (Fin dA) ℂ)ᴴ *
            (hω_herm.eigenvectorUnitary : Matrix (Fin dA) (Fin dA) ℂ) = 1 from hU1, Matrix.mul_one]
        ext i
        simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply,
          Pi.single_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single i0]
        · simp only [↓reduceIte, mul_one]
          rw [Finset.sum_eq_single i0]
          · simp [mul_comm]
          · intro x _ hx; simp [hx]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro x _ hx; simp [hx]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, re_star_dot_eq_sum_norm_sq, ha_unit, mul_one]
    rw [← hray, ← re_star_dot_eq_sum_norm_sq]
    congr 1
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, wraw, ω, ptraceR, pureProj,
      star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
    conv_rhs =>
      arg 2; ext i1
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ =>
      Finset.sum_congr rfl fun i1 _ => Finset.sum_congr rfl fun i2 _ => by ring
  set b : Fin dB → ℂ := ((Real.sqrt s)⁻¹ : ℂ) • wraw
  have hb_unit : isUnitVec b := by
    unfold isUnitVec
    simp only [b, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg s), ← Finset.mul_sum, inv_pow,
      Real.sq_sqrt hs_pos.le, hwraw_norm]
    exact inv_mul_cancel₀ hs_pos.ne'
  refine ⟨a, b, ha_unit, hb_unit, ?_⟩
  have hdot2 : star ψ ⬝ᵥ (fun p => a p.1 * b p.2) =
      ((Real.sqrt s)⁻¹ : ℂ) * ((∑ r : Fin dB, ‖wraw r‖ ^ 2 : ℝ) : ℂ) := by
    have hsum_w : ((∑ r : Fin dB, ‖wraw r‖ ^ 2 : ℝ) : ℂ) = star wraw ⬝ᵥ wraw := by
      rw [Complex.ofReal_sum]
      simp only [dotProduct, Pi.star_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hsum_w]
    simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type,
      b, wraw, star_sum, star_mul, star_star, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i2 _ => by ring
  rw [hdot2, hwraw_norm]
  have hs_ne : (Real.sqrt s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hs_pos).ne'
  have hsq : (Real.sqrt s : ℂ) * (Real.sqrt s : ℂ) = (s : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hs_pos.le]
  rw [← hsq]; field_simp [hs_ne]

/-- Every pure-state decomposition of `ρ` gives a separable state whose fidelity with `ρ` is at least
the mean of the largest squared Schmidt coefficients. -/
lemma exists_isSeparable_le_fidelity {dA dB : ℕ}
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) (hρ : IsDensityMatrix ρ) {k : ℕ}
    {t : Fin k → ℝ} {ψ : Fin k → Fin dA × Fin dB → ℂ} (hdec : IsPureDecomp ρ k t ψ) :
    ∃ τ, IsSeparable τ ∧
      ∑ j, t j * schattenInftyNorm (ptraceR (pureProj (ψ j))) ≤ uhlmannSqFidelity ρ τ := by
  let ι := Fin dA × Fin dB
  have hdA : 0 < dA := by
    by_contra h0; have hd0 : dA = 0 := Nat.eq_zero_of_not_pos h0; subst hd0
    have htr0 : ρ.trace = 0 := by simp [Matrix.trace]
    rw [hρ.2] at htr0; exact one_ne_zero htr0
  have hschmidt : ∀ j : Fin k, ∃ (a : Fin dA → ℂ) (b : Fin dB → ℂ),
      isUnitVec a ∧ isUnitVec b ∧
      star (ψ j) ⬝ᵥ (fun p => a p.1 * b p.2) =
        (Real.sqrt (schattenInftyNorm (ptraceR (pureProj (ψ j)))) : ℂ) := fun j =>
    leading_schmidt_product hdA (ψ j) (hdec.2.2.1 j)
  choose a b ha hb hdot_ab using hschmidt
  set s : Fin k → ℝ := fun j => schattenInftyNorm (ptraceR (pureProj (ψ j)))
  set Z : ℝ := ∑ j : Fin k, t j * s j
  have hZ_pos : 0 < Z := by
    have hlb : 1 / (dA : ℝ) ≤ Z := by
      calc 1 / (dA : ℝ) = ∑ j : Fin k, t j * (1 / (dA : ℝ)) := by rw [← Finset.sum_mul, hdec.2.1, one_mul]
        _ ≤ ∑ j : Fin k, t j * s j := by
            refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hdec.1 j)
            have ⟨hpsd, htr⟩ := ptraceR_pureProj_psd_trace (ψ j)
            have htr1 : (ptraceR (pureProj (ψ j))).trace.re = 1 := htr.trans (hdec.2.2.1 j)
            simpa [htr1] using (schatten_psd_bounds hdA _ hpsd).1
    exact lt_of_lt_of_le (one_div_pos.2 (Nat.cast_pos.2 hdA)) hlb
  set q : Fin k → ℝ := fun j => t j * s j / Z
  have hq0 : ∀ j, 0 ≤ q j := fun j => div_nonneg (mul_nonneg (hdec.1 j) (Real.sqrt_nonneg _)) hZ_pos.le
  have hq1 : ∑ j : Fin k, q j = 1 := by simp only [q, ← Finset.sum_div]; exact div_self hZ_pos.ne'
  set τ : Matrix ι ι ℂ := ∑ j : Fin k, (q j : ℂ) • pureProj (fun p => a j p.1 * b j p.2)
  have hτ_sep : IsSeparable τ := ⟨k, q, a, b, hq0, hq1, ha, hb, rfl⟩
  have hR_props := psdPower_half_props ρ hρ.1
  have hT_props := psdPower_half_props τ (separable_posSemidef hτ_sep)
  set R : Matrix ι ι ℂ := psdPower (1 / 2 : ℝ) ρ
  set B : Matrix ι (Fin k) ℂ := fun p j => (Real.sqrt (q j) : ℂ) * (a j p.1 * b j p.2)
  set C : Matrix ι (Fin k) ℂ := fun p j => (Real.sqrt (t j) : ℂ) * ψ j p
  have hBB : B * Bᴴ = τ := col_weighted_mul_conj q hq0 (fun j (p : Fin dA × Fin dB) => a j p.1 * b j p.2)
  have hCC : C * Cᴴ = ρ := (col_weighted_mul_conj t hdec.1 ψ).trans hdec.2.2.2
  have ⟨hWR, hW_contr⟩ := psdPower_half_range_contraction ρ hρ.1 C hCC
  set W : Matrix ι (Fin k) ℂ := psdPower (-(1 / 2 : ℝ)) ρ * C
  have hXX_eq : (R * psdPower (1 / 2 : ℝ) τ) * (R * psdPower (1 / 2 : ℝ) τ)ᴴ = (R * B) * (R * B)ᴴ := by
    simp only [Matrix.conjTranspose_mul, hT_props.1.eq, hR_props.1.eq]
    calc R * psdPower (1 / 2 : ℝ) τ * (psdPower (1 / 2 : ℝ) τ * R)
        = R * (psdPower (1 / 2 : ℝ) τ * psdPower (1 / 2 : ℝ) τ) * R := by simp only [Matrix.mul_assoc]
      _ = R * τ * R := by rw [hT_props.2.1]
      _ = R * (B * Bᴴ) * R := by rw [hBB]
      _ = R * B * (Bᴴ * R) := by simp only [Matrix.mul_assoc]
  have hnorm_eq : schattenNorm 1 (R * psdPower (1 / 2 : ℝ) τ) = schattenNorm 1 (R * B) :=
    schattenNorm_one_eq_of_mul_conj_eq _ _ hXX_eq
  have hWRB : Wᴴ * (R * B) = Cᴴ * B := by rw [← Matrix.mul_assoc, hWR]
  have htr_CB : (Cᴴ * B).trace = ((Real.sqrt Z : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp only [C, B, star_mul, Complex.star_def, Complex.conj_ofReal]
    have hterm : ∀ j : Fin k,
        ∑ p : ι, (starRingEnd ℂ) (ψ j p) * (Real.sqrt (t j) : ℂ) *
            ((Real.sqrt (q j) : ℂ) * (a j p.1 * b j p.2)) =
          ((t j * s j / Real.sqrt Z : ℝ) : ℂ) := by
      intro j
      have h1 : ∑ p : ι, (starRingEnd ℂ) (ψ j p) * (Real.sqrt (t j) : ℂ) *
          ((Real.sqrt (q j) : ℂ) * (a j p.1 * b j p.2)) =
          (Real.sqrt (t j) : ℂ) * (Real.sqrt (q j) : ℂ) *
            (star (ψ j) ⬝ᵥ (fun p => a j p.1 * b j p.2)) := by
        simp only [dotProduct, Pi.star_apply, Complex.star_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by ring
      rw [h1, hdot_ab j]
      have hsj_nn : 0 ≤ s j := Real.sqrt_nonneg _
      have hr_eq : Real.sqrt (t j) * Real.sqrt (q j) * Real.sqrt (s j) = t j * s j / Real.sqrt Z := by
        simp only [q, Real.sqrt_div (mul_nonneg (hdec.1 j) hsj_nn), Real.sqrt_mul (hdec.1 j)]
        have hst : Real.sqrt (t j) * Real.sqrt (t j) = t j := Real.mul_self_sqrt (hdec.1 j)
        have hss : Real.sqrt (s j) * Real.sqrt (s j) = s j := Real.mul_self_sqrt hsj_nn
        calc Real.sqrt (t j) * (Real.sqrt (t j) * Real.sqrt (s j) / Real.sqrt Z) * Real.sqrt (s j)
            = (Real.sqrt (t j) * Real.sqrt (t j)) * (Real.sqrt (s j) * Real.sqrt (s j)) / Real.sqrt Z := by ring
          _ = t j * s j / Real.sqrt Z := by rw [hst, hss]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, hr_eq]
    simp_rw [hterm]
    rw [← Complex.ofReal_sum, ← Finset.sum_div]
    congr 1
    have hsq : Real.sqrt Z * Real.sqrt Z = Z := Real.mul_self_sqrt hZ_pos.le
    have hne : Real.sqrt Z ≠ 0 := (Real.sqrt_pos.2 hZ_pos).ne'
    calc Z / Real.sqrt Z = (Real.sqrt Z * Real.sqrt Z) / Real.sqrt Z := by rw [hsq]
      _ = Real.sqrt Z := mul_div_cancel_right₀ _ hne
  have hbound := (svd_trace_norm_repr (R * B)).2.2.2 W hW_contr
  rw [hWRB, htr_CB, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg Z)] at hbound
  have hZ_le_F : Z ≤ uhlmannSqFidelity ρ τ := by
    unfold uhlmannSqFidelity
    rw [hnorm_eq, ← Real.sq_sqrt hZ_pos.le]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg Z) hbound 2
  exact ⟨τ, hτ_sep, hZ_le_F⟩

private lemma concaveRoofLInfty_le_sepFidelity {dA dB : ℕ}
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) (hρ : IsDensityMatrix ρ) :
    concaveRoofLInfty ρ ≤ sepFidelity ρ := by
  let ι := Fin dA × Fin dB
  have hF_bdd : BddAbove { u : ℝ | ∃ τ : Matrix ι ι ℂ, IsSeparable τ ∧ u = uhlmannSqFidelity ρ τ } :=
    ⟨concaveRoofLInfty ρ, by rintro u ⟨τ, hτ, rfl⟩; exact sepFidelity_le_concaveRoofLInfty ρ τ hρ hτ⟩
  have hL_ne : { v : ℝ | ∃ (k : ℕ) (t : Fin k → ℝ) (ψ : Fin k → ι → ℂ),
      IsPureDecomp ρ k t ψ ∧ v = ∑ j, t j * schattenInftyNorm (ptraceR (pureProj (ψ j))) }.Nonempty := by
    rcases densityMatrix_spectral_decomp ρ hρ with ⟨k, t, ψ, hdec⟩
    exact ⟨_, k, t, ψ, hdec, rfl⟩
  refine csSup_le hL_ne ?_
  rintro v ⟨k, t, ψ, hdec, rfl⟩
  obtain ⟨τ, hτ_sep, hle⟩ := exists_isSeparable_le_fidelity ρ hρ hdec
  exact le_trans hle (le_csSup hF_bdd ⟨τ, hτ_sep, rfl⟩)

/-- Eq. (A.7): `F_sep(ρ) = L_∞(ρ)` for every finite-dimensional bipartite state `ρ`. -/
private lemma sepFidelity_eq_concaveRoofLInfty {dA dB : ℕ}
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) (hρ : IsDensityMatrix ρ) :
    sepFidelity ρ = concaveRoofLInfty ρ := by
  have hdA : 0 < dA := by
    by_contra h0; have hd0 : dA = 0 := Nat.eq_zero_of_not_pos h0; subst hd0
    have htr0 : ρ.trace = 0 := by simp [Matrix.trace]
    rw [hρ.2] at htr0; exact one_ne_zero htr0
  have hdB : 0 < dB := by
    by_contra h0; have hd0 : dB = 0 := Nat.eq_zero_of_not_pos h0; subst hd0
    have htr0 : ρ.trace = 0 := by simp [Matrix.trace]
    rw [hρ.2] at htr0; exact one_ne_zero htr0
  have hF_ne : { u : ℝ | ∃ τ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ,
      IsSeparable τ ∧ u = uhlmannSqFidelity ρ τ }.Nonempty := by
    let a0 : Fin dA → ℂ := fun i => if i = ⟨0, hdA⟩ then 1 else 0
    let b0 : Fin dB → ℂ := fun j => if j = ⟨0, hdB⟩ then 1 else 0
    refine ⟨_, pureProj (fun p => a0 p.1 * b0 p.2), ⟨1, fun _ => 1, fun _ => a0, fun _ => b0,
      fun _ => zero_le_one, by simp,
      fun _ => by unfold isUnitVec; rw [Finset.sum_eq_single ⟨0, hdA⟩] <;> simp [a0],
      fun _ => by unfold isUnitVec; rw [Finset.sum_eq_single ⟨0, hdB⟩] <;> simp [b0], by simp⟩, rfl⟩
  exact le_antisymm
    (csSup_le hF_ne fun u ⟨τ, hτ, hu⟩ => hu ▸ sepFidelity_le_concaveRoofLInfty ρ τ hρ hτ)
    (concaveRoofLInfty_le_sepFidelity ρ hρ)

end SeparableFidelity

section BinarySimplexThreshold

private lemma x_log_sq_le_four {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    x * (Real.log x) ^ 2 ≤ 4 := by
  have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have hinv_pos : 0 < (Real.sqrt x)⁻¹ := inv_pos.2 hs_pos
  have hlog_inv : Real.log ((Real.sqrt x)⁻¹) ≤ (Real.sqrt x)⁻¹ := by
    linarith [Real.log_le_sub_one_of_pos hinv_pos]
  have hlog_x : - Real.log x = 2 * Real.log ((Real.sqrt x)⁻¹) := by
    rw [Real.log_inv, Real.log_sqrt hx0.le]; ring
  have hneg : 0 ≤ - Real.log x := neg_nonneg.2 (Real.log_nonpos hx0.le hx1)
  have hle : - Real.log x ≤ 2 * (Real.sqrt x)⁻¹ := by linarith
  have hsq : (- Real.log x) ^ 2 ≤ (2 * (Real.sqrt x)⁻¹) ^ 2 :=
    pow_le_pow_left₀ hneg hle 2
  have hsq' : (Real.log x) ^ 2 ≤ 4 / x := by
    have h1 : (2 * (Real.sqrt x)⁻¹) ^ 2 = 4 / x := by
      rw [mul_pow, inv_pow, Real.sq_sqrt hx0.le]; ring
    linarith
  have := mul_le_mul_of_nonneg_left hsq' hx0.le
  rwa [mul_div_cancel₀ _ hx0.ne'] at this

private lemma rpow_sub_linear_le {x r : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hr1 : 1 ≤ r) :
    x ^ r - x ≤ (r - 1) * xLogx x + 2 * (r - 1) ^ 2 := by
  rcases eq_or_lt_of_le hx0 with rfl | hxpos
  · have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr1
    simp only [Real.zero_rpow hr0.ne', sub_zero, xLogx, le_refl, ↓reduceIte, mul_zero, zero_add]
    positivity
  · simp only [xLogx, not_le.2 hxpos, ↓reduceIte]
    set g : ℝ → ℝ := fun s => x ^ s - x - (s - 1) * (x * Real.log x) - 2 * (s - 1) ^ 2
    set g' : ℝ → ℝ := fun s => x ^ s * Real.log x - x * Real.log x - 4 * (s - 1)
    have hg_deriv : ∀ s : ℝ, HasDerivAt g (g' s) s := fun s => by
      have h1 : HasDerivAt (fun t : ℝ => x ^ t) (x ^ s * Real.log x) s := by
        have heq : (fun t : ℝ => x ^ t) = fun t : ℝ => Real.exp (Real.log x * t) := by
          funext t; exact Real.rpow_def_of_pos hxpos t
        rw [heq]
        have hd := ((hasDerivAt_id s).const_mul (Real.log x)).exp
        have hfun : (fun t : ℝ => Real.exp (Real.log x * t)) =
            (fun t : ℝ => Real.exp (Real.log x * id t)) := rfl
        rw [hfun]
        convert hd using 1
        simp only [id_eq]
        rw [← Real.rpow_def_of_pos hxpos s]; ring
      have h2 : HasDerivAt (fun t : ℝ => (t - 1) * (x * Real.log x)) (1 * (x * Real.log x)) s :=
        ((hasDerivAt_id s).sub_const 1).mul_const (x * Real.log x)
      have h3 : HasDerivAt (fun t : ℝ => 2 * (t - 1) ^ 2) (2 * (2 * (s - 1) ^ (2 - 1) * 1)) s :=
        (((hasDerivAt_id s).sub_const 1).pow 2).const_mul 2
      have hcomb := ((h1.sub_const x).sub h2).sub h3
      convert hcomb using 1
      simp only [g']; ring
    have hg'_deriv : ∀ s : ℝ, HasDerivAt g' (x ^ s * (Real.log x) ^ 2 - 4) s := fun s => by
      have h1 : HasDerivAt (fun t : ℝ => x ^ t * Real.log x) (x ^ s * Real.log x * Real.log x) s := by
        have heq : (fun t : ℝ => x ^ t) = fun t : ℝ => Real.exp (Real.log x * t) := by
          funext t; exact Real.rpow_def_of_pos hxpos t
        have hbase : HasDerivAt (fun t : ℝ => x ^ t) (x ^ s * Real.log x) s := by
          rw [heq]
          have hd := ((hasDerivAt_id s).const_mul (Real.log x)).exp
          have hfun : (fun t : ℝ => Real.exp (Real.log x * t)) =
              (fun t : ℝ => Real.exp (Real.log x * id t)) := rfl
          rw [hfun]
          convert hd using 1
          simp only [id_eq]
          rw [← Real.rpow_def_of_pos hxpos s]; ring
        exact hbase.mul_const (Real.log x)
      have h2 : HasDerivAt (fun t : ℝ => 4 * (t - 1)) (4 * 1) s :=
        ((hasDerivAt_id s).sub_const 1).const_mul 4
      have hcomb := (h1.sub_const (x * Real.log x)).sub h2
      convert hcomb using 1
      ring
    have hg'_anti : AntitoneOn g' (Set.Ici (1 : ℝ)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 1)
        (fun s _ => (hg'_deriv s).continuousAt.continuousWithinAt)
        (fun s _ => (hg'_deriv s).differentiableAt.differentiableWithinAt) ?_
      intro s hs
      rw [interior_Ici] at hs
      rw [(hg'_deriv s).deriv]
      have hxs_le : x ^ s ≤ x := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hxpos hx1 (le_of_lt hs)
      have h1 : x ^ s * (Real.log x) ^ 2 ≤ x * (Real.log x) ^ 2 :=
        mul_le_mul_of_nonneg_right hxs_le (sq_nonneg _)
      linarith [x_log_sq_le_four hxpos hx1]
    have hg_anti : AntitoneOn g (Set.Ici (1 : ℝ)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 1)
        (fun s _ => (hg_deriv s).continuousAt.continuousWithinAt)
        (fun s _ => (hg_deriv s).differentiableAt.differentiableWithinAt) ?_
      intro s hs
      rw [interior_Ici] at hs
      rw [(hg_deriv s).deriv]
      have hle := hg'_anti (Set.mem_Ici.2 le_rfl) (le_of_lt hs) (le_of_lt hs)
      have hg'1 : g' 1 = 0 := by simp [g']
      rw [hg'1] at hle
      exact hle
    have hgr : g r ≤ g 1 := hg_anti (Set.mem_Ici.2 le_rfl) hr1 hr1
    have hg1 : g 1 = 0 := by simp [g]
    rw [hg1] at hgr
    dsimp [g] at hgr
    linarith

private lemma exp_le_quad_of_nonpos {y : ℝ} (hy : y ≤ 0) :
    Real.exp y ≤ 1 + y + y ^ 2 / 2 := by
  set h : ℝ → ℝ := fun t => Real.exp t - (1 + t + t ^ 2 / 2)
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (Real.exp t - (1 + t)) t := fun t => by
    have h1 : HasDerivAt Real.exp (Real.exp t) t := Real.hasDerivAt_exp t
    have hpow : HasDerivAt (fun s : ℝ => s ^ 2 / 2) (((2 : ℕ) : ℝ) * t ^ (2 - 1) * 1 / 2) t :=
      ((hasDerivAt_id t).pow 2).div_const 2
    have h2 : HasDerivAt (fun s : ℝ => 1 + s + s ^ 2 / 2) (0 + 1 + ((2 : ℕ) : ℝ) * t ^ (2 - 1) * 1 / 2) t :=
      ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).add hpow
    have hsub := h1.sub h2
    convert hsub using 1
    push_cast; ring
  have hh_mono : Monotone h := by
    refine monotone_of_deriv_nonneg (fun t => (hh_deriv t).differentiableAt) ?_
    intro t
    rw [(hh_deriv t).deriv]
    linarith [Real.add_one_le_exp t]
  have hle : h y ≤ h 0 := hh_mono hy
  have h0 : h 0 = 0 := by simp [h]
  rw [h0] at hle
  dsimp [h] at hle
  linarith

lemma pure_qubit_schatten_jensen {dA dB : ℕ} (hdA : dA ≤ 2)
    (ψ : Fin dA × Fin dB → ℂ) (hψ : isUnitVec ψ) :
    (∀ t : ℝ, 0 < t → t < 1 →
      Real.exp (- t * vnEntropy (ptraceR (pureProj ψ))) ≤
        schattenNorm (1 / (1 - t)) (ptraceR (pureProj ψ))) ∧
    Real.exp (- vnEntropy (ptraceR (pureProj ψ))) ≤
      schattenInftyNorm (ptraceR (pureProj ψ)) := by
  let ω := ptraceR (pureProj ψ)
  have ⟨hω_psd, hω_tr⟩ := ptraceR_pureProj_psd_trace ψ
  have hω_tr1 : ω.trace.re = 1 := hω_tr.trans hψ
  have hω_herm := hω_psd.isHermitian
  have hnn : ∀ i, 0 ≤ hω_herm.eigenvalues i := hω_psd.eigenvalues_nonneg
  have hsum1 : ∑ i : Fin dA, hω_herm.eigenvalues i = 1 :=
    (herm_trace_re_eq_sum_eigs hω_herm).symm.trans hω_tr1
  have hvn_eq : vnEntropy ω = - ∑ i : Fin dA, xLogx (hω_herm.eigenvalues i) := by
    unfold vnEntropy hermEigenvalues
    rw [dite_eq_left hω_herm]
  have hsum_rpow : ∀ r : ℝ, 1 < r →
      Real.exp (- (r - 1) * vnEntropy ω) ≤ ∑ i : Fin dA, (hω_herm.eigenvalues i) ^ r := by
    intro r hr
    have hr0 : 0 < r := by linarith
    have hconv : ConvexOn ℝ Set.univ Real.exp := convexOn_exp
    have hj := hconv.map_sum_le (t := Finset.univ)
      (w := hω_herm.eigenvalues)
      (p := fun i => if 0 < hω_herm.eigenvalues i then (r - 1) * Real.log (hω_herm.eigenvalues i) else 0)
      (fun i _ => hnn i) hsum1 (fun _ _ => Set.mem_univ _)
    have hlhs : ∑ i : Fin dA, hω_herm.eigenvalues i •
        (if 0 < hω_herm.eigenvalues i then (r - 1) * Real.log (hω_herm.eigenvalues i) else 0) =
        - (r - 1) * vnEntropy ω := by
      rw [hvn_eq]
      have hmul : - (r - 1) * (- ∑ i : Fin dA, xLogx (hω_herm.eigenvalues i)) =
          ∑ i : Fin dA, (r - 1) * xLogx (hω_herm.eigenvalues i) := by
        rw [neg_mul_neg, Finset.mul_sum]
      rw [hmul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [smul_eq_mul]
      by_cases hpos : 0 < hω_herm.eigenvalues i
      · simp only [ite_eq_left hpos, xLogx, not_le.2 hpos, ↓reduceIte]; ring
      · have h0 : hω_herm.eigenvalues i = 0 := le_antisymm (not_lt.1 hpos) (hnn i)
        simp [h0, xLogx]
    have hrhs : ∑ i : Fin dA, hω_herm.eigenvalues i •
        Real.exp (if 0 < hω_herm.eigenvalues i then (r - 1) * Real.log (hω_herm.eigenvalues i) else 0) =
        ∑ i : Fin dA, (hω_herm.eigenvalues i) ^ r := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [smul_eq_mul]
      by_cases hpos : 0 < hω_herm.eigenvalues i
      · rw [ite_eq_left hpos, mul_comm (r - 1), ← Real.rpow_def_of_pos hpos,
          ← Real.rpow_one_add' hpos.le (by linarith)]
        congr 1; ring
      · have h0 : hω_herm.eigenvalues i = 0 := le_antisymm (not_lt.1 hpos) (hnn i)
        rw [h0, zero_mul, Real.zero_rpow hr0.ne']
    rw [hlhs, hrhs] at hj
    exact hj
  constructor
  · intro t ht0 ht1
    set r : ℝ := 1 / (1 - t)
    have h1mt : 0 < 1 - t := sub_pos.2 ht1
    have hr1 : 1 < r := by
      simp only [r, one_lt_div h1mt]; linarith
    have hr0 : 0 < r := by linarith
    rw [schattenNorm_psd_eq ω hω_psd r]
    have h1 := Real.rpow_le_rpow (Real.exp_pos _).le (hsum_rpow r hr1) (one_div_nonneg.2 hr0.le)
    rw [← Real.exp_mul] at h1
    have hexp_eq : - (r - 1) * vnEntropy ω * (1 / r) = - t * vnEntropy ω := by
      simp only [r]
      field_simp [h1mt.ne']
      ring
    rwa [hexp_eq] at h1
  · have hinf_pos : 0 < schattenInftyNorm ω := by
      have hdA_pos : 0 < dA := by
        by_contra h0; have hd0 : dA = 0 := Nat.eq_zero_of_not_pos h0; subst hd0
        simp at hsum1
      have hlb := (schatten_psd_bounds hdA_pos ω hω_psd).1
      rw [hω_tr1, mul_one] at hlb
      exact lt_of_lt_of_le (one_div_pos.2 (Nat.cast_pos.2 hdA_pos)) hlb
    rw [← Real.log_le_log_iff (Real.exp_pos _) hinf_pos, Real.log_exp]
    rw [hvn_eq, neg_neg]
    calc ∑ i : Fin dA, xLogx (hω_herm.eigenvalues i)
        ≤ ∑ i : Fin dA, hω_herm.eigenvalues i * Real.log (schattenInftyNorm ω) := by
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases hpos : 0 < hω_herm.eigenvalues i
          · simp only [xLogx, not_le.2 hpos, ↓reduceIte]
            refine mul_le_mul_of_nonneg_left (Real.log_le_log hpos ?_) hpos.le
            rw [schattenInftyNorm_psd_eq ω hω_psd]
            exact le_fold_max_mem (Finset.mem_univ i)
          · have h0 : hω_herm.eigenvalues i = 0 := le_antisymm (not_lt.1 hpos) (hnn i)
            simp [h0, xLogx]
      _ = Real.log (schattenInftyNorm ω) := by rw [← Finset.sum_mul, hsum1, one_mul]

lemma pure_qubit_schatten_upper {dA dB : ℕ} (hdA : dA ≤ 2)
    (ψ : Fin dA × Fin dB → ℂ) (hψ : isUnitVec ψ) (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1 / 4) :
    schattenNorm (1 / (1 - t)) (ptraceR (pureProj ψ)) ≤
      1 - t * vnEntropy (ptraceR (pureProj ψ)) + 30 * t ^ 2 := by
  let ω := ptraceR (pureProj ψ)
  have ⟨hω_psd, hω_tr⟩ := ptraceR_pureProj_psd_trace ψ
  have hω_tr1 : ω.trace.re = 1 := hω_tr.trans hψ
  have hω_herm := hω_psd.isHermitian
  have hnn : ∀ i, 0 ≤ hω_herm.eigenvalues i := hω_psd.eigenvalues_nonneg
  have hsum1 : ∑ i : Fin dA, hω_herm.eigenvalues i = 1 :=
    (herm_trace_re_eq_sum_eigs hω_herm).symm.trans hω_tr1
  have hle1 : ∀ i, hω_herm.eigenvalues i ≤ 1 := fun i =>
    hsum1 ▸ Finset.single_le_sum (f := hω_herm.eigenvalues) (fun j _ => hnn j) (Finset.mem_univ i)
  have hvn_eq : vnEntropy ω = - ∑ i : Fin dA, xLogx (hω_herm.eigenvalues i) := by
    unfold vnEntropy hermEigenvalues
    rw [dite_eq_left hω_herm]
  set r : ℝ := 1 / (1 - t)
  have h1mt : 0 < 1 - t := by linarith
  have hr1 : 1 ≤ r := by simp only [r, one_le_div h1mt]; linarith
  have hr0 : 0 < r := by linarith
  have hr2 : r ≤ 2 := by simp only [r, div_le_iff₀ h1mt]; linarith
  have hrm1 : r - 1 = t / (1 - t) := by simp only [r]; field_simp [h1mt.ne']; ring
  set u : ℝ := ∑ i : Fin dA, (hω_herm.eigenvalues i) ^ r
  have hu_le1 : u ≤ 1 := by
    calc u ≤ ∑ i : Fin dA, hω_herm.eigenvalues i := by
          refine Finset.sum_le_sum fun i _ => ?_
          rcases eq_or_lt_of_le (hnn i) with h0 | hpos
          · rw [← h0, Real.zero_rpow hr0.ne']
          · simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos (hle1 i) hr1
      _ = 1 := hsum1
  have hu_ge_half : (1 / 2 : ℝ) ≤ u := by
    have hsq_ge : (1 / 2 : ℝ) ≤ ∑ i : Fin dA, (hω_herm.eigenvalues i) ^ 2 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin dA))
        (fun _ => (1 : ℝ)) hω_herm.eigenvalues
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, hsum1] at hcs
      have hdA_le : (dA : ℝ) ≤ 2 := by exact_mod_cast hdA
      have hsum_sq_nn : 0 ≤ ∑ i : Fin dA, (hω_herm.eigenvalues i) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith
    refine le_trans hsq_ge (Finset.sum_le_sum fun i _ => ?_)
    rcases eq_or_lt_of_le (hnn i) with h0 | hpos
    · rw [← h0, zero_pow (by norm_num), Real.zero_rpow hr0.ne']
    · simpa [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_ge hpos (hle1 i) hr2
  have hu_pos : 0 < u := by linarith
  -- Bound u - 1 via rpow_sub_linear_le
  have hu_sub : u - 1 ≤ - (r - 1) * vnEntropy ω + 4 * (r - 1) ^ 2 := by
    have hdiff : u - 1 = ∑ i : Fin dA, ((hω_herm.eigenvalues i) ^ r - hω_herm.eigenvalues i) := by
      rw [Finset.sum_sub_distrib, hsum1]
    rw [hdiff, hvn_eq]
    calc ∑ i : Fin dA, ((hω_herm.eigenvalues i) ^ r - hω_herm.eigenvalues i)
        ≤ ∑ i : Fin dA, ((r - 1) * xLogx (hω_herm.eigenvalues i) + 2 * (r - 1) ^ 2) :=
          Finset.sum_le_sum fun i _ => rpow_sub_linear_le (hnn i) (hle1 i) hr1
      _ = (r - 1) * (∑ i : Fin dA, xLogx (hω_herm.eigenvalues i)) + (dA : ℝ) * (2 * (r - 1) ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
      _ ≤ - (r - 1) * (- ∑ i : Fin dA, xLogx (hω_herm.eigenvalues i)) + 4 * (r - 1) ^ 2 := by
          have hdA_le : (dA : ℝ) ≤ 2 := by exact_mod_cast hdA
          nlinarith [sq_nonneg (r - 1)]
  -- Also bound S(ω) ≤ log 2 ≤ 1 so we can bound |(1 - t) * log u| ≤ 4 t
  have hS_le : vnEntropy ω ≤ 1 := by
    have hlog2 : Real.log 2 ≤ 1 := by
      have : Real.log 2 ≤ 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      linarith
    have hvn_le_log2 : vnEntropy ω ≤ Real.log 2 := by
      -- For dA ≤ 2, ∑ λ_i log (1/λ_i) ≤ log dA ≤ log 2 by Jensen on log!
      rw [hvn_eq]
      have hsum_neg : - ∑ i : Fin dA, xLogx (hω_herm.eigenvalues i) ≤ Real.log 2 := by
        -- Use x * log(2 * x) ≥ x - 1/2? Better: log(2 * x) ≥ 1 - 1/(2x), so x * log x + x * log 2 ≥ x - 1/2!
        have hpt : ∀ i : Fin dA, - xLogx (hω_herm.eigenvalues i) ≤
            hω_herm.eigenvalues i * Real.log 2 + (1 / 2 - hω_herm.eigenvalues i) := by
          intro i
          by_cases hpos : 0 < hω_herm.eigenvalues i
          · simp only [xLogx, not_le.2 hpos, ↓reduceIte]
            have h1 : Real.log ((2 * hω_herm.eigenvalues i)⁻¹) ≤ (2 * hω_herm.eigenvalues i)⁻¹ - 1 :=
              Real.log_le_sub_one_of_pos (inv_pos.2 (by linarith))
            rw [Real.log_inv, Real.log_mul (by norm_num) hpos.ne'] at h1
            have hmul := mul_le_mul_of_nonneg_left h1 hpos.le
            have hsimp : hω_herm.eigenvalues i * ((2 * hω_herm.eigenvalues i)⁻¹ - 1) =
                1 / 2 - hω_herm.eigenvalues i := by
              field_simp [hpos.ne']
            linarith
          · have h0 : hω_herm.eigenvalues i = 0 := le_antisymm (not_lt.1 hpos) (hnn i)
            simp [h0, xLogx]
        calc - ∑ i : Fin dA, xLogx (hω_herm.eigenvalues i)
            = ∑ i : Fin dA, - xLogx (hω_herm.eigenvalues i) := by rw [Finset.sum_neg_distrib]
          _ ≤ ∑ i : Fin dA, (hω_herm.eigenvalues i * Real.log 2 + (1 / 2 - hω_herm.eigenvalues i)) :=
              Finset.sum_le_sum fun i _ => hpt i
          _ = (∑ i : Fin dA, hω_herm.eigenvalues i) * Real.log 2 +
                ((dA : ℝ) * (1 / 2) - ∑ i : Fin dA, hω_herm.eigenvalues i) := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
                Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ Real.log 2 := by
              rw [hsum1, one_mul]
              have hdA_le : (dA : ℝ) ≤ 2 := by exact_mod_cast hdA
              linarith
      exact hsum_neg
    linarith
  have hS_nn : 0 ≤ vnEntropy ω := by
    rw [hvn_eq, neg_nonneg]
    exact Finset.sum_nonpos fun i _ => by
      by_cases hpos : 0 < hω_herm.eigenvalues i
      · simp only [xLogx, not_le.2 hpos, ↓reduceIte]
        exact mul_nonpos_of_nonneg_of_nonpos hpos.le (Real.log_nonpos hpos.le (hle1 i))
      · simp [xLogx, not_lt.1 hpos]
  -- Now y := (1 - t) * log u ≤ 0 and u^(1 - t) = exp y ≤ 1 + y + y^2 / 2
  set y : ℝ := (1 - t) * Real.log u
  have hy_nonpos : y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1mt.le (Real.log_nonpos hu_pos.le hu_le1)
  have hnorm_eq : schattenNorm r ω = Real.exp y := by
    rw [schattenNorm_psd_eq ω hω_psd r, Real.rpow_def_of_pos hu_pos]
    congr 1
    have : 1 / r = 1 - t := by simp [r]
    rw [this, mul_comm]
  rw [hnorm_eq]
  have hy_upper : y ≤ - t * vnEntropy ω + 8 * t ^ 2 := by
    have hlog_le : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
    have hmul : y ≤ (1 - t) * (- (r - 1) * vnEntropy ω + 4 * (r - 1) ^ 2) :=
      mul_le_mul_of_nonneg_left (le_trans hlog_le hu_sub) h1mt.le
    have hprod : (1 - t) * (r - 1) = t := by rw [hrm1]; field_simp [h1mt.ne']
    have hsq_le : (1 - t) * (4 * (r - 1) ^ 2) ≤ 8 * t ^ 2 := by
      rw [hrm1]
      have hsimp : (1 - t) * (4 * (t / (1 - t)) ^ 2) = 4 * t ^ 2 / (1 - t) := by
        field_simp [h1mt.ne']
      rw [hsimp, div_le_iff₀ h1mt]
      nlinarith [sq_nonneg t]
    nlinarith
  have hy_lower : - 4 * t ≤ y := by
    have hj := (pure_qubit_schatten_jensen hdA ψ hψ).1 t ht0 (by linarith)
    rw [hnorm_eq, Real.exp_le_exp] at hj
    nlinarith
  have hy_sq : y ^ 2 / 2 ≤ 8 * t ^ 2 := by
    have h1 : - y ≤ 4 * t := by linarith
    have h2 : (- y) ^ 2 ≤ (4 * t) ^ 2 := pow_le_pow_left₀ (neg_nonneg.2 hy_nonpos) h1 2
    nlinarith
  have hexp := exp_le_quad_of_nonpos hy_nonpos
  change Real.exp y ≤ 1 - t * vnEntropy ω + 30 * t ^ 2
  nlinarith [sq_nonneg t]

private lemma binary_simplex_threshold {dA dB : ℕ}
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
    (hdA : dA ≤ 2) (hρ : IsDensityMatrix ρ) :
    (∀ t : ℝ, 0 < t → t < 1 →
      - Real.log (concaveRoofL (1 / (1 - t)) ρ) ≤ t * entanglementOfFormation ρ) ∧
    (- Real.log (concaveRoofLInfty ρ) ≤ entanglementOfFormation ρ) ∧
    Filter.Tendsto
      (fun t : ℝ => (- Real.log (concaveRoofL (1 / (1 - t)) ρ)) / t)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (entanglementOfFormation ρ)) := by
  let ι := Fin dA × Fin dB
  have hdA_pos : 0 < dA := by
    by_contra h0; have hd0 : dA = 0 := Nat.eq_zero_of_not_pos h0; subst hd0
    have htr0 : ρ.trace = 0 := by simp [Matrix.trace]
    rw [hρ.2] at htr0; exact one_ne_zero htr0
  have hdec0 : ∃ (k : ℕ) (t : Fin k → ℝ) (ψ : Fin k → ι → ℂ), IsPureDecomp ρ k t ψ :=
    densityMatrix_spectral_decomp ρ hρ
  have hEF_ne : { v : ℝ | ∃ (k : ℕ) (w : Fin k → ℝ) (ψ : Fin k → ι → ℂ),
      IsPureDecomp ρ k w ψ ∧ v = ∑ j, w j * vnEntropy (ptraceR (pureProj (ψ j))) }.Nonempty := by
    rcases hdec0 with ⟨k, w, ψ, hdec⟩
    exact ⟨_, k, w, ψ, hdec, rfl⟩
  have hEF_bdd : BddBelow { v : ℝ | ∃ (k : ℕ) (w : Fin k → ℝ) (ψ : Fin k → ι → ℂ),
      IsPureDecomp ρ k w ψ ∧ v = ∑ j, w j * vnEntropy (ptraceR (pureProj (ψ j))) } := by
    refine ⟨0, ?_⟩
    rintro v ⟨k, w, ψ, hdec, rfl⟩
    refine Finset.sum_nonneg fun j _ => mul_nonneg (hdec.1 j) ?_
    have ⟨hpsd, htr⟩ := ptraceR_pureProj_psd_trace (ψ j)
    have htr1 : (ptraceR (pureProj (ψ j))).trace.re = 1 := htr.trans (hdec.2.2.1 j)
    have hsum1 := (herm_trace_re_eq_sum_eigs hpsd.isHermitian).symm.trans htr1
    unfold vnEntropy
    simp only [hermEigenvalues, hpsd.isHermitian, ↓reduceDIte, neg_nonneg]
    exact Finset.sum_nonpos fun i _ => by
      have hnn := hpsd.eigenvalues_nonneg i
      have hle1 : hpsd.isHermitian.eigenvalues i ≤ 1 :=
        hsum1 ▸ Finset.single_le_sum (f := hpsd.isHermitian.eigenvalues)
          (fun l _ => hpsd.eigenvalues_nonneg l) (Finset.mem_univ i)
      by_cases hpos : 0 < hpsd.isHermitian.eigenvalues i
      · simp only [xLogx, not_le.2 hpos, ↓reduceIte]
        exact mul_nonpos_of_nonneg_of_nonpos hpos.le (Real.log_nonpos hpos.le hle1)
      · simp [xLogx, not_lt.1 hpos]
  have hLr_bdd : ∀ r : ℝ, 1 ≤ r → BddAbove { v : ℝ | ∃ (k : ℕ) (w : Fin k → ℝ) (ψ : Fin k → ι → ℂ),
      IsPureDecomp ρ k w ψ ∧ v = ∑ j, w j * schattenNorm r (ptraceR (pureProj (ψ j))) } := by
    intro r hr
    refine ⟨1, ?_⟩
    rintro v ⟨k, w, ψ, hdec, rfl⟩
    calc ∑ j : Fin k, w j * schattenNorm r (ptraceR (pureProj (ψ j)))
        ≤ ∑ j : Fin k, w j * 1 := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (by
          have ⟨hpsd, htr⟩ := ptraceR_pureProj_psd_trace (ψ j)
          have htr1 : (ptraceR (pureProj (ψ j))).trace.re = 1 := htr.trans (hdec.2.2.1 j)
          simpa [htr1] using ((schatten_psd_bounds hdA_pos _ hpsd).2.2 r hr).2) (hdec.1 j)
      _ = 1 := by simp [hdec.2.1]
  have hLinf_bdd : BddAbove { v : ℝ | ∃ (k : ℕ) (w : Fin k → ℝ) (ψ : Fin k → ι → ℂ),
      IsPureDecomp ρ k w ψ ∧ v = ∑ j, w j * schattenInftyNorm (ptraceR (pureProj (ψ j))) } := by
    refine ⟨1, ?_⟩
    rintro v ⟨k, w, ψ, hdec, rfl⟩
    calc ∑ j : Fin k, w j * schattenInftyNorm (ptraceR (pureProj (ψ j)))
        ≤ ∑ j : Fin k, w j * 1 := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (by
          have ⟨hpsd, htr⟩ := ptraceR_pureProj_psd_trace (ψ j)
          have htr1 : (ptraceR (pureProj (ψ j))).trace.re = 1 := htr.trans (hdec.2.2.1 j)
          simpa [htr1] using (schatten_psd_bounds hdA_pos _ hpsd).2.1) (hdec.1 j)
      _ = 1 := by simp [hdec.2.1]
  have hLr_pos : ∀ r : ℝ, 1 ≤ r → 0 < concaveRoofL r ρ := by
    intro r hr
    rcases hdec0 with ⟨k, w, ψ, hdec⟩
    have hlb : 1 / (dA : ℝ) ≤ ∑ j : Fin k, w j * schattenNorm r (ptraceR (pureProj (ψ j))) := by
      calc 1 / (dA : ℝ) = ∑ j : Fin k, w j * (1 / (dA : ℝ)) := by rw [← Finset.sum_mul, hdec.2.1, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (by
            have ⟨hpsd, htr⟩ := ptraceR_pureProj_psd_trace (ψ j)
            have htr1 : (ptraceR (pureProj (ψ j))).trace.re = 1 := htr.trans (hdec.2.2.1 j)
            simpa [htr1] using ((schatten_psd_bounds hdA_pos _ hpsd).2.2 r hr).1) (hdec.1 j)
    exact lt_of_lt_of_le (one_div_pos.2 (Nat.cast_pos.2 hdA_pos))
      (le_trans hlb (le_csSup (hLr_bdd r hr) ⟨k, w, ψ, hdec, rfl⟩))
  have hLinf_pos : 0 < concaveRoofLInfty ρ := by
    rcases hdec0 with ⟨k, w, ψ, hdec⟩
    have hlb : 1 / (dA : ℝ) ≤ ∑ j : Fin k, w j * schattenInftyNorm (ptraceR (pureProj (ψ j))) := by
      calc 1 / (dA : ℝ) = ∑ j : Fin k, w j * (1 / (dA : ℝ)) := by rw [← Finset.sum_mul, hdec.2.1, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (by
            have ⟨hpsd, htr⟩ := ptraceR_pureProj_psd_trace (ψ j)
            have htr1 : (ptraceR (pureProj (ψ j))).trace.re = 1 := htr.trans (hdec.2.2.1 j)
            simpa [htr1] using (schatten_psd_bounds hdA_pos _ hpsd).1) (hdec.1 j)
    exact lt_of_lt_of_le (one_div_pos.2 (Nat.cast_pos.2 hdA_pos))
      (le_trans hlb (le_csSup hLinf_bdd ⟨k, w, ψ, hdec, rfl⟩))
  have hjensen_fin : ∀ t : ℝ, 0 < t → t < 1 →
      - Real.log (concaveRoofL (1 / (1 - t)) ρ) ≤ t * entanglementOfFormation ρ := by
    intro t ht0 ht1
    have hr1 : 1 ≤ 1 / (1 - t) := by rw [one_le_div (sub_pos.2 ht1)]; linarith
    have hpos := hLr_pos (1 / (1 - t)) hr1
    rw [← div_le_iff₀' ht0]
    refine le_csInf hEF_ne ?_
    rintro v ⟨k, w, ψ, hdec, rfl⟩
    rw [div_le_iff₀' ht0]
    have hexp_le : Real.exp (- t * ∑ j : Fin k, w j * vnEntropy (ptraceR (pureProj (ψ j)))) ≤
        concaveRoofL (1 / (1 - t)) ρ := by
      have hj := convexOn_exp.map_sum_le (t := Finset.univ) (w := w)
        (p := fun j => - t * vnEntropy (ptraceR (pureProj (ψ j))))
        (fun j _ => hdec.1 j) hdec.2.1 (fun _ _ => Set.mem_univ _)
      have hlhs : ∑ j : Fin k, w j • (- t * vnEntropy (ptraceR (pureProj (ψ j)))) =
          - t * ∑ j : Fin k, w j * vnEntropy (ptraceR (pureProj (ψ j))) := by
        simp only [smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hlhs] at hj
      refine le_trans hj ?_
      have hsum_le : ∑ j : Fin k, w j • Real.exp (- t * vnEntropy (ptraceR (pureProj (ψ j)))) ≤
          ∑ j : Fin k, w j * schattenNorm (1 / (1 - t)) (ptraceR (pureProj (ψ j))) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
          ((pure_qubit_schatten_jensen hdA (ψ j) (hdec.2.2.1 j)).1 t ht0 ht1) (hdec.1 j)
      exact le_trans hsum_le (le_csSup (hLr_bdd _ hr1) ⟨k, w, ψ, hdec, rfl⟩)
    have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
    rw [Real.log_exp] at hlog
    linarith
  have hjensen_inf : - Real.log (concaveRoofLInfty ρ) ≤ entanglementOfFormation ρ := by
    refine le_csInf hEF_ne ?_
    rintro v ⟨k, w, ψ, hdec, rfl⟩
    have hexp_le : Real.exp (- ∑ j : Fin k, w j * vnEntropy (ptraceR (pureProj (ψ j)))) ≤
        concaveRoofLInfty ρ := by
      have hj := convexOn_exp.map_sum_le (t := Finset.univ) (w := w)
        (p := fun j => - vnEntropy (ptraceR (pureProj (ψ j))))
        (fun j _ => hdec.1 j) hdec.2.1 (fun _ _ => Set.mem_univ _)
      have hlhs : ∑ j : Fin k, w j • (- vnEntropy (ptraceR (pureProj (ψ j)))) =
          - ∑ j : Fin k, w j * vnEntropy (ptraceR (pureProj (ψ j))) := by
        simp only [smul_eq_mul, mul_neg, Finset.sum_neg_distrib]
      rw [hlhs] at hj
      refine le_trans hj ?_
      have hsum_le : ∑ j : Fin k, w j • Real.exp (- vnEntropy (ptraceR (pureProj (ψ j)))) ≤
          ∑ j : Fin k, w j * schattenInftyNorm (ptraceR (pureProj (ψ j))) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
          ((pure_qubit_schatten_jensen hdA (ψ j) (hdec.2.2.1 j)).2) (hdec.1 j)
      exact le_trans hsum_le (le_csSup hLinf_bdd ⟨k, w, ψ, hdec, rfl⟩)
    have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
    rw [Real.log_exp] at hlog
    linarith
  refine ⟨hjensen_fin, hjensen_inf, ?_⟩
  -- Squeeze theorem on (0, 1/4]: E_F(ρ) - 30 t ≤ (-log L_{1/(1-t)}(ρ)) / t ≤ E_F(ρ)
  have hlow_lim : Filter.Tendsto (fun t : ℝ => entanglementOfFormation ρ - 30 * t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (entanglementOfFormation ρ)) := by
    have h1 : Filter.Tendsto (fun t : ℝ => entanglementOfFormation ρ - 30 * t)
        (nhds (0 : ℝ)) (nhds (entanglementOfFormation ρ - 30 * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul Filter.tendsto_id)
    simpa using h1.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with t ⟨ht0, ht1⟩
    have hr1 : 1 ≤ 1 / (1 - t) := by rw [one_le_div (by linarith)]; linarith
    have hLr_le : concaveRoofL (1 / (1 - t)) ρ ≤ 1 - t * entanglementOfFormation ρ + 30 * t ^ 2 := by
      rcases hdec0 with ⟨k0, w0, ψ0, hdec0'⟩
      refine csSup_le ⟨_, k0, w0, ψ0, hdec0', rfl⟩ ?_
      rintro v ⟨k, w, ψ, hdec, rfl⟩
      calc ∑ j : Fin k, w j * schattenNorm (1 / (1 - t)) (ptraceR (pureProj (ψ j)))
          ≤ ∑ j : Fin k, w j * (1 - t * vnEntropy (ptraceR (pureProj (ψ j))) + 30 * t ^ 2) :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
              (pure_qubit_schatten_upper hdA (ψ j) (hdec.2.2.1 j) t ht0 ht1.le) (hdec.1 j)
        _ = (∑ j : Fin k, w j) - t * (∑ j : Fin k, w j * vnEntropy (ptraceR (pureProj (ψ j)))) +
              (∑ j : Fin k, w j) * (30 * t ^ 2) := by
            simp only [mul_add, mul_sub, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib,
              ← Finset.sum_mul]
            congr 1; congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ ≤ 1 - t * entanglementOfFormation ρ + 30 * t ^ 2 := by
            rw [hdec.2.1, one_mul]
            have hEF_le : entanglementOfFormation ρ ≤
                ∑ j : Fin k, w j * vnEntropy (ptraceR (pureProj (ψ j))) :=
              csInf_le hEF_bdd ⟨k, w, ψ, hdec, rfl⟩
            nlinarith
    have hpos := hLr_pos (1 / (1 - t)) hr1
    have hlog := Real.log_le_sub_one_of_pos hpos
    have hneg_log : t * entanglementOfFormation ρ - 30 * t ^ 2 ≤
        - Real.log (concaveRoofL (1 / (1 - t)) ρ) := by linarith
    rw [le_div_iff₀ ht0]
    nlinarith
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ⟨ht0, ht1⟩
    rw [div_le_iff₀ ht0]
    have := hjensen_fin t ht0 ht1
    linarith

end BinarySimplexThreshold

/-- **3. Concave-Roof Duality (Lemma A.1), Separable Fidelity `F_sep = L_∞`
(Eq. (A.7)), and Binary-Simplex Dilution Threshold (Eq. (A.11)).** -/
theorem sec7_concave_roof_duality_and_fidelity :
    -- (1) Lemma A.1 (finite r ≥ 1)
    (∀ (dA dB : ℕ) (r : ℝ) (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ),
      1 ≤ r → IsDensityMatrix ρ →
      concaveRoofL r ρ =
        sInf { u : ℝ | ∃ H : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ,
          H.IsHermitian ∧
          (∀ z : Fin dA × Fin dB → ℂ,
            schattenNorm r (ptraceR (pureProj z)) ≤ (star z ⬝ᵥ (H *ᵥ z)).re) ∧
          u = (H * ρ).trace.re } ∧
      (∀ H : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ,
        H.IsHermitian →
        (∀ z : Fin dA × Fin dB → ℂ,
          schattenNorm r (ptraceR (pureProj z)) ≤ (star z ⬝ᵥ (H *ᵥ z)).re) →
        H.PosDef ∧ nuR r (dualFilterStinespring H) ≤ 1) ∧
      (∀ H : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ,
        H.PosDef → nuR r (dualFilterStinespring H) ≤ 1 →
        ∀ z : Fin dA × Fin dB → ℂ,
          schattenNorm r (ptraceR (pureProj z)) ≤ (star z ⬝ᵥ (H *ᵥ z)).re)) ∧
    -- (2) Lemma A.1 (r = ∞)
    (∀ (dA dB : ℕ) (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ),
      IsDensityMatrix ρ →
      concaveRoofLInfty ρ =
        sInf { u : ℝ | ∃ H : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ,
          H.IsHermitian ∧
          (∀ z : Fin dA × Fin dB → ℂ,
            schattenInftyNorm (ptraceR (pureProj z)) ≤ (star z ⬝ᵥ (H *ᵥ z)).re) ∧
          u = (H * ρ).trace.re } ∧
      (∀ H : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ,
        H.IsHermitian →
        (∀ z : Fin dA × Fin dB → ℂ,
          schattenInftyNorm (ptraceR (pureProj z)) ≤ (star z ⬝ᵥ (H *ᵥ z)).re) →
        H.PosDef ∧ nuInfty (dualFilterStinespring H) ≤ 1) ∧
      (∀ H : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ,
        H.PosDef → nuInfty (dualFilterStinespring H) ≤ 1 →
        ∀ z : Fin dA × Fin dB → ℂ,
          schattenInftyNorm (ptraceR (pureProj z)) ≤ (star z ⬝ᵥ (H *ᵥ z)).re)) ∧
    -- (3) Eq. (A.7): F_sep(ρ) = L_∞(ρ) for every finite-dimensional bipartite state
    (∀ (dA dB : ℕ) (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ),
      IsDensityMatrix ρ → sepFidelity ρ = concaveRoofLInfty ρ) ∧
    -- (4) Eq. (A.11): binary-simplex right derivative and sharp threshold at E_F(ρ)
    (∀ (dA dB : ℕ) (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ),
      dA ≤ 2 → IsDensityMatrix ρ →
      (∀ t : ℝ, 0 < t → t < 1 →
        - Real.log (concaveRoofL (1 / (1 - t)) ρ) ≤ t * entanglementOfFormation ρ) ∧
      (- Real.log (concaveRoofLInfty ρ) ≤ entanglementOfFormation ρ) ∧
      Filter.Tendsto
        (fun t : ℝ => (- Real.log (concaveRoofL (1 / (1 - t)) ρ)) / t)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (entanglementOfFormation ρ))) :=
  ⟨fun _ _ r ρ hr hρ => lemma71_finite r ρ hr hρ,
   fun _ _ ρ hρ => lemma71_infty ρ hρ,
   fun _ _ ρ hρ => sepFidelity_eq_concaveRoofLInfty ρ hρ,
   fun _ _ ρ hdA hρ => binary_simplex_threshold ρ hdA hρ⟩

end QubitAdditivity
