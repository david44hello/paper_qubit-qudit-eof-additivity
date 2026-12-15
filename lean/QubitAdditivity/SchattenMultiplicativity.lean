/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib
public import QubitAdditivity.Core
public import QubitAdditivity.TwoRowAnalysis
public import QubitAdditivity.Matching
public import QubitAdditivity.EntanglementOfFormation

/-!
# All-Order Multiplicativity of Maximum Output Schatten Norms (Section 5)

Proves:
- Shared CP-map, Stinespring, Schatten-norm scaling/Schmidt/boundedness, and Lemma 6.1
  output-entropy-roof (`outputEntropyRoof V ρ = E_F(V ρ V*)`) helpers;
- Theorem 1.2(1): complete multiplicativity `ν_r(N ⊗ M) = ν_r(N) ν_r(M)` for arbitrary (possibly
  non-trace-preserving) finite-dimensional CP maps with `dOut ≤ 2 ∨ dE ≤ 2` and all `1 ≤ r ≤ ∞`;
- Theorem 1.2(2): strong additivity of all minimum output Rényi entropies `S_{r,min}` (`1 ≤ r ≤ ∞`)
  for CPTP channels with `dOut ≤ 2 ∨ dE ≤ 2`.
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder
open Polynomial

section SharedCPAndSchattenHelpers

lemma cpApply_pureProj {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (V : Matrix (β × γ) α ℂ) (ψ : α → ℂ) :
    cpApply V (pureProj ψ) = ptraceR (pureProj (V *ᵥ ψ)) := by
  ext b1 b2
  simp only [cpApply, ptraceR, pureProj, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [star_sum, Finset.sum_mul]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ => by
    simp only [star_mul']; ring

lemma cpComp_pureProj {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (V : Matrix (β × γ) α ℂ) (ψ : α → ℂ) :
    cpComp V (pureProj ψ) = ptraceL (pureProj (V *ᵥ ψ)) := by
  ext e1 e2
  simp only [cpComp, ptraceL, pureProj, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [star_sum, Finset.sum_mul]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ => by
    simp only [star_mul']; ring

lemma cpApply_posSemidef {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq γ]
    (V : Matrix (β × γ) α ℂ) {X : Matrix α α ℂ} (hX : X.PosSemidef) :
    (cpApply V X).PosSemidef :=
  ptraceR_posSemidef (posSemidef_conj_matrix hX V)

lemma cpApply_trace_of_isCPTP {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] {V : Matrix (β × γ) α ℂ} (hV : IsCPTP V) (X : Matrix α α ℂ) :
    (cpApply V X).trace = X.trace := by
  unfold cpApply
  rw [ptraceR_trace, Matrix.trace_mul_cycle, hV, Matrix.one_mul]

lemma cpApply_isDensityMatrix {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq γ] {V : Matrix (β × γ) α ℂ} (hV : IsCPTP V)
    {ρ : Matrix α α ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (cpApply V ρ) :=
  ⟨cpApply_posSemidef V hρ.1, by rw [cpApply_trace_of_isCPTP hV, hρ.2]⟩

lemma cpApply_smul {α β γ : Type*} [Fintype α] [Fintype γ]
    (V : Matrix (β × γ) α ℂ) (c : ℂ) (X : Matrix α α ℂ) :
    cpApply V (c • X) = c • cpApply V X := by
  ext b1 b2
  simp [cpApply, ptraceR, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum]

lemma cpApply_sum_smul {α β γ ι : Type*} [Fintype α] [Fintype γ]
    (V : Matrix (β × γ) α ℂ) (s : Finset ι) (c : ι → ℂ) (X : ι → Matrix α α ℂ) :
    cpApply V (∑ k ∈ s, c k • X k) = ∑ k ∈ s, c k • cpApply V (X k) := by
  unfold cpApply
  rw [Matrix.mul_sum, Matrix.sum_mul]
  have h1 : ∑ k ∈ s, V * (c k • X k) * Vᴴ = ∑ k ∈ s, c k • (V * X k * Vᴴ) :=
    Finset.sum_congr rfl fun k _ => by simp [Matrix.mul_smul, Matrix.smul_mul]
  rw [h1, ptraceR_sum_smul]

lemma isUnitVec_mulVec_of_isCPTP {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] {V : Matrix (β × γ) α ℂ} (hV : IsCPTP V) {ψ : α → ℂ} (hψ : isUnitVec ψ) :
    isUnitVec (V *ᵥ ψ) := by
  have htr : (pureProj (V *ᵥ ψ)).trace = (pureProj ψ).trace := by
    rw [← ptraceR_trace, ← cpApply_pureProj, cpApply_trace_of_isCPTP hV]
  rw [pureProj_trace, pureProj_trace] at htr
  have hreal := Complex.ofReal_injective htr
  exact hreal.trans hψ

lemma cpTensor_isCPTP {α β γ α' β' γ' : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype α'] [Fintype β'] [Fintype γ']
    [DecidableEq α] [DecidableEq α']
    {V : Matrix (β × γ) α ℂ} {W : Matrix (β' × γ') α' ℂ}
    (hV : IsCPTP V) (hW : IsCPTP W) :
    IsCPTP (cpTensor V W) := by
  ext p q
  rw [Matrix.mul_apply]
  simp_rw [Matrix.conjTranspose_apply, cpTensor]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, star_mul']
  have h1 : ∑ b : β, ∑ b' : β', ∑ e : γ, ∑ e' : γ',
      star (V (b, e) p.1) * star (W (b', e') p.2) * (V (b, e) q.1 * W (b', e') q.2) =
      ((Vᴴ * V) p.1 q.1) * ((Wᴴ * W) p.2 q.2) := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp_rw [Matrix.conjTranspose_apply, Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e' _ => by ring
  rw [h1, hV, hW, Matrix.one_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases hpq : p = q
  · subst hpq; simp
  · have hne : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
      by_contra h; push Not at h; exact hpq (Prod.ext h.1 h.2)
    rcases hne with h | h <;> simp [hpq, h]

lemma cpTensorFin_isCPTP {dIn dOut dE dIn' dOut' dE' : ℕ}
    {V : Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ}
    {W : Matrix (Fin dOut' × Fin dE') (Fin dIn') ℂ}
    (hV : IsCPTP V) (hW : IsCPTP W) :
    IsCPTP (cpTensorFin V W) := by
  have heq : cpTensorFin V W =
      Matrix.reindex (finProdFinEquiv.prodCongr finProdFinEquiv) finProdFinEquiv (cpTensor V W) := by
    ext ⟨b, e⟩ a
    simp [cpTensorFin, cpTensor, Equiv.prodCongr_symm, Equiv.prodCongr_apply]
  rw [IsCPTP, heq, reindex_conjTranspose_mul, cpTensor_isCPTP hV hW]
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply,
    EmbeddingLike.apply_eq_iff_eq]

lemma cpTensorPow_isCPTP {dIn dOut dE : ℕ}
    {V : Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ} (hV : IsCPTP V) :
    ∀ n : ℕ, IsCPTP (cpTensorPow V n)
  | 0 => by
    ext i j
    rw [Matrix.mul_apply]
    simp_rw [Matrix.conjTranspose_apply, cpTensorPow]
    have h1 : (∑ _ : Fin (dOut ^ 0) × Fin (dE ^ 0), (1 : ℂ)) = 1 := by
      change ∑ _ : Fin 1 × Fin 1, (1 : ℂ) = 1
      simp
    have hij : i = j := Fin.ext (by
      have hi := i.isLt; have hj := j.isLt; simp only [Nat.pow_zero] at hi hj; omega)
    subst hij
    simpa [Matrix.one_apply] using h1
  | n + 1 => cpTensorFin_isCPTP (cpTensorPow_isCPTP hV n) hV

lemma cpApply_cpTensor_pure_prod {α β γ α' β' γ' : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype α'] [Fintype β'] [Fintype γ']
    (V : Matrix (β × γ) α ℂ) (W : Matrix (β' × γ') α' ℂ) (ψ1 : α → ℂ) (ψ2 : α' → ℂ) :
    cpApply (cpTensor V W) (pureProj (fun p : α × α' => ψ1 p.1 * ψ2 p.2)) =
      Matrix.kronecker (cpApply V (pureProj ψ1)) (cpApply W (pureProj ψ2)) := by
  rw [cpApply_pureProj, cpApply_pureProj, cpApply_pureProj]
  have hmul : cpTensor V W *ᵥ (fun p : α × α' => ψ1 p.1 * ψ2 p.2) =
      fun q : (β × β') × (γ × γ') => (V *ᵥ ψ1) (q.1.1, q.2.1) * (W *ᵥ ψ2) (q.1.2, q.2.2) := by
    ext q
    simp only [Matrix.mulVec, dotProduct, cpTensor, Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ => by ring
  rw [hmul]
  ext p q
  change ∑ x : γ × γ',
      ((V *ᵥ ψ1) (p.1, x.1) * (W *ᵥ ψ2) (p.2, x.2)) *
        star ((V *ᵥ ψ1) (q.1, x.1) * (W *ᵥ ψ2) (q.2, x.2)) =
    (∑ e : γ, (V *ᵥ ψ1) (p.1, e) * star ((V *ᵥ ψ1) (q.1, e))) *
      (∑ e' : γ', (W *ᵥ ψ2) (p.2, e') * star ((W *ᵥ ψ2) (q.2, e')))
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e' _ => ?_
  simp only [star_mul']; ring

lemma schattenNorm_nonneg {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (p : ℝ) (X : Matrix α β ℂ) : 0 ≤ schattenNorm p X := by
  unfold schattenNorm
  exact Real.rpow_nonneg (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (le_max_left _ _) _) _

lemma schattenInftyNorm_nonneg {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (X : Matrix α β ℂ) : 0 ≤ schattenInftyNorm X :=
  Real.sqrt_nonneg _

lemma schattenNorm_zero {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {p : ℝ} (hp : 0 < p) : schattenNorm p (0 : Matrix α β ℂ) = 0 := by
  unfold schattenNorm
  have h0 : ∀ j : β, hermEigenvalues ((0 : Matrix α β ℂ)ᴴ * (0 : Matrix α β ℂ)) j = 0 := by
    intro j
    rw [Matrix.mul_zero]
    have htr := trace_re_eq_sum_hermEigenvalues (Matrix.PosSemidef.zero (n := β)).isHermitian
    simp only [Matrix.trace_zero, Complex.zero_re] at htr
    exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
      hermEigenvalues_nonneg Matrix.PosSemidef.zero k).mp htr.symm j (Finset.mem_univ j)
  simp_rw [h0, max_self, Real.zero_rpow (by linarith : p / 2 ≠ 0), Finset.sum_const_zero,
    Real.zero_rpow (by positivity : (1 / p : ℝ) ≠ 0)]

lemma schattenInftyNorm_zero {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] :
    schattenInftyNorm (0 : Matrix α β ℂ) = 0 := by
  unfold schattenInftyNorm
  have h0 : ∀ j : β, max 0 (hermEigenvalues ((0 : Matrix α β ℂ)ᴴ * (0 : Matrix α β ℂ)) j) = 0 := by
    intro j
    rw [Matrix.mul_zero]
    have htr := trace_re_eq_sum_hermEigenvalues (Matrix.PosSemidef.zero (n := β)).isHermitian
    simp only [Matrix.trace_zero, Complex.zero_re] at htr
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
      hermEigenvalues_nonneg Matrix.PosSemidef.zero k).mp htr.symm j (Finset.mem_univ j)
    simp [hj]
  have hfold : Finset.univ.fold max (0 : ℝ)
      (fun j : β => max 0 (hermEigenvalues ((0 : Matrix α β ℂ)ᴴ * (0 : Matrix α β ℂ)) j)) = 0 := by
    apply le_antisymm
    · rw [Finset.fold_max_le]
      exact ⟨le_rfl, fun j _ => by rw [h0 j]⟩
    · exact init_le_fold_max _ _ _
  rw [hfold, Real.sqrt_zero]

lemma schattenNorm_smul_nonneg_psd {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) {r : ℝ} (hr : 1 ≤ r) :
    schattenNorm r ((c : ℂ) • A) = c * schattenNorm r A := by
  by_cases hc0 : c = 0
  · subst hc0
    simp only [Complex.ofReal_zero, zero_smul, zero_mul]
    exact schattenNorm_zero (by linarith)
  · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    have hcA : ((c : ℂ) • A).PosSemidef :=
      hA.smul (Complex.le_def.mpr ⟨by simpa using hc, by simp⟩)
    rw [schattenNorm_eq_of_posSemidef hcA hr, schattenNorm_eq_of_posSemidef hA hr]
    let U : Matrix α α ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix α α ℂ)
    have hU : Uᴴ * U = 1 := eigUnitary_star_mul_self hA.isHermitian
    have hfac : (c : ℂ) • A =
        U * Matrix.diagonal (fun i => ((c * hA.isHermitian.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
      have hspec := spectral_eq hA.isHermitian
      conv_lhs => rw [hspec]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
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
        max_eq_right (mul_nonneg hc (hA.eigenvalues_nonneg i))]
      rw [hermEigenvalues_eq_eigenvalues hA.isHermitian,
          Real.mul_rpow hc (hA.eigenvalues_nonneg i)]
    rw [hL, hR] at hsum
    have hsum' : ∑ i : α, (hermEigenvalues ((c : ℂ) • A) i) ^ r =
        c ^ r * ∑ i : α, (hermEigenvalues A i) ^ r := by
      change ∑ i : α, (hermEigenvalues ((c : ℂ) • A) i) ^ r =
          ∑ i : α, c ^ r * (hermEigenvalues A i) ^ r at hsum
      rw [hsum, ← Finset.mul_sum]
    rw [hsum', Real.mul_rpow (Real.rpow_nonneg hc r)
          (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hermEigenvalues_nonneg hA i) r),
        ← Real.rpow_mul hc, mul_one_div_cancel (by linarith : r ≠ 0), Real.rpow_one]

lemma schattenInftyNorm_smul_nonneg_psd {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    schattenInftyNorm ((c : ℂ) • A) = c * schattenInftyNorm A := by
  by_cases hc0 : c = 0
  · subst hc0
    simp only [Complex.ofReal_zero, zero_smul, zero_mul]
    exact schattenInftyNorm_zero
  · let C1 : Matrix (Fin 1) (Fin 1) ℂ := fun _ _ => (c : ℂ)
    have hA_eq : (c : ℂ) • A =
        Matrix.reindex (Equiv.uniqueProd α (Fin 1)) (Equiv.uniqueProd α (Fin 1))
          (Matrix.kronecker C1 A) := by
      ext i j
      rfl
    have hC_psd : C1.PosSemidef := by
      have h1 : C1 = (c : ℂ) • pureProj (fun _ : Fin 1 => (1 : ℂ)) := by
        ext i j; simp [C1, pureProj]
      rw [h1]
      exact (pureProj_posSemidef _).smul (Complex.le_def.mpr ⟨by simpa using hc, by simp⟩)
    rw [hA_eq, schattenInftyNorm_reindex, schattenInftyNorm_kronecker_psd hC_psd hA]
    congr 1
    rw [schattenInftyNorm_eq_of_posSemidef hC_psd]
    have heig : hermEigenvalues C1 0 = c := by
      have htr := trace_re_eq_sum_hermEigenvalues hC_psd.isHermitian
      simp only [C1, Fin.sum_univ_one, Matrix.trace] at htr
      exact htr.symm
    have hfold : Finset.univ.fold max (0 : ℝ) (fun i : Fin 1 => hermEigenvalues C1 i) = c := by
      apply le_antisymm
      · rw [Finset.fold_max_le]
        refine ⟨hc, fun i _ => ?_⟩
        have hi : i = 0 := Subsingleton.elim i 0
        rw [hi, heig]
      · rw [← heig]
        exact le_fold_max_of_mem (b := (0 : ℝ))
          (f := fun i : Fin 1 => hermEigenvalues C1 i) (Finset.mem_univ 0)
    exact hfold

lemma schattenNorm_le_trace_re {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.PosSemidef) {r : ℝ} (hr : 1 ≤ r) :
    schattenNorm r A ≤ A.trace.re := by
  rw [schattenNorm_eq_of_posSemidef hA hr]
  set T := A.trace.re
  have hT_eq : ∑ i : α, hermEigenvalues A i = T :=
    (trace_re_eq_sum_hermEigenvalues hA.isHermitian).symm
  have hT_nn : 0 ≤ T := by
    rw [← hT_eq]; exact Finset.sum_nonneg fun i _ => hermEigenvalues_nonneg hA i
  have hterm : ∀ i : α, (hermEigenvalues A i) ^ r ≤ hermEigenvalues A i * T ^ (r - 1) := by
    intro i
    have hi0 := hermEigenvalues_nonneg hA i
    have hiT : hermEigenvalues A i ≤ T := hermEigenvalues_le_trace_re hA i
    by_cases h0 : hermEigenvalues A i = 0
    · rw [h0, Real.zero_rpow (by linarith), zero_mul]
    · have hipos : 0 < hermEigenvalues A i := lt_of_le_of_ne hi0 (Ne.symm h0)
      have h1 : (hermEigenvalues A i) ^ r = hermEigenvalues A i * (hermEigenvalues A i) ^ (r - 1) := by
        rw [← Real.rpow_one_add' hi0 (by linarith)]; congr 1; ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hi0 hiT (by linarith)) hi0
  have hsum_le : ∑ i : α, (hermEigenvalues A i) ^ r ≤ T ^ r := by
    calc ∑ i : α, (hermEigenvalues A i) ^ r
        ≤ ∑ i : α, hermEigenvalues A i * T ^ (r - 1) := Finset.sum_le_sum fun i _ => hterm i
      _ = T * T ^ (r - 1) := by rw [← Finset.sum_mul, hT_eq]
      _ = T ^ r := by
          by_cases hT0 : T = 0
          · rw [hT0]; simp [Real.zero_rpow (by linarith : r ≠ 0)]
          · rw [← Real.rpow_one_add' hT_nn (by linarith)]; congr 1; ring
  calc (∑ i : α, (hermEigenvalues A i) ^ r) ^ (1 / r)
      ≤ (T ^ r) ^ (1 / r) :=
        Real.rpow_le_rpow
          (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hermEigenvalues_nonneg hA i) r)
          hsum_le (by positivity)
    _ = T := by rw [← Real.rpow_mul hT_nn, mul_one_div_cancel (by linarith : r ≠ 0), Real.rpow_one]

lemma schattenInftyNorm_le_trace_re {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.PosSemidef) :
    schattenInftyNorm A ≤ A.trace.re := by
  rw [schattenInftyNorm_eq_of_posSemidef hA, Finset.fold_max_le]
  have hT_nn : 0 ≤ A.trace.re := by
    rw [trace_re_eq_sum_hermEigenvalues hA.isHermitian]
    exact Finset.sum_nonneg fun i _ => hermEigenvalues_nonneg hA i
  exact ⟨hT_nn, fun i _ => hermEigenvalues_le_trace_re hA i⟩

lemma schattenNorm_pos_of_isDensityMatrix {α : Type*} [Fintype α] [DecidableEq α]
    {ρ : Matrix α α ℂ} (hρ : IsDensityMatrix ρ) {r : ℝ} (hr : 1 ≤ r) :
    0 < schattenNorm r ρ := by
  rw [schattenNorm_eq_of_posSemidef hρ.1 hr]
  have htr : ∑ i : α, hermEigenvalues ρ i = 1 := by
    rw [← trace_re_eq_sum_hermEigenvalues hρ.1.isHermitian, hρ.2]; simp
  have hex : ∃ i0 : α, 0 < hermEigenvalues ρ i0 := by
    by_contra hno; push Not at hno
    have h0 : ∑ i : α, hermEigenvalues ρ i = 0 :=
      Finset.sum_eq_zero fun i _ => le_antisymm (hno i) (hermEigenvalues_nonneg hρ.1 i)
    linarith
  obtain ⟨i0, hi0⟩ := hex
  have hsum_pos : 0 < ∑ i : α, (hermEigenvalues ρ i) ^ r := by
    calc 0 < (hermEigenvalues ρ i0) ^ r := Real.rpow_pos_of_pos hi0 r
      _ ≤ ∑ i : α, (hermEigenvalues ρ i) ^ r :=
        Finset.single_le_sum (fun i _ => Real.rpow_nonneg (hermEigenvalues_nonneg hρ.1 i) r)
          (Finset.mem_univ i0)
  exact Real.rpow_pos_of_pos hsum_pos _

lemma schattenInftyNorm_pos_of_isDensityMatrix {α : Type*} [Fintype α] [DecidableEq α]
    {ρ : Matrix α α ℂ} (hρ : IsDensityMatrix ρ) :
    0 < schattenInftyNorm ρ := by
  rw [schattenInftyNorm_eq_of_posSemidef hρ.1]
  have htr : ∑ i : α, hermEigenvalues ρ i = 1 := by
    rw [← trace_re_eq_sum_hermEigenvalues hρ.1.isHermitian, hρ.2]; simp
  have hex : ∃ i0 : α, 0 < hermEigenvalues ρ i0 := by
    by_contra hno; push Not at hno
    have h0 : ∑ i : α, hermEigenvalues ρ i = 0 :=
      Finset.sum_eq_zero fun i _ => le_antisymm (hno i) (hermEigenvalues_nonneg hρ.1 i)
    linarith
  obtain ⟨i0, hi0⟩ := hex
  exact lt_of_lt_of_le hi0 (le_fold_max_of_mem (b := (0 : ℝ))
    (f := fun i : α => hermEigenvalues ρ i) (Finset.mem_univ i0))

lemma schattenNorm_ptraceR_eq_ptraceL {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (ψ : α × β → ℂ) {r : ℝ} (hr : 1 ≤ r) :
    schattenNorm r (ptraceR (pureProj ψ)) = schattenNorm r (ptraceL (pureProj ψ)) := by
  have hrpos : 0 < r := by linarith
  let M : Matrix α β ℂ := fun a b => ψ (a, b)
  have hR : ptraceR (pureProj ψ) = M * Mᴴ := by ext a1 a2; rfl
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
  rw [hR, schattenNorm_eq_of_posSemidef hR_psd hr, schattenNorm_eq_of_posSemidef hL_psd hr]
  congr 1
  exact sum_hermEigenvalues_eq_of_charpoly_mul_X hR_psd.isHermitian hL_psd.isHermitian
    hchar_RL (fun x => x ^ r) (Real.zero_rpow (ne_of_gt hrpos))

lemma schattenInftyNorm_ptraceR_eq_ptraceL {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (ψ : α × β → ℂ) :
    schattenInftyNorm (ptraceR (pureProj ψ)) = schattenInftyNorm (ptraceL (pureProj ψ)) := by
  let M : Matrix α β ℂ := fun a b => ψ (a, b)
  have hR : ptraceR (pureProj ψ) = M * Mᴴ := by ext a1 a2; rfl
  have hL : ptraceL (pureProj ψ) = (Mᴴ * M).transpose := by
    ext b1 b2
    change ∑ a : α, ψ (a, b1) * star (ψ (a, b2)) = ∑ a : α, star (M a b2) * M a b1
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hR_psd : (M * Mᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose M
  have hMM_psd : (Mᴴ * M).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self M
  have hL_psd : (ptraceL (pureProj ψ)).PosSemidef := ptraceL_posSemidef (pureProj_posSemidef ψ)
  rw [hR, schattenInftyNorm_eq_of_posSemidef hR_psd, schattenInftyNorm_eq_of_posSemidef hL_psd]
  have h1 := fold_max_hermEigenvalues_mul_comm (A := M) (B := Mᴴ) hR_psd hMM_psd
  have hL1 : (fun i : α => max 0 (hermEigenvalues (M * Mᴴ) i)) =
      fun i : α => hermEigenvalues (M * Mᴴ) i := by
    ext i; exact max_zero_hermEigenvalues hR_psd i
  have hR1 : (fun j : β => max 0 (hermEigenvalues (Mᴴ * M) j)) =
      fun j : β => hermEigenvalues (Mᴴ * M) j := by
    ext j; exact max_zero_hermEigenvalues hMM_psd j
  rw [hL1, hR1] at h1
  rw [h1]
  have hroots : ((ptraceL (pureProj ψ)).charpoly).roots = ((Mᴴ * M).charpoly).roots := by
    rw [hL, Matrix.charpoly_transpose]
  rw [hL_psd.isHermitian.roots_charpoly_eq_eigenvalues,
      hMM_psd.isHermitian.roots_charpoly_eq_eigenvalues] at hroots
  have hmem_iff : ∀ x : ℝ,
      (∃ i : β, hermEigenvalues (Mᴴ * M) i = x) ↔
      (∃ j : β, hermEigenvalues (ptraceL (pureProj ψ)) j = x) := by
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

private lemma cpApply_pureProj_trace_le_frob {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (V : Matrix (β × γ) α ℂ) {ψ : α → ℂ} (hψ : isUnitVec ψ) :
    (cpApply V (pureProj ψ)).trace.re ≤ ∑ p : β × γ, ∑ a : α, ‖V p a‖ ^ 2 := by
  rw [cpApply_pureProj, ptraceR_trace, pureProj_trace]
  simp only [Complex.ofReal_re]
  refine Finset.sum_le_sum fun p _ => ?_
  have hcs : ‖(V *ᵥ ψ) p‖ ^ 2 ≤ (∑ a : α, ‖V p a‖ ^ 2) * (∑ a : α, ‖ψ a‖ ^ 2) := by
    calc ‖(V *ᵥ ψ) p‖ ^ 2
        = ‖∑ a : α, V p a * ψ a‖ ^ 2 := rfl
      _ ≤ (∑ a : α, ‖V p a * ψ a‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ = (∑ a : α, ‖V p a‖ * ‖ψ a‖) ^ 2 := by simp_rw [norm_mul]
      _ ≤ (∑ a : α, ‖V p a‖ ^ 2) * (∑ a : α, ‖ψ a‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a => ‖V p a‖) (fun a => ‖ψ a‖)
  rw [hψ, mul_one] at hcs
  exact hcs

lemma nuR_bddAbove {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ]
    (r : ℝ) (hr : 1 ≤ r) (V : Matrix (β × γ) α ℂ) :
    BddAbove { u : ℝ | ∃ ψ : α → ℂ, isUnitVec ψ ∧ u = schattenNorm r (cpApply V (pureProj ψ)) } := by
  refine ⟨∑ p : β × γ, ∑ a : α, ‖V p a‖ ^ 2, ?_⟩
  rintro u ⟨ψ, hψ, rfl⟩
  exact le_trans (schattenNorm_le_trace_re (cpApply_posSemidef V (pureProj_posSemidef ψ)) hr)
    (cpApply_pureProj_trace_le_frob V hψ)

lemma nuInfty_bddAbove {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ]
    (V : Matrix (β × γ) α ℂ) :
    BddAbove { u : ℝ | ∃ ψ : α → ℂ, isUnitVec ψ ∧ u = schattenInftyNorm (cpApply V (pureProj ψ)) } := by
  refine ⟨∑ p : β × γ, ∑ a : α, ‖V p a‖ ^ 2, ?_⟩
  rintro u ⟨ψ, hψ, rfl⟩
  exact le_trans (schattenInftyNorm_le_trace_re (cpApply_posSemidef V (pureProj_posSemidef ψ)))
    (cpApply_pureProj_trace_le_frob V hψ)

lemma nuR_nonneg {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ]
    {r : ℝ} (hr : 1 ≤ r) (V : Matrix (β × γ) α ℂ) : 0 ≤ nuR r V := by
  unfold nuR
  by_cases hne : { u : ℝ | ∃ ψ : α → ℂ, isUnitVec ψ ∧ u = schattenNorm r (cpApply V (pureProj ψ)) }.Nonempty
  · obtain ⟨u, ⟨ψ, hψ, rfl⟩⟩ := hne
    exact le_trans (schattenNorm_nonneg r _)
      (le_csSup (nuR_bddAbove r hr V) ⟨ψ, hψ, rfl⟩)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

lemma nuInfty_nonneg {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ] (V : Matrix (β × γ) α ℂ) : 0 ≤ nuInfty V := by
  unfold nuInfty
  by_cases hne : { u : ℝ | ∃ ψ : α → ℂ, isUnitVec ψ ∧ u = schattenInftyNorm (cpApply V (pureProj ψ)) }.Nonempty
  · obtain ⟨u, ⟨ψ, hψ, rfl⟩⟩ := hne
    exact le_trans (schattenInftyNorm_nonneg _)
      (le_csSup (nuInfty_bddAbove V) ⟨ψ, hψ, rfl⟩)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

lemma schattenNorm_cpApply_pureProj_le_nuR {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ]
    (V : Matrix (β × γ) α ℂ) {r : ℝ} (hr : 1 ≤ r) (w : α → ℂ) :
    schattenNorm r (cpApply V (pureProj w)) ≤ (∑ a : α, ‖w a‖ ^ 2) * nuR r V := by
  set c := ∑ a : α, ‖w a‖ ^ 2
  have hc_nn : 0 ≤ c := Finset.sum_nonneg fun a _ => sq_nonneg _
  by_cases hc0 : c = 0
  · have hw0 : w = 0 := by
      ext a
      have ha0 : ‖w a‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _).mp hc0 a (Finset.mem_univ a)
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (w a)])
    have hcp0 : cpApply V (pureProj w) = 0 := by
      have hp0 : pureProj w = 0 := by ext a b; simp [hw0, pureProj]
      rw [hp0]; ext i j; simp [cpApply, ptraceR]
    rw [hcp0, hc0, zero_mul, schattenNorm_zero (by linarith)]
  · have hcpos : 0 < c := lt_of_le_of_ne hc_nn (Ne.symm hc0)
    let what : α → ℂ := ((Real.sqrt c)⁻¹ : ℂ) • w
    have hwhat : isUnitVec what := by
      unfold isUnitVec what
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, ← Finset.mul_sum]
      rw [inv_pow, Real.sq_sqrt hc_nn, inv_mul_cancel₀ (ne_of_gt hcpos)]
    have hproj : (c : ℂ) • pureProj what = pureProj w := by
      simp only [what, pureProj_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hc_nn, smul_smul,
        ← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt hcpos), Complex.ofReal_one, one_smul]
    rw [← hproj, cpApply_smul, schattenNorm_smul_nonneg_psd
      (cpApply_posSemidef V (pureProj_posSemidef what)) hc_nn hr]
    exact mul_le_mul_of_nonneg_left
      (le_csSup (nuR_bddAbove r hr V) ⟨what, hwhat, rfl⟩) hc_nn

lemma schattenInftyNorm_cpApply_pureProj_le_nuInfty {α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [DecidableEq β] [DecidableEq γ]
    (V : Matrix (β × γ) α ℂ) (w : α → ℂ) :
    schattenInftyNorm (cpApply V (pureProj w)) ≤ (∑ a : α, ‖w a‖ ^ 2) * nuInfty V := by
  set c := ∑ a : α, ‖w a‖ ^ 2
  have hc_nn : 0 ≤ c := Finset.sum_nonneg fun a _ => sq_nonneg _
  by_cases hc0 : c = 0
  · have hw0 : w = 0 := by
      ext a
      have ha0 : ‖w a‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _).mp hc0 a (Finset.mem_univ a)
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (w a)])
    have hcp0 : cpApply V (pureProj w) = 0 := by
      have hp0 : pureProj w = 0 := by ext a b; simp [hw0, pureProj]
      rw [hp0]; ext i j; simp [cpApply, ptraceR]
    rw [hcp0, hc0, zero_mul, schattenInftyNorm_zero]
  · have hcpos : 0 < c := lt_of_le_of_ne hc_nn (Ne.symm hc0)
    let what : α → ℂ := ((Real.sqrt c)⁻¹ : ℂ) • w
    have hwhat : isUnitVec what := by
      unfold isUnitVec what
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, ← Finset.mul_sum]
      rw [inv_pow, Real.sq_sqrt hc_nn, inv_mul_cancel₀ (ne_of_gt hcpos)]
    have hproj : (c : ℂ) • pureProj what = pureProj w := by
      simp only [what, pureProj_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hc_nn, smul_smul,
        ← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt hcpos), Complex.ofReal_one, one_smul]
    rw [← hproj, cpApply_smul, schattenInftyNorm_smul_nonneg_psd
      (cpApply_posSemidef V (pureProj_posSemidef what)) hc_nn]
    exact mul_le_mul_of_nonneg_left
      (le_csSup (nuInfty_bddAbove V) ⟨what, hwhat, rfl⟩) hc_nn

/-- **Lemma 6.1(1):** Stinespring identification `Shat_N(ρ) = E_F(V ρ V*)` for any CPTP channel `V`. -/
theorem outputEntropyRoof_eq_eof_stinespring {dA dB dE : ℕ}
    (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ) (ρ : Matrix (Fin dA) (Fin dA) ℂ)
    (hV : IsCPTP V) (_hρ : IsDensityMatrix ρ) :
    outputEntropyRoof V ρ = entanglementOfFormation (V * ρ * Vᴴ) := by
  unfold outputEntropyRoof entanglementOfFormation
  congr 1
  ext v
  constructor
  · rintro ⟨k, t, φ, ⟨ht_nn, ht_sum, hφ_unit, hsum⟩, rfl⟩
    refine ⟨k, t, fun j => V *ᵥ φ j, ⟨ht_nn, ht_sum,
      fun j => isUnitVec_mulVec_of_isCPTP hV (hφ_unit j), ?_⟩, ?_⟩
    · have hterm : ∀ j : Fin k, pureProj (V *ᵥ φ j) = V * pureProj (φ j) * Vᴴ := by
        intro j
        ext p q
        simp only [pureProj, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct]
        rw [star_sum, Finset.sum_mul]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun a1 _ => by
          simp only [star_mul']; ring
      simp_rw [hterm]
      rw [← hsum, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by simp [Matrix.mul_smul, Matrix.smul_mul]
    · refine Finset.sum_congr rfl fun j _ => by rw [cpApply_pureProj]
  · rintro ⟨k, t, ψ, ⟨ht_nn, ht_sum, hψ_unit, hsum⟩, rfl⟩
    have hproj_ker : (1 - V * Vᴴ) * (V * ρ * Vᴴ) = 0 := by
      calc (1 - V * Vᴴ) * (V * ρ * Vᴴ)
          = V * ρ * Vᴴ - V * (Vᴴ * V) * ρ * Vᴴ := by
            simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
        _ = 0 := by rw [hV, Matrix.mul_one, sub_self]
    have hpos_ex : ∃ j0 : Fin k, 0 < t j0 := by
      by_contra hno; push Not at hno
      have h0 : ∑ j : Fin k, t j = 0 :=
        Finset.sum_eq_zero fun j _ => le_antisymm (hno j) (ht_nn j)
      linarith
    obtain ⟨j0, hj0⟩ := hpos_ex
    have hin_range : ∀ j : Fin k, 0 < t j → V *ᵥ (Vᴴ *ᵥ ψ j) = ψ j := by
      intro j htj
      let Q : Matrix (Fin dB × Fin dE) (Fin dB × Fin dE) ℂ := 1 - V * Vᴴ
      have hQ_herm : Q.IsHermitian := by
        change (1 - V * Vᴴ)ᴴ = 1 - V * Vᴴ
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose]
      have hQ_idem : Q * Q = Q := by
        calc (1 - V * Vᴴ) * (1 - V * Vᴴ)
            = 1 - V * Vᴴ - V * Vᴴ + V * (Vᴴ * V) * Vᴴ := by
              simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
                Matrix.mul_assoc]; abel
          _ = 1 - V * Vᴴ := by rw [hV, Matrix.mul_one]; abel
      have hQ_psd : Q.PosSemidef := by
        have h1 : Q = Qᴴ * Q := by rw [hQ_herm.eq, hQ_idem]
        rw [h1]
        exact Matrix.posSemidef_conjTranspose_mul_self Q
      have htr0 : (Q * (V * ρ * Vᴴ)).trace = 0 := by rw [hproj_ker, Matrix.trace_zero]
      rw [← hsum, Matrix.mul_sum, Matrix.trace_sum] at htr0
      have hterm_re : ∀ l : Fin k,
          (Q * ((t l : ℂ) • pureProj (ψ l))).trace.re =
            t l * (star (ψ l) ⬝ᵥ (Q *ᵥ ψ l)).re := by
        intro l
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero]
        congr 1
        have htrp : (Q * pureProj (ψ l)).trace = star (ψ l) ⬝ᵥ (Q *ᵥ ψ l) := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureProj, dotProduct,
            Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
        rw [htrp]
      have hre0 := congrArg Complex.re htr0
      rw [Complex.re_sum, Complex.zero_re] at hre0
      simp_rw [hterm_re] at hre0
      have hq0 : t j * (star (ψ j) ⬝ᵥ (Q *ᵥ ψ j)).re = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun l _ =>
          mul_nonneg (ht_nn l)
            (by simpa [RCLike.re_to_complex] using hQ_psd.re_dotProduct_nonneg (ψ l))).mp
          hre0 j (Finset.mem_univ j)
      have hquad0 : (star (ψ j) ⬝ᵥ (Q *ᵥ ψ j)).re = 0 :=
        (mul_eq_zero.mp hq0).resolve_left (ne_of_gt htj)
      have hnorm0 : ∑ p : Fin dB × Fin dE, ‖(Q *ᵥ ψ j) p‖ ^ 2 = 0 := by
        have h1 : star (Q *ᵥ ψ j) ⬝ᵥ (Q *ᵥ ψ j) = star (ψ j) ⬝ᵥ (Q *ᵥ ψ j) := by
          rw [herm_star_mulVec hQ_herm, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hQ_idem]
        have hre1 := congrArg Complex.re h1
        rw [hquad0] at hre1
        simpa only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
          ← Complex.ofReal_pow, Complex.re_sum, Complex.ofReal_re] using hre1
      have hQψ : Q *ᵥ ψ j = 0 := by
        ext p
        have hp0 : ‖(Q *ᵥ ψ j) p‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun q _ => sq_nonneg _).mp hnorm0 p (Finset.mem_univ p)
        exact norm_eq_zero.mp (by nlinarith [norm_nonneg ((Q *ᵥ ψ j) p)])
      have hsub : ψ j - (V * Vᴴ) *ᵥ ψ j = 0 := by
        simpa [Q, Matrix.sub_mulVec, Matrix.one_mulVec] using hQψ
      rw [← Matrix.mulVec_mulVec] at hsub
      exact (sub_eq_zero.mp hsub).symm
    let φ : Fin k → Fin dA → ℂ := fun j =>
      if 0 < t j then Vᴴ *ᵥ ψ j else Vᴴ *ᵥ ψ j0
    have hφ_unit : ∀ j : Fin k, isUnitVec (φ j) := by
      intro j
      have hunit_pos : ∀ l : Fin k, 0 < t l → isUnitVec (Vᴴ *ᵥ ψ l) := by
        intro l htl
        have htr : (pureProj (V *ᵥ (Vᴴ *ᵥ ψ l))).trace = (pureProj (Vᴴ *ᵥ ψ l)).trace := by
          rw [← ptraceR_trace, ← cpApply_pureProj, cpApply_trace_of_isCPTP hV]
        rw [hin_range l htl, pureProj_trace, pureProj_trace] at htr
        exact (Complex.ofReal_injective htr).symm.trans (hψ_unit l)
      dsimp only [φ]
      split_ifs with htj
      · exact hunit_pos j htj
      · exact hunit_pos j0 hj0
    refine ⟨k, t, φ, ⟨ht_nn, ht_sum, hφ_unit, ?_⟩, ?_⟩
    · have hconj : Vᴴ * (V * ρ * Vᴴ) * V = ρ := by
        calc Vᴴ * (V * ρ * Vᴴ) * V = (Vᴴ * V) * ρ * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
          _ = ρ := by rw [hV, Matrix.one_mul, Matrix.mul_one]
      rw [← hconj, ← hsum, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases htj : 0 < t j
      · simp only [φ, htj, ↓reduceIte, Matrix.mul_smul, Matrix.smul_mul]
        congr 1
        ext a1 a2
        simp only [pureProj, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct]
        rw [star_sum, Finset.sum_mul]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p2 _ => Finset.sum_congr rfl fun p1 _ => by
          simp only [star_mul', star_star]; ring
      · have ht0 : t j = 0 := le_antisymm (not_lt.mp htj) (ht_nn j)
        simp [ht0]
    · refine Finset.sum_congr rfl fun j _ => ?_
      by_cases htj : 0 < t j
      · simp only [φ, htj, ↓reduceIte, cpApply_pureProj, hin_range j htj]
      · have ht0 : t j = 0 := le_antisymm (not_lt.mp htj) (ht_nn j)
        simp [ht0]

end SharedCPAndSchattenHelpers

section Theorem12Proof

private lemma sum_conj_unitary_mul' {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U * Uᴴ = 1) (f g : Fin d → ℂ) :
    ∑ j : Fin d, (∑ m1 : Fin d, star (U m1 j) * f m1) *
      (∑ m2 : Fin d, star (g m2) * U m2 j) =
    ∑ m : Fin d, f m * star (g m) := by
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m1 _ => ?_
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single m1]
  · have h1 : ∑ j : Fin d, U m1 j * star (U m1 j) = 1 := by
      have h := congrFun (congrFun hU m1) m1
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
    calc ∑ j : Fin d, star (U m1 j) * f m1 * (star (g m1) * U m1 j)
        = (∑ j : Fin d, U m1 j * star (U m1 j)) * (f m1 * star (g m1)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = f m1 * star (g m1) := by rw [h1, one_mul]
  · intro m2 _ hm2
    have h0 : ∑ j : Fin d, U m2 j * star (U m1 j) = 0 := by
      have h := congrFun (congrFun hU m2) m1
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hm2] using h
    calc ∑ j : Fin d, star (U m1 j) * f m1 * (star (g m2) * U m2 j)
        = (∑ j : Fin d, U m2 j * star (U m1 j)) * (f m1 * star (g m2)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [h0, zero_mul]
  · intro hm1; exact absurd (Finset.mem_univ m1) hm1

private lemma quadForm_mul_conjTranspose' {dB dC : ℕ}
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

private lemma nuR_cpTensorFin_eq_cpTensor {dIn dOut dE dIn' dOut' dE' : ℕ}
    (r : ℝ) (hr : 1 ≤ r)
    (V : Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ)
    (W : Matrix (Fin dOut' × Fin dE') (Fin dIn') ℂ) :
    nuR r (cpTensorFin V W) = nuR r (cpTensor V W) := by
  unfold nuR
  congr 1
  ext u
  constructor
  · rintro ⟨ψ, hψ, rfl⟩
    let φ : Fin dIn × Fin dIn' → ℂ := fun p => ψ (finProdFinEquiv p)
    refine ⟨φ, ?_, ?_⟩
    · unfold isUnitVec
      exact (finProdFinEquiv.sum_comp (fun x => ‖ψ x‖ ^ 2)).trans hψ
    · have hcp : cpApply (cpTensorFin V W) (pureProj ψ) =
          Matrix.reindex finProdFinEquiv finProdFinEquiv (cpApply (cpTensor V W) (pureProj φ)) := by
        rw [cpApply_pureProj, cpApply_pureProj]
        ext b1 b2
        simp only [ptraceR, pureProj, Matrix.reindex_apply, Matrix.submatrix_apply]
        have hvec : ∀ (b : Fin (dOut * dOut')) (e : Fin (dE * dE')),
            (cpTensorFin V W *ᵥ ψ) (b, e) =
              (cpTensor V W *ᵥ φ) (finProdFinEquiv.symm b, finProdFinEquiv.symm e) := by
          intro b e
          simp only [Matrix.mulVec, dotProduct, cpTensorFin, cpTensor, φ]
          rw [← finProdFinEquiv.sum_comp]
          refine Finset.sum_congr rfl fun a _ => by simp
        simp_rw [hvec]
        exact finProdFinEquiv.symm.sum_comp fun e =>
          (cpTensor V W *ᵥ φ) (finProdFinEquiv.symm b1, e) *
            star ((cpTensor V W *ᵥ φ) (finProdFinEquiv.symm b2, e))
      rw [hcp, schattenNorm_reindex finProdFinEquiv finProdFinEquiv _ (by linarith)]
  · rintro ⟨φ, hφ, rfl⟩
    let ψ : Fin (dIn * dIn') → ℂ := fun x => φ (finProdFinEquiv.symm x)
    refine ⟨ψ, ?_, ?_⟩
    · unfold isUnitVec
      exact (finProdFinEquiv.symm.sum_comp (fun p => ‖φ p‖ ^ 2)).trans hφ
    · have hcp : cpApply (cpTensorFin V W) (pureProj ψ) =
          Matrix.reindex finProdFinEquiv finProdFinEquiv (cpApply (cpTensor V W) (pureProj φ)) := by
        rw [cpApply_pureProj, cpApply_pureProj]
        ext b1 b2
        simp only [ptraceR, pureProj, Matrix.reindex_apply, Matrix.submatrix_apply]
        have hvec : ∀ (b : Fin (dOut * dOut')) (e : Fin (dE * dE')),
            (cpTensorFin V W *ᵥ ψ) (b, e) =
              (cpTensor V W *ᵥ φ) (finProdFinEquiv.symm b, finProdFinEquiv.symm e) := by
          intro b e
          simp only [Matrix.mulVec, dotProduct, cpTensorFin, cpTensor, ψ]
          exact finProdFinEquiv.symm.sum_comp fun a =>
            V ((finProdFinEquiv.symm b).1, (finProdFinEquiv.symm e).1) a.1 *
              W ((finProdFinEquiv.symm b).2, (finProdFinEquiv.symm e).2) a.2 * φ a
        simp_rw [hvec]
        exact finProdFinEquiv.symm.sum_comp fun e =>
          (cpTensor V W *ᵥ φ) (finProdFinEquiv.symm b1, e) *
            star ((cpTensor V W *ᵥ φ) (finProdFinEquiv.symm b2, e))
      rw [hcp, schattenNorm_reindex finProdFinEquiv finProdFinEquiv _ (by linarith)]

private lemma nuInfty_cpTensorFin_eq_cpTensor {dIn dOut dE dIn' dOut' dE' : ℕ}
    (V : Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ)
    (W : Matrix (Fin dOut' × Fin dE') (Fin dIn') ℂ) :
    nuInfty (cpTensorFin V W) = nuInfty (cpTensor V W) := by
  unfold nuInfty
  congr 1
  ext u
  constructor
  · rintro ⟨ψ, hψ, rfl⟩
    let φ : Fin dIn × Fin dIn' → ℂ := fun p => ψ (finProdFinEquiv p)
    refine ⟨φ, (finProdFinEquiv.sum_comp (fun x => ‖ψ x‖ ^ 2)).trans hψ, ?_⟩
    have hcp : cpApply (cpTensorFin V W) (pureProj ψ) =
        Matrix.reindex finProdFinEquiv finProdFinEquiv (cpApply (cpTensor V W) (pureProj φ)) := by
      rw [cpApply_pureProj, cpApply_pureProj]
      ext b1 b2
      simp only [ptraceR, pureProj, Matrix.reindex_apply, Matrix.submatrix_apply]
      have hvec : ∀ (b : Fin (dOut * dOut')) (e : Fin (dE * dE')),
          (cpTensorFin V W *ᵥ ψ) (b, e) =
            (cpTensor V W *ᵥ φ) (finProdFinEquiv.symm b, finProdFinEquiv.symm e) := by
        intro b e
        simp only [Matrix.mulVec, dotProduct, cpTensorFin, cpTensor, φ]
        rw [← finProdFinEquiv.sum_comp]
        refine Finset.sum_congr rfl fun a _ => by simp
      simp_rw [hvec]
      exact finProdFinEquiv.symm.sum_comp fun e =>
        (cpTensor V W *ᵥ φ) (finProdFinEquiv.symm b1, e) *
          star ((cpTensor V W *ᵥ φ) (finProdFinEquiv.symm b2, e))
    rw [hcp, schattenInftyNorm_reindex]
  · rintro ⟨φ, hφ, rfl⟩
    let ψ : Fin (dIn * dIn') → ℂ := fun x => φ (finProdFinEquiv.symm x)
    refine ⟨ψ, (finProdFinEquiv.symm.sum_comp (fun p => ‖φ p‖ ^ 2)).trans hφ, ?_⟩
    have hcp : cpApply (cpTensorFin V W) (pureProj ψ) =
        Matrix.reindex finProdFinEquiv finProdFinEquiv (cpApply (cpTensor V W) (pureProj φ)) := by
      rw [cpApply_pureProj, cpApply_pureProj]
      ext b1 b2
      simp only [ptraceR, pureProj, Matrix.reindex_apply, Matrix.submatrix_apply]
      have hvec : ∀ (b : Fin (dOut * dOut')) (e : Fin (dE * dE')),
          (cpTensorFin V W *ᵥ ψ) (b, e) =
            (cpTensor V W *ᵥ φ) (finProdFinEquiv.symm b, finProdFinEquiv.symm e) := by
        intro b e
        simp only [Matrix.mulVec, dotProduct, cpTensorFin, cpTensor, ψ]
        exact finProdFinEquiv.symm.sum_comp fun a =>
          V ((finProdFinEquiv.symm b).1, (finProdFinEquiv.symm e).1) a.1 *
            W ((finProdFinEquiv.symm b).2, (finProdFinEquiv.symm e).2) a.2 * φ a
      simp_rw [hvec]
      exact finProdFinEquiv.symm.sum_comp fun e =>
        (cpTensor V W *ᵥ φ) (finProdFinEquiv.symm b1, e) *
          star ((cpTensor V W *ᵥ φ) (finProdFinEquiv.symm b2, e))
    rw [hcp, schattenInftyNorm_reindex]

private lemma nuR_cpTensor_ge_mul {dIn dOut dE dIn' dOut' dE' : ℕ}
    {r : ℝ} (hr : 1 ≤ r)
    (V : Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ)
    (W : Matrix (Fin dOut' × Fin dE') (Fin dIn') ℂ) :
    nuR r V * nuR r W ≤ nuR r (cpTensor V W) := by
  by_cases hV0 : nuR r V = 0
  · rw [hV0, zero_mul]; exact nuR_nonneg hr _
  by_cases hW0 : nuR r W = 0
  · rw [hW0, mul_zero]; exact nuR_nonneg hr _
  have hVpos : 0 < nuR r V := lt_of_le_of_ne (nuR_nonneg hr V) (Ne.symm hV0)
  have hWpos : 0 < nuR r W := lt_of_le_of_ne (nuR_nonneg hr W) (Ne.symm hW0)
  have hVne : { u : ℝ | ∃ ψ : Fin dIn → ℂ, isUnitVec ψ ∧ u = schattenNorm r (cpApply V (pureProj ψ)) }.Nonempty := by
    by_contra h
    have hempty := Set.not_nonempty_iff_eq_empty.mp h
    have : nuR r V = 0 := by unfold nuR; rw [hempty, Real.sSup_empty]
    exact hV0 this
  have hWne : { u : ℝ | ∃ ψ : Fin dIn' → ℂ, isUnitVec ψ ∧ u = schattenNorm r (cpApply W (pureProj ψ)) }.Nonempty := by
    by_contra h
    have hempty := Set.not_nonempty_iff_eq_empty.mp h
    have : nuR r W = 0 := by unfold nuR; rw [hempty, Real.sSup_empty]
    exact hW0 this
  by_contra hlt
  push Not at hlt
  set θ := Real.sqrt (nuR r (cpTensor V W) / (nuR r V * nuR r W))
  have hθ_lt : θ < 1 := by
    have hdiv : nuR r (cpTensor V W) / (nuR r V * nuR r W) < 1 :=
      (div_lt_one (mul_pos hVpos hWpos)).mpr hlt
    calc θ < Real.sqrt 1 := Real.sqrt_lt_sqrt (div_nonneg (nuR_nonneg hr _) (le_of_lt (mul_pos hVpos hWpos))) hdiv
      _ = 1 := Real.sqrt_one
  have hθ_nn : 0 ≤ θ := Real.sqrt_nonneg _
  obtain ⟨u1, ⟨ψ1, hψ1, rfl⟩, hu1⟩ := exists_lt_of_lt_csSup hVne (by nlinarith : θ * nuR r V < nuR r V)
  obtain ⟨u2, ⟨ψ2, hψ2, rfl⟩, hu2⟩ := exists_lt_of_lt_csSup hWne (by nlinarith : θ * nuR r W < nuR r W)
  let ψ : Fin dIn × Fin dIn' → ℂ := fun p => ψ1 p.1 * ψ2 p.2
  have hψ : isUnitVec ψ := by
    unfold isUnitVec ψ
    simp_rw [norm_mul, mul_pow]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    have h2 : ∑ a' : Fin dIn', ‖ψ2 a'‖ ^ 2 = 1 := hψ2
    simp_rw [h2, mul_one]
    exact hψ1
  have hprod : schattenNorm r (cpApply (cpTensor V W) (pureProj ψ)) =
      schattenNorm r (cpApply V (pureProj ψ1)) * schattenNorm r (cpApply W (pureProj ψ2)) := by
    rw [cpApply_cpTensor_pure_prod]
    exact schattenNorm_kronecker_psd (cpApply_posSemidef V (pureProj_posSemidef ψ1))
      (cpApply_posSemidef W (pureProj_posSemidef ψ2)) hr
  have hle : schattenNorm r (cpApply (cpTensor V W) (pureProj ψ)) ≤ nuR r (cpTensor V W) :=
    le_csSup (nuR_bddAbove r hr (cpTensor V W)) ⟨ψ, hψ, rfl⟩
  rw [hprod] at hle
  have hmul : θ * nuR r V * (θ * nuR r W) <
      schattenNorm r (cpApply V (pureProj ψ1)) * schattenNorm r (cpApply W (pureProj ψ2)) :=
    mul_lt_mul'' hu1 hu2 (mul_nonneg hθ_nn (le_of_lt hVpos)) (mul_nonneg hθ_nn (le_of_lt hWpos))
  have hθsq : θ * nuR r V * (θ * nuR r W) = nuR r (cpTensor V W) := by
    have h1 : θ ^ 2 = nuR r (cpTensor V W) / (nuR r V * nuR r W) :=
      Real.sq_sqrt (div_nonneg (nuR_nonneg hr _) (le_of_lt (mul_pos hVpos hWpos)))
    have hne : nuR r V * nuR r W ≠ 0 := ne_of_gt (mul_pos hVpos hWpos)
    calc θ * nuR r V * (θ * nuR r W) = θ ^ 2 * (nuR r V * nuR r W) := by ring
      _ = nuR r (cpTensor V W) := by rw [h1, div_mul_cancel₀ _ hne]
  linarith

private lemma nuInfty_cpTensor_ge_mul {dIn dOut dE dIn' dOut' dE' : ℕ}
    (V : Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ)
    (W : Matrix (Fin dOut' × Fin dE') (Fin dIn') ℂ) :
    nuInfty V * nuInfty W ≤ nuInfty (cpTensor V W) := by
  by_cases hV0 : nuInfty V = 0
  · rw [hV0, zero_mul]; exact nuInfty_nonneg _
  by_cases hW0 : nuInfty W = 0
  · rw [hW0, mul_zero]; exact nuInfty_nonneg _
  have hVpos : 0 < nuInfty V := lt_of_le_of_ne (nuInfty_nonneg V) (Ne.symm hV0)
  have hWpos : 0 < nuInfty W := lt_of_le_of_ne (nuInfty_nonneg W) (Ne.symm hW0)
  have hVne : { u : ℝ | ∃ ψ : Fin dIn → ℂ, isUnitVec ψ ∧ u = schattenInftyNorm (cpApply V (pureProj ψ)) }.Nonempty := by
    by_contra h
    have hempty := Set.not_nonempty_iff_eq_empty.mp h
    have : nuInfty V = 0 := by unfold nuInfty; rw [hempty, Real.sSup_empty]
    exact hV0 this
  have hWne : { u : ℝ | ∃ ψ : Fin dIn' → ℂ, isUnitVec ψ ∧ u = schattenInftyNorm (cpApply W (pureProj ψ)) }.Nonempty := by
    by_contra h
    have hempty := Set.not_nonempty_iff_eq_empty.mp h
    have : nuInfty W = 0 := by unfold nuInfty; rw [hempty, Real.sSup_empty]
    exact hW0 this
  by_contra hlt
  push Not at hlt
  set θ := Real.sqrt (nuInfty (cpTensor V W) / (nuInfty V * nuInfty W))
  have hθ_lt : θ < 1 := by
    have hdiv : nuInfty (cpTensor V W) / (nuInfty V * nuInfty W) < 1 :=
      (div_lt_one (mul_pos hVpos hWpos)).mpr hlt
    calc θ < Real.sqrt 1 := Real.sqrt_lt_sqrt (div_nonneg (nuInfty_nonneg _) (le_of_lt (mul_pos hVpos hWpos))) hdiv
      _ = 1 := Real.sqrt_one
  have hθ_nn : 0 ≤ θ := Real.sqrt_nonneg _
  obtain ⟨u1, ⟨ψ1, hψ1, rfl⟩, hu1⟩ := exists_lt_of_lt_csSup hVne (by nlinarith : θ * nuInfty V < nuInfty V)
  obtain ⟨u2, ⟨ψ2, hψ2, rfl⟩, hu2⟩ := exists_lt_of_lt_csSup hWne (by nlinarith : θ * nuInfty W < nuInfty W)
  let ψ : Fin dIn × Fin dIn' → ℂ := fun p => ψ1 p.1 * ψ2 p.2
  have hψ : isUnitVec ψ := by
    unfold isUnitVec ψ
    simp_rw [norm_mul, mul_pow]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    have h2 : ∑ a' : Fin dIn', ‖ψ2 a'‖ ^ 2 = 1 := hψ2
    simp_rw [h2, mul_one]
    exact hψ1
  have hprod : schattenInftyNorm (cpApply (cpTensor V W) (pureProj ψ)) =
      schattenInftyNorm (cpApply V (pureProj ψ1)) * schattenInftyNorm (cpApply W (pureProj ψ2)) := by
    rw [cpApply_cpTensor_pure_prod]
    exact schattenInftyNorm_kronecker_psd (cpApply_posSemidef V (pureProj_posSemidef ψ1))
      (cpApply_posSemidef W (pureProj_posSemidef ψ2))
  have hle : schattenInftyNorm (cpApply (cpTensor V W) (pureProj ψ)) ≤ nuInfty (cpTensor V W) :=
    le_csSup (nuInfty_bddAbove (cpTensor V W)) ⟨ψ, hψ, rfl⟩
  rw [hprod] at hle
  have hmul : θ * nuInfty V * (θ * nuInfty W) <
      schattenInftyNorm (cpApply V (pureProj ψ1)) * schattenInftyNorm (cpApply W (pureProj ψ2)) :=
    mul_lt_mul'' hu1 hu2 (mul_nonneg hθ_nn (le_of_lt hVpos)) (mul_nonneg hθ_nn (le_of_lt hWpos))
  have hθsq : θ * nuInfty V * (θ * nuInfty W) = nuInfty (cpTensor V W) := by
    have h1 : θ ^ 2 = nuInfty (cpTensor V W) / (nuInfty V * nuInfty W) :=
      Real.sq_sqrt (div_nonneg (nuInfty_nonneg _) (le_of_lt (mul_pos hVpos hWpos)))
    have hne : nuInfty V * nuInfty W ≠ 0 := ne_of_gt (mul_pos hVpos hWpos)
    calc θ * nuInfty V * (θ * nuInfty W) = θ ^ 2 * (nuInfty V * nuInfty W) := by ring
      _ = nuInfty (cpTensor V W) := by rw [h1, div_mul_cancel₀ _ hne]
  linarith

private lemma nuR_cpTensor_le_mul_of_dOut_le_two (hVuong : VuongTwoRowCompression)
    {dIn dOut dE dIn' dOut' dE' : ℕ}
    (V : Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ)
    (W : Matrix (Fin dOut' × Fin dE') (Fin dIn') ℂ)
    (hdOut : dOut ≤ 2) :
    (∀ r : ℝ, 1 ≤ r → nuR r (cpTensor V W) ≤ nuR r V * nuR r W) ∧
    nuInfty (cpTensor V W) ≤ nuInfty V * nuInfty W := by
  have hcases : dOut = 0 ∨ dOut = 1 ∨ dOut = 2 := by omega
  rcases hcases with rfl | rfl | rfl
  · -- dOut = 0: all outputs are 0 × 0 matrices
    constructor
    · intro r hr
      unfold nuR
      by_cases hne : { u : ℝ | ∃ ψ : Fin dIn × Fin dIn' → ℂ, isUnitVec ψ ∧
          u = schattenNorm r (cpApply (cpTensor V W) (pureProj ψ)) }.Nonempty
      · refine csSup_le hne ?_
        rintro u ⟨ψ, _, rfl⟩
        have h0 : cpApply (cpTensor V W) (pureProj ψ) = 0 := by ext ⟨i, _⟩ _; exact Fin.elim0 i
        rw [h0, schattenNorm_zero (by linarith)]
        exact mul_nonneg (nuR_nonneg hr V) (nuR_nonneg hr W)
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
        exact mul_nonneg (nuR_nonneg hr V) (nuR_nonneg hr W)
    · unfold nuInfty
      by_cases hne : { u : ℝ | ∃ ψ : Fin dIn × Fin dIn' → ℂ, isUnitVec ψ ∧
          u = schattenInftyNorm (cpApply (cpTensor V W) (pureProj ψ)) }.Nonempty
      · refine csSup_le hne ?_
        rintro u ⟨ψ, _, rfl⟩
        have h0 : cpApply (cpTensor V W) (pureProj ψ) = 0 := by ext ⟨i, _⟩ _; exact Fin.elim0 i
        rw [h0, schattenInftyNorm_zero]
        exact mul_nonneg (nuInfty_nonneg V) (nuInfty_nonneg W)
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
        exact mul_nonneg (nuInfty_nonneg V) (nuInfty_nonneg W)
  · -- dOut = 1: direct triangle inequality over Fin dE
    have hfin1_norm : ∀ (y : Fin dIn → ℂ),
        (∀ r : ℝ, 1 ≤ r → schattenNorm r (cpApply V (pureProj y)) = (cpApply V (pureProj y) 0 0).re) ∧
        schattenInftyNorm (cpApply V (pureProj y)) = (cpApply V (pureProj y) 0 0).re := by
      intro y
      have hpsd := cpApply_posSemidef V (pureProj_posSemidef y)
      have heig : hermEigenvalues (cpApply V (pureProj y)) 0 = (cpApply V (pureProj y) 0 0).re := by
        have htr := trace_re_eq_sum_hermEigenvalues hpsd.isHermitian
        simp only [Fin.sum_univ_one, Matrix.trace, Matrix.diag_apply] at htr
        exact htr.symm
      have hnn : 0 ≤ (cpApply V (pureProj y) 0 0).re := by
        rw [← heig]; exact hermEigenvalues_nonneg hpsd 0
      constructor
      · intro r hr
        rw [schattenNorm_eq_of_posSemidef hpsd hr, Fin.sum_univ_one, heig, ← Real.rpow_mul hnn,
            mul_one_div_cancel (by linarith : r ≠ 0), Real.rpow_one]
      · rw [schattenInftyNorm_eq_of_posSemidef hpsd]
        apply le_antisymm
        · rw [Finset.fold_max_le]
          refine ⟨hnn, fun i _ => ?_⟩
          have hi : i = 0 := Subsingleton.elim i 0
          rw [hi, heig]
        · rw [← heig]
          exact le_fold_max_of_mem (b := (0 : ℝ))
            (f := fun i : Fin 1 => hermEigenvalues (cpApply V (pureProj y)) i) (Finset.mem_univ 0)
    have hdecomp : ∀ (ψ : Fin dIn × Fin dIn' → ℂ),
        let x : Fin dE → Fin dIn' → ℂ := fun e a' => ∑ a : Fin dIn, V (0, e) a * ψ (a, a')
        Matrix.reindex (Equiv.uniqueProd (Fin dOut') (Fin 1)) (Equiv.uniqueProd (Fin dOut') (Fin 1))
            (cpApply (cpTensor V W) (pureProj ψ)) =
          ∑ e : Fin dE, cpApply W (pureProj (x e)) ∧
        ∑ e : Fin dE, ∑ a' : Fin dIn', ‖x e a'‖ ^ 2 =
          ∑ a' : Fin dIn', (cpApply V (pureProj (fun a => ψ (a, a'))) 0 0).re := by
      intro ψ x
      constructor
      · rw [cpApply_pureProj]
        ext b1' b2'
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.uniqueProd_symm_apply,
          ptraceR, pureProj, Matrix.sum_apply, cpApply_pureProj]
        have hdef : (default : Fin 1) = 0 := Subsingleton.elim _ _
        rw [hdef, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => ?_
        have hvec : ∀ (b' : Fin dOut'),
            (cpTensor V W *ᵥ ψ) ((0, b'), (e, e')) = (W *ᵥ x e) (b', e') := by
          intro b'
          simp only [Matrix.mulVec, dotProduct, cpTensor, x, Fintype.sum_prod_type]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a' _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring
        rw [hvec b1', hvec b2']
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [cpApply_pureProj]
        simp only [ptraceR, pureProj, Matrix.mulVec, dotProduct, x, Complex.re_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    constructor
    · intro r hr
      unfold nuR
      by_cases hne : { u : ℝ | ∃ ψ : Fin dIn × Fin dIn' → ℂ, isUnitVec ψ ∧
          u = schattenNorm r (cpApply (cpTensor V W) (pureProj ψ)) }.Nonempty
      · refine csSup_le hne ?_
        rintro u ⟨ψ, hψ, rfl⟩
        let x : Fin dE → Fin dIn' → ℂ := fun e a' => ∑ a : Fin dIn, V (0, e) a * ψ (a, a')
        obtain ⟨hre, hnorm_sum⟩ := hdecomp ψ
        rw [← schattenNorm_reindex (Equiv.uniqueProd (Fin dOut') (Fin 1))
              (Equiv.uniqueProd (Fin dOut') (Fin 1)) _ (by linarith), hre]
        calc schattenNorm r (∑ e : Fin dE, cpApply W (pureProj (x e)))
            ≤ ∑ e : Fin dE, schattenNorm r (cpApply W (pureProj (x e))) :=
              schattenNorm_sum_le_psd _ (fun e => cpApply_posSemidef W (pureProj_posSemidef (x e))) hr
          _ ≤ ∑ e : Fin dE, (∑ a' : Fin dIn', ‖x e a'‖ ^ 2) * nuR r W :=
              Finset.sum_le_sum fun e _ => schattenNorm_cpApply_pureProj_le_nuR W hr (x e)
          _ = (∑ a' : Fin dIn', (cpApply V (pureProj (fun a => ψ (a, a'))) 0 0).re) * nuR r W := by
              rw [← Finset.sum_mul, hnorm_sum]
          _ = (∑ a' : Fin dIn', schattenNorm r (cpApply V (pureProj (fun a => ψ (a, a'))))) * nuR r W := by
              congr 1; exact Finset.sum_congr rfl fun a' _ => ((hfin1_norm _).1 r hr).symm
          _ ≤ (∑ a' : Fin dIn', (∑ a : Fin dIn, ‖ψ (a, a')‖ ^ 2) * nuR r V) * nuR r W :=
              mul_le_mul_of_nonneg_right
                (Finset.sum_le_sum fun a' _ => schattenNorm_cpApply_pureProj_le_nuR V hr _)
                (nuR_nonneg hr W)
          _ = nuR r V * nuR r W := by
              rw [← Finset.sum_mul, Finset.sum_comm,
                  ← Fintype.sum_prod_type (f := fun p : Fin dIn × Fin dIn' => ‖ψ p‖ ^ 2),
                  hψ, one_mul]
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
        exact mul_nonneg (nuR_nonneg hr V) (nuR_nonneg hr W)
    · unfold nuInfty
      by_cases hne : { u : ℝ | ∃ ψ : Fin dIn × Fin dIn' → ℂ, isUnitVec ψ ∧
          u = schattenInftyNorm (cpApply (cpTensor V W) (pureProj ψ)) }.Nonempty
      · refine csSup_le hne ?_
        rintro u ⟨ψ, hψ, rfl⟩
        let x : Fin dE → Fin dIn' → ℂ := fun e a' => ∑ a : Fin dIn, V (0, e) a * ψ (a, a')
        obtain ⟨hre, hnorm_sum⟩ := hdecomp ψ
        rw [← schattenInftyNorm_reindex (Equiv.uniqueProd (Fin dOut') (Fin 1))
              (Equiv.uniqueProd (Fin dOut') (Fin 1)), hre]
        calc schattenInftyNorm (∑ e : Fin dE, cpApply W (pureProj (x e)))
            ≤ ∑ e : Fin dE, schattenInftyNorm (cpApply W (pureProj (x e))) :=
              schattenInftyNorm_sum_le_psd _ (fun e => cpApply_posSemidef W (pureProj_posSemidef (x e)))
          _ ≤ ∑ e : Fin dE, (∑ a' : Fin dIn', ‖x e a'‖ ^ 2) * nuInfty W :=
              Finset.sum_le_sum fun e _ => schattenInftyNorm_cpApply_pureProj_le_nuInfty W (x e)
          _ = (∑ a' : Fin dIn', (cpApply V (pureProj (fun a => ψ (a, a'))) 0 0).re) * nuInfty W := by
              rw [← Finset.sum_mul, hnorm_sum]
          _ = (∑ a' : Fin dIn', schattenInftyNorm (cpApply V (pureProj (fun a => ψ (a, a'))))) * nuInfty W := by
              congr 1; exact Finset.sum_congr rfl fun a' _ => ((hfin1_norm _).2).symm
          _ ≤ (∑ a' : Fin dIn', (∑ a : Fin dIn, ‖ψ (a, a')‖ ^ 2) * nuInfty V) * nuInfty W :=
              mul_le_mul_of_nonneg_right
                (Finset.sum_le_sum fun a' _ => schattenInftyNorm_cpApply_pureProj_le_nuInfty V _)
                (nuInfty_nonneg W)
          _ = nuInfty V * nuInfty W := by
              rw [← Finset.sum_mul, Finset.sum_comm,
                  ← Fintype.sum_prod_type (f := fun p : Fin dIn × Fin dIn' => ‖ψ p‖ ^ 2),
                  hψ, one_mul]
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
        exact mul_nonneg (nuInfty_nonneg V) (nuInfty_nonneg W)
  · -- dOut = 2: Section 5 proof via Matching + Vuong + Lemma 5.1
    have hpt : ∀ (ψ : Fin dIn × Fin dIn' → ℂ), isUnitVec ψ →
        (∀ r : ℝ, 1 ≤ r →
          schattenNorm r (cpApply (cpTensor V W) (pureProj ψ)) ≤ nuR r V * nuR r W) ∧
        schattenInftyNorm (cpApply (cpTensor V W) (pureProj ψ)) ≤ nuInfty V * nuInfty W := by
      intro ψ hψ
      let U0 : Matrix (Fin dE) (Fin dIn') ℂ := fun e a' => ∑ a : Fin dIn, V (0, e) a * ψ (a, a')
      let U1 : Matrix (Fin dE) (Fin dIn') ℂ := fun e a' => ∑ a : Fin dIn, V (1, e) a * ψ (a, a')
      let P0 := U0 * U0ᴴ
      let P1 := U1 * U1ᴴ
      let G := gramMatrixG U0 U1
      have hsec3 := sec3_fuchs_caves_and_polar_matching dE dIn' U0 U1
      have hG_psd : G.PosSemidef := hsec3.2.1
      obtain ⟨UB, hUB, hX_eq⟩ := hsec3.2.2.2.1
      obtain ⟨UC, φ, hUC, _, _, _, hG_le_r, hG_le_inf⟩ := hsec3.2.2.2.2
      have hUB_mul : UB * UBᴴ = 1 := unitary_mul_conjTranspose_eq_one hUB
      have hUC_mul : UC * UCᴴ = 1 := unitary_mul_conjTranspose_eq_one hUC
      let Xreal : Matrix (Fin 2) (Fin dE) ℝ := fun i j =>
        let b : Fin dE → ℂ := fun m => UB m j
        let Pi := if i.val = 0 then P0 else P1
        Real.sqrt (star b ⬝ᵥ (Pi *ᵥ b)).re
      let X : Matrix (Fin 2) (Fin dE) ℂ := Xreal.map (fun x => (x : ℂ))
      have hXX : X * Xᴴ = G := hX_eq
      -- Polar-unitary bound on G: ‖G‖_r ≤ ν_r(V) and ‖G‖_∞ ≤ ν_∞(V)
      let xk : Fin dIn' → Fin dIn → ℂ := fun k a => ∑ a' : Fin dIn', ψ (a, a') * UC a' k
      have hzk_eq : ∀ k : Fin dIn',
          (fun p : Fin 2 × Fin dE =>
            let v : Fin dIn' → ℂ := fun m => UC m k
            if p.1.val = 0 then (U0 *ᵥ v) p.2 else (U1 *ᵥ v) p.2) =
          V *ᵥ xk k := by
        intro k
        ext ⟨i, e⟩
        fin_cases i
        · change ∑ a' : Fin dIn', (∑ a : Fin dIn, V (0, e) a * ψ (a, a')) * UC a' k =
              ∑ a : Fin dIn, V (0, e) a * ∑ a' : Fin dIn', ψ (a, a') * UC a' k
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => by ring
        · change ∑ a' : Fin dIn', (∑ a : Fin dIn, V (1, e) a * ψ (a, a')) * UC a' k =
              ∑ a : Fin dIn, V (1, e) a * ∑ a' : Fin dIn', ψ (a, a') * UC a' k
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => by ring
      have hxk_sum : ∑ k : Fin dIn', ∑ a : Fin dIn, ‖xk k a‖ ^ 2 = 1 := by
        have h1 : ((∑ k : Fin dIn', ∑ a : Fin dIn, ‖xk k a‖ ^ 2 : ℝ) : ℂ) = 1 := by
          simp only [Complex.ofReal_sum]
          rw [Finset.sum_comm]
          have hinner : ∀ a : Fin dIn,
              ∑ k : Fin dIn', ((‖xk k a‖ ^ 2 : ℝ) : ℂ) =
                ∑ a' : Fin dIn', ((‖ψ (a, a')‖ ^ 2 : ℝ) : ℂ) := by
            intro a
            have hstep : ∀ k : Fin dIn',
                ((‖xk k a‖ ^ 2 : ℝ) : ℂ) =
                  (∑ a1 : Fin dIn', star (UCᴴ k a1) * ψ (a, a1)) *
                    (∑ a2 : Fin dIn', star (ψ (a, a2)) * UCᴴ k a2) := by
              intro k
              rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def]
              simp only [xk, star_sum, star_mul', Matrix.conjTranspose_apply, star_star]
              congr 1
              refine Finset.sum_congr rfl fun a1 _ => mul_comm _ _
            simp_rw [hstep]
            have hdirect : ∑ k : Fin dIn',
                (∑ a1 : Fin dIn', ψ (a, a1) * UC a1 k) *
                  (∑ a2 : Fin dIn', star (UC a2 k) * star (ψ (a, a2))) =
                ∑ a' : Fin dIn', ψ (a, a') * star (ψ (a, a')) := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a1 _ => ?_
              rw [Finset.sum_comm]
              rw [Finset.sum_eq_single a1]
              · have h1 : ∑ k : Fin dIn', UC a1 k * star (UC a1 k) = 1 := by
                  have h := congrFun (congrFun hUC_mul a1) a1
                  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
                calc ∑ k : Fin dIn', ψ (a, a1) * UC a1 k * (star (UC a1 k) * star (ψ (a, a1)))
                    = (∑ k : Fin dIn', UC a1 k * star (UC a1 k)) *
                        (ψ (a, a1) * star (ψ (a, a1))) := by
                      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
                  _ = ψ (a, a1) * star (ψ (a, a1)) := by rw [h1, one_mul]
              · intro a2 _ ha2
                have h0 : ∑ k : Fin dIn', UC a1 k * star (UC a2 k) = 0 := by
                  have h := congrFun (congrFun hUC_mul a1) a2
                  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Ne.symm ha2] using h
                calc ∑ k : Fin dIn', ψ (a, a1) * UC a1 k * (star (UC a2 k) * star (ψ (a, a2)))
                    = (∑ k : Fin dIn', UC a1 k * star (UC a2 k)) *
                        (ψ (a, a1) * star (ψ (a, a2))) := by
                      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
                  _ = 0 := by rw [h0, zero_mul]
              · intro ha1; exact absurd (Finset.mem_univ a1) ha1
            have hconv : ∀ k : Fin dIn',
                (∑ a1 : Fin dIn', star (UCᴴ k a1) * ψ (a, a1)) *
                  (∑ a2 : Fin dIn', star (ψ (a, a2)) * UCᴴ k a2) =
                (∑ a1 : Fin dIn', ψ (a, a1) * UC a1 k) *
                  (∑ a2 : Fin dIn', star (UC a2 k) * star (ψ (a, a2))) := by
              intro k
              congr 1
              · refine Finset.sum_congr rfl fun a1 _ => by
                  simp [Matrix.conjTranspose_apply, mul_comm]
              · refine Finset.sum_congr rfl fun a2 _ => by
                  simp [Matrix.conjTranspose_apply, mul_comm]
            simp_rw [hconv]
            rw [hdirect]
            refine Finset.sum_congr rfl fun a' _ => ?_
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          rw [Finset.sum_congr rfl fun a _ => hinner a]
          have h2 : ∑ a : Fin dIn, ∑ a' : Fin dIn', ‖ψ (a, a')‖ ^ 2 = 1 := by
            rw [← Fintype.sum_prod_type (f := fun p : Fin dIn × Fin dIn' => ‖ψ p‖ ^ 2)]; exact hψ
          simp_rw [← Complex.ofReal_sum]
          rw [h2, Complex.ofReal_one]
        exact Complex.ofReal_injective h1
      have hG_r_le : ∀ r : ℝ, 1 ≤ r → schattenNorm r G ≤ nuR r V := by
        intro r hr
        calc schattenNorm r G
            ≤ ∑ k : Fin dIn', schattenNorm r (ptraceR (pureProj (V *ᵥ xk k))) := by
              simpa only [hzk_eq] using (hG_le_r r hr).1
          _ = ∑ k : Fin dIn', schattenNorm r (cpApply V (pureProj (xk k))) :=
              Finset.sum_congr rfl fun k _ => by rw [cpApply_pureProj]
          _ ≤ ∑ k : Fin dIn', (∑ a : Fin dIn, ‖xk k a‖ ^ 2) * nuR r V :=
              Finset.sum_le_sum fun k _ => schattenNorm_cpApply_pureProj_le_nuR V hr (xk k)
          _ = nuR r V := by rw [← Finset.sum_mul, hxk_sum, one_mul]
      have hG_inf_le : schattenInftyNorm G ≤ nuInfty V := by
        calc schattenInftyNorm G
            ≤ ∑ k : Fin dIn', schattenInftyNorm (ptraceR (pureProj (V *ᵥ xk k))) := by
              simpa only [hzk_eq] using hG_le_inf.1
          _ = ∑ k : Fin dIn', schattenInftyNorm (cpApply V (pureProj (xk k))) :=
              Finset.sum_congr rfl fun k _ => by rw [cpApply_pureProj]
          _ ≤ ∑ k : Fin dIn', (∑ a : Fin dIn, ‖xk k a‖ ^ 2) * nuInfty V :=
              Finset.sum_le_sum fun k _ => schattenInftyNorm_cpApply_pureProj_le_nuInfty V (xk k)
          _ = nuInfty V := by rw [← Finset.sum_mul, hxk_sum, one_mul]
      -- Block matrix T across (2 × dOut') | (dE × dE')
      let wij : Fin 2 → Fin dE → Fin dIn' → ℂ := fun i j a' =>
        ∑ e : Fin dE, star (UB e j) * (if i.val = 0 then U0 e a' else U1 e a')
      have hwij_norm : ∀ i j, ∑ a' : Fin dIn', ‖wij i j a'‖ ^ 2 = (Xreal i j) ^ 2 := by
        intro i j
        let b : Fin dE → ℂ := fun m => UB m j
        let Ui : Matrix (Fin dE) (Fin dIn') ℂ := if i.val = 0 then U0 else U1
        have hPi : (if i.val = 0 then P0 else P1) = Ui * Uiᴴ := by fin_cases i <;> rfl
        have hnn : 0 ≤ (star b ⬝ᵥ ((if i.val = 0 then P0 else P1) *ᵥ b)).re := by
          rw [hPi]
          simpa [RCLike.re_to_complex] using
            (Matrix.posSemidef_self_mul_conjTranspose Ui).re_dotProduct_nonneg b
        dsimp only [Xreal]
        rw [Real.sq_sqrt hnn, hPi, quadForm_mul_conjTranspose' Ui b]
        refine Finset.sum_congr rfl fun a' _ => ?_
        have hconj : star (wij i j a') = (Uiᴴ *ᵥ b) a' := by
          fin_cases i
          · change star (∑ e : Fin dE, star (UB e j) * U0 e a') = ∑ e : Fin dE, star (U0 e a') * UB e j
            rw [star_sum]; refine Finset.sum_congr rfl fun e _ => by rw [star_mul', star_star, mul_comm]
          · change star (∑ e : Fin dE, star (UB e j) * U1 e a') = ∑ e : Fin dE, star (U1 e a') * UB e j
            rw [star_sum]; refine Finset.sum_congr rfl fun e _ => by rw [star_mul', star_star, mul_comm]
        rw [← norm_star, hconj]
      let T : Matrix (Fin 2 × Fin dOut') (Fin dE × Fin dE') ℂ := fun p q =>
        ∑ a' : Fin dIn', W (p.2, q.2) a' * wij p.1 q.1 a'
      let Tij : Fin 2 → Fin dE → Matrix (Fin dOut') (Fin dE') ℂ := fun i j b' e' =>
        T (i, b') (j, e')
      have hTij_mul : ∀ i j, Tij i j * (Tij i j)ᴴ = cpApply W (pureProj (wij i j)) := by
        intro i j
        rw [cpApply_pureProj]
        ext b1' b2'
        rw [Matrix.mul_apply]
        simp_rw [Matrix.conjTranspose_apply]
        rfl
      have hTT : T * Tᴴ = cpApply (cpTensor V W) (pureProj ψ) := by
        rw [cpApply_pureProj]
        ext ⟨i1, b1'⟩ ⟨i2, b2'⟩
        rw [Matrix.mul_apply]
        simp_rw [Matrix.conjTranspose_apply]
        have hT_eq : ∀ (i : Fin 2) (b' : Fin dOut') (j : Fin dE) (e' : Fin dE'),
            T (i, b') (j, e') =
              ∑ e : Fin dE, star (UB e j) * (cpTensor V W *ᵥ ψ) ((i, b'), (e, e')) := by
          intro i b' j e'
          dsimp only [T, wij]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ => ?_
          fin_cases i
          · change ∑ a' : Fin dIn', W (b', e') a' * (star (UB e j) * ∑ a : Fin dIn, V (0, e) a * ψ (a, a')) =
                star (UB e j) * ∑ x : Fin dIn × Fin dIn', (V (0, e) x.1 * W (b', e') x.2) * ψ x
            have hR : star (UB e j) * ∑ x : Fin dIn × Fin dIn', (V (0, e) x.1 * W (b', e') x.2) * ψ x =
                ∑ a' : Fin dIn', ∑ a : Fin dIn, star (UB e j) * ((V (0, e) a * W (b', e') a') * ψ (a, a')) := by
              rw [Fintype.sum_prod_type, Finset.mul_sum]
              simp_rw [Finset.mul_sum]
              exact Finset.sum_comm
            rw [hR]
            refine Finset.sum_congr rfl fun a' _ => ?_
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => by ring
          · change ∑ a' : Fin dIn', W (b', e') a' * (star (UB e j) * ∑ a : Fin dIn, V (1, e) a * ψ (a, a')) =
                star (UB e j) * ∑ x : Fin dIn × Fin dIn', (V (1, e) x.1 * W (b', e') x.2) * ψ x
            have hR : star (UB e j) * ∑ x : Fin dIn × Fin dIn', (V (1, e) x.1 * W (b', e') x.2) * ψ x =
                ∑ a' : Fin dIn', ∑ a : Fin dIn, star (UB e j) * ((V (1, e) a * W (b', e') a') * ψ (a, a')) := by
              rw [Fintype.sum_prod_type, Finset.mul_sum]
              simp_rw [Finset.mul_sum]
              exact Finset.sum_comm
            rw [hR]
            refine Finset.sum_congr rfl fun a' _ => ?_
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => by ring
        simp only [ptraceR, pureProj, Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        calc ∑ e' : Fin dE', ∑ j : Fin dE, T (i1, b1') (j, e') * star (T (i2, b2') (j, e'))
            = ∑ e' : Fin dE', ∑ j : Fin dE,
                (∑ e1 : Fin dE, star (UB e1 j) * (cpTensor V W *ᵥ ψ) ((i1, b1'), (e1, e'))) *
                (∑ e2 : Fin dE, star ((cpTensor V W *ᵥ ψ) ((i2, b2'), (e2, e'))) * UB e2 j) := by
              refine Finset.sum_congr rfl fun e' _ => Finset.sum_congr rfl fun j _ => ?_
              rw [hT_eq i1 b1' j e', hT_eq i2 b2' j e', star_sum]
              congr 1
              refine Finset.sum_congr rfl fun e2 _ => by rw [star_mul', star_star, mul_comm]
          _ = ∑ e' : Fin dE', ∑ e : Fin dE,
                (cpTensor V W *ᵥ ψ) ((i1, b1'), (e, e')) *
                  star ((cpTensor V W *ᵥ ψ) ((i2, b2'), (e, e'))) :=
              Finset.sum_congr rfl fun e' _ =>
                sum_conj_unitary_mul' hUB_mul
                  (fun e => (cpTensor V W *ᵥ ψ) ((i1, b1'), (e, e')))
                  (fun e => (cpTensor V W *ᵥ ψ) ((i2, b2'), (e, e')))
          _ = ∑ e : Fin dE, ∑ e' : Fin dE',
                (cpTensor V W *ᵥ ψ) ((i1, b1'), (e, e')) *
                  star ((cpTensor V W *ᵥ ψ) ((i2, b2'), (e, e'))) := Finset.sum_comm
      constructor
      · intro r hr
        let A : Matrix (Fin 2) (Fin dE) ℝ := fun i j => schattenNorm (2 * r) (Tij i j)
        let B : Matrix (Fin 2) (Fin dE) ℝ := fun i j => Real.sqrt (nuR r W) * Xreal i j
        have hAB : ∀ i j, 0 ≤ A i j ∧ A i j ≤ B i j := by
          intro i j
          refine ⟨schattenNorm_nonneg (2 * r) (Tij i j), ?_⟩
          have hsq : (A i j) ^ 2 ≤ (B i j) ^ 2 := by
            dsimp only [A, B]
            rw [schattenNorm_two_mul_sq (Tij i j) hr, hTij_mul i j,
                ← schattenNorm_eq_of_posSemidef (cpApply_posSemidef W (pureProj_posSemidef (wij i j))) hr,
                mul_pow, Real.sq_sqrt (nuR_nonneg hr W), ← hwij_norm i j, mul_comm]
            exact schattenNorm_cpApply_pureProj_le_nuR W hr (wij i j)
          have hB_nn : 0 ≤ B i j := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          have hA_nn : 0 ≤ A i j := schattenNorm_nonneg (2 * r) (Tij i j)
          nlinarith [sq_nonneg (A i j - B i j)]
        have hV1 := (hVuong dOut' dE' dE T).1 r hr
        have hL51 := (lemma51_two_row_monotonicity dE A B hAB).1 r hr
        have hsq_le : (schattenNorm (2 * r) T) ^ 2 ≤ (schattenNorm (2 * r) (B.map (fun x => (x : ℂ)))) ^ 2 :=
          pow_le_pow_left₀ (schattenNorm_nonneg _ _) (le_trans hV1 hL51) 2
        rw [schattenNorm_two_mul_sq T hr, hTT,
            ← schattenNorm_eq_of_posSemidef
                (cpApply_posSemidef (cpTensor V W) (pureProj_posSemidef ψ)) hr] at hsq_le
        have hBB : B.map (fun x => (x : ℂ)) * (B.map (fun x => (x : ℂ)))ᴴ = (nuR r W : ℂ) • G := by
          rw [← hXX]
          ext i1 i2
          rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.mul_apply]
          simp_rw [Matrix.conjTranspose_apply, Matrix.map_apply, B, X, Matrix.map_apply,
            Complex.ofReal_mul, Complex.star_def, map_mul, Complex.conj_ofReal, smul_eq_mul,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hsq : ((Real.sqrt (nuR r W) : ℂ) * (Real.sqrt (nuR r W) : ℂ)) = (nuR r W : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt (nuR_nonneg hr W)]
          calc (Real.sqrt (nuR r W) : ℂ) * (Xreal i1 j : ℂ) *
                ((Real.sqrt (nuR r W) : ℂ) * (Xreal i2 j : ℂ))
              = ((Real.sqrt (nuR r W) : ℂ) * (Real.sqrt (nuR r W) : ℂ)) *
                  ((Xreal i1 j : ℂ) * (Xreal i2 j : ℂ)) := by ring
            _ = (nuR r W : ℂ) * ((Xreal i1 j : ℂ) * (Xreal i2 j : ℂ)) := by rw [hsq]
        rw [schattenNorm_two_mul_sq _ hr, hBB,
            ← schattenNorm_eq_of_posSemidef
                (hG_psd.smul (Complex.le_def.mpr ⟨by simpa using nuR_nonneg hr W, by simp⟩)) hr,
            schattenNorm_smul_nonneg_psd hG_psd (nuR_nonneg hr W) hr] at hsq_le
        calc schattenNorm r (cpApply (cpTensor V W) (pureProj ψ))
            ≤ nuR r W * schattenNorm r G := hsq_le
          _ ≤ nuR r W * nuR r V := mul_le_mul_of_nonneg_left (hG_r_le r hr) (nuR_nonneg hr W)
          _ = nuR r V * nuR r W := mul_comm _ _
      · let A : Matrix (Fin 2) (Fin dE) ℝ := fun i j => schattenInftyNorm (Tij i j)
        let B : Matrix (Fin 2) (Fin dE) ℝ := fun i j => Real.sqrt (nuInfty W) * Xreal i j
        have hAB : ∀ i j, 0 ≤ A i j ∧ A i j ≤ B i j := by
          intro i j
          refine ⟨schattenInftyNorm_nonneg (Tij i j), ?_⟩
          have hsq : (A i j) ^ 2 ≤ (B i j) ^ 2 := by
            dsimp only [A, B]
            rw [schattenInftyNorm_sq_mul_conjTranspose (Tij i j), hTij_mul i j,
                ← schattenInftyNorm_eq_of_posSemidef
                    (cpApply_posSemidef W (pureProj_posSemidef (wij i j))),
                mul_pow, Real.sq_sqrt (nuInfty_nonneg W), ← hwij_norm i j, mul_comm]
            exact schattenInftyNorm_cpApply_pureProj_le_nuInfty W (wij i j)
          have hB_nn : 0 ≤ B i j := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          have hA_nn : 0 ≤ A i j := schattenInftyNorm_nonneg (Tij i j)
          nlinarith [sq_nonneg (A i j - B i j)]
        have hV2 := (hVuong dOut' dE' dE T).2
        have hL51 := (lemma51_two_row_monotonicity dE A B hAB).2
        have hsq_le : (schattenInftyNorm T) ^ 2 ≤
            (schattenInftyNorm (B.map (fun x => (x : ℂ)))) ^ 2 :=
          pow_le_pow_left₀ (schattenInftyNorm_nonneg _) (le_trans hV2 hL51) 2
        rw [schattenInftyNorm_sq_mul_conjTranspose T, hTT,
            ← schattenInftyNorm_eq_of_posSemidef
                (cpApply_posSemidef (cpTensor V W) (pureProj_posSemidef ψ))] at hsq_le
        have hBB : B.map (fun x => (x : ℂ)) * (B.map (fun x => (x : ℂ)))ᴴ = (nuInfty W : ℂ) • G := by
          rw [← hXX]
          ext i1 i2
          rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.mul_apply]
          simp_rw [Matrix.conjTranspose_apply, Matrix.map_apply, B, X, Matrix.map_apply,
            Complex.ofReal_mul, Complex.star_def, map_mul, Complex.conj_ofReal, smul_eq_mul,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hsq : ((Real.sqrt (nuInfty W) : ℂ) * (Real.sqrt (nuInfty W) : ℂ)) = (nuInfty W : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt (nuInfty_nonneg W)]
          calc (Real.sqrt (nuInfty W) : ℂ) * (Xreal i1 j : ℂ) *
                ((Real.sqrt (nuInfty W) : ℂ) * (Xreal i2 j : ℂ))
              = ((Real.sqrt (nuInfty W) : ℂ) * (Real.sqrt (nuInfty W) : ℂ)) *
                  ((Xreal i1 j : ℂ) * (Xreal i2 j : ℂ)) := by ring
            _ = (nuInfty W : ℂ) * ((Xreal i1 j : ℂ) * (Xreal i2 j : ℂ)) := by rw [hsq]
        rw [schattenInftyNorm_sq_mul_conjTranspose _, hBB,
            ← schattenInftyNorm_eq_of_posSemidef
                (hG_psd.smul (Complex.le_def.mpr ⟨by simpa using nuInfty_nonneg W, by simp⟩)),
            schattenInftyNorm_smul_nonneg_psd hG_psd (nuInfty_nonneg W)] at hsq_le
        calc schattenInftyNorm (cpApply (cpTensor V W) (pureProj ψ))
            ≤ nuInfty W * schattenInftyNorm G := hsq_le
          _ ≤ nuInfty W * nuInfty V := mul_le_mul_of_nonneg_left hG_inf_le (nuInfty_nonneg W)
          _ = nuInfty V * nuInfty W := mul_comm _ _
    constructor
    · intro r hr
      unfold nuR
      by_cases hne : { u : ℝ | ∃ ψ : Fin dIn × Fin dIn' → ℂ, isUnitVec ψ ∧
          u = schattenNorm r (cpApply (cpTensor V W) (pureProj ψ)) }.Nonempty
      · refine csSup_le hne ?_
        rintro u ⟨ψ, hψ, rfl⟩
        exact (hpt ψ hψ).1 r hr
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
        exact mul_nonneg (nuR_nonneg hr V) (nuR_nonneg hr W)
    · unfold nuInfty
      by_cases hne : { u : ℝ | ∃ ψ : Fin dIn × Fin dIn' → ℂ, isUnitVec ψ ∧
          u = schattenInftyNorm (cpApply (cpTensor V W) (pureProj ψ)) }.Nonempty
      · refine csSup_le hne ?_
        rintro u ⟨ψ, hψ, rfl⟩
        exact (hpt ψ hψ).2
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
        exact mul_nonneg (nuInfty_nonneg V) (nuInfty_nonneg W)

/-- Complementary Stinespring operator `V^c : α → γ × β` obtained by swapping output and
environment factors. -/
def swapStinespring {α β γ : Type*} (V : Matrix (β × γ) α ℂ) : Matrix (γ × β) α ℂ :=
  fun p a => V (p.2, p.1) a

lemma nuR_swapStinespring {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ]
    {r : ℝ} (hr : 1 ≤ r) (V : Matrix (β × γ) α ℂ) :
    nuR r (swapStinespring V) = nuR r V := by
  unfold nuR
  congr 1
  ext u
  constructor <;> rintro ⟨ψ, hψ, rfl⟩ <;> refine ⟨ψ, hψ, ?_⟩
  · have hcp : cpApply (swapStinespring V) (pureProj ψ) = ptraceL (pureProj (V *ᵥ ψ)) := by
      rw [cpApply_pureProj]
      ext e1 e2
      change ∑ b : β, (swapStinespring V *ᵥ ψ) (e1, b) * star ((swapStinespring V *ᵥ ψ) (e2, b)) =
        ∑ b : β, (V *ᵥ ψ) (b, e1) * star ((V *ᵥ ψ) (b, e2))
      rfl
    rw [hcp, cpApply_pureProj, schattenNorm_ptraceR_eq_ptraceL _ hr]
  · have hcp : cpApply (swapStinespring V) (pureProj ψ) = ptraceL (pureProj (V *ᵥ ψ)) := by
      rw [cpApply_pureProj]
      ext e1 e2
      change ∑ b : β, (swapStinespring V *ᵥ ψ) (e1, b) * star ((swapStinespring V *ᵥ ψ) (e2, b)) =
        ∑ b : β, (V *ᵥ ψ) (b, e1) * star ((V *ᵥ ψ) (b, e2))
      rfl
    rw [hcp, cpApply_pureProj, schattenNorm_ptraceR_eq_ptraceL _ hr]

lemma nuInfty_swapStinespring {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ] (V : Matrix (β × γ) α ℂ) :
    nuInfty (swapStinespring V) = nuInfty V := by
  unfold nuInfty
  congr 1
  ext u
  constructor <;> rintro ⟨ψ, hψ, rfl⟩ <;> refine ⟨ψ, hψ, ?_⟩
  · have hcp : cpApply (swapStinespring V) (pureProj ψ) = ptraceL (pureProj (V *ᵥ ψ)) := by
      rw [cpApply_pureProj]
      ext e1 e2; rfl
    rw [hcp, cpApply_pureProj, schattenInftyNorm_ptraceR_eq_ptraceL]
  · have hcp : cpApply (swapStinespring V) (pureProj ψ) = ptraceL (pureProj (V *ᵥ ψ)) := by
      rw [cpApply_pureProj]
      ext e1 e2; rfl
    rw [hcp, cpApply_pureProj, schattenInftyNorm_ptraceR_eq_ptraceL]

private lemma cpTensor_swapStinespring_eq {α β γ α' β' γ' : Type*}
    (V : Matrix (β × γ) α ℂ) (W : Matrix (β' × γ') α' ℂ) :
    cpTensor (swapStinespring V) (swapStinespring W) = swapStinespring (cpTensor V W) := by
  ext ⟨⟨e, e'⟩, ⟨b, b'⟩⟩ ⟨a, a'⟩
  rfl

private lemma exists_unitVec_fin {d : ℕ} (hd : 0 < d) : ∃ ψ : Fin d → ℂ, isUnitVec ψ := by
  let ψ : Fin d → ℂ := Pi.single ⟨0, hd⟩ 1
  refine ⟨ψ, ?_⟩
  unfold isUnitVec ψ
  rw [Finset.sum_eq_single ⟨0, hd⟩]
  · simp
  · intro i _ hi; simp [Pi.single_eq_of_ne hi]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma minOutputRenyi_eq_log_nuR {dIn dOut dE : ℕ} {r : ℝ} (hr : 1 < r)
    {V : Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ} (hV : IsCPTP V) (hdIn : 0 < dIn) :
    minOutputRenyi r V = (r / (1 - r)) * Real.log (nuR r V) := by
  obtain ⟨ψ0, hψ0⟩ := exists_unitVec_fin hdIn
  have hne : { u : ℝ | ∃ ψ : Fin dIn → ℂ, isUnitVec ψ ∧
      u = renyiEntropy r (cpApply V (pureProj ψ)) }.Nonempty := ⟨_, ψ0, hψ0, rfl⟩
  have hne_nu : { u : ℝ | ∃ ψ : Fin dIn → ℂ, isUnitVec ψ ∧
      u = schattenNorm r (cpApply V (pureProj ψ)) }.Nonempty := ⟨_, ψ0, hψ0, rfl⟩
  have hnu_pos : 0 < nuR r V := by
    have hpos0 := schattenNorm_pos_of_isDensityMatrix
      (cpApply_isDensityMatrix hV (pureProj_isDensityMatrix hψ0)) (le_of_lt hr)
    exact lt_of_lt_of_le hpos0 (le_csSup (nuR_bddAbove r (le_of_lt hr) V) ⟨ψ0, hψ0, rfl⟩)
  have hrenyi_eq : ∀ ψ : Fin dIn → ℂ, isUnitVec ψ →
      renyiEntropy r (cpApply V (pureProj ψ)) =
        (r / (1 - r)) * Real.log (schattenNorm r (cpApply V (pureProj ψ))) := by
    intro ψ hψ
    have hdm := cpApply_isDensityMatrix hV (pureProj_isDensityMatrix hψ)
    have hnorm := schattenNorm_eq_of_posSemidef hdm.1 (le_of_lt hr)
    have hmax : ∑ i : Fin dOut, (max 0 (hermEigenvalues (cpApply V (pureProj ψ)) i)) ^ r =
        ∑ i : Fin dOut, (hermEigenvalues (cpApply V (pureProj ψ)) i) ^ r :=
      Finset.sum_congr rfl fun i _ => by rw [max_zero_hermEigenvalues hdm.1]
    have hsum_pos : 0 < ∑ i : Fin dOut, (hermEigenvalues (cpApply V (pureProj ψ)) i) ^ r := by
      have hpos := schattenNorm_pos_of_isDensityMatrix hdm (le_of_lt hr)
      rw [hnorm] at hpos
      by_contra hle; push Not at hle
      have h0 : ∑ i : Fin dOut, (hermEigenvalues (cpApply V (pureProj ψ)) i) ^ r = 0 :=
        le_antisymm hle (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hermEigenvalues_nonneg hdm.1 i) r)
      rw [h0, Real.zero_rpow (by positivity : (1 / r : ℝ) ≠ 0)] at hpos
      exact lt_irrefl 0 hpos
    unfold renyiEntropy
    rw [hmax, hnorm, Real.log_rpow hsum_pos]
    have hrne : r ≠ 0 := by linarith
    field_simp [hrne]
  have hbdd : BddBelow { u : ℝ | ∃ ψ : Fin dIn → ℂ, isUnitVec ψ ∧
      u = renyiEntropy r (cpApply V (pureProj ψ)) } := by
    refine ⟨(r / (1 - r)) * Real.log (nuR r V), ?_⟩
    rintro u ⟨ψ, hψ, rfl⟩
    rw [hrenyi_eq ψ hψ]
    have hpos := schattenNorm_pos_of_isDensityMatrix
      (cpApply_isDensityMatrix hV (pureProj_isDensityMatrix hψ)) (le_of_lt hr)
    have hle := le_csSup (nuR_bddAbove r (le_of_lt hr) V) ⟨ψ, hψ, rfl⟩
    have hlog := Real.log_le_log hpos hle
    have hneg : r / (1 - r) < 0 := div_neg_of_pos_of_neg (by linarith) (by linarith)
    exact mul_le_mul_of_nonpos_left hlog (le_of_lt hneg)
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    set ε := (minOutputRenyi r V - (r / (1 - r)) * Real.log (nuR r V)) / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith
    have hfactor_lt : Real.exp (- (ε * (r - 1) / r)) < 1 := by
      rw [Real.exp_lt_one_iff]
      have : 0 < ε * (r - 1) / r := div_pos (mul_pos hε (by linarith)) (by linarith)
      linarith
    obtain ⟨u, ⟨ψ, hψ, rfl⟩, hu⟩ :=
      exists_lt_of_lt_csSup hne_nu (by nlinarith : Real.exp (- (ε * (r - 1) / r)) * nuR r V < nuR r V)
    have hle : minOutputRenyi r V ≤ renyiEntropy r (cpApply V (pureProj ψ)) :=
      csInf_le hbdd ⟨ψ, hψ, rfl⟩
    rw [hrenyi_eq ψ hψ] at hle
    have hlog_gt : Real.log (Real.exp (- (ε * (r - 1) / r)) * nuR r V) <
        Real.log (schattenNorm r (cpApply V (pureProj ψ))) :=
      Real.log_lt_log (mul_pos (Real.exp_pos _) hnu_pos) hu
    rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hnu_pos), Real.log_exp] at hlog_gt
    have hneg : r / (1 - r) < 0 := div_neg_of_pos_of_neg (by linarith) (by linarith)
    have hmul := mul_lt_mul_of_neg_left hlog_gt hneg
    have hsimp : (r / (1 - r)) * (-(ε * (r - 1) / r) + Real.log (nuR r V)) =
        (r / (1 - r)) * Real.log (nuR r V) + ε := by
      have h1 : 1 - r ≠ 0 := by linarith
      have h2 : r ≠ 0 := by linarith
      field_simp [h1, h2]
      ring
    rw [hsimp] at hmul
    dsimp only [ε] at hmul
    linarith
  · refine le_csInf hne ?_
    rintro u ⟨ψ, hψ, rfl⟩
    rw [hrenyi_eq ψ hψ]
    have hpos := schattenNorm_pos_of_isDensityMatrix
      (cpApply_isDensityMatrix hV (pureProj_isDensityMatrix hψ)) (le_of_lt hr)
    have hle := le_csSup (nuR_bddAbove r (le_of_lt hr) V) ⟨ψ, hψ, rfl⟩
    have hneg : r / (1 - r) < 0 := div_neg_of_pos_of_neg (by linarith) (by linarith)
    exact mul_le_mul_of_nonpos_left (Real.log_le_log hpos hle) (le_of_lt hneg)

private lemma minOutputRenyiInfty_eq_neg_log_nuInfty {dIn dOut dE : ℕ}
    {V : Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ} (hV : IsCPTP V) (hdIn : 0 < dIn) :
    minOutputRenyiInfty V = - Real.log (nuInfty V) := by
  obtain ⟨ψ0, hψ0⟩ := exists_unitVec_fin hdIn
  have hne : { u : ℝ | ∃ ψ : Fin dIn → ℂ, isUnitVec ψ ∧
      u = minRenyiEntropy (cpApply V (pureProj ψ)) }.Nonempty := ⟨_, ψ0, hψ0, rfl⟩
  have hne_nu : { u : ℝ | ∃ ψ : Fin dIn → ℂ, isUnitVec ψ ∧
      u = schattenInftyNorm (cpApply V (pureProj ψ)) }.Nonempty := ⟨_, ψ0, hψ0, rfl⟩
  have hnu_pos : 0 < nuInfty V := by
    have hpos0 := schattenInftyNorm_pos_of_isDensityMatrix
      (cpApply_isDensityMatrix hV (pureProj_isDensityMatrix hψ0))
    exact lt_of_lt_of_le hpos0 (le_csSup (nuInfty_bddAbove V) ⟨ψ0, hψ0, rfl⟩)
  have hbdd : BddBelow { u : ℝ | ∃ ψ : Fin dIn → ℂ, isUnitVec ψ ∧
      u = minRenyiEntropy (cpApply V (pureProj ψ)) } := by
    refine ⟨- Real.log (nuInfty V), ?_⟩
    rintro u ⟨ψ, hψ, rfl⟩
    unfold minRenyiEntropy
    have hpos := schattenInftyNorm_pos_of_isDensityMatrix
      (cpApply_isDensityMatrix hV (pureProj_isDensityMatrix hψ))
    have hle : schattenInftyNorm (cpApply V (pureProj ψ)) ≤ nuInfty V :=
      le_csSup (nuInfty_bddAbove V) ⟨ψ, hψ, rfl⟩
    linarith [Real.log_le_log hpos hle]
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    set ε := (minOutputRenyiInfty V - (- Real.log (nuInfty V))) / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith
    have hfactor_lt : Real.exp (- ε) < 1 := by rw [Real.exp_lt_one_iff]; linarith
    obtain ⟨u, ⟨ψ, hψ, rfl⟩, hu⟩ :=
      exists_lt_of_lt_csSup hne_nu (by nlinarith : Real.exp (- ε) * nuInfty V < nuInfty V)
    have hle : minOutputRenyiInfty V ≤ minRenyiEntropy (cpApply V (pureProj ψ)) :=
      csInf_le hbdd ⟨ψ, hψ, rfl⟩
    unfold minRenyiEntropy at hle
    have hlog_gt : Real.log (Real.exp (- ε) * nuInfty V) <
        Real.log (schattenInftyNorm (cpApply V (pureProj ψ))) :=
      Real.log_lt_log (mul_pos (Real.exp_pos _) hnu_pos) hu
    rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hnu_pos), Real.log_exp] at hlog_gt
    dsimp only [ε] at hlog_gt
    linarith
  · refine le_csInf hne ?_
    rintro u ⟨ψ, hψ, rfl⟩
    unfold minRenyiEntropy
    have hpos := schattenInftyNorm_pos_of_isDensityMatrix
      (cpApply_isDensityMatrix hV (pureProj_isDensityMatrix hψ))
    have hle : schattenInftyNorm (cpApply V (pureProj ψ)) ≤ nuInfty V :=
      le_csSup (nuInfty_bddAbove V) ⟨ψ, hψ, rfl⟩
    linarith [Real.log_le_log hpos hle]

private lemma minOutputEntropy_le_outputEntropyRoof {dIn dOut dE : ℕ}
    {V : Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ} (hV : IsCPTP V)
    {ρ : Matrix (Fin dIn) (Fin dIn) ℂ} (hρ : IsDensityMatrix ρ) :
    minOutputEntropy V ≤ outputEntropyRoof V ρ := by
  have hne : { v : ℝ | ∃ (k : ℕ) (t : Fin k → ℝ) (ψ : Fin k → Fin dIn → ℂ),
      IsPureDecomp ρ k t ψ ∧ v = ∑ j, t j * vnEntropy (cpApply V (pureProj (ψ j))) }.Nonempty := by
    obtain ⟨k, t, ψ, hdec⟩ := exists_pureDecomp_of_isDensityMatrix hρ
    exact ⟨_, k, t, ψ, hdec, rfl⟩
  have hbdd : BddBelow { u : ℝ | ∃ ψ : Fin dIn → ℂ, isUnitVec ψ ∧
      u = vnEntropy (cpApply V (pureProj ψ)) } := by
    refine ⟨0, ?_⟩
    rintro u ⟨ψ, hψ, rfl⟩
    exact vnEntropy_nonneg_of_isDensityMatrix (cpApply_isDensityMatrix hV (pureProj_isDensityMatrix hψ))
  refine le_csInf hne ?_
  rintro v ⟨k, t, ψ, ⟨ht_nn, ht_sum, hψ_unit, _⟩, rfl⟩
  calc minOutputEntropy V = (∑ j : Fin k, t j) * minOutputEntropy V := by rw [ht_sum, one_mul]
    _ = ∑ j : Fin k, t j * minOutputEntropy V := Finset.sum_mul _ _ _
    _ ≤ ∑ j : Fin k, t j * vnEntropy (cpApply V (pureProj (ψ j))) :=
      Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (csInf_le hbdd ⟨ψ j, hψ_unit j, rfl⟩) (ht_nn j)

private lemma minOutputEntropy_cpTensor_eq_add (hVuong : VuongTwoRowCompression)
    {dIn dOut dE dIn' dOut' dE' : ℕ}
    {V : Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ}
    {W : Matrix (Fin dOut' × Fin dE') (Fin dIn') ℂ}
    (hdim : dOut ≤ 2 ∨ dE ≤ 2) (hV : IsCPTP V) (hW : IsCPTP W)
    (hdIn : 0 < dIn) (hdIn' : 0 < dIn') :
    minOutputEntropy (cpTensor V W) = minOutputEntropy V + minOutputEntropy W := by
  obtain ⟨ψ10, hψ10⟩ := exists_unitVec_fin hdIn
  obtain ⟨ψ20, hψ20⟩ := exists_unitVec_fin hdIn'
  have hneV : { u : ℝ | ∃ ψ : Fin dIn → ℂ, isUnitVec ψ ∧
      u = vnEntropy (cpApply V (pureProj ψ)) }.Nonempty := ⟨_, ψ10, hψ10, rfl⟩
  have hneW : { u : ℝ | ∃ ψ : Fin dIn' → ℂ, isUnitVec ψ ∧
      u = vnEntropy (cpApply W (pureProj ψ)) }.Nonempty := ⟨_, ψ20, hψ20, rfl⟩
  have hneVW : { u : ℝ | ∃ ψ : Fin dIn × Fin dIn' → ℂ, isUnitVec ψ ∧
      u = vnEntropy (cpApply (cpTensor V W) (pureProj ψ)) }.Nonempty := by
    refine ⟨_, fun p => ψ10 p.1 * ψ20 p.2, ?_, rfl⟩
    unfold isUnitVec
    simp_rw [norm_mul, mul_pow]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    have h2 : ∑ a' : Fin dIn', ‖ψ20 a'‖ ^ 2 = 1 := hψ20
    simp_rw [h2, mul_one]
    exact hψ10
  have hbddVW : BddBelow { u : ℝ | ∃ ψ : Fin dIn × Fin dIn' → ℂ, isUnitVec ψ ∧
      u = vnEntropy (cpApply (cpTensor V W) (pureProj ψ)) } := by
    refine ⟨0, ?_⟩
    rintro u ⟨ψ, hψ, rfl⟩
    exact vnEntropy_nonneg_of_isDensityMatrix
      (cpApply_isDensityMatrix (cpTensor_isCPTP hV hW) (pureProj_isDensityMatrix hψ))
  apply le_antisymm
  · -- Upper bound: product inputs
    by_contra hlt
    push Not at hlt
    set ε := (minOutputEntropy (cpTensor V W) - (minOutputEntropy V + minOutputEntropy W)) / 4
    have hε : 0 < ε := by dsimp only [ε]; linarith
    obtain ⟨u1, ⟨ψ1, hψ1, rfl⟩, hu1⟩ :=
      exists_lt_of_csInf_lt hneV (lt_add_of_pos_right (minOutputEntropy V) hε)
    obtain ⟨u2, ⟨ψ2, hψ2, rfl⟩, hu2⟩ :=
      exists_lt_of_csInf_lt hneW (lt_add_of_pos_right (minOutputEntropy W) hε)
    let ψ : Fin dIn × Fin dIn' → ℂ := fun p => ψ1 p.1 * ψ2 p.2
    have hψ : isUnitVec ψ := by
      unfold isUnitVec ψ
      simp_rw [norm_mul, mul_pow]
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum]
      have h2 : ∑ a' : Fin dIn', ‖ψ2 a'‖ ^ 2 = 1 := hψ2
      simp_rw [h2, mul_one]
      exact hψ1
    have hle : minOutputEntropy (cpTensor V W) ≤ vnEntropy (cpApply (cpTensor V W) (pureProj ψ)) :=
      csInf_le hbddVW ⟨ψ, hψ, rfl⟩
    rw [cpApply_cpTensor_pure_prod,
        vnEntropy_kronecker
          (cpApply_isDensityMatrix hV (pureProj_isDensityMatrix hψ1))
          (cpApply_isDensityMatrix hW (pureProj_isDensityMatrix hψ2))] at hle
    dsimp only [ε] at hu1 hu2
    linarith
  · -- Lower bound: Proposition 4.1 + Lemma 6.1
    refine le_csInf hneVW ?_
    rintro u ⟨ψ, hψ, rfl⟩
    let Φ : (Fin dOut × Fin dOut') × (Fin dE × Fin dE') → ℂ := cpTensor V W *ᵥ ψ
    have hΦ_unit : isUnitVec Φ := isUnitVec_mulVec_of_isCPTP (cpTensor_isCPTP hV hW) hψ
    have hmargAB : marginalAB (pureProj Φ) = V * ptraceR (pureProj ψ) * Vᴴ := by
      ext ⟨b1, e1⟩ ⟨b2, e2⟩
      have hW_id : ∀ a1' a2' : Fin dIn',
          ∑ q : Fin dOut' × Fin dE', star (W q a2') * W q a1' =
            if a2' = a1' then 1 else 0 := by
        intro a1' a2'
        have h := congrFun (congrFun hW a2') a1'
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
      have hL : marginalAB (pureProj Φ) (b1, e1) (b2, e2) =
          ∑ q : Fin dOut' × Fin dE', ∑ p1 : Fin dIn × Fin dIn', ∑ p2 : Fin dIn × Fin dIn',
            (star (W q p2.2) * W q p1.2) *
              (V (b1, e1) p1.1 * ψ p1 * star (ψ p2) * star (V (b2, e2) p2.1)) := by
        simp only [marginalAB, pureProj, Φ, Matrix.mulVec, dotProduct, cpTensor]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun e' _ => ?_
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p1 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p2 _ => by simp only [star_mul']; ring
      rw [hL]
      calc ∑ q : Fin dOut' × Fin dE', ∑ p1 : Fin dIn × Fin dIn', ∑ p2 : Fin dIn × Fin dIn',
              (star (W q p2.2) * W q p1.2) *
                (V (b1, e1) p1.1 * ψ p1 * star (ψ p2) * star (V (b2, e2) p2.1))
          = ∑ p1 : Fin dIn × Fin dIn', ∑ p2 : Fin dIn × Fin dIn',
              (∑ q : Fin dOut' × Fin dE', star (W q p2.2) * W q p1.2) *
                (V (b1, e1) p1.1 * ψ p1 * star (ψ p2) * star (V (b2, e2) p2.1)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p1 _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p2 _ => (Finset.sum_mul _ _ _).symm
        _ = ∑ a1 : Fin dIn, ∑ a1' : Fin dIn', ∑ a2 : Fin dIn,
              V (b1, e1) a1 * ψ (a1, a1') * star (ψ (a2, a1')) * star (V (b2, e2) a2) := by
            simp_rw [hW_id]
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a1' _ => ?_
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun a2 _ => ?_
            rw [Finset.sum_eq_single a1']
            · simp
            · intro a2' _ ha2'; simp [ha2']
            · intro h; exact absurd (Finset.mem_univ _) h
        _ = (V * ptraceR (pureProj ψ) * Vᴴ) (b1, e1) (b2, e2) := by
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ptraceR, pureProj]
            conv_lhs =>
              arg 2; ext a1; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a2 _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a1 _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a1' _ => by ring
    have hmargA'B' : marginalA'B' (pureProj Φ) = W * ptraceL (pureProj ψ) * Wᴴ := by
      ext ⟨b1', e1'⟩ ⟨b2', e2'⟩
      have hV_id : ∀ a1 a2 : Fin dIn,
          ∑ q : Fin dOut × Fin dE, star (V q a2) * V q a1 =
            if a2 = a1 then 1 else 0 := by
        intro a1 a2
        have h := congrFun (congrFun hV a2) a1
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
      have hL : marginalA'B' (pureProj Φ) (b1', e1') (b2', e2') =
          ∑ q : Fin dOut × Fin dE, ∑ p1 : Fin dIn × Fin dIn', ∑ p2 : Fin dIn × Fin dIn',
            (star (V q p2.1) * V q p1.1) *
              (W (b1', e1') p1.2 * ψ p1 * star (ψ p2) * star (W (b2', e2') p2.2)) := by
        simp only [marginalA'B', pureProj, Φ, Matrix.mulVec, dotProduct, cpTensor]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun e _ => ?_
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p1 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p2 _ => by simp only [star_mul']; ring
      rw [hL]
      calc ∑ q : Fin dOut × Fin dE, ∑ p1 : Fin dIn × Fin dIn', ∑ p2 : Fin dIn × Fin dIn',
              (star (V q p2.1) * V q p1.1) *
                (W (b1', e1') p1.2 * ψ p1 * star (ψ p2) * star (W (b2', e2') p2.2))
          = ∑ p1 : Fin dIn × Fin dIn', ∑ p2 : Fin dIn × Fin dIn',
              (∑ q : Fin dOut × Fin dE, star (V q p2.1) * V q p1.1) *
                (W (b1', e1') p1.2 * ψ p1 * star (ψ p2) * star (W (b2', e2') p2.2)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p1 _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p2 _ => (Finset.sum_mul _ _ _).symm
        _ = ∑ a1 : Fin dIn, ∑ a1' : Fin dIn', ∑ a2' : Fin dIn',
              W (b1', e1') a1' * ψ (a1, a1') * star (ψ (a1, a2')) * star (W (b2', e2') a2') := by
            simp_rw [hV_id]
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a1' _ => ?_
            rw [Fintype.sum_prod_type]
            rw [Finset.sum_eq_single a1]
            · simp
            · intro a2 _ ha2; simp [ha2]
            · intro h; exact absurd (Finset.mem_univ _) h
        _ = (W * ptraceL (pureProj ψ) * Wᴴ) (b1', e1') (b2', e2') := by
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ptraceL, pureProj]
            rw [Finset.sum_comm]
            conv_lhs =>
              arg 2; ext a1'; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a2' _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a1' _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a1 _ => by ring
    have hsup : entanglementOfFormation (marginalAB (pureProj Φ)) +
        entanglementOfFormation (marginalA'B' (pureProj Φ)) ≤
        vnEntropy (ptraceR (pureProj Φ)) := by
      rcases hdim with hdOut | hdE
      · exact prop41_pure_strong_superadditivity hVuong dOut dE dOut' dE' Φ hdOut hΦ_unit
      · let Φs : (Fin dE × Fin dE') × (Fin dOut × Fin dOut') → ℂ := fun p => Φ (p.2, p.1)
        have hΦs_unit : isUnitVec Φs := by
          unfold isUnitVec Φs
          exact (Equiv.prodComm _ _).sum_comp (fun q => ‖Φ q‖ ^ 2) |>.trans hΦ_unit
        have h1 := prop41_pure_strong_superadditivity hVuong dE dOut dE' dOut' Φs hdE hΦs_unit
        have hm1 : marginalAB (pureProj Φs) = swapBipartite (marginalAB (pureProj Φ)) := by
          ext p q
          simp only [marginalAB, swapBipartite, pureProj, Φs]
          exact Finset.sum_comm
        have hm2 : marginalA'B' (pureProj Φs) = swapBipartite (marginalA'B' (pureProj Φ)) := by
          ext p q
          simp only [marginalA'B', swapBipartite, pureProj, Φs]
          exact Finset.sum_comm
        have hpt_eq : ptraceR (pureProj Φs) = ptraceL (pureProj Φ) := by ext p q; rfl
        rw [hm1, hm2, hpt_eq, entanglementOfFormation_swap, entanglementOfFormation_swap,
            ← vnEntropy_ptraceR_eq_ptraceL] at h1
        exact h1
    rw [hmargAB, hmargA'B',
        ← outputEntropyRoof_eq_eof_stinespring V _ hV
            (ptraceR_isDensityMatrix (pureProj_isDensityMatrix hψ)),
        ← outputEntropyRoof_eq_eof_stinespring W _ hW
            (ptraceL_isDensityMatrix (pureProj_isDensityMatrix hψ))] at hsup
    rw [cpApply_pureProj]
    exact le_trans (add_le_add
      (minOutputEntropy_le_outputEntropyRoof hV (ptraceR_isDensityMatrix (pureProj_isDensityMatrix hψ)))
      (minOutputEntropy_le_outputEntropyRoof hW (ptraceL_isDensityMatrix (pureProj_isDensityMatrix hψ))))
      hsup

/-- **6. Theorem 1.2 (All-Order Multiplicativity of Maximum Output Schatten Norms and Strong
Additivity of Minimum Output Rényi Entropies, Section 5).**
Depends solely on `VuongTwoRowCompression` (Vuong 2026, Theorem 1.1). -/
theorem thm2_all_order_schatten_multiplicativity :
    VuongTwoRowCompression →
      ∀ (dIn dOut dE dIn' dOut' dE' : ℕ)
        (V : Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ)
        (W : Matrix (Fin dOut' × Fin dE') (Fin dIn') ℂ),
        (dOut ≤ 2 ∨ dE ≤ 2) →
        -- (1) Eq. (1.4): arbitrary (possibly non-TP) CP maps, all 1 ≤ r ≤ ∞
        (∀ r : ℝ, 1 ≤ r →
          nuR r (cpTensor V W) = nuR r V * nuR r W ∧
          nuR r (cpTensorFin V W) = nuR r V * nuR r W) ∧
        (nuInfty (cpTensor V W) = nuInfty V * nuInfty W ∧
          nuInfty (cpTensorFin V W) = nuInfty V * nuInfty W) ∧
        -- (2) Eq. (1.5): CPTP channels, all minimum output Rényi entropies 1 ≤ r ≤ ∞
        (IsCPTP V → IsCPTP W → 0 < dIn → 0 < dIn' →
          (∀ r : ℝ, 1 < r →
            minOutputRenyi r (cpTensor V W) = minOutputRenyi r V + minOutputRenyi r W) ∧
          minOutputEntropy (cpTensor V W) = minOutputEntropy V + minOutputEntropy W ∧
          minOutputRenyiInfty (cpTensor V W) =
            minOutputRenyiInfty V + minOutputRenyiInfty W) := by
  intro hVuong dIn dOut dE dIn' dOut' dE' V W hdim
  have hnu_eq : (∀ r : ℝ, 1 ≤ r → nuR r (cpTensor V W) = nuR r V * nuR r W) ∧
      nuInfty (cpTensor V W) = nuInfty V * nuInfty W := by
    rcases hdim with hdOut | hdE
    · have hle := nuR_cpTensor_le_mul_of_dOut_le_two hVuong V W hdOut
      exact ⟨fun r hr => le_antisymm (hle.1 r hr) (nuR_cpTensor_ge_mul hr V W),
             le_antisymm hle.2 (nuInfty_cpTensor_ge_mul V W)⟩
    · have hle := nuR_cpTensor_le_mul_of_dOut_le_two hVuong
        (swapStinespring V) (swapStinespring W) hdE
      refine ⟨fun r hr => le_antisymm ?_ (nuR_cpTensor_ge_mul hr V W),
              le_antisymm ?_ (nuInfty_cpTensor_ge_mul V W)⟩
      · have h1 := hle.1 r hr
        rw [cpTensor_swapStinespring_eq, nuR_swapStinespring hr,
            nuR_swapStinespring hr, nuR_swapStinespring hr] at h1
        exact h1
      · have h2 := hle.2
        rw [cpTensor_swapStinespring_eq, nuInfty_swapStinespring,
            nuInfty_swapStinespring, nuInfty_swapStinespring] at h2
        exact h2
  refine ⟨fun r hr => ⟨hnu_eq.1 r hr, by rw [nuR_cpTensorFin_eq_cpTensor r hr, hnu_eq.1 r hr]⟩,
          ⟨hnu_eq.2, by rw [nuInfty_cpTensorFin_eq_cpTensor, hnu_eq.2]⟩, ?_⟩
  intro hV hW hdIn hdIn'
  have hnu_pos_r : ∀ r : ℝ, 1 ≤ r → 0 < nuR r V ∧ 0 < nuR r W := by
    intro r hr
    obtain ⟨ψ1, hψ1⟩ := exists_unitVec_fin hdIn
    obtain ⟨ψ2, hψ2⟩ := exists_unitVec_fin hdIn'
    exact ⟨lt_of_lt_of_le
        (schattenNorm_pos_of_isDensityMatrix
          (cpApply_isDensityMatrix hV (pureProj_isDensityMatrix hψ1)) hr)
        (le_csSup (nuR_bddAbove r hr V) ⟨ψ1, hψ1, rfl⟩),
      lt_of_lt_of_le
        (schattenNorm_pos_of_isDensityMatrix
          (cpApply_isDensityMatrix hW (pureProj_isDensityMatrix hψ2)) hr)
        (le_csSup (nuR_bddAbove r hr W) ⟨ψ2, hψ2, rfl⟩)⟩
  have hnu_pos_inf : 0 < nuInfty V ∧ 0 < nuInfty W := by
    obtain ⟨ψ1, hψ1⟩ := exists_unitVec_fin hdIn
    obtain ⟨ψ2, hψ2⟩ := exists_unitVec_fin hdIn'
    exact ⟨lt_of_lt_of_le
        (schattenInftyNorm_pos_of_isDensityMatrix
          (cpApply_isDensityMatrix hV (pureProj_isDensityMatrix hψ1)))
        (le_csSup (nuInfty_bddAbove V) ⟨ψ1, hψ1, rfl⟩),
      lt_of_lt_of_le
        (schattenInftyNorm_pos_of_isDensityMatrix
          (cpApply_isDensityMatrix hW (pureProj_isDensityMatrix hψ2)))
        (le_csSup (nuInfty_bddAbove W) ⟨ψ2, hψ2, rfl⟩)⟩
  have hrenyi_fin : ∀ r : ℝ, 1 < r →
      minOutputRenyi r (cpTensor V W) = minOutputRenyi r V + minOutputRenyi r W := by
    intro r hr
    have hVW : minOutputRenyi r (cpTensor V W) = minOutputRenyi r (cpTensorFin V W) := by
      unfold minOutputRenyi
      congr 1
      ext u
      constructor
      · rintro ⟨φ, hφ, rfl⟩
        let ψ : Fin (dIn * dIn') → ℂ := fun x => φ (finProdFinEquiv.symm x)
        refine ⟨ψ, (finProdFinEquiv.symm.sum_comp (fun p => ‖φ p‖ ^ 2)).trans hφ, ?_⟩
        have hcp : cpApply (cpTensorFin V W) (pureProj ψ) =
            Matrix.reindex finProdFinEquiv finProdFinEquiv (cpApply (cpTensor V W) (pureProj φ)) := by
          rw [cpApply_pureProj, cpApply_pureProj]
          ext b1 b2
          simp only [ptraceR, pureProj, Matrix.reindex_apply, Matrix.submatrix_apply]
          have hvec : ∀ (b : Fin (dOut * dOut')) (e : Fin (dE * dE')),
              (cpTensorFin V W *ᵥ ψ) (b, e) =
                (cpTensor V W *ᵥ φ) (finProdFinEquiv.symm b, finProdFinEquiv.symm e) := by
            intro b e
            simp only [Matrix.mulVec, dotProduct, cpTensorFin, cpTensor, ψ]
            exact finProdFinEquiv.symm.sum_comp fun a =>
              V ((finProdFinEquiv.symm b).1, (finProdFinEquiv.symm e).1) a.1 *
                W ((finProdFinEquiv.symm b).2, (finProdFinEquiv.symm e).2) a.2 * φ a
          simp_rw [hvec]
          exact finProdFinEquiv.symm.sum_comp fun e =>
            (cpTensor V W *ᵥ φ) (finProdFinEquiv.symm b1, e) *
              star ((cpTensor V W *ᵥ φ) (finProdFinEquiv.symm b2, e))
        rw [hcp]
        unfold renyiEntropy
        congr 2
        exact (sum_hermEigenvalues_reindex finProdFinEquiv
          (cpApply_posSemidef (cpTensor V W) (pureProj_posSemidef φ)).isHermitian
          (fun x => (max 0 x) ^ r) (by simp [Real.zero_rpow (by linarith : r ≠ 0)])).symm
      · rintro ⟨ψ, hψ, rfl⟩
        let φ : Fin dIn × Fin dIn' → ℂ := fun p => ψ (finProdFinEquiv p)
        refine ⟨φ, (finProdFinEquiv.sum_comp (fun x => ‖ψ x‖ ^ 2)).trans hψ, ?_⟩
        have hcp : cpApply (cpTensorFin V W) (pureProj ψ) =
            Matrix.reindex finProdFinEquiv finProdFinEquiv (cpApply (cpTensor V W) (pureProj φ)) := by
          rw [cpApply_pureProj, cpApply_pureProj]
          ext b1 b2
          simp only [ptraceR, pureProj, Matrix.reindex_apply, Matrix.submatrix_apply]
          have hvec : ∀ (b : Fin (dOut * dOut')) (e : Fin (dE * dE')),
              (cpTensorFin V W *ᵥ ψ) (b, e) =
                (cpTensor V W *ᵥ φ) (finProdFinEquiv.symm b, finProdFinEquiv.symm e) := by
            intro b e
            simp only [Matrix.mulVec, dotProduct, cpTensorFin, cpTensor, φ]
            rw [← finProdFinEquiv.sum_comp]
            refine Finset.sum_congr rfl fun a _ => by simp
          simp_rw [hvec]
          exact finProdFinEquiv.symm.sum_comp fun e =>
            (cpTensor V W *ᵥ φ) (finProdFinEquiv.symm b1, e) *
              star ((cpTensor V W *ᵥ φ) (finProdFinEquiv.symm b2, e))
        rw [hcp]
        unfold renyiEntropy
        congr 2
        exact sum_hermEigenvalues_reindex finProdFinEquiv
          (cpApply_posSemidef (cpTensor V W) (pureProj_posSemidef φ)).isHermitian
          (fun x => (max 0 x) ^ r) (by simp [Real.zero_rpow (by linarith : r ≠ 0)])
    rw [hVW, minOutputRenyi_eq_log_nuR hr (cpTensorFin_isCPTP hV hW) (Nat.mul_pos hdIn hdIn'),
        minOutputRenyi_eq_log_nuR hr hV hdIn, minOutputRenyi_eq_log_nuR hr hW hdIn',
        nuR_cpTensorFin_eq_cpTensor r (le_of_lt hr), hnu_eq.1 r (le_of_lt hr),
        Real.log_mul (ne_of_gt (hnu_pos_r r (le_of_lt hr)).1)
          (ne_of_gt (hnu_pos_r r (le_of_lt hr)).2)]
    ring
  have hrenyi_inf : minOutputRenyiInfty (cpTensor V W) =
      minOutputRenyiInfty V + minOutputRenyiInfty W := by
    have hVW : minOutputRenyiInfty (cpTensor V W) = minOutputRenyiInfty (cpTensorFin V W) := by
      unfold minOutputRenyiInfty
      congr 1
      ext u
      constructor
      · rintro ⟨φ, hφ, rfl⟩
        let ψ : Fin (dIn * dIn') → ℂ := fun x => φ (finProdFinEquiv.symm x)
        refine ⟨ψ, (finProdFinEquiv.symm.sum_comp (fun p => ‖φ p‖ ^ 2)).trans hφ, ?_⟩
        have hcp : cpApply (cpTensorFin V W) (pureProj ψ) =
            Matrix.reindex finProdFinEquiv finProdFinEquiv (cpApply (cpTensor V W) (pureProj φ)) := by
          rw [cpApply_pureProj, cpApply_pureProj]
          ext b1 b2
          simp only [ptraceR, pureProj, Matrix.reindex_apply, Matrix.submatrix_apply]
          have hvec : ∀ (b : Fin (dOut * dOut')) (e : Fin (dE * dE')),
              (cpTensorFin V W *ᵥ ψ) (b, e) =
                (cpTensor V W *ᵥ φ) (finProdFinEquiv.symm b, finProdFinEquiv.symm e) := by
            intro b e
            simp only [Matrix.mulVec, dotProduct, cpTensorFin, cpTensor, ψ]
            exact finProdFinEquiv.symm.sum_comp fun a =>
              V ((finProdFinEquiv.symm b).1, (finProdFinEquiv.symm e).1) a.1 *
                W ((finProdFinEquiv.symm b).2, (finProdFinEquiv.symm e).2) a.2 * φ a
          simp_rw [hvec]
          exact finProdFinEquiv.symm.sum_comp fun e =>
            (cpTensor V W *ᵥ φ) (finProdFinEquiv.symm b1, e) *
              star ((cpTensor V W *ᵥ φ) (finProdFinEquiv.symm b2, e))
        unfold minRenyiEntropy
        rw [hcp, schattenInftyNorm_reindex]
      · rintro ⟨ψ, hψ, rfl⟩
        let φ : Fin dIn × Fin dIn' → ℂ := fun p => ψ (finProdFinEquiv p)
        refine ⟨φ, (finProdFinEquiv.sum_comp (fun x => ‖ψ x‖ ^ 2)).trans hψ, ?_⟩
        have hcp : cpApply (cpTensorFin V W) (pureProj ψ) =
            Matrix.reindex finProdFinEquiv finProdFinEquiv (cpApply (cpTensor V W) (pureProj φ)) := by
          rw [cpApply_pureProj, cpApply_pureProj]
          ext b1 b2
          simp only [ptraceR, pureProj, Matrix.reindex_apply, Matrix.submatrix_apply]
          have hvec : ∀ (b : Fin (dOut * dOut')) (e : Fin (dE * dE')),
              (cpTensorFin V W *ᵥ ψ) (b, e) =
                (cpTensor V W *ᵥ φ) (finProdFinEquiv.symm b, finProdFinEquiv.symm e) := by
            intro b e
            simp only [Matrix.mulVec, dotProduct, cpTensorFin, cpTensor, φ]
            rw [← finProdFinEquiv.sum_comp]
            refine Finset.sum_congr rfl fun a _ => by simp
          simp_rw [hvec]
          exact finProdFinEquiv.symm.sum_comp fun e =>
            (cpTensor V W *ᵥ φ) (finProdFinEquiv.symm b1, e) *
              star ((cpTensor V W *ᵥ φ) (finProdFinEquiv.symm b2, e))
        unfold minRenyiEntropy
        rw [hcp, schattenInftyNorm_reindex]
    rw [hVW, minOutputRenyiInfty_eq_neg_log_nuInfty (cpTensorFin_isCPTP hV hW) (Nat.mul_pos hdIn hdIn'),
        minOutputRenyiInfty_eq_neg_log_nuInfty hV hdIn,
        minOutputRenyiInfty_eq_neg_log_nuInfty hW hdIn',
        nuInfty_cpTensorFin_eq_cpTensor, hnu_eq.2,
        Real.log_mul (ne_of_gt hnu_pos_inf.1) (ne_of_gt hnu_pos_inf.2)]
    ring
  exact ⟨hrenyi_fin, minOutputEntropy_cpTensor_eq_add hVuong hdim hV hW hdIn hdIn', hrenyi_inf⟩

end Theorem12Proof

end QubitAdditivity
