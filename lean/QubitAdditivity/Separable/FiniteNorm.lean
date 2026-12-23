/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import QubitAdditivity.Separable.FiniteEntropy

/-!
# Schatten norms of positive matrices, `1 ≤ r ≤ ∞`

The norm of the order `r ∈ [1, ∞]` as a function on positive matrices: it is homogeneous, monotone,
continuous and multiplicative. `pureNorm r v` is the norm of the reduced operator of `|v⟩⟨v|`.
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder ENNReal
open Filter Topology

variable {α β α' β' : Type*} [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
  [DecidableEq α] [DecidableEq β] [DecidableEq α'] [DecidableEq β']

/-- The Schatten norm of the order `r ∈ [1, ∞]` of a matrix. -/
noncomputable def matNorm (r : ℝ≥0∞) (A : Matrix α α ℂ) : ℝ :=
  if r = ⊤ then schattenInftyNorm A else schattenNorm r.toReal A

lemma matNorm_top (A : Matrix α α ℂ) : matNorm ⊤ A = schattenInftyNorm A := by simp [matNorm]

lemma matNorm_ofReal {r : ℝ} (hr : 0 ≤ r) (A : Matrix α α ℂ) :
    matNorm (ENNReal.ofReal r) A = schattenNorm r A := by
  simp [matNorm, ENNReal.toReal_ofReal hr]

/-- The largest eigenvalue of a positive matrix, as a maximum with `0`. -/
lemma schattenInftyNorm_le_iff {A : Matrix α α ℂ} (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    schattenInftyNorm A ≤ c ↔ ∀ i, hermEigenvalues A i ≤ c := by
  rw [schattenInftyNorm_eq_of_posSemidef hA]
  constructor
  · intro h i
    exact (le_fold_max_of_mem (f := fun i => hermEigenvalues A i) (Finset.mem_univ i)).trans h
  · intro h
    exact Finset.fold_max_le _ |>.mpr ⟨hc, fun i _ => h i⟩

lemma le_schattenInftyNorm {A : Matrix α α ℂ} (hA : A.PosSemidef) (i : α) :
    hermEigenvalues A i ≤ schattenInftyNorm A := by
  rw [schattenInftyNorm_eq_of_posSemidef hA]
  exact le_fold_max_of_mem (f := fun i => hermEigenvalues A i) (Finset.mem_univ i)

lemma schattenInftyNorm_nonneg' {A : Matrix α α ℂ} (hA : A.PosSemidef) :
    0 ≤ schattenInftyNorm A := by
  rw [schattenInftyNorm_eq_of_posSemidef hA]
  exact init_le_fold_max _ _ _

lemma schattenNorm_nonneg' {A : Matrix α α ℂ} (hA : A.PosSemidef) {r : ℝ} (hr : 1 ≤ r) :
    0 ≤ schattenNorm r A := by
  rw [schattenNorm_eq_of_posSemidef hA hr]
  exact Real.rpow_nonneg
    (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hermEigenvalues_nonneg hA i) r) _

/-- The norm of order `∞` is the limit of the norms of finite order. -/
lemma tendsto_schattenNorm_atTop {A : Matrix α α ℂ} (hA : A.PosSemidef) :
    Tendsto (fun r : ℝ => schattenNorm r A) atTop (𝓝 (schattenInftyNorm A)) := by
  set m := schattenInftyNorm A
  have hm : 0 ≤ m := schattenInftyNorm_nonneg' hA
  have hev := hermEigenvalues_nonneg hA
  have hlow : ∀ r : ℝ, 1 ≤ r → m ≤ schattenNorm r A := by
    intro r hr
    have hr0 : 0 < r := lt_of_lt_of_le one_pos hr
    refine (schattenInftyNorm_le_iff hA (schattenNorm_nonneg' hA hr)).mpr fun i => ?_
    rw [schattenNorm_eq_of_posSemidef hA hr]
    calc hermEigenvalues A i = (hermEigenvalues A i ^ r) ^ (1 / r) := by
          rw [← Real.rpow_mul (hev i), mul_one_div_cancel hr0.ne', Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg (hev i) r)
          (Finset.single_le_sum (f := fun i => hermEigenvalues A i ^ r)
            (fun j _ => Real.rpow_nonneg (hev j) r) (Finset.mem_univ i)) (by positivity)
  have hupp : ∀ r : ℝ, 1 ≤ r →
      schattenNorm r A ≤ ((Fintype.card α : ℝ) + 1) ^ (1 / r) * m := by
    intro r hr
    have hr0 : 0 < r := lt_of_lt_of_le one_pos hr
    rw [schattenNorm_eq_of_posSemidef hA hr]
    have h1 : ∑ i, hermEigenvalues A i ^ r ≤ ((Fintype.card α : ℝ) + 1) * m ^ r := by
      calc ∑ i, hermEigenvalues A i ^ r ≤ ∑ _i : α, m ^ r :=
            Finset.sum_le_sum fun i _ =>
              Real.rpow_le_rpow (hev i) (le_schattenInftyNorm hA i) hr0.le
        _ = (Fintype.card α : ℝ) * m ^ r := by simp
        _ ≤ _ := by nlinarith [Real.rpow_nonneg hm r]
    calc (∑ i, hermEigenvalues A i ^ r) ^ (1 / r)
        ≤ (((Fintype.card α : ℝ) + 1) * m ^ r) ^ (1 / r) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hev i) r) h1
            (by positivity)
      _ = _ := by
          rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hm r), ← Real.rpow_mul hm,
            mul_one_div_cancel hr0.ne', Real.rpow_one]
  have hlim : Tendsto (fun r : ℝ => ((Fintype.card α : ℝ) + 1) ^ (1 / r) * m) atTop (𝓝 m) := by
    have h1 : Tendsto (fun r : ℝ => 1 / r) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero (𝕜 := ℝ)
    have h2 := (Real.continuousAt_const_rpow
      (a := (Fintype.card α : ℝ) + 1) (b := 0) (by positivity)).tendsto.comp h1
    rw [Real.rpow_zero] at h2
    simpa using h2.mul_const m
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    ((eventually_ge_atTop 1).mono hlow) ((eventually_ge_atTop 1).mono hupp)

/-- A statement about the norms of finite order that is closed under limits holds for `∞`. -/
lemma matNorm_le_of_real {A : Matrix α α ℂ} {B : Matrix β β ℂ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (h : ∀ r : ℝ, 1 ≤ r → schattenNorm r A ≤ schattenNorm r B) {r : ℝ≥0∞}
    (hr : 1 ≤ r) : matNorm r A ≤ matNorm r B := by
  by_cases htop : r = ⊤
  · rw [htop, matNorm_top, matNorm_top]
    exact le_of_tendsto_of_tendsto (tendsto_schattenNorm_atTop hA) (tendsto_schattenNorm_atTop hB)
      ((eventually_ge_atTop 1).mono h)
  · simp only [matNorm, if_neg htop]
    exact h _ (by simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top htop).mpr hr)

lemma matNorm_nonneg {A : Matrix α α ℂ} (hA : A.PosSemidef) {r : ℝ≥0∞} (hr : 1 ≤ r) :
    0 ≤ matNorm r A := by
  by_cases htop : r = ⊤
  · rw [htop, matNorm_top]; exact schattenInftyNorm_nonneg' hA
  · simp only [matNorm, if_neg htop]
    exact schattenNorm_nonneg' hA
      (by simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top htop).mpr hr)

/-! ### Diagonal entries of a positive matrix -/

/-- For a convex function the sum over the diagonal is at most the sum over the eigenvalues. -/
lemma sum_convex_diag_le {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f) {A : Matrix α α ℂ}
    (hA : A.PosSemidef) : ∑ i, f (A i i).re ≤ ∑ k, f (hermEigenvalues A k) := by
  let U : Matrix α α ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix α α ℂ)
  have hU : Uᴴ * U = 1 := eigUnitary_star_mul_self hA.isHermitian
  have hU' : U * Uᴴ = 1 := eigUnitary_mul_star_self hA.isHermitian
  have hentry : ∀ i, (A i i).re = ∑ k, ‖U i k‖ ^ 2 * hermEigenvalues A k := by
    intro i
    conv_lhs => rw [spectral_eq hA.isHermitian]
    rw [Matrix.mul_apply, Complex.re_sum, hermEigenvalues_eq_eigenvalues hA.isHermitian]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, mul_right_comm, Complex.star_def,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hrow : ∀ i, ∑ k, ‖U i k‖ ^ 2 = 1 := by
    intro i
    have h1 := congrArg Complex.re (congrFun (congrFun hU' i) i)
    rw [Matrix.mul_apply, Complex.re_sum] at h1
    simpa only [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re, Matrix.one_apply_eq, Complex.one_re] using h1
  have hcol : ∀ k, ∑ i, ‖U i k‖ ^ 2 = 1 := by
    intro k
    have h1 := congrArg Complex.re (congrFun (congrFun hU k) k)
    rw [Matrix.mul_apply, Complex.re_sum] at h1
    simpa only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.ofReal_re, Matrix.one_apply_eq, Complex.one_re] using h1
  calc ∑ i, f (A i i).re ≤ ∑ i, ∑ k, ‖U i k‖ ^ 2 * f (hermEigenvalues A k) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [hentry i]
        exact hf.map_sum_le (fun k _ => by positivity) (hrow i)
          fun k _ => hermEigenvalues_nonneg hA k
    _ = ∑ k, f (hermEigenvalues A k) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_mul, hcol k, one_mul]

/-- **Monotonicity.** -/
theorem matNorm_le_add {A B : Matrix α α ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) {r : ℝ≥0∞}
    (hr : 1 ≤ r) : matNorm r A ≤ matNorm r (A + B) := by
  refine matNorm_le_of_real hA (hA.add hB) (fun r hr => ?_) hr
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hr
  rw [schattenNorm_eq_of_posSemidef hA hr, schattenNorm_eq_of_posSemidef (hA.add hB) hr]
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun i _ =>
    Real.rpow_nonneg (hermEigenvalues_nonneg hA i) r) ?_ (by positivity)
  -- in the eigenbasis of `A`
  let U : Matrix α α ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix α α ℂ)
  have hU : Uᴴ * U = 1 := eigUnitary_star_mul_self hA.isHermitian
  have hU' : Uᴴᴴ * Uᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]; exact eigUnitary_mul_star_self hA.isHermitian
  have hdiag : Uᴴ * A * U = Matrix.diagonal fun i => (hA.isHermitian.eigenvalues i : ℂ) := by
    conv_lhs => rw [spectral_eq hA.isHermitian]
    change Uᴴ * (U * _ * Uᴴ) * U = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul, Matrix.mul_assoc, hU,
      Matrix.mul_one]
  have hC : (Uᴴ * (A + B) * U).PosSemidef := (hA.add hB).conjTranspose_mul_mul_same U
  have hBU : (Uᴴ * B * U).PosSemidef := hB.conjTranspose_mul_mul_same U
  have h1 := sum_convex_diag_le (convexOn_rpow hr) hC
  have h2 := sum_hermEigenvalues_conj_unitary (A := A + B) (U := Uᴴ) (hA.add hB).isHermitian hU'
    (fun x => x ^ r) (Real.zero_rpow hr0.ne')
  rw [Matrix.conjTranspose_conjTranspose] at h2
  rw [← h2]
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) h1
  refine Real.rpow_le_rpow (hermEigenvalues_nonneg hA i) ?_ hr0.le
  rw [Matrix.mul_add, Matrix.add_mul, hdiag, Matrix.add_apply, Complex.add_re,
    Matrix.diagonal_apply_eq, Complex.ofReal_re, hermEigenvalues_eq_eigenvalues hA.isHermitian]
  exact le_add_of_nonneg_right (Complex.le_def.mp hBU.diag_nonneg).1

/-! ### Continuity -/

lemma schattenInftyNorm_reindex' {A : Matrix α α ℂ} (hA : A.PosSemidef) (e : α ≃ β) :
    schattenInftyNorm (Matrix.reindex e e A) = schattenInftyNorm A := by
  refine tendsto_nhds_unique (tendsto_schattenNorm_atTop (reindex_posSemidef e hA)) ?_
  refine (tendsto_schattenNorm_atTop hA).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with r hr
  have hr0 : r ≠ 0 := (lt_of_lt_of_le one_pos hr).ne'
  rw [schattenNorm_eq_of_posSemidef hA hr,
    schattenNorm_eq_of_posSemidef (reindex_posSemidef e hA) hr,
    sum_hermEigenvalues_reindex e hA.isHermitian (fun x => x ^ r) (Real.zero_rpow hr0)]

lemma schattenInftyNorm_le_add_frobNorm {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    schattenInftyNorm A ≤ schattenInftyNorm B + frobNorm (A - B) := by
  refine (schattenInftyNorm_le_iff hA
    (add_nonneg (schattenInftyNorm_nonneg' hB) (frobNorm_nonneg _))).mpr fun i => ?_
  obtain ⟨σA, hσA⟩ := exists_antitone_perm hA.isHermitian.eigenvalues
  obtain ⟨σB, hσB⟩ := exists_antitone_perm hB.isHermitian.eigenvalues
  have h1 := weyl_sorted_eig_le A B hA.isHermitian hB.isHermitian σA σB hσA hσB (σA.symm i)
  rw [Equiv.apply_symm_apply] at h1
  rw [hermEigenvalues_eq_eigenvalues hA.isHermitian]
  have h2 := le_schattenInftyNorm hB (σB (σA.symm i))
  rw [hermEigenvalues_eq_eigenvalues hB.isHermitian] at h2
  linarith

/-- The Hermitian matrices, as a space. -/
abbrev σHerm (α : Type*) : Type _ := {M : Matrix α α ℂ // M.IsHermitian}

/-- **Continuity.** -/
theorem tendsto_matNorm {κ : Type*} {l : Filter κ} {A : κ → Matrix α α ℂ} {B : Matrix α α ℂ}
    (hA : ∀ k, (A k).PosSemidef) (hB : B.PosSemidef)
    (h : ∀ i j, Tendsto (fun k => A k i j) l (𝓝 (B i j))) {r : ℝ≥0∞} (hr : 1 ≤ r) :
    Tendsto (fun k => matNorm r (A k)) l (𝓝 (matNorm r B)) := by
  by_cases htop : r = ⊤
  · simp only [htop, matNorm_top]
    let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
    have hA' : ∀ k, (Matrix.reindex e e (A k)).PosSemidef := fun k => reindex_posSemidef e (hA k)
    have hB' : (Matrix.reindex e e B).PosSemidef := reindex_posSemidef e hB
    have hfrob : Tendsto (fun k => frobNorm (Matrix.reindex e e (A k) - Matrix.reindex e e B)) l
        (𝓝 0) := by
      unfold frobNorm
      have h1 : Tendsto (fun k => ∑ i, ∑ j,
          ‖(Matrix.reindex e e (A k) - Matrix.reindex e e B) i j‖ ^ 2) l (𝓝 0) := by
        have h2 : (0 : ℝ) = ∑ _i : Fin (Fintype.card α), ∑ _j : Fin (Fintype.card α), 0 := by simp
        rw [h2]
        refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
        have h3 := ((h (e.symm i) (e.symm j)).sub_const (B (e.symm i) (e.symm j))).norm.pow 2
        simpa using h3
      have h4 := (Real.continuous_sqrt.tendsto 0).comp h1
      rwa [Real.sqrt_zero] at h4
    have h1 : Tendsto (fun k => schattenInftyNorm (Matrix.reindex e e (A k))) l
        (𝓝 (schattenInftyNorm (Matrix.reindex e e B))) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) hfrob
      have h2 := schattenInftyNorm_le_add_frobNorm (hA' k) hB'
      have h3 := schattenInftyNorm_le_add_frobNorm hB' (hA' k)
      have hsym : frobNorm (Matrix.reindex e e B - Matrix.reindex e e (A k)) =
          frobNorm (Matrix.reindex e e (A k) - Matrix.reindex e e B) := by
        unfold frobNorm
        congr 1
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.sub_apply, Matrix.sub_apply, norm_sub_rev]
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith
    rw [schattenInftyNorm_reindex' hB] at h1
    exact h1.congr fun k => schattenInftyNorm_reindex' (hA k) e
  · have hr1 : 1 ≤ r.toReal := by
      simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top htop).mpr hr
    have hr0 : 0 < r.toReal := lt_of_lt_of_le one_pos hr1
    simp only [matNorm, if_neg htop]
    have hpow : ∀ {C : Matrix α α ℂ} (hC : C.PosSemidef), schattenNorm r.toReal C =
        (∑ i, (max (hermEigenvalues C i) 0) ^ r.toReal) ^ (1 / r.toReal) := by
      intro C hC
      rw [schattenNorm_eq_of_posSemidef hC hr1]
      simp only [max_eq_left (hermEigenvalues_nonneg hC _)]
    have hc := continuous_sum_hermEigenvalues (X := σHerm α) (f := fun x => (max x 0) ^ r.toReal)
      ((by fun_prop : Continuous fun x : ℝ => max x 0).rpow_const fun _ => Or.inr hr0.le)
      (by simp [Real.zero_rpow hr0.ne']) (A := fun x => x.1) (fun x => x.2)
      fun i j => (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
    have ht : Tendsto (fun k => (⟨A k, (hA k).isHermitian⟩ : σHerm α)) l
        (𝓝 ⟨B, hB.isHermitian⟩) :=
      tendsto_subtype_rng.mpr (tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => h i j)
    have h1 := ((hc.tendsto _).comp ht).rpow_const (p := 1 / r.toReal)
      (Or.inr (by positivity))
    rw [hpow hB]
    refine h1.congr fun k => ?_
    rw [hpow (hA k)]
    rfl

/-! ### Scaling, products, diagonal matrices -/

lemma matNorm_eq_of_real {A : Matrix α α ℂ} {B : Matrix β β ℂ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (c : ℝ)
    (h : ∀ r : ℝ, 1 ≤ r → schattenNorm r A = c * schattenNorm r B) {r : ℝ≥0∞} (hr : 1 ≤ r) :
    matNorm r A = c * matNorm r B := by
  by_cases htop : r = ⊤
  · rw [htop, matNorm_top, matNorm_top]
    exact tendsto_nhds_unique (tendsto_schattenNorm_atTop hA)
      (((tendsto_schattenNorm_atTop hB).const_mul c).congr'
        ((eventually_ge_atTop 1).mono fun r hr => (h r hr).symm))
  · simp only [matNorm, if_neg htop]
    exact h _ (by simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top htop).mpr hr)

lemma matNorm_smul {A : Matrix α α ℂ} (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) {r : ℝ≥0∞}
    (hr : 1 ≤ r) : matNorm r ((c : ℂ) • A) = c * matNorm r A := by
  have hcA := posSemidef_smul_real hA hc
  refine matNorm_eq_of_real hcA hA c (fun r hr => ?_) hr
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hr
  have hU := eigUnitary_star_mul_self hA.isHermitian
  have hspec : (c : ℂ) • A = (hA.isHermitian.eigenvectorUnitary : Matrix α α ℂ) *
      Matrix.diagonal (fun i => ((c * hA.isHermitian.eigenvalues i : ℝ) : ℂ)) *
      (hA.isHermitian.eigenvectorUnitary : Matrix α α ℂ)ᴴ := by
    conv_lhs => rw [spectral_eq hA.isHermitian]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [schattenNorm_eq_of_posSemidef hcA hr, schattenNorm_eq_of_posSemidef hA hr,
    sum_hermEigenvalues_spectral hcA.isHermitian hU _ hspec (fun x => x ^ r),
    hermEigenvalues_eq_eigenvalues hA.isHermitian]
  simp only [Real.mul_rpow hc (hA.eigenvalues_nonneg _), ← Finset.mul_sum]
  rw [Real.mul_rpow (Real.rpow_nonneg hc r)
    (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hA.eigenvalues_nonneg i) r),
    ← Real.rpow_mul hc, mul_one_div_cancel hr0.ne', Real.rpow_one]

lemma matNorm_kronecker {A : Matrix α α ℂ} {B : Matrix β β ℂ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) {r : ℝ≥0∞} (hr : 1 ≤ r) :
    matNorm r (Matrix.kronecker A B) = matNorm r A * matNorm r B := by
  by_cases htop : r = ⊤
  · rw [htop, matNorm_top, matNorm_top, matNorm_top, schattenInftyNorm_kronecker_psd hA hB]
  · simp only [matNorm, if_neg htop]
    exact schattenNorm_kronecker_psd hA hB
      (by simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top htop).mpr hr)

lemma posSemidef_diagonal {d : α → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (Matrix.diagonal fun i => (d i : ℂ)).PosSemidef :=
  Matrix.PosSemidef.diagonal fun i => Complex.le_def.mpr ⟨by simpa using hd i, by simp⟩

lemma schattenNorm_diagonal {d : α → ℝ} (hd : ∀ i, 0 ≤ d i) {r : ℝ} (hr : 1 ≤ r) :
    schattenNorm r (Matrix.diagonal fun i => (d i : ℂ)) = (∑ i, d i ^ r) ^ (1 / r) := by
  rw [schattenNorm_eq_of_posSemidef (posSemidef_diagonal hd) hr,
    sum_hermEigenvalues_diagonal d fun x => x ^ r]

lemma schattenInftyNorm_diagonal_le {d : α → ℝ} (hd : ∀ i, 0 ≤ d i) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, d i ≤ c) : schattenInftyNorm (Matrix.diagonal fun i => (d i : ℂ)) ≤ c := by
  have h1 := sum_hermEigenvalues_diagonal d fun x => max (x - c) 0
  have h2 : ∑ i, max (d i - c) 0 = 0 :=
    Finset.sum_eq_zero fun i _ => max_eq_right (sub_nonpos.mpr (h i))
  rw [h2] at h1
  refine (schattenInftyNorm_le_iff (posSemidef_diagonal hd) hc).mpr fun i => ?_
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => le_max_right _ _).mp h1 i
    (Finset.mem_univ i)
  exact sub_nonpos.mp (max_eq_right_iff.mp h3)

lemma le_schattenInftyNorm_diagonal {d : α → ℝ} (hd : ∀ i, 0 ≤ d i) (i : α) :
    d i ≤ schattenInftyNorm (Matrix.diagonal fun i => (d i : ℂ)) := by
  set c := schattenInftyNorm (Matrix.diagonal fun i => (d i : ℂ))
  have h1 := sum_hermEigenvalues_diagonal d fun x => max (x - c) 0
  have h2 : ∑ i, max (hermEigenvalues (Matrix.diagonal fun i => (d i : ℂ)) i - c) 0 = 0 :=
    Finset.sum_eq_zero fun i _ => max_eq_right (sub_nonpos.mpr
      (le_schattenInftyNorm (posSemidef_diagonal hd) i))
  rw [h2] at h1
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => le_max_right _ _).mp h1.symm i
    (Finset.mem_univ i)
  exact sub_nonpos.mp (max_eq_right_iff.mp h3)

/-! ### Vectors -/

/-- The norm of order `r` of the reduced operator of `|v⟩⟨v|`. -/
noncomputable def pureNorm (r : ℝ≥0∞) (v : α × β → ℂ) : ℝ := matNorm r (ptraceR (pureProj v))

lemma pureNorm_nonneg {r : ℝ≥0∞} (hr : 1 ≤ r) (v : α × β → ℂ) : 0 ≤ pureNorm r v :=
  matNorm_nonneg (ptraceR_pureProj_posSemidef' v) hr

lemma pureNorm_sqrt_smul {r : ℝ≥0∞} (hr : 1 ≤ r) (a : ℝ) (v : α × β → ℂ) (ha : 0 ≤ a) :
    pureNorm r ((Real.sqrt a : ℂ) • v) = a * pureNorm r v := by
  have h : ptraceR (pureProj ((Real.sqrt a : ℂ) • v)) = (a : ℂ) • ptraceR (pureProj v) := by
    rw [pureProj_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg a), Real.sq_sqrt ha]
    ext i j
    simp [ptraceR, Finset.mul_sum]
  rw [pureNorm, h, matNorm_smul (ptraceR_pureProj_posSemidef' v) ha hr, pureNorm]

lemma sum_hermEigenvalues_ptrace_swap (v : α × β → ℂ) (f : ℝ → ℝ) (hf0 : f 0 = 0) :
    ∑ i, f (hermEigenvalues (ptraceR (pureProj v)) i) =
      ∑ j, f (hermEigenvalues (ptraceL (pureProj v)) j) := by
  let M : Matrix α β ℂ := fun a b => v (a, b)
  have hR : ptraceR (pureProj v) = M * Mᴴ := by ext a1 a2; rfl
  have hL : ptraceL (pureProj v) = (Mᴴ * M).transpose := by
    ext b1 b2
    change ∑ a : α, v (a, b1) * star (v (a, b2)) = ∑ a : α, star (M a b2) * M a b1
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hL_psd : (ptraceL (pureProj v)).PosSemidef := ptraceL_posSemidef (pureProj_posSemidef v)
  rw [hR]
  refine sum_hermEigenvalues_eq_of_charpoly_mul_X
    (Matrix.posSemidef_self_mul_conjTranspose M).isHermitian hL_psd.isHermitian ?_ f hf0
  rw [hL, Matrix.charpoly_transpose]
  exact Matrix.charpoly_mul_comm' M Mᴴ

lemma pureNorm_swap {r : ℝ≥0∞} (hr : 1 ≤ r) (v : α × β → ℂ) :
    pureNorm r (fun p : β × α => v (p.2, p.1)) = pureNorm r v := by
  have h : ptraceR (pureProj fun p : β × α => v (p.2, p.1)) = ptraceL (pureProj v) := rfl
  have hL : (ptraceL (pureProj v)).PosSemidef := ptraceL_posSemidef (pureProj_posSemidef v)
  have hR := ptraceR_pureProj_posSemidef' v
  have h1 := matNorm_eq_of_real hL hR 1 (fun r hr => by
    have hr0 : r ≠ 0 := (lt_of_lt_of_le one_pos hr).ne'
    rw [one_mul, schattenNorm_eq_of_posSemidef hL hr, schattenNorm_eq_of_posSemidef hR hr,
      sum_hermEigenvalues_ptrace_swap v (fun x => x ^ r) (Real.zero_rpow hr0)]) hr
  rw [one_mul] at h1
  rw [pureNorm, h, h1, pureNorm]

lemma pureNorm_comp_snd_le {r : ℝ≥0∞} (hr : 1 ≤ r) (v : α × β → ℂ) {f : β' → β}
    (hf : Function.Injective f) : pureNorm r (fun p : α × β' => v (p.1, f p.2)) ≤ pureNorm r v := by
  classical
  let w : α × β → ℂ := fun p => if p.2 ∈ Set.range f then 0 else v p
  have h : ptraceR (pureProj v) =
      ptraceR (pureProj fun p : α × β' => v (p.1, f p.2)) + ptraceR (pureProj w) := by
    ext i j
    simp only [ptraceR, pureProj, Matrix.add_apply, w]
    have h1 : ∑ k', v (i, f k') * star (v (j, f k')) =
        ∑ k ∈ Finset.univ.image f, v (i, k) * star (v (j, k)) := by
      rw [Finset.sum_image fun a _ b _ hab => hf hab]
    rw [h1, ← Finset.sum_add_sum_compl (Finset.univ.image f)
      (fun k => v (i, k) * star (v (j, k)))]
    congr 1
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)ᶜ)]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k ∉ Set.range f := by simpa using hk
      simp [hk']
    · intro k _ hk
      have hk' : k ∈ Set.range f := by simpa using hk
      simp [hk']
  rw [pureNorm, pureNorm, h]
  exact matNorm_le_add (ptraceR_pureProj_posSemidef' _) (ptraceR_pureProj_posSemidef' _) hr

lemma pureNorm_comp_fst_le {r : ℝ≥0∞} (hr : 1 ≤ r) (v : α × β → ℂ) {f : α' → α}
    (hf : Function.Injective f) : pureNorm r (fun p : α' × β => v (f p.1, p.2)) ≤ pureNorm r v := by
  have h := pureNorm_comp_snd_le hr (fun p : β × α => v (p.2, p.1)) hf
  rw [pureNorm_swap hr v] at h
  rwa [pureNorm_swap hr (fun p : α' × β => v (f p.1, p.2))] at h

lemma pureNorm_comp_le {r : ℝ≥0∞} (hr : 1 ≤ r) (v : α × β → ℂ) {f : α' → α} {g : β' → β}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    pureNorm r (fun p : α' × β' => v (f p.1, g p.2)) ≤ pureNorm r v :=
  (pureNorm_comp_fst_le hr (fun p : α × β' => v (p.1, g p.2)) hf).trans
    (pureNorm_comp_snd_le hr v hg)

lemma continuous_pureNorm {r : ℝ≥0∞} (hr : 1 ≤ r) :
    Continuous (pureNorm r : (α × β → ℂ) → ℝ) := by
  rw [continuous_iff_continuousAt]
  intro v
  refine tendsto_matNorm (fun w => ptraceR_pureProj_posSemidef' w) (ptraceR_pureProj_posSemidef' v)
    (fun i j => ?_) hr
  have hc : Continuous fun w : α × β → ℂ => ptraceR (pureProj w) i j := by
    unfold ptraceR pureProj
    fun_prop
  exact hc.tendsto v

lemma pureNorm_tensor {r : ℝ≥0∞} (hr : 1 ≤ r) (v : α × β → ℂ) (w : α' × β' → ℂ) :
    pureNorm r (fun p : (α × α') × (β × β') => v (p.1.1, p.2.1) * w (p.1.2, p.2.2)) =
      pureNorm r v * pureNorm r w := by
  have h : ptraceR (pureProj fun p : (α × α') × (β × β') => v (p.1.1, p.2.1) * w (p.1.2, p.2.2)) =
      Matrix.kronecker (ptraceR (pureProj v)) (ptraceR (pureProj w)) := by
    ext ⟨i, i'⟩ ⟨j, j'⟩
    simp only [ptraceR, pureProj, Matrix.kronecker, Matrix.kroneckerMap_apply, Finset.sum_mul_sum,
      Fintype.sum_prod_type, star_mul']
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => by ring
  rw [pureNorm, h, matNorm_kronecker (ptraceR_pureProj_posSemidef' v)
    (ptraceR_pureProj_posSemidef' w) hr, pureNorm, pureNorm]

end QubitAdditivity
