/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import QubitAdditivity.Separable.FiniteNorm
public import QubitAdditivity.Separable.Marginals

/-!
# The trace norm of a Hermitian matrix as a cost of positive parts

`‖M‖₁ ≤ ε` for a Hermitian matrix `M` on `ℓ²(ι)` if and only if `M = P - N` with positive matrices
`P` and `N` whose traces add up to at most `ε`.
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder ENNReal Topology
open Filter

section Finite

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

lemma schattenNorm_one_hermitian {M : Matrix σ σ ℂ} (hM : M.IsHermitian) :
    schattenNorm 1 M = ∑ i, |hM.eigenvalues i| := by
  let U : Matrix σ σ ℂ := (hM.eigenvectorUnitary : Matrix σ σ ℂ)
  have hU : Uᴴ * U = 1 := eigUnitary_star_mul_self hM
  have hspec : M = U * Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) * Uᴴ := spectral_eq hM
  have hsq : Mᴴ * M = U * Matrix.diagonal (fun i => ((hM.eigenvalues i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
    rw [hM.eq]
    conv_lhs => rw [hspec]
    have h1 : U * Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) * Uᴴ *
        (U * Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) * Uᴴ) =
        U * (Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) * (Uᴴ * U) *
          Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ))) * Uᴴ := by
      simp only [Matrix.mul_assoc]
    rw [h1, hU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
    congr 3
    funext i
    push_cast
    ring
  have h2 := sum_hermEigenvalues_spectral (Matrix.isHermitian_conjTranspose_mul_self M) hU _ hsq
    fun x => (max 0 x) ^ ((1 : ℝ) / 2)
  rw [schattenNorm, h2, div_one, Real.rpow_one]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [max_eq_right (sq_nonneg _), ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]

lemma trace_spectral {U : Matrix σ σ ℂ} (hU : Uᴴ * U = 1) (d : σ → ℝ) :
    (U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ).trace.re = ∑ i, d i := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, Matrix.trace_diagonal,
    Complex.re_sum]
  simp

/-- The positive and the negative part of a Hermitian matrix. -/
lemma exists_jordan_finite {M : Matrix σ σ ℂ} (hM : M.IsHermitian) :
    ∃ P N : Matrix σ σ ℂ, P.PosSemidef ∧ N.PosSemidef ∧ M = P - N ∧
      P.trace.re + N.trace.re = schattenNorm 1 M := by
  let U : Matrix σ σ ℂ := (hM.eigenvectorUnitary : Matrix σ σ ℂ)
  have hU : Uᴴ * U = 1 := eigUnitary_star_mul_self hM
  have hspec : M = U * Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) * Uᴴ := spectral_eq hM
  have hpos : ∀ d : σ → ℝ, (∀ i, 0 ≤ d i) →
      (U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ).PosSemidef := fun d hd =>
    (posSemidef_diagonal hd).mul_mul_conjTranspose_same U
  refine ⟨U * Matrix.diagonal (fun i => ((max (hM.eigenvalues i) 0 : ℝ) : ℂ)) * Uᴴ,
    U * Matrix.diagonal (fun i => ((max (-hM.eigenvalues i) 0 : ℝ) : ℂ)) * Uᴴ,
    hpos _ fun i => le_max_right _ _, hpos _ fun i => le_max_right _ _, ?_, ?_⟩
  · conv_lhs => rw [hspec]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
    congr 3
    funext i
    rw [← Complex.ofReal_sub, max_zero_sub_max_neg_zero_eq_self]
  · rw [trace_spectral hU, trace_spectral hU, schattenNorm_one_hermitian hM, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases le_total 0 (hM.eigenvalues i) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h, add_zero]
    · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h, zero_add]

lemma schattenNorm_one_sub_le {P N : Matrix σ σ ℂ} (hP : P.PosSemidef) (hN : N.PosSemidef) :
    schattenNorm 1 (P - N) ≤ P.trace.re + N.trace.re := by
  have hM : (P - N).IsHermitian := hP.isHermitian.sub hN.isHermitian
  let U : Matrix σ σ ℂ := (hM.eigenvectorUnitary : Matrix σ σ ℂ)
  have hU : Uᴴ * U = 1 := eigUnitary_star_mul_self hM
  have hU' : U * Uᴴ = 1 := eigUnitary_mul_star_self hM
  have hdiag : ∀ i, hM.eigenvalues i = ((Uᴴ * P * U) i i).re - ((Uᴴ * N * U) i i).re := by
    intro i
    have h1 : Uᴴ * (P - N) * U = Matrix.diagonal fun i => (hM.eigenvalues i : ℂ) := by
      conv_lhs => rw [spectral_eq hM]
      change Uᴴ * (U * Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) * Uᴴ) * U = _
      have h2 : Uᴴ * (U * Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) * Uᴴ) * U =
          (Uᴴ * U) * Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) * (Uᴴ * U) := by
        simp only [Matrix.mul_assoc]
      rw [h2, hU, Matrix.one_mul, Matrix.mul_one]
    have h3 := congrArg Complex.re (congrFun (congrFun h1 i) i)
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, Complex.sub_re, Matrix.diagonal_apply_eq,
      Complex.ofReal_re] at h3
    exact h3.symm
  have hnn : ∀ {A : Matrix σ σ ℂ}, A.PosSemidef → ∀ i, 0 ≤ ((Uᴴ * A * U) i i).re := fun hA i =>
    (Complex.le_def.mp ((hA.conjTranspose_mul_mul_same U).diag_nonneg (i := i))).1
  have htr : ∀ A : Matrix σ σ ℂ, ∑ i, ((Uᴴ * A * U) i i).re = A.trace.re := by
    intro A
    have h1 : (Uᴴ * A * U).trace = A.trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU', Matrix.one_mul]
    rw [← h1, Matrix.trace, Complex.re_sum]
    rfl
  rw [schattenNorm_one_hermitian hM, ← htr P, ← htr N, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [hdiag i, abs_le]
  constructor <;> linarith [hnn hP i, hnn hN i]

end Finite

/-! ### Entries of positive matrices -/

lemma norm_entry_sq_le {ι : Type*} {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (i j : ι) :
    ‖A i j‖ ^ 2 ≤ (A i i).re * (A j j).re := by
  have h1 : (A.submatrix ![i, j] ![i, j]).PosSemidef := hA.submatrix _
  have h2 := (Complex.le_def.mp h1.det_nonneg).1
  rw [Matrix.det_fin_two] at h2
  simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.zero_re] at h2
  have h3 : A j i = star (A i j) := (hA.isHermitian.apply j i).symm
  have h4 : ∀ k, (A k k).im = 0 := fun k =>
    (Complex.le_def.mp (hA.diag_nonneg (i := k))).2.symm
  rw [h3, mul_star_re, Complex.sub_re, Complex.mul_re, h4 i, zero_mul, sub_zero,
    Complex.ofReal_re] at h2
  linarith

/-! ### Infinite matrices -/

section Infinite

variable {ι : Type*}

/-- `M = P - N` with positive matrices whose traces add up to at most `ε`. -/
def IsJordanBounded (M : Matrix ι ι ℂ) (ε : ℝ) : Prop :=
  ∃ P N : Matrix ι ι ℂ, P.PosSemidef ∧ N.PosSemidef ∧ M = P - N ∧
    ∀ s : Finset ι, ∑ i ∈ s, ((P i i).re + (N i i).re) ≤ ε

lemma traceNorm_le_of_jordan {M : Matrix ι ι ℂ} {ε : ℝ} (h : IsJordanBounded M ε) :
    traceNorm M ≤ ENNReal.ofReal ε := by
  classical
  obtain ⟨P, N, hP, hN, rfl, hsum⟩ := h
  refine iSup_le fun s => ENNReal.ofReal_le_ofReal ?_
  have h1 := schattenNorm_one_sub_le (hP.submatrix (fun i : s => (i : ι)))
    (hN.submatrix (fun i : s => (i : ι)))
  have h2 : (P.submatrix (fun i : s => (i : ι)) fun i : s => (i : ι)).trace.re +
      (N.submatrix (fun i : s => (i : ι)) fun i : s => (i : ι)).trace.re ≤ ε := by
    refine le_trans (le_of_eq ?_) (hsum s)
    rw [Matrix.trace, Matrix.trace, Complex.re_sum, Complex.re_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_coe_sort s]
    rfl
  refine le_trans (le_of_eq ?_) (h1.trans h2)
  rw [Matrix.submatrix_sub]
  congr!

variable [Countable ι]

theorem jordan_of_traceNorm_le {M : Matrix ι ι ℂ} (hM : M.IsHermitian) {ε : ℝ} (hε : 0 ≤ ε)
    (h : traceNorm M ≤ ENNReal.ofReal ε) : IsJordanBounded M ε := by
  classical
  obtain ⟨s, hs⟩ := exists_seq_tendsto (atTop : Filter (Finset ι))
  have hblock : ∀ n, ∃ P N : Matrix (s n) (s n) ℂ, P.PosSemidef ∧ N.PosSemidef ∧
      M.submatrix (fun i : s n => (i : ι)) (fun i : s n => (i : ι)) = P - N ∧
      P.trace.re + N.trace.re ≤ ε := by
    intro n
    obtain ⟨P, N, hP, hN, hPN, htr⟩ := exists_jordan_finite (hM.submatrix fun i : s n => (i : ι))
    refine ⟨P, N, hP, hN, hPN, htr.le.trans ?_⟩
    have h1 := (le_iSup (fun s : Finset ι => ENNReal.ofReal (schattenNorm 1
      (M.submatrix (fun i : s => (i : ι)) fun i : s => (i : ι)))) (s n)).trans h
    rw [ENNReal.ofReal_le_ofReal_iff hε] at h1
    refine le_trans (le_of_eq ?_) h1
    congr!
  choose P N hP hN hPN htr using hblock
  have hdiag : ∀ {n} {A : Matrix (s n) (s n) ℂ}, A.PosSemidef → ∀ i, 0 ≤ (A i i).re := fun hA i =>
    (Complex.le_def.mp (hA.diag_nonneg (i := i))).1
  have hbound : ∀ {n} {A : Matrix (s n) (s n) ℂ}, A.PosSemidef → A.trace.re ≤ ε →
      ∀ i j, ‖A i j‖ ≤ ε := by
    intro n A hA hle i j
    have h1 : ∀ i, (A i i).re ≤ ε := fun i => by
      refine le_trans ?_ hle
      rw [Matrix.trace, Complex.re_sum]
      exact Finset.single_le_sum (f := fun i => (A i i).re) (fun k _ => hdiag hA k)
        (Finset.mem_univ i)
    have h2 := norm_entry_sq_le hA i j
    nlinarith [norm_nonneg (A i j), h1 i, h1 j, hdiag hA i, hdiag hA j,
      mul_le_mul (h1 i) (h1 j) (hdiag hA j) hε]
  let ext : ∀ n, Matrix (s n) (s n) ℂ → ι × ι → ℂ := fun n A p =>
    if hp : p.1 ∈ s n ∧ p.2 ∈ s n then A ⟨p.1, hp.1⟩ ⟨p.2, hp.2⟩ else 0
  let K : Set ((ι × ι → ℂ) × (ι × ι → ℂ)) :=
    (Set.univ.pi fun _ => Metric.closedBall 0 ε) ×ˢ (Set.univ.pi fun _ => Metric.closedBall 0 ε)
  have hK : IsCompact K := (isCompact_univ_pi fun _ => isCompact_closedBall _ _).prod
    (isCompact_univ_pi fun _ => isCompact_closedBall _ _)
  have hext : ∀ n (A : Matrix (s n) (s n) ℂ), A.PosSemidef → A.trace.re ≤ ε →
      ext n A ∈ Set.univ.pi fun _ : ι × ι => Metric.closedBall (0 : ℂ) ε := by
    intro n A hA hle p _
    rw [mem_closedBall_zero_iff]
    simp only [ext]
    split_ifs with hp
    · exact hbound hA hle _ _
    · simpa using hε
  have htrnn : ∀ {n} {A : Matrix (s n) (s n) ℂ}, A.PosSemidef → 0 ≤ A.trace.re := fun hA =>
    trace_re_nonneg hA
  obtain ⟨⟨P', N'⟩, -, φ, hφ, hlim⟩ := hK.tendsto_subseq (x := fun n => (ext n (P n), ext n (N n)))
    fun n => ⟨hext n _ (hP n) (by linarith [htr n, htrnn (hN n)]),
      hext n _ (hN n) (by linarith [htr n, htrnn (hP n)])⟩
  have hlimP : ∀ i j, Tendsto (fun n => ext (φ n) (P (φ n)) (i, j)) atTop (𝓝 (P' (i, j))) :=
    fun i j => tendsto_pi_nhds.mp ((continuous_fst.tendsto _).comp hlim) (i, j)
  have hlimN : ∀ i j, Tendsto (fun n => ext (φ n) (N (φ n)) (i, j)) atTop (𝓝 (N' (i, j))) :=
    fun i j => tendsto_pi_nhds.mp ((continuous_snd.tendsto _).comp hlim) (i, j)
  have hsub : ∀ S : Finset ι, ∀ᶠ n in atTop, S ⊆ s (φ n) := fun S =>
    (hs.comp hφ.tendsto_atTop).eventually (eventually_ge_atTop S)
  have hval : ∀ {n} (A : Matrix (s n) (s n) ℂ) {i j} (hi : i ∈ s n) (hj : j ∈ s n),
      ext n A (i, j) = A ⟨i, hi⟩ ⟨j, hj⟩ := fun A i j hi hj => dif_pos ⟨hi, hj⟩
  have hpsd : ∀ (A : ∀ n, Matrix (s n) (s n) ℂ), (∀ n, (A n).PosSemidef) → ∀ S : Finset ι,
      ∀ᶠ n in atTop, ((Matrix.of fun i j => ext (φ n) (A (φ n)) (i, j)).submatrix
        (Subtype.val : S → ι) Subtype.val).PosSemidef := by
    intro A hA S
    filter_upwards [hsub S] with n hn
    refine (congrArg Matrix.PosSemidef ?_).mp ((hA (φ n)).submatrix (Set.inclusion hn))
    ext i j
    exact (hval (A (φ n)) (hn i.2) (hn j.2)).symm
  refine ⟨Matrix.of fun i j => P' (i, j), Matrix.of fun i j => N' (i, j),
    posSemidef_of_tendsto (A := fun n => Matrix.of fun i j => ext (φ n) (P (φ n)) (i, j)) hlimP
      (hpsd P hP),
    posSemidef_of_tendsto (A := fun n => Matrix.of fun i j => ext (φ n) (N (φ n)) (i, j)) hlimN
      (hpsd N hN), ?_, fun S => ?_⟩
  · ext i j
    refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds ((hlimP i j).sub (hlimN i j)) ?_
    filter_upwards [hsub {i, j}] with n hn
    have hi : i ∈ s (φ n) := hn (by simp)
    have hj : j ∈ s (φ n) := hn (by simp)
    rw [hval _ hi hj, hval _ hi hj]
    exact congrFun (congrFun (hPN (φ n)) ⟨i, hi⟩) ⟨j, hj⟩
  · have h1 : Tendsto (fun n => ∑ i ∈ S, ((ext (φ n) (P (φ n)) (i, i)).re +
        (ext (φ n) (N (φ n)) (i, i)).re)) atTop (𝓝 (∑ i ∈ S, ((P' (i, i)).re + (N' (i, i)).re))) :=
      tendsto_finset_sum _ fun i _ => ((Complex.continuous_re.tendsto _).comp (hlimP i i)).add
        ((Complex.continuous_re.tendsto _).comp (hlimN i i))
    refine le_of_tendsto h1 ?_
    filter_upwards [hsub S] with n hn
    refine le_trans ?_ (htr (φ n))
    rw [Matrix.trace, Matrix.trace, Complex.re_sum, Complex.re_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_coe_sort S]
    have h2 : ∑ i : S, ((ext (φ n) (P (φ n)) ((i : ι), (i : ι))).re +
        (ext (φ n) (N (φ n)) ((i : ι), (i : ι))).re) =
        ∑ i : S, ((P (φ n) (Set.inclusion hn i) (Set.inclusion hn i)).re +
          (N (φ n) (Set.inclusion hn i) (Set.inclusion hn i)).re) :=
      Finset.sum_congr rfl fun i _ => by
        rw [hval _ (hn i.2) (hn i.2), hval _ (hn i.2) (hn i.2)]
    have h3 := Finset.sum_map Finset.univ
      ⟨Set.inclusion hn, Set.inclusion_injective hn⟩
      fun i : s (φ n) => (P (φ n) i i).re + (N (φ n) i i).re
    rw [h2]
    exact h3.symm.le.trans (Finset.sum_le_univ_sum_of_nonneg fun i =>
      add_nonneg (hdiag (hP _) i) (hdiag (hN _) i))

/-- **The trace norm of a Hermitian matrix.** -/
theorem traceNorm_le_iff {M : Matrix ι ι ℂ} (hM : M.IsHermitian) {ε : ℝ} (hε : 0 ≤ ε) :
    traceNorm M ≤ ENNReal.ofReal ε ↔ IsJordanBounded M ε :=
  ⟨jordan_of_traceNorm_le hM hε, traceNorm_le_of_jordan⟩

end Infinite

end QubitAdditivity
