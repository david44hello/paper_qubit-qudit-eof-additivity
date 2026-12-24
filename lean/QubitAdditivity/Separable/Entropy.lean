/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import QubitAdditivity.Separable.FiniteEntropy
public import QubitAdditivity.Separable.Spectral

/-!
# The entropy of a reduced state from finite blocks

For a unit vector `ψ` of `ℓ²(α × β)` the entropy of `Tr_B |ψ⟩⟨ψ|` is the supremum of the homogeneous
entropies of the finite blocks of `ψ`. So it is lower semicontinuous in `ψ` and local compressions
do not increase it.
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder ENNReal InnerProductSpace
open Filter Topology

variable {α β : Type*}

/-- The homogeneous entropy of the block `s × t` of a vector. -/
noncomputable def blockEnt [DecidableEq α] [DecidableEq β] (s : Finset α) (t : Finset β)
    (ψ : α × β → ℂ) : ℝ :=
  pureEnt fun p : s × t => ψ (p.1, p.2)

section Finite

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The Hermitian part of a matrix. -/
noncomputable def hermPart (M : σ → σ → ℂ) : Matrix σ σ ℂ :=
  fun i j => (1 / 2 : ℂ) * (M i j + star (M j i))

omit [Fintype σ] [DecidableEq σ] in
lemma isHermitian_hermPart (M : σ → σ → ℂ) : (hermPart M).IsHermitian := by
  ext i j
  simp [hermPart, Matrix.conjTranspose_apply, add_comm]

omit [Fintype σ] [DecidableEq σ] in
lemma hermPart_eq {A : Matrix σ σ ℂ} (hA : A.IsHermitian) : hermPart A = A := by
  ext i j
  have h : star (A j i) = A i j := congrFun (congrFun hA.eq i) j
  change (1 / 2 : ℂ) * (A i j + star (A j i)) = A i j
  rw [h]; ring

lemma continuous_homEntropy_hermPart : Continuous fun M : σ → σ → ℂ => homEntropy (hermPart M) :=
  continuous_homEntropy isHermitian_hermPart fun i j => by
    unfold hermPart
    fun_prop

lemma tendsto_homEntropy {κ : Type*} {l : Filter κ} {A : κ → Matrix σ σ ℂ} {B : Matrix σ σ ℂ}
    (hA : ∀ k, (A k).IsHermitian) (hB : B.IsHermitian)
    (h : ∀ i j, Tendsto (fun k => A k i j) l (𝓝 (B i j))) :
    Tendsto (fun k => homEntropy (A k)) l (𝓝 (homEntropy B)) := by
  have ht : Tendsto (fun k => (A k : σ → σ → ℂ)) l (𝓝 (B : σ → σ → ℂ)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => h i j
  have h1 := (continuous_homEntropy_hermPart.tendsto (B : σ → σ → ℂ)).comp ht
  rw [hermPart_eq hB] at h1
  refine h1.congr fun k => ?_
  change homEntropy (hermPart (A k)) = homEntropy (A k)
  rw [hermPart_eq (hA k)]

variable {K : Type*} [DecidableEq K] {c : σ × K → ℂ} {R : Matrix σ σ ℂ}

lemma ptraceR_block (c : σ × K → ℂ) (F : Finset K) (a j : σ) :
    ptraceR (pureProj fun p : σ × F => c (p.1, p.2)) a j = ∑ k ∈ F, c (a, k) * star (c (j, k)) := by
  simp only [ptraceR, pureProj]
  exact Finset.sum_coe_sort F fun k => c (a, k) * star (c (j, k))

lemma isHermitian_of_hasSum (hR : ∀ a j, HasSum (fun k => c (a, k) * star (c (j, k))) (R a j)) :
    R.IsHermitian := by
  ext a j
  rw [Matrix.conjTranspose_apply]
  have h1 := (hR j a).star
  refine h1.unique ?_
  simpa [mul_comm] using hR a j

/-- The entropies of the partial sums tend to the entropy of the sum. -/
lemma tendsto_pureEnt_sum (hR : ∀ a j, HasSum (fun k => c (a, k) * star (c (j, k))) (R a j)) :
    Tendsto (fun F : Finset K => pureEnt fun p : σ × F => c (p.1, p.2)) atTop
      (𝓝 (homEntropy R)) := by
  refine tendsto_homEntropy (fun F => (ptraceR_pureProj_posSemidef' _).isHermitian)
    (isHermitian_of_hasSum hR) fun i j => ?_
  simp only [ptraceR_block]
  exact hR i j

lemma pureEnt_mono_snd (c : σ × K → ℂ) {F F' : Finset K} (h : F ⊆ F') :
    pureEnt (fun p : σ × F => c (p.1, p.2)) ≤ pureEnt fun p : σ × F' => c (p.1, p.2) :=
  pureEnt_comp_snd_le (fun p : σ × F' => c (p.1, p.2)) (f := Set.inclusion h)
    (Set.inclusion_injective h)

lemma pureEnt_le_sum (hR : ∀ a j, HasSum (fun k => c (a, k) * star (c (j, k))) (R a j))
    (F : Finset K) : pureEnt (fun p : σ × F => c (p.1, p.2)) ≤ homEntropy R :=
  ge_of_tendsto (tendsto_pureEnt_sum hR)
    ((eventually_ge_atTop F).mono fun _ hF' => pureEnt_mono_snd c hF')

end Finite

section Blocks

variable [DecidableEq α] [DecidableEq β]

lemma blockEnt_nonneg (s : Finset α) (t : Finset β) (ψ : α × β → ℂ) : 0 ≤ blockEnt s t ψ :=
  pureEnt_nonneg _

lemma blockEnt_mono {s s' : Finset α} {t t' : Finset β} (hs : s ⊆ s') (ht : t ⊆ t')
    (ψ : α × β → ℂ) : blockEnt s t ψ ≤ blockEnt s' t' ψ :=
  pureEnt_comp_le (fun p : s' × t' => ψ (p.1, p.2)) (f := Set.inclusion hs) (g := Set.inclusion ht)
    (Set.inclusion_injective hs) (Set.inclusion_injective ht)

lemma continuous_blockEnt (s : Finset α) (t : Finset β) :
    Continuous (blockEnt s t : (α × β → ℂ) → ℝ) :=
  continuous_pureEnt.comp (by fun_prop)

variable {ψ : α × β → ℂ}

/-- The rows of `ψ` with index in `s` represent the block `s` of the reduced matrix. -/
lemma hasSum_row_block (hψ : HasSum (fun p => ‖ψ p‖ ^ 2) 1) (a j : α) :
    HasSum (fun k => ψ (a, k) * star (ψ (j, k))) (traceRight (pureProj ψ) a j) := by
  refine Summable.hasSum (f := fun k => ψ (a, k) * star (ψ (j, k))) ?_
  refine Summable.of_norm_bounded ((summable_row hψ a).add (summable_row hψ j)) fun k => ?_
  rw [norm_mul, norm_star]
  nlinarith [sq_nonneg (‖ψ (a, k)‖ - ‖ψ (j, k)‖), sq_nonneg ‖ψ (a, k)‖, sq_nonneg ‖ψ (j, k)‖]

/-- The block `s` of the reduced matrix. -/
noncomputable def reducedBlock (ψ : α × β → ℂ) (s : Finset α) : Matrix s s ℂ :=
  fun a j => traceRight (pureProj ψ) a j

lemma blockEnt_le_reducedBlock (hψ : HasSum (fun p => ‖ψ p‖ ^ 2) 1) (s : Finset α)
    (t : Finset β) : blockEnt s t ψ ≤ homEntropy (reducedBlock ψ s) :=
  pureEnt_le_sum (c := fun p : s × β => ψ (p.1, p.2)) (fun a j => hasSum_row_block hψ a j) t

lemma tendsto_blockEnt (hψ : HasSum (fun p => ‖ψ p‖ ^ 2) 1) (s : Finset α) :
    Tendsto (fun t : Finset β => blockEnt s t ψ) atTop (𝓝 (homEntropy (reducedBlock ψ s))) :=
  tendsto_pureEnt_sum (c := fun p : s × β => ψ (p.1, p.2)) fun a j => hasSum_row_block hψ a j

section SpectralSide

variable {N : Type*} [DecidableEq N] {q : N → ℝ} {e : N → L2 α}

/-- The scaled eigenvectors, cut to `s`. -/
noncomputable def scaledVec (q : N → ℝ) (e : N → L2 α) (s : Finset α) (p : s × N) : ℂ :=
  (Real.sqrt (q p.2) : ℂ) * e p.2 p.1

omit [DecidableEq N] [DecidableEq β] [DecidableEq α] in
lemma sqrt_mul_sqrt_complex (hq : ∀ n, 0 ≤ q n) (n : N) :
    ((Real.sqrt (q n) : ℝ) : ℂ) * ((Real.sqrt (q n) : ℝ) : ℂ) = (q n : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hq n)]

omit [DecidableEq N] [DecidableEq β] [DecidableEq α] in
lemma hasSum_scaledVec (hq : ∀ n, 0 ≤ q n)
    (hentry : ∀ a j, HasSum (fun n => (q n : ℂ) * (e n a * star (e n j)))
      (traceRight (pureProj ψ) a j)) (s : Finset α) (a j : s) :
    HasSum (fun n => scaledVec q e s (a, n) * star (scaledVec q e s (j, n)))
      (reducedBlock ψ s a j) := by
  refine (hentry a j).congr_fun fun n => ?_
  simp only [scaledVec, star_mul', Complex.star_def, Complex.conj_ofReal]
  rw [← sqrt_mul_sqrt_complex hq n]; ring

omit [DecidableEq N] [DecidableEq β] [DecidableEq α] in
/-- The Gram matrix of the scaled eigenvectors is diagonal. -/
lemma hasSum_gram (hq : ∀ n, 0 ≤ q n) (he : Orthonormal ℂ e) (M : Finset N) [DecidableEq M]
    (m n : M) :
    HasSum (fun a => ((Real.sqrt (q m) : ℂ) * e m a) * star ((Real.sqrt (q n) : ℂ) * e n a))
      ((Matrix.diagonal fun i : M => (q i : ℂ)) m n) := by
  have h1 := (lp.hasSum_inner (e n) (e m)).mul_left
    (((Real.sqrt (q m) : ℝ) : ℂ) * ((Real.sqrt (q n) : ℝ) : ℂ))
  have h2 : ((Real.sqrt (q m) : ℝ) : ℂ) * ((Real.sqrt (q n) : ℝ) : ℂ) * ⟪e n, e m⟫_ℂ =
      (Matrix.diagonal fun i : M => (q i : ℂ)) m n := by
    by_cases hmn : m = n
    · subst hmn
      rw [inner_self_eq_norm_sq_to_K, he.1, Matrix.diagonal_apply_eq, sqrt_mul_sqrt_complex hq]
      simp
    · rw [he.2 fun h => hmn (Subtype.ext h.symm), mul_zero, Matrix.diagonal_apply_ne _ hmn]
  rw [h2] at h1
  refine h1.congr_fun fun a => ?_
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal, RCLike.inner_apply]
  ring

lemma sum_xLogx_eq (hq : ∀ n, 0 ≤ q n) (M : Finset N) :
    -∑ n : M, xLogx (q n) = ∑ n ∈ M, Real.negMulLog (q n) := by
  rw [Finset.sum_coe_sort M fun n => xLogx (q n), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [xLogx_eq, max_eq_left (hq n), neg_neg]

/-- Finitely many eigenvalues give at most the entropy of a large block. -/
lemma sum_negMulLog_le (hq : ∀ n, 0 ≤ q n) (he : Orthonormal ℂ e)
    (hentry : ∀ a j, HasSum (fun n => (q n : ℂ) * (e n a * star (e n j)))
      (traceRight (pureProj ψ) a j)) {G : ℝ} (hG : ∀ s, homEntropy (reducedBlock ψ s) ≤ G)
    (M : Finset N) : ∑ n ∈ M, Real.negMulLog (q n) + xLogx (∑ n ∈ M, q n) ≤ G := by
  have hlim := tendsto_pureEnt_sum
    (c := fun p : M × α => (Real.sqrt (q p.1) : ℂ) * e p.1 p.2) (hasSum_gram hq he M)
  rw [homEntropy_diagonal, sum_xLogx_eq hq, Finset.sum_coe_sort M q] at hlim
  refine le_of_tendsto hlim (Eventually.of_forall fun s => ?_)
  have h1 : pureEnt (fun p : M × s => (Real.sqrt (q p.1) : ℂ) * e p.1 p.2) =
      pureEnt fun p : s × M => scaledVec q e s (p.1, p.2) :=
    pureEnt_swap fun p : s × M => scaledVec q e s (p.1, p.2)
  rw [h1]
  exact (pureEnt_le_sum (hasSum_scaledVec hq hentry s) M).trans (hG s)

/-- The part of finitely many eigenvectors in a block has at most the entropy of the
eigenvalues. -/
lemma pureEnt_scaledVec_le (hq : ∀ n, 0 ≤ q n) (hqsum : HasSum q 1) (he : Orthonormal ℂ e)
    (s : Finset α) (M : Finset N) :
    pureEnt (fun p : s × M => scaledVec q e s (p.1, p.2)) ≤ ∑ n ∈ M, Real.negMulLog (q n) := by
  have h2 : pureEnt (fun p : s × M => scaledVec q e s (p.1, p.2)) =
      homEntropy (ptraceR (pureProj fun p : M × s => scaledVec q e s (p.2, p.1))) :=
    (pureEnt_swap fun p : s × M => scaledVec q e s (p.1, p.2)).symm
  have hdiag : ∀ n : M, (ptraceR (pureProj fun p : M × s => scaledVec q e s (p.2, p.1)) n n).re =
      q n * ∑ a ∈ s, ‖e n a‖ ^ 2 := by
    intro n
    rw [ptraceR, Complex.re_sum, Finset.mul_sum, ← Finset.sum_coe_sort s fun a => q n * ‖e n a‖ ^ 2]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [pureProj, scaledVec, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_re, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt (hq n)]
  have hbessel : ∀ n : M, ∑ a ∈ s, ‖e n a‖ ^ 2 ≤ 1 := by
    intro n
    have h3 := sum_le_hasSum s (fun a _ => by positivity) (L2.norm_sq (e n))
    rwa [he.1, one_pow] at h3
  rw [h2]
  refine (homEntropy_le_diag (ptraceR_pureProj_posSemidef' _)).trans ?_
  simp only [hdiag]
  refine (weights_mono (p := fun n : M => q n)
    (fun n => mul_nonneg (hq n) (Finset.sum_nonneg fun a _ => by positivity))
    (fun n => mul_le_of_le_one_right (hq n) (hbessel n))).trans ?_
  rw [sum_xLogx_eq hq, Finset.sum_coe_sort M q]
  have h4 : ∑ n ∈ M, q n ≤ 1 := sum_le_hasSum M (fun n _ => hq n) hqsum
  have h6 : 0 ≤ ∑ n ∈ M, q n := Finset.sum_nonneg fun n _ => hq n
  have h5 : xLogx (∑ n ∈ M, q n) ≤ 0 := by
    rw [xLogx_of_nonneg h6]
    exact mul_nonpos_of_nonneg_of_nonpos h6 (Real.log_nonpos h6 h4)
  linarith

end SpectralSide

/-- **The entropy of the reduced state is the supremum over the finite blocks.** -/
theorem entropy_eq_iSup (hψ : HasSum (fun p => ‖ψ p‖ ^ 2) 1) :
    entropy (traceRight (pureProj ψ)) =
      ⨆ p : Finset α × Finset β, ENNReal.ofReal (blockEnt p.1 p.2 ψ) := by
  classical
  obtain ⟨N, q, e, hq, hqsum, he, hentry, hS⟩ := exists_spectral hψ
  rw [entropy, hS (fun x => ENNReal.ofReal (Real.negMulLog x)) (by simp)]
  have hη : ∀ n, 0 ≤ Real.negMulLog (q n) := fun n =>
    Real.negMulLog_nonneg (hq n) (le_hasSum hqsum n fun m _ => hq m)
  refine le_antisymm ?_ (iSup_le fun p => ?_)
  · -- finite sums of the spectral series are below the supremum
    set G := ⨆ p : Finset α × Finset β, ENNReal.ofReal (blockEnt p.1 p.2 ψ) with hGdef
    by_cases hG : G = ⊤
    · rw [hG]; exact le_top
    have hRG : ∀ s, homEntropy (reducedBlock ψ s) ≤ G.toReal := fun s =>
      le_of_tendsto (tendsto_blockEnt hψ s) (Eventually.of_forall fun t => by
        rw [← ENNReal.ofReal_le_iff_le_toReal hG]
        exact le_iSup (fun p : Finset α × Finset β => ENNReal.ofReal (blockEnt p.1 p.2 ψ)) (s, t))
    have hM := sum_negMulLog_le hq he hentry hRG
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun M => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun n _ => hη n, ENNReal.ofReal_le_iff_le_toReal hG]
    have hlim : Tendsto (fun M' : Finset N => ∑ n ∈ M, Real.negMulLog (q n) +
        xLogx (∑ n ∈ M', q n)) atTop (𝓝 (∑ n ∈ M, Real.negMulLog (q n) + xLogx 1)) :=
      tendsto_const_nhds.add ((continuous_xLogx.tendsto 1).comp hqsum)
    rw [xLogx_one, add_zero] at hlim
    refine le_of_tendsto hlim ((eventually_ge_atTop M).mono fun M' hM' => ?_)
    refine le_trans (add_le_add ?_ le_rfl) (hM M')
    exact Finset.sum_le_sum_of_subset_of_nonneg hM' fun n _ _ => hη n
  · -- every block is below the spectral series
    by_cases hfin : ∑' n, ENNReal.ofReal (Real.negMulLog (q n)) = ⊤
    · rw [hfin]; exact le_top
    rw [ENNReal.ofReal_le_iff_le_toReal hfin]
    refine (blockEnt_le_reducedBlock hψ p.1 p.2).trans
      (le_of_tendsto (tendsto_pureEnt_sum (hasSum_scaledVec hq hentry p.1))
        (Eventually.of_forall fun M => ?_))
    refine (pureEnt_scaledVec_le hq hqsum he p.1 M).trans ?_
    rw [← ENNReal.ofReal_le_iff_le_toReal hfin, ENNReal.ofReal_sum_of_nonneg fun n _ => hη n]
    exact ENNReal.sum_le_tsum M

end Blocks

end QubitAdditivity
