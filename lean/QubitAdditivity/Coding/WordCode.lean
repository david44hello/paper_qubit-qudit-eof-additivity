/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import QubitAdditivity.Coding.GoodWords

/-!
# Codes of product words for a finite ensemble of states

For a finite ensemble of states with Holevo quantity `χ` there are words of letters from any set of
good words of weight at least `1/2`, and a measurement, with an error of the order
`1 / (n δ²) + M e ^ (-n (χ - 2 δ))`.
-/

@[expose] public section

namespace QubitAdditivity.Packing

noncomputable section

open scoped BigOperators ComplexOrder MatrixOrder
open Matrix

variable {X ι : Type*} [Fintype X] [Fintype ι] [DecidableEq ι]

/-- The eigenvalues and an eigenbasis of a state. -/
theorem exists_spectralMatrix {A : Matrix ι ι ℂ} (hA : IsDensityMatrix A) :
    ∃ (U : Matrix.unitaryGroup ι ℂ) (q : ι → ℝ), (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧
      A = spectralMatrix U q ∧ entropy A = classicalEntropy q :=
  ⟨hA.1.isHermitian.eigenvectorUnitary, hA.1.isHermitian.eigenvalues, hA.1.eigenvalues_nonneg,
    spectral_weights_sum hA, hA.1.isHermitian.spectral_theorem, entropy_eq_sum hA.1.isHermitian⟩

/-- Products of matrices that are diagonal in given bases. -/
theorem wordMatrix_spectral {n : ℕ} (U : Fin n → Matrix.unitaryGroup ι ℂ) (q : Fin n → ι → ℝ) :
    wordMatrix (fun k => spectralMatrix (U k) (q k)) =
      spectralMatrix (wordUnitary U) (fun i => ∏ k, q k (i k)) := by
  dsimp only [spectralMatrix, Unitary.conjStarAlgAut_apply, wordUnitary]
  simp only [Complex.ofReal_prod, Matrix.star_eq_conjTranspose]
  rw [← wordMatrix_diagonal (fun k i => (q k i : ℂ)), wordMatrix_conjTranspose, wordMatrix_mul,
    wordMatrix_mul]

theorem wordMatrix_state {n : ℕ} {A : Fin n → Matrix ι ι ℂ} (hA : ∀ k, IsDensityMatrix (A k)) :
    IsDensityMatrix (wordMatrix A) := by
  choose U q hq hs hAq _ using fun k => exists_spectralMatrix (hA k)
  have h : wordMatrix A = spectralMatrix (wordUnitary U) (fun i => ∏ k, q k (i k)) := by
    rw [← wordMatrix_spectral]
    exact congrArg wordMatrix (funext hAq)
  rw [h]
  refine ⟨spectralMatrix_posSemidef _ _ fun i => Finset.prod_nonneg fun k _ => hq k _, ?_⟩
  rw [spectralMatrix_trace, ← Fintype.prod_sum]
  simp [hs]

/-- The mean of the product states of random words is the product of the mean state. -/
theorem wordMatrix_mean (p : X → ℝ) (A : X → Matrix ι ι ℂ) (n : ℕ) :
    ∑ x : Fin n → X, iidWeight p n x • wordMatrix (fun k => A (x k)) =
      wordMatrix (fun _ : Fin n => ∑ x, p x • A x) := by
  ext i j
  simp only [wordMatrix, Matrix.sum_apply, Matrix.smul_apply, iidWeight, Complex.real_smul]
  rw [Fintype.prod_sum (fun (k : Fin n) x => (p x : ℂ) * A x (i k) (j k))]
  exact Finset.sum_congr rfl fun x _ => by rw [Complex.ofReal_prod, Finset.prod_mul_distrib]

theorem mixture_state {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) (hps : ∑ x, p x = 1)
    {A : X → Matrix ι ι ℂ} (hA : ∀ x, IsDensityMatrix (A x)) : IsDensityMatrix (∑ x, p x • A x) := by
  refine ⟨Matrix.posSemidef_sum _ fun x _ => (hA x).1.smul (hp x), ?_⟩
  simp only [Matrix.trace_sum, Matrix.trace_smul, (hA _).2, Complex.real_smul, mul_one]
  exact_mod_cast hps

open scoped Classical in
/-- The projections for the words: for each word the space of its typical outputs. -/
theorem exists_word_projections (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hps : ∑ x, p x = 1)
    (A : X → Matrix ι ι ℂ) (hA : ∀ x, IsDensityMatrix (A x)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, ∀ n : ℕ, 0 < n → ∃ Q : (Fin n → X) → Matrix (Fin n → ι) (Fin n → ι) ℂ,
      (∀ x, IsProjection (Q x)) ∧
      (∀ x, (Q x).trace.re ≤ Real.exp (n * (∑ x, p x * entropy (A x) + δ))) ∧
      ∑ x, iidWeight p n x * (1 - (Q x * wordMatrix fun k => A (x k)).trace.re) ≤ K / (n * δ ^ 2) := by
  choose U lam hlam hlams hAlam hent using fun x => exists_spectralMatrix (hA x)
  have hS : ∑ x, p x * entropy (A x) = meanEntropy p lam := by simp only [meanEntropy, hent]
  refine ⟨pairVariance p lam, fun n hn => ?_⟩
  let T : (Fin n → X) → Finset (Fin n → ι) :=
    fun x => Finset.univ.filter (IsCondTypical p lam δ x)
  refine ⟨fun x => spectralMask (wordUnitary fun k => U (x k)) (T x),
    fun x => spectralMask_projection _ _, fun x => ?_, ?_⟩
  · rw [spectralMask_trace, Complex.natCast_re, hS]
    exact condTypical_card hlam hlams δ x (T x) fun i hi => (Finset.mem_filter.mp hi).2
  · refine le_of_eq_of_le (Finset.sum_congr rfl fun x _ => ?_)
      (condTypical_tail hp hps hlam hlams hδ hn)
    have h1 : wordMatrix (fun k => A (x k)) =
        spectralMatrix (wordUnitary fun k => U (x k)) (fun i => ∏ k, lam (x k) (i k)) := by
      rw [← wordMatrix_spectral]
      exact congrArg wordMatrix (funext fun k => hAlam (x k))
    have h2 : ∑ i : Fin n → ι, ∏ k, lam (x k) (i k) = 1 := by
      rw [← Fintype.prod_sum fun k i => lam (x k) i]
      simp only [hlams, Finset.prod_const_one]
    rw [h1, spectralMask_loss _ _ _ h2]
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]

open scoped Classical in
/-- **Random codes of good words.** The constant `K` depends on the ensemble only. -/
theorem exists_word_code (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hps : ∑ x, p x = 1)
    (A : X → Matrix ι ι ℂ) (hA : ∀ x, IsDensityMatrix (A x)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, ∀ n : ℕ, 0 < n → ∀ good : (Fin n → X) → Prop,
      1 / 2 ≤ (∑ x, if good x then iidWeight p n x else 0) → ∀ M : ℕ, 0 < M →
      ∃ (x : Fin M → Fin n → X) (D : Fin M → Matrix (Fin n → ι) (Fin n → ι) ℂ),
        (∀ m, good (x m)) ∧ (∀ m, (D m).PosSemidef) ∧ ∑ m, D m = 1 ∧
        1 - (∑ m, (D m * wordMatrix fun k => A (x m k)).trace.re) / (M : ℝ) ≤
          K / (n * δ ^ 2) + 8 * M * Real.exp (-n * (entropy (∑ x, p x • A x) -
            ∑ x, p x * entropy (A x) - 2 * δ)) := by
  obtain ⟨K1, hK1⟩ := exists_word_projections p hp hps A hA hδ
  obtain ⟨U, q, hq, hqs, hAq, hent⟩ := exists_spectralMatrix (mixture_state hp hps hA)
  refine ⟨2 * (9 * logVariance q + 8 * K1), fun n hn good hgood M hM => ?_⟩
  obtain ⟨Q, hQ, hQr, hQb⟩ := hK1 n hn
  obtain ⟨hP, _, hPa, hPc⟩ := typicalProjection_properties n (fun _ => U) q hq hqs hδ hn
  have hmean := wordMatrix_mean p A n
  rw [hAq] at hmean
  set P := typicalProjection n (fun _ => U) q δ with hPdef
  have hstate : ∀ x : Fin n → X, IsDensityMatrix (wordMatrix fun k => A (x k)) :=
    fun x => wordMatrix_state fun k => hA _
  have hga : ∑ x, iidWeight p n x * (1 - (P * wordMatrix fun k => A (x k)).trace.re) ≤
      logVariance q / (n * δ ^ 2) := by
    refine le_of_eq_of_le ?_ hPa
    rw [← hmean, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    simp only [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul, mul_sub,
      mul_one, Finset.sum_sub_distrib, iidWeight_total p hps n]
  rw [← hmean] at hPc
  obtain ⟨x, D, hx, hD, hDs, herr⟩ := exists_good_packed_measurement (iidWeight p n)
    (iidWeight_nonneg p hp n) (fun x => wordMatrix fun k => A (x k)) Q hstate hQ P hP
    (Real.exp_pos _).le (Real.exp_pos _).le hga hQb hQr hPc good hgood M hM
  refine ⟨x, D, hx, hD, hDs, herr.trans (le_of_eq ?_)⟩
  have hexp : Real.exp (-(n : ℝ) * (classicalEntropy q - δ)) *
      Real.exp (n * (∑ x, p x * entropy (A x) + δ)) =
      Real.exp (-n * (entropy (∑ x, p x • A x) - ∑ x, p x * entropy (A x) - 2 * δ)) := by
    rw [← Real.exp_add, hent]
    congr 1
    ring
  rw [← hexp]
  ring

end

end QubitAdditivity.Packing
