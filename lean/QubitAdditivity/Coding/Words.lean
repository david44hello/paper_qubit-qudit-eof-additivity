/- Adapted from https://github.com/openai/math (commit 25d68c071b48, folder
lean/OAI/InformationTheory/AmplitudeDamping), files TypicalProjectors (there for qubits, here for
every finite index). Licensed under the Apache License 2.0; see LICENSE and NOTICE. Changed:
imports, namespaces, the name of the predicate for density matrices, and only the declarations that
are used are kept. -/
module

public import QubitAdditivity.Core
public import QubitAdditivity.Coding.Random
public import QubitAdditivity.Coding.Entropy

/-!
# Products of matrices over words, and typical projections
-/

@[expose] public section

namespace QubitAdditivity.Packing

noncomputable section

section

section
open scoped BigOperators ComplexOrder MatrixOrder
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The product `A_1 ⊗ ... ⊗ A_n`, with the words of length `n` as indices. -/
def wordMatrix {n : ℕ} (A : Fin n → Matrix ι ι ℂ) : Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  fun i j ↦ ∏ k, A k (i k) (j k)

theorem wordMatrix_mul {n : ℕ} (A B : Fin n → Matrix ι ι ℂ) :
    wordMatrix A * wordMatrix B = wordMatrix (fun k ↦ A k*B k) := by
  ext i j
  simp only [wordMatrix,Matrix.mul_apply,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun k l ↦ A k (i k) l*B k l (j k))).symm

theorem wordMatrix_conjTranspose {n : ℕ} (A : Fin n → Matrix ι ι ℂ) :
    (wordMatrix A)ᴴ=wordMatrix (fun k ↦ (A k)ᴴ) := by
  ext i j
  simp [wordMatrix,Matrix.conjTranspose_apply]

theorem wordMatrix_diagonal {n : ℕ} (a : Fin n → ι → ℂ) :
    wordMatrix (fun k ↦ Matrix.diagonal (a k))=Matrix.diagonal (fun i ↦ ∏ k, a k (i k)) := by
  ext i j
  by_cases hij : i=j
  · subst j; simp [wordMatrix]
  · rw [Matrix.diagonal_apply_ne _ hij]
    have hx : ∃ k, i k ≠ j k := by simpa only [not_forall,funext_iff] using hij
    obtain ⟨k,hk⟩ := hx
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    exact Matrix.diagonal_apply_ne _ hk

theorem wordMatrix_one {n : ℕ} : wordMatrix (fun _ : Fin n ↦ (1 : Matrix ι ι ℂ))=1 := by
  have h := wordMatrix_diagonal (fun _ : Fin n ↦ fun _ : ι ↦ (1:ℂ))
  simpa using h

def wordUnitary {n : ℕ} (U : Fin n → Matrix.unitaryGroup ι ℂ) :
    Matrix.unitaryGroup (Fin n → ι) ℂ :=
  ⟨wordMatrix (fun k ↦ U k), by
    constructor
    · change (wordMatrix _)ᴴ*wordMatrix _=1
      rw [wordMatrix_conjTranspose,wordMatrix_mul]
      simp only [← Matrix.star_eq_conjTranspose,Unitary.coe_star_mul_self]
      exact wordMatrix_one
    · change wordMatrix _*(wordMatrix _)ᴴ=1
      rw [wordMatrix_conjTranspose,wordMatrix_mul]
      simp only [← Matrix.star_eq_conjTranspose,← Unitary.coe_star,Unitary.coe_mul_star_self]
      exact wordMatrix_one⟩

def spectralMatrix (U : Matrix.unitaryGroup ι ℂ) (q : ι → ℝ) : Matrix ι ι ℂ :=
  Unitary.conjStarAlgAut ℂ _ U (Matrix.diagonal (fun i ↦ (q i:ℂ)))

theorem spectralMatrix_hermitian (U : Matrix.unitaryGroup ι ℂ) (q : ι → ℝ) :
    (spectralMatrix U q).IsHermitian := by
  apply Matrix.isHermitian_mul_mul_conjTranspose
  apply Matrix.isHermitian_diagonal_iff.mpr
  intro i; exact Complex.conj_ofReal _

theorem spectralMatrix_posSemidef (U : Matrix.unitaryGroup ι ℂ) (q : ι → ℝ)
    (hq : ∀ i, 0 ≤ q i) : (spectralMatrix U q).PosSemidef := by
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  apply Matrix.PosSemidef.diagonal
  intro i
  change (0:ℂ) ≤ (q i:ℂ)
  exact_mod_cast hq i

theorem spectralMatrix_trace (U : Matrix.unitaryGroup ι ℂ) (q : ι → ℝ) :
    (spectralMatrix U q).trace=(∑ i, q i:ℝ) := by
  rw [spectralMatrix,trace_unitary_conj,Matrix.trace_diagonal]
  simp

theorem spectralMatrix_entropy (U : Matrix.unitaryGroup ι ℂ) (q : ι → ℝ) :
    entropy (spectralMatrix U q)=∑ i, Real.negMulLog (q i) := by
  rw [spectralMatrix,entropy_unitary_conj]
  · exact entropy_diagonal q
  · apply Matrix.isHermitian_diagonal_iff.mpr
    intro i; exact Complex.conj_ofReal _

theorem spectralMatrix_mul (U : Matrix.unitaryGroup ι ℂ) (q r : ι → ℝ) :
    spectralMatrix U q*spectralMatrix U r=spectralMatrix U (fun i ↦ q i*r i) := by
  rw [spectralMatrix,spectralMatrix,← map_mul,Matrix.diagonal_mul_diagonal]
  congr 2; funext i; exact (Complex.ofReal_mul _ _).symm

theorem spectralMatrix_sub (U : Matrix.unitaryGroup ι ℂ) (q r : ι → ℝ) :
    spectralMatrix U q-spectralMatrix U r=spectralMatrix U (fun i ↦ q i-r i) := by
  rw [spectralMatrix,spectralMatrix,← map_sub]
  congr 1
  ext i j
  by_cases h : i=j <;> simp [h]

theorem spectralMatrix_smul (U : Matrix.unitaryGroup ι ℂ) (c : ℝ) (q : ι → ℝ) :
    c • spectralMatrix U q=spectralMatrix U (fun i ↦ c*q i) := by
  simp only [spectralMatrix,Unitary.conjStarAlgAut_apply]
  rw [← Matrix.smul_mul,← Matrix.mul_smul]
  congr 2
  ext i j
  simp [Matrix.diagonal_apply,Complex.real_smul]

def spectralMask (U : Matrix.unitaryGroup ι ℂ) (s : Finset ι) : Matrix ι ι ℂ :=
  spectralMatrix U (fun i ↦ if i ∈ s then 1 else 0)

theorem spectralMask_projection (U : Matrix.unitaryGroup ι ℂ) (s : Finset ι) :
    IsProjection (spectralMask U s) := by
  refine ⟨spectralMatrix_hermitian _ _, ?_⟩
  rw [spectralMask,spectralMatrix_mul]
  congr 1; funext i; split_ifs <;> simp

theorem spectralMask_trace (U : Matrix.unitaryGroup ι ℂ) (s : Finset ι) :
    (spectralMask U s).trace=(s.card:ℂ) := by
  rw [spectralMask,spectralMatrix_trace]
  simp

theorem spectralMask_compress (U : Matrix.unitaryGroup ι ℂ) (q : ι → ℝ) (s : Finset ι) :
    spectralMask U s*spectralMatrix U q*spectralMask U s=
      spectralMatrix U (fun i ↦ if i ∈ s then q i else 0) := by
  rw [spectralMask,spectralMatrix_mul,spectralMatrix_mul]
  congr 1; funext i; split_ifs <;> simp

theorem spectralMask_compress_bound (U : Matrix.unitaryGroup ι ℂ) (q : ι → ℝ) (s : Finset ι)
    {c : ℝ} (hc : ∀ i ∈ s, q i ≤ c) :
    (c • spectralMask U s-spectralMask U s*spectralMatrix U q*spectralMask U s).PosSemidef := by
  rw [spectralMask_compress,spectralMask,spectralMatrix_smul,spectralMatrix_sub]
  apply spectralMatrix_posSemidef
  intro i
  split_ifs with hi
  · simpa using sub_nonneg.mpr (hc i hi)
  · simp

end

open scoped BigOperators ComplexOrder MatrixOrder
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem word_spectralMatrix (n : ℕ) (U : Fin n → Matrix.unitaryGroup ι ℂ)
    (q : ι → ℝ) :
    wordMatrix (fun k ↦ spectralMatrix (U k) q)=
      spectralMatrix (wordUnitary U) (iidWeight q n) := by
  dsimp only [spectralMatrix,Unitary.conjStarAlgAut_apply,wordUnitary]
  simp only [iidWeight,Complex.ofReal_prod,Matrix.star_eq_conjTranspose]
  rw [← wordMatrix_diagonal (fun _ : Fin n ↦ fun i : ι ↦ (q i:ℂ)),
    wordMatrix_conjTranspose, wordMatrix_mul,wordMatrix_mul]

theorem spectralMask_mass (U : Matrix.unitaryGroup ι ℂ) (q : ι → ℝ) (s : Finset ι) :
    (spectralMask U s*spectralMatrix U q).trace.re=∑ i ∈ s, q i := by
  rw [spectralMask,spectralMatrix_mul,spectralMatrix_trace,Complex.ofReal_re]
  simp [ite_mul]

theorem spectralMask_loss (U : Matrix.unitaryGroup ι ℂ) (q : ι → ℝ) (s : Finset ι)
    (hs : ∑ i, q i=1) :
    1-(spectralMask U s*spectralMatrix U q).trace.re=∑ i, if i ∈ s then 0 else q i := by
  rw [spectralMask_mass,← hs]
  have he : (∑ i, q i)=(∑ i ∈ s, q i)+(∑ i, if i ∈ s then 0 else q i) := by
    calc
      _ = ∑ i, ((if i ∈ s then q i else 0)+(if i ∈ s then 0 else q i)) := by
        apply Finset.sum_congr rfl
        intro i _; split_ifs <;> simp
      _ = _ := by rw [Finset.sum_add_distrib]; simp
  linarith

def typicalProjection (n : ℕ) (U : Fin n → Matrix.unitaryGroup ι ℂ)
    (q : ι → ℝ) (δ : ℝ) : Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  spectralMask (wordUnitary U) (typicalSet q δ n)

theorem typicalProjection_properties (n : ℕ) (U : Fin n → Matrix.unitaryGroup ι ℂ)
    (q : ι → ℝ) (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i=1)
    {δ : ℝ} (hδ : 0 < δ) (hn : 0 < n) :
    IsProjection (typicalProjection n U q δ) ∧
    (typicalProjection n U q δ).trace.re ≤ Real.exp ((n:ℝ)*(classicalEntropy q+δ)) ∧
    1-(typicalProjection n U q δ*wordMatrix (fun k ↦ spectralMatrix (U k) q)).trace.re ≤
      logVariance q/((n:ℝ)*δ^2) ∧
    (Real.exp (-(n:ℝ)*(classicalEntropy q-δ)) • typicalProjection n U q δ-
      typicalProjection n U q δ*wordMatrix (fun k ↦ spectralMatrix (U k) q)*typicalProjection n U q δ).PosSemidef := by
  classical
  refine ⟨spectralMask_projection _ _, ?_, ?_, ?_⟩
  · rw [typicalProjection,spectralMask_trace,Complex.natCast_re]
    exact typical_card q hq hs δ n
  · rw [word_spectralMatrix,typicalProjection,spectralMask_loss _ _ _ (iidWeight_total q hs n)]
    simpa only [typicalSet,Finset.mem_filter,Finset.mem_univ,true_and] using typical_tail q hq hs hδ hn
  · rw [word_spectralMatrix,typicalProjection]
    apply spectralMask_compress_bound
    intro x hx
    exact typical_weight_upper q δ n x (Finset.mem_filter.mp hx).2

end
end

end QubitAdditivity.Packing
