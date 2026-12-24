/- Adapted from https://github.com/openai/math (commit 25d68c071b48, folder
lean/OAI/InformationTheory/AmplitudeDamping), files GramMatrices, Channel, StateEntropy,
EntropyContinuity, BlockFactors. Licensed under the Apache License 2.0; see LICENSE and NOTICE.
Changed: imports, namespaces, the name of the predicate for density matrices, and only the
declarations that are used are kept. -/
module

public import QubitAdditivity.Core

/-!
# Projections and the masses `Re Tr(A A*)` of matrices
-/

@[expose] public section

namespace QubitAdditivity.Packing

noncomputable section

section
open scoped BigOperators ComplexOrder MatrixOrder InnerProductSpace
open Matrix
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def gram (A : Matrix ι κ ℂ) : Matrix ι ι ℂ := A * Aᴴ

def mass (A : Matrix ι κ ℂ) : ℝ := (gram A).trace.re

end

section
open scoped BigOperators ComplexOrder MatrixOrder InnerProductSpace
open Matrix
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem mass_nonneg (A : Matrix ι κ ℂ) : 0 ≤ mass A :=
  (Complex.nonneg_iff.mp (Matrix.posSemidef_self_mul_conjTranspose A).trace_nonneg).1

end

def pure {ι : Type*} (ψ : ι → ℂ) : Matrix ι ι ℂ := fun i j ↦ ψ i * star (ψ j)

section
open scoped BigOperators ComplexOrder MatrixOrder InnerProductSpace
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem spectral_pure_decomposition {P : Matrix ι ι ℂ} (hP : P.IsHermitian) :
    P = ∑ a, hP.eigenvalues a • pure (fun i ↦ hP.eigenvectorUnitary i a) := by
  conv_lhs => rw [hP.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply]
  ext i j
  simp only [Matrix.mul_apply,Matrix.star_apply,Matrix.sum_apply,
    Matrix.smul_apply,pure,Complex.real_smul]
  apply Finset.sum_congr rfl
  intro a _
  simp only [diagonal_apply, Function.comp_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  change hP.eigenvectorUnitary i a * (hP.eigenvalues a : ℂ) * star (hP.eigenvectorUnitary j a) =
    (hP.eigenvalues a : ℂ) * (hP.eigenvectorUnitary i a * star (hP.eigenvectorUnitary j a))
  ring

theorem spectral_weights_sum {P : Matrix ι ι ℂ} (hP : IsDensityMatrix P) :
    ∑ a, hP.1.isHermitian.eigenvalues a = 1 := by
  simpa using congrArg Complex.re
    (hP.1.isHermitian.trace_eq_sum_eigenvalues.symm.trans hP.2)

end

section
open scoped BigOperators ComplexOrder MatrixOrder InnerProductSpace
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def spectralFactor {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : Matrix ι ι ℂ :=
  fun i k ↦ (Real.sqrt (hA.isHermitian.eigenvalues k) : ℂ) * hA.isHermitian.eigenvectorUnitary i k

theorem spectralFactor_gram {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    gram (spectralFactor hA) = A := by
  conv_rhs => rw [spectral_pure_decomposition hA.isHermitian]
  ext i j
  simp only [gram,Matrix.mul_apply,Matrix.conjTranspose_apply,spectralFactor,
    star_mul,Matrix.sum_apply,Matrix.smul_apply,pure,Complex.real_smul,
    Complex.star_def,Complex.conj_ofReal]
  apply Finset.sum_congr rfl
  intro k _
  have hs : (Real.sqrt (hA.isHermitian.eigenvalues k) : ℂ)^2 =
      (hA.isHermitian.eigenvalues k : ℂ) := by exact_mod_cast Real.sq_sqrt (hA.eigenvalues_nonneg k)
  calc
    _ = (Real.sqrt (hA.isHermitian.eigenvalues k) : ℂ)^2 *
      (hA.isHermitian.eigenvectorUnitary i k * star (hA.isHermitian.eigenvectorUnitary j k)) := by
        simp only [Complex.star_def]; ring
    _ = _ := by rw [hs]; rfl

end

section
open scoped BigOperators ComplexOrder MatrixOrder InnerProductSpace
open Matrix
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def frobVector (A : Matrix ι κ ℂ) : EuclideanSpace ℂ (ι × κ) :=
  WithLp.toLp 2 (fun ik ↦ A ik.1 ik.2)

theorem mass_eq_sum_normSq (A : Matrix ι κ ℂ) : mass A=∑ i, ∑ k, Complex.normSq (A i k) := by
  simp [mass,gram,Matrix.trace,Matrix.mul_apply,Complex.mul_conj]

theorem frobVector_norm (A : Matrix ι κ ℂ) : ‖frobVector A‖^2=mass A := by
  rw [EuclideanSpace.norm_sq_eq,mass_eq_sum_normSq]
  simp only [Fintype.sum_prod_type,frobVector,PiLp.toLp_apply,Complex.sq_norm]

omit [Fintype ι] [Fintype κ] in
theorem frobVector_add (A B : Matrix ι κ ℂ) : frobVector (A+B)=frobVector A+frobVector B := rfl
omit [Fintype ι] [Fintype κ] in
theorem frobVector_sub (A B : Matrix ι κ ℂ) : frobVector (A-B)=frobVector A-frobVector B := rfl

theorem frobVector_inner (A B : Matrix ι κ ℂ) :
    ⟪frobVector A,frobVector B⟫_ℝ=(Aᴴ*B).trace.re := by
  have hn := norm_add_sq_real (frobVector A) (frobVector B)
  rw [← frobVector_add,frobVector_norm,frobVector_norm,frobVector_norm] at hn
  have hm : mass (A+B)=mass A+mass B+2*(Aᴴ*B).trace.re := by
    rw [mass_eq_sum_normSq,mass_eq_sum_normSq,mass_eq_sum_normSq]
    simp only [Matrix.add_apply,Complex.normSq_add,Finset.sum_add_distrib,← Finset.mul_sum]
    congr 1
    simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.re_sum]
    rw [Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro k _
    simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.star_def]
    ring
  linarith

variable [DecidableEq ι]

def IsProjection (P : Matrix ι ι ℂ) : Prop := P.IsHermitian ∧ P*P=P

omit [DecidableEq ι] in
theorem IsProjection.posSemidef {P : Matrix ι ι ℂ} (hP : IsProjection P) : P.PosSemidef := by
  have h := Matrix.posSemidef_self_mul_conjTranspose P
  rwa [hP.1.eq,hP.2] at h

theorem IsProjection.complement {P : Matrix ι ι ℂ} (hP : IsProjection P) : IsProjection (1-P) := by
  refine ⟨(Matrix.isHermitian_one).sub hP.1, ?_⟩
  rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,hP.2]
  simp

omit [DecidableEq ι] in
theorem projection_orthogonal {P : Matrix ι ι ℂ} (hP : IsProjection P) (A B : Matrix ι κ ℂ) :
    ⟪frobVector (P*A),frobVector (B-P*B)⟫_ℝ=0 := by
  rw [frobVector_inner,Matrix.conjTranspose_mul,hP.1.eq,Matrix.mul_sub]
  have he : Aᴴ*P*(P*B)=Aᴴ*P*B := by
    rw [← Matrix.mul_assoc _ P,Matrix.mul_assoc Aᴴ P P,hP.2]
  rw [he,sub_self,Matrix.trace_zero,Complex.zero_re]

omit [DecidableEq ι] in
theorem projection_mass_decomposition {P : Matrix ι ι ℂ} (hP : IsProjection P) (A : Matrix ι κ ℂ) :
    mass (P*A)+mass (A-P*A)=mass A := by
  have h := norm_add_sq_real (frobVector (P*A)) (frobVector (A-P*A))
  rw [← frobVector_add,projection_orthogonal hP A A,mul_zero,add_zero] at h
  have he : P*A+(A-P*A)=A := by abel
  rw [he,frobVector_norm,frobVector_norm,frobVector_norm] at h
  linarith

omit [DecidableEq ι] in
theorem projection_mass_le {P : Matrix ι ι ℂ} (hP : IsProjection P) (A : Matrix ι κ ℂ) :
    mass (P*A) ≤ mass A := by
  have h := projection_mass_decomposition hP A
  linarith [mass_nonneg (A-P*A)]

end

section
open scoped BigOperators ComplexOrder MatrixOrder InnerProductSpace
open Matrix
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem mass_real_smul (a : ℝ) (A : Matrix ι κ ℂ) : mass (a • A)=a^2*mass A := by
  rw [← frobVector_norm,← frobVector_norm]
  have he : frobVector (a • A)=a • frobVector A := rfl
  rw [he,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]

theorem mass_add (A B : Matrix ι κ ℂ) :
    mass (A+B)=mass A+mass B+2*⟪frobVector A,frobVector B⟫_ℝ := by
  have h := norm_add_sq_real (frobVector A) (frobVector B)
  rw [← frobVector_add,frobVector_norm,frobVector_norm,frobVector_norm] at h
  linarith

theorem mass_sub (A B : Matrix ι κ ℂ) :
    mass (A-B)=mass A+mass B-2*⟪frobVector A,frobVector B⟫_ℝ := by
  have h := norm_sub_sq_real (frobVector A) (frobVector B)
  rw [← frobVector_sub,frobVector_norm,frobVector_norm,frobVector_norm] at h
  linarith

theorem gram_posSemidef (A : Matrix ι κ ℂ) : (gram A).PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose A

theorem gram_trace (A : Matrix ι κ ℂ) : (gram A).trace=(mass A:ℂ) := by
  exact Complex.ext (by rfl) (by simpa using (Complex.nonneg_iff.mp (gram_posSemidef A).trace_nonneg).2.symm)

end

section
open scoped BigOperators ComplexOrder MatrixOrder InnerProductSpace
open Matrix
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem mass_eq_zero (A : Matrix ι κ ℂ) : mass A=0 ↔ A=0 := by
  rw [← frobVector_norm,sq_eq_zero_iff,norm_eq_zero]
  constructor
  · intro h; ext i k; exact congrArg (fun v : EuclideanSpace ℂ (ι × κ) ↦ v (i,k)) h
  · intro h; subst A; rfl

theorem projection_inner {P : Matrix ι ι ℂ} (hP : IsProjection P) (X : Matrix ι κ ℂ) :
    ⟪frobVector X,frobVector (P*X)⟫_ℝ=mass (P*X) := by
  have h := projection_orthogonal hP X X
  rw [frobVector_sub,inner_sub_right,real_inner_self_eq_norm_sq,
    frobVector_norm,real_inner_comm] at h
  linarith

/-- Normalize a successful projection without losing more than twice its failure mass. -/
theorem exists_projected_factor {P : Matrix ι ι ℂ} (hP : IsProjection P)
    (X B : Matrix ι κ ℂ) (hX : mass X=1) (hB : mass B=1) (hPB : P*B=B) :
    ∃ Y : Matrix ι κ ℂ, mass Y=1 ∧ P*Y=Y ∧ mass (X-Y) ≤ 2*(1-mass (P*X)) := by
  let p := mass (P*X)
  have hp0 : 0 ≤ p := mass_nonneg _
  have hp1 : p ≤ 1 := by simpa only [hX] using projection_mass_le hP X
  by_cases hp : p=0
  · refine ⟨B,hB,hPB,?_⟩
    have hz : P*X=0 := (mass_eq_zero _).mp hp
    have hi := projection_orthogonal hP B X
    rw [hPB,hz,sub_zero,real_inner_comm] at hi
    rw [mass_sub,hX,hB,hi]
    change 1+1-2*0 ≤ 2*(1-p)
    rw [hp]; norm_num
  · have hpp : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp)
    have hs : 0 < Real.sqrt p := Real.sqrt_pos.mpr hpp
    let a : ℝ := (Real.sqrt p)⁻¹
    refine ⟨a • (P*X), ?_, ?_, ?_⟩
    · rw [mass_real_smul]
      change (Real.sqrt p)⁻¹^2*p=1
      rw [inv_pow,Real.sq_sqrt hp0,inv_mul_cancel₀ hp]
    · rw [Matrix.mul_smul,← Matrix.mul_assoc,hP.2]
    · rw [mass_sub,mass_real_smul,hX]
      have he : a^2*mass (P*X)=1 := by
        change (Real.sqrt p)⁻¹^2*p=1
        rw [inv_pow,Real.sq_sqrt hp0,inv_mul_cancel₀ hp]
      rw [he]
      change 1+1-2*⟪frobVector X,a • frobVector (P*X)⟫_ℝ ≤ 2*(1-p)
      rw [real_inner_smul_right,projection_inner hP X]
      have hsp : p ≤ Real.sqrt p := by nlinarith [Real.sq_sqrt hp0,(Real.sqrt_nonneg p)]
      have hprod : a*p=Real.sqrt p := by
        dsimp [a]
        calc
          _ = (Real.sqrt p)⁻¹ * (Real.sqrt p*Real.sqrt p) := by congr 1; nlinarith [Real.sq_sqrt hp0]
          _ = _ := by field_simp
      change 1+1-2*(a*p) ≤ 2*(1-p)
      rw [hprod]; linarith

end

section
open scoped BigOperators ComplexOrder MatrixOrder InnerProductSpace
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem trace_product_nonneg {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A*B).trace.re := by
  let L := spectralFactor hB
  have hL : L*Lᴴ=B := spectralFactor_gram hB
  have h := (hA.conjTranspose_mul_mul_same L).trace_nonneg
  rw [Matrix.trace_mul_cycle] at h
  rw [hL] at h
  simpa only [Matrix.trace_mul_comm B A] using (Complex.nonneg_iff.mp h).1

theorem trace_product_mono {P A B : Matrix ι ι ℂ} (hP : P.PosSemidef)
    (hAB : (B-A).PosSemidef) : (P*A).trace.re ≤ (P*B).trace.re := by
  have h := trace_product_nonneg hP hAB
  simpa only [Matrix.mul_sub,Matrix.trace_sub,Complex.sub_re,sub_nonneg] using h

theorem le_one_of_state {A : Matrix ι ι ℂ} (hA : IsDensityMatrix A) : (1-A).PosSemidef := by
  let U := hA.1.isHermitian.eigenvectorUnitary
  let l := hA.1.isHermitian.eigenvalues
  have hl : ∀ i, l i ≤ 1 := by
    intro i
    rw [← spectral_weights_sum hA]
    exact Finset.single_le_sum (fun j _ ↦ hA.1.eigenvalues_nonneg j) (Finset.mem_univ i)
  have hd : (Matrix.diagonal (fun i ↦ ((1-l i:ℝ):ℂ))).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    change (0:ℂ) ≤ ((1-l i:ℝ):ℂ)
    exact_mod_cast sub_nonneg.mpr (hl i)
  have he : 1-A=U.val*Matrix.diagonal (fun i ↦ ((1-l i:ℝ):ℂ))*U.valᴴ := by
    have hs := hA.1.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    have hd' : Matrix.diagonal (fun i ↦ ((1-l i:ℝ):ℂ))=1-Matrix.diagonal (fun i ↦ (l i:ℂ)) := by
      ext i j
      by_cases h : i=j <;> simp [h]
    rw [hd',Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one]
    have hu : U.val*U.valᴴ=1 := by
      change U.val*star U.val=1
      exact Unitary.mul_star_self_of_mem U.prop
    rw [hu]
    exact congrArg (fun M ↦ 1-M) hs
  rw [he]
  exact hd.mul_mul_conjTranspose_same _

theorem state_measurement_prob_le_trace {A D : Matrix ι ι ℂ} (hA : IsDensityMatrix A)
    (hD : D.PosSemidef) : (D*A).trace.re ≤ D.trace.re := by
  simpa only [Matrix.mul_one] using trace_product_mono hD (le_one_of_state hA)

end

end

end QubitAdditivity.Packing
