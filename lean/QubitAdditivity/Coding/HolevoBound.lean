/- Adapted from https://github.com/openai/math (commit 25d68c071b48, folder
lean/OAI/InformationTheory/AmplitudeDamping), files EntropyContinuity, BlockFactors, Naimark,
HolevoInformation. Licensed under the Apache License 2.0; see LICENSE and NOTICE. Changed: imports,
namespaces, the name of the predicate for density matrices, and only the declarations that are used
are kept. -/
module

public import QubitAdditivity.Core
public import QubitAdditivity.Coding.Entropy
public import QubitAdditivity.Coding.Sequential

/-!
# The bound of Holevo for a code, by Naimark's dilation
-/

@[expose] public section

namespace QubitAdditivity.Packing

noncomputable section

section
open scoped BigOperators ComplexOrder MatrixOrder InnerProductSpace
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem shannon_le_log_card [Nonempty ι] (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) : (∑ i, Real.negMulLog (p i)) ≤ Real.log (Fintype.card ι) := by
  let d : ℝ := Fintype.card ι
  have hd : 0 < d := by dsimp [d]; exact_mod_cast (Fintype.card_pos (α := ι))
  have h := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ)
    (w := fun _ : ι ↦ d⁻¹) (p := p)
    (fun _ _ ↦ inv_nonneg.mpr hd.le)
    (by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; exact mul_inv_cancel₀ hd.ne')
    (fun i _ ↦ (show p i ∈ Set.Ici 0 from hp i))
  simp only [smul_eq_mul,← Finset.mul_sum,hs,mul_one,Real.negMulLog,Real.log_inv] at h
  have hh := mul_le_mul_of_nonneg_left h hd.le
  dsimp only [d] at *
  calc
    _ = (Fintype.card ι:ℝ) * ((Fintype.card ι:ℝ)⁻¹ * ∑ i, Real.negMulLog (p i)) := by
      rw [← mul_assoc,mul_inv_cancel₀ hd.ne',one_mul]
    _ ≤ _ := hh
    _ = _ := by field_simp

theorem entropy_le_log_card [Nonempty ι] {A : Matrix ι ι ℂ} (hA : IsDensityMatrix A) :
    entropy A ≤ Real.log (Fintype.card ι) := by
  rw [entropy_eq_sum hA.1.isHermitian]
  exact shannon_le_log_card _ hA.1.eigenvalues_nonneg (spectral_weights_sum hA)

theorem state_normalize_trace {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {t : ℝ}
    (ht : 0 < t) (htr : A.trace=(t:ℂ)) : IsDensityMatrix (t⁻¹ • A) := by
  refine ⟨hA.smul (inv_nonneg.mpr ht.le), ?_⟩
  rw [Matrix.trace_smul,htr]
  simp [Complex.real_smul,ht.ne']

/-- Entropy continuity from a positive common-mixture coupling. -/
theorem entropy_coupling_bound [Nonempty ι] {A B U V : Matrix ι ι ℂ}
    (hA : IsDensityMatrix A) (hB : IsDensityMatrix B) (hU : U.PosSemidef) (hV : V.PosSemidef)
    {t : ℝ} (ht : 0 < t) (htrU : U.trace=(t:ℂ)) (htrV : V.trace=(t:ℂ))
    (heq : A+U=B+V) :
    entropy A-entropy B ≤ t*Real.log (Fintype.card ι)+(1+t)*Real.binEntropy (t/(1+t)) := by
  let a : ℝ := (1+t)⁻¹
  let b : ℝ := t/(1+t)
  have ht1 : 0 < 1+t := by positivity
  have ha : 0 ≤ a := inv_nonneg.mpr ht1.le
  have hb : 0 ≤ b := div_nonneg ht.le ht1.le
  have hab : a+b=1 := by dsimp [a,b]; field_simp
  have hu := state_normalize_trace hU ht htrU
  have hv := state_normalize_trace hV ht htrV
  have he : a • A+b • (t⁻¹ • U)=a • B+b • (t⁻¹ • V) := by
    have hba : b*t⁻¹=a := by dsimp [a,b]; field_simp
    simp only [smul_smul,hba,← smul_add,heq]
  have hlo := concaveOn_entropy.2 hA.1 hu.1 ha hb hab
  have hup := entropy_mixture_upper (fun s : Fin 2 ↦ if s=0 then a else b)
    (fun s : Fin 2 ↦ if s=0 then B else t⁻¹ • V)
    (by intro s; split_ifs <;> assumption)
    (by intro s; split_ifs <;> assumption)
  simp only [Fin.sum_univ_two,ite_true,show (1:Fin 2) ≠ 0 by decide,ite_false] at hup
  rw [he] at hlo
  have hU0 := entropy_nonneg hu
  have hVmax := entropy_le_log_card hv
  have hm := mul_le_mul_of_nonneg_left hVmax hb
  have hh : Real.negMulLog a+Real.negMulLog b=Real.binEntropy b := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    have heab : a=1-b := by linarith
    rw [heab]; ring
  have htotal : a*(entropy A-entropy B) ≤ b*Real.log (Fintype.card ι)+Real.binEntropy b := by
    change a*entropy A+b*entropy (t⁻¹ • U) ≤ _ at hlo
    nlinarith [mul_nonneg hb hU0]
  have hh' := mul_le_mul_of_nonneg_left htotal ht1.le
  dsimp only [a,b] at hh'
  have hc : (1+t)*((1+t)⁻¹*(entropy A-entropy B)) = entropy A-entropy B := by
    rw [← mul_assoc,mul_inv_cancel₀ ht1.ne',one_mul]
  rw [hc,mul_add] at hh'
  have hc' : (1+t)*(t/(1+t)*Real.log (Fintype.card ι))=t*Real.log (Fintype.card ι) := by
    field_simp
  rwa [hc'] at hh'

end

section
open scoped BigOperators ComplexOrder MatrixOrder InnerProductSpace
open Matrix
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable [DecidableEq ι]

/-- Quantitative entropy comparison from close normalized Gram factors. -/
theorem factor_entropy_bound [Nonempty ι] (X Y : Matrix ι κ ℂ)
    (hX : mass X=1) (hY : mass Y=1) {ε : ℝ} (hε : 0 < ε) :
    entropy (gram X)-entropy (gram Y) ≤
      (mass (X-Y)/(4*ε)+ε)*Real.log (Fintype.card ι)+
        (1+mass (X-Y)/(4*ε)+ε)*Real.log 2 := by
  let D := X-Y
  let S := X+Y
  have hDS : ⟪frobVector D,frobVector S⟫_ℝ=0 := by
    dsimp [D,S]
    rw [frobVector_sub,frobVector_add,inner_sub_left,inner_add_right,inner_add_right,
      real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,real_inner_comm (frobVector Y),
      frobVector_norm,frobVector_norm,hX,hY]
    ring
  have hsum : mass D+mass S=4 := by
    dsimp [D,S]; rw [mass_add,mass_sub,hX,hY]; ring
  have hSle : mass S ≤ 4 := by linarith [mass_nonneg D]
  let c : ℝ := (4*ε)⁻¹
  let U : Matrix ι ι ℂ := c • gram (D-ε • S)
  let V : Matrix ι ι ℂ := c • gram (D+ε • S)
  let t : ℝ := c*(mass D+ε^2*mass S)
  have hc : 0 < c := inv_pos.mpr (by positivity)
  have htm : 0 < mass D+ε^2*mass S := by
    have hd := mass_nonneg D
    have hs := mass_nonneg S
    have hes : 0 < ε^2 := sq_pos_of_pos hε
    by_cases hdz : mass D=0
    · have hspos : 0 < mass S := by linarith
      exact add_pos_of_nonneg_of_pos hd (mul_pos hes hspos)
    · exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne hd (Ne.symm hdz)) (mul_nonneg hes.le hs)
  have ht : 0 < t := mul_pos hc htm
  have hin : ⟪frobVector D,frobVector (ε • S)⟫_ℝ=0 := by
    change ⟪frobVector D,ε • frobVector S⟫_ℝ=0
    rw [real_inner_smul_right,hDS,mul_zero]
  have hmU : mass (D-ε • S)=mass D+ε^2*mass S := by rw [mass_sub,mass_real_smul,hin]; ring
  have hmV : mass (D+ε • S)=mass D+ε^2*mass S := by rw [mass_add,mass_real_smul,hin]; ring
  have htrU : U.trace=(t:ℂ) := by
    dsimp [U,t]; rw [Matrix.trace_smul,gram_trace,hmU]; simp [Complex.real_smul]; ring
  have htrV : V.trace=(t:ℂ) := by
    dsimp [V,t]; rw [Matrix.trace_smul,gram_trace,hmV]; simp [Complex.real_smul]; ring
  have hUV : gram X+U=gram Y+V := by
    have hcε : c*(4*ε)=1 := inv_mul_cancel₀ (by positivity)
    ext i j
    simp only [U,V,D,S,gram,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,star_sub,star_add,
      Complex.real_smul,star_mul,Complex.star_def,Complex.conj_ofReal]
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    have hcε' : (c:ℂ)*(4*ε)=1 := by exact_mod_cast hcε
    linear_combination -(X i k*(starRingEnd ℂ) (X j k)-Y i k*(starRingEnd ℂ) (Y j k))*hcε'
  have hA : IsDensityMatrix (gram X) := ⟨gram_posSemidef X, by rw [gram_trace,hX]; norm_num⟩
  have hB : IsDensityMatrix (gram Y) := ⟨gram_posSemidef Y, by rw [gram_trace,hY]; norm_num⟩
  have hb := entropy_coupling_bound hA hB ((gram_posSemidef _).smul hc.le)
    ((gram_posSemidef _).smul hc.le) ht htrU htrV hUV
  have htle : t ≤ mass (X-Y)/(4*ε)+ε := by
    dsimp [t,c,D]
    have haux : ε^2*mass S ≤ ε^2*4 := mul_le_mul_of_nonneg_left hSle (sq_nonneg _)
    have h := mul_le_mul_of_nonneg_left haux (inv_nonneg.mpr (show 0 ≤ 4*ε by positivity))
    have he : (4*ε)⁻¹*(mass (X-Y)+ε^2*4)=mass (X-Y)/(4*ε)+ε := by field_simp
    rw [← he]; nlinarith
  have hlog : 0 ≤ Real.log (Fintype.card ι) := Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := ι))
  have hint : Real.binEntropy (t/(1+t)) ≤ Real.log 2 := Real.binEntropy_le_log_two
  calc
    _ ≤ t*Real.log (Fintype.card ι)+(1+t)*Real.binEntropy (t/(1+t)) := hb
    _ ≤ t*Real.log (Fintype.card ι)+(1+t)*Real.log 2 :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hint (by positivity))
    _ ≤ _ := by
      have h1 := mul_le_mul_of_nonneg_right htle hlog
      have h2 := mul_le_mul_of_nonneg_right htle (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
      nlinarith

end

section

section
open scoped BigOperators ComplexOrder MatrixOrder
open Matrix

section
variable {ι : Type*} {μ : Type*} [Fintype ι] [Fintype μ] [DecidableEq ι] [DecidableEq μ]

def blockUnitary (U : μ → Matrix.unitaryGroup ι ℂ) : Matrix.unitaryGroup (ι × μ) ℂ :=
  ⟨Matrix.blockDiagonal (fun m ↦ U m), by
    constructor
    · change (Matrix.blockDiagonal _)ᴴ*Matrix.blockDiagonal _=1
      rw [Matrix.blockDiagonal_conjTranspose,← Matrix.blockDiagonal_mul]
      simp only [← Matrix.star_eq_conjTranspose,Unitary.coe_star_mul_self]
      exact Matrix.blockDiagonal_one
    · change Matrix.blockDiagonal _*(Matrix.blockDiagonal _)ᴴ=1
      rw [Matrix.blockDiagonal_conjTranspose,← Matrix.blockDiagonal_mul]
      simp only [← Matrix.star_eq_conjTranspose,← Unitary.coe_star,Unitary.coe_mul_star_self]
      exact Matrix.blockDiagonal_one⟩

theorem entropy_blockDiagonal (A : μ → Matrix ι ι ℂ) (hA : ∀ m, (A m).IsHermitian) :
    entropy (Matrix.blockDiagonal A)=∑ m, entropy (A m) := by
  let U := blockUnitary (fun m ↦ (hA m).eigenvectorUnitary)
  let d : ι × μ → ℝ := fun im ↦ (hA im.2).eigenvalues im.1
  have he : Matrix.blockDiagonal A=Unitary.conjStarAlgAut ℂ _ U (Matrix.diagonal (fun im ↦ (d im:ℂ))) := by
    rw [Unitary.conjStarAlgAut_apply]
    change Matrix.blockDiagonal A=Matrix.blockDiagonal _*Matrix.diagonal _*(Matrix.blockDiagonal _)ᴴ
    dsimp only [d]
    rw [← Matrix.blockDiagonal_diagonal (fun m i ↦ ((hA m).eigenvalues i:ℂ)),Matrix.blockDiagonal_conjTranspose,
      ← Matrix.blockDiagonal_mul,← Matrix.blockDiagonal_mul]
    congr 1; funext m
    exact (hA m).spectral_theorem
  have hh : (Matrix.diagonal (fun im ↦ (d im:ℂ))).IsHermitian := by
    apply Matrix.isHermitian_diagonal_iff.mpr
    intro im; exact Complex.conj_ofReal _
  rw [he,entropy_unitary_conj U hh,entropy_diagonal,Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  exact (entropy_eq_sum (hA m)).symm

end

variable {ι : Type*} {κ : Type*} {μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
  [DecidableEq ι] [DecidableEq μ]

def blockProjection (m : μ) : Matrix (ι × μ) (ι × μ) ℂ :=
  Matrix.diagonal (fun im ↦ if im.2=m then 1 else 0)

def blockInjection (m : μ) : Matrix (ι × μ) ι ℂ :=
  fun ia j ↦ if ia.2=m then if ia.1=j then 1 else 0 else 0

theorem blockProjection_isProjection (m : μ) : IsProjection (blockProjection (ι := ι) m) := by
  constructor
  · apply Matrix.isHermitian_diagonal_iff.mpr
    intro im; split_ifs <;> simp
  · rw [blockProjection,Matrix.diagonal_mul_diagonal]
    congr 1; funext im; split_ifs <;> simp

omit [Fintype κ] in
theorem blockProjection_mul (m : μ) (X : Matrix (ι × μ) κ ℂ) (ia : ι × μ) (j : κ) :
    (blockProjection (ι := ι) m*X) ia j=if ia.2=m then X ia j else 0 := by
  simp [blockProjection,Matrix.diagonal_mul]

omit [Fintype κ] [Fintype μ] in
theorem blockInjection_mul (m : μ) (X : Matrix ι κ ℂ) (ia : ι × μ) (j : κ) :
    (blockInjection (ι := ι) m*X) ia j=if ia.2=m then X ia.1 j else 0 := by
  simp [blockInjection,Matrix.mul_apply,ite_mul]

theorem blockInjection_isometry (m : μ) :
    (blockInjection (ι := ι) m)ᴴ*blockInjection (ι := ι) m=1 := by
  ext i j
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.conjTranspose_apply,blockInjection]
  simp [Matrix.one_apply,eq_comm]

omit [Fintype κ] in
theorem blockProjection_range {m : μ} {X : Matrix (ι × μ) κ ℂ}
    (hX : blockProjection (ι := ι) m*X=X) : blockInjection (ι := ι) m*(show Matrix ι κ ℂ from fun i j ↦ X (i,m) j)=X := by
  ext ia j
  have h := congrArg (fun A : Matrix (ι × μ) κ ℂ ↦ A ia j) hX
  rw [blockProjection_mul] at h
  rw [blockInjection_mul]
  split_ifs with hm
  · cases ia with | mk i a => change a=m at hm; subst a; rfl
  · simpa only [ite_eq_right hm] using h

theorem mass_isometry {ρ : Type*} [Fintype ρ] (W : Matrix ρ ι ℂ)
    (hW : Wᴴ*W=1) (X : Matrix ι κ ℂ) : mass (W*X)=mass X := by
  dsimp [mass,gram]
  rw [Matrix.conjTranspose_mul,Matrix.trace_mul_comm]
  have h : Xᴴ*Wᴴ*(W*X)=Xᴴ*X := by
    rw [← Matrix.mul_assoc _ W,Matrix.mul_assoc Xᴴ, hW,Matrix.mul_one]
  rw [h,Matrix.trace_mul_comm]

theorem entropy_gram_isometry {ρ : Type*} [Fintype ρ] [DecidableEq ρ] [DecidableEq κ]
    (W : Matrix ρ ι ℂ) (hW : Wᴴ*W=1) (X : Matrix ι κ ℂ) :
    entropy (gram (W*X))=entropy (gram X) := by
  change entropy ((W*X)*(W*X)ᴴ)=entropy (X*Xᴴ)
  rw [entropy_mul_conjTranspose,entropy_mul_conjTranspose X,Matrix.conjTranspose_mul]
  congr 1
  rw [← Matrix.mul_assoc _ W,Matrix.mul_assoc Xᴴ,hW,Matrix.mul_one]

theorem block_factor_entropy [DecidableEq κ] (m : μ) (X : Matrix ι κ ℂ) :
    entropy (gram (blockInjection (ι := ι) m*X))=entropy (gram X) :=
  entropy_gram_isometry _ (blockInjection_isometry m) X

omit [Fintype μ] in
theorem gram_blockInjection (m : μ) (X : Matrix ι κ ℂ) (ia jb : ι × μ) :
    gram (blockInjection (ι := ι) m*X) ia jb=
      if ia.2=m ∧ jb.2=m then gram X ia.1 jb.1 else 0 := by
  change (∑ k, (blockInjection (ι := ι) m*X) ia k*star ((blockInjection (ι := ι) m*X) jb k)) = _
  simp only [blockInjection_mul]
  by_cases hi : ia.2=m <;> by_cases hj : jb.2=m <;>
    simp [hi,hj,gram,Matrix.mul_apply,Matrix.conjTranspose_apply]

end

open scoped BigOperators ComplexOrder MatrixOrder
end

section

section
open scoped BigOperators ComplexOrder MatrixOrder
open Matrix
variable {ι : Type*} {μ : Type*} [Fintype ι] [Fintype μ] [DecidableEq ι] [DecidableEq μ]

def naimark (D : μ → Matrix ι ι ℂ) (hD : ∀ m, (D m).PosSemidef) : Matrix (ι × μ) ι ℂ :=
  fun im j ↦ star (spectralFactor (hD im.2) j im.1)

omit [DecidableEq μ] in
theorem naimark_isometry (D : μ → Matrix ι ι ℂ) (hD : ∀ m, (D m).PosSemidef)
    (hDs : ∑ m, D m=1) : (naimark D hD)ᴴ*naimark D hD=1 := by
  rw [← hDs]
  ext i j
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.conjTranspose_apply,naimark,star_star,
    Matrix.sum_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  exact congrArg (fun A : Matrix ι ι ℂ ↦ A i j) (spectralFactor_gram (hD m))

theorem naimark_block (D : μ → Matrix ι ι ℂ) (hD : ∀ m, (D m).PosSemidef)
    (X : Matrix ι ι ℂ) (m : μ) :
    blockProjection (ι := ι) m*(naimark D hD*X)=
      blockInjection (ι := ι) m*((spectralFactor (hD m))ᴴ*X) := by
  ext im j
  rw [blockProjection_mul,blockInjection_mul]
  split_ifs with h
  · simp only [Matrix.mul_apply,naimark,h,Matrix.conjTranspose_apply]
  · rfl

theorem naimark_success (D : μ → Matrix ι ι ℂ) (hD : ∀ m, (D m).PosSemidef)
    (X : Matrix ι ι ℂ) (m : μ) :
    mass (blockProjection (ι := ι) m*(naimark D hD*X))=(D m*gram X).trace.re := by
  rw [naimark_block,mass_isometry _ (blockInjection_isometry m)]
  dsimp only [mass,gram]
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.trace_mul_cycle]
  have hF : spectralFactor (hD m)*(spectralFactor (hD m))ᴴ=D m := spectralFactor_gram (hD m)
  rw [Matrix.mul_assoc Xᴴ (spectralFactor (hD m)) _,hF,Matrix.trace_mul_cycle,Matrix.trace_mul_comm (X*Xᴴ)]

theorem blockProjection_injection (m : μ) (X : Matrix ι ι ℂ) :
    blockProjection (ι := ι) m*(blockInjection (ι := ι) m*X)=blockInjection (ι := ι) m*X := by
  ext im j
  rw [blockProjection_mul,blockInjection_mul]
  split_ifs <;> rfl

/-- Approximate orthogonalization of well decoded states in a Naimark dilation. -/
theorem exists_orthogonal_factors (A D : μ → Matrix ι ι ℂ)
    (hA : ∀ m, IsDensityMatrix (A m)) (hD : ∀ m, (D m).PosSemidef) (hDs : ∑ m, D m=1) :
    ∃ Y : μ → Matrix (ι × μ) ι ℂ,
      (∀ m, mass (Y m)=1) ∧ (∀ m, blockProjection (ι := ι) m*Y m=Y m) ∧
      (∀ m, mass (naimark D hD*spectralFactor (hA m).1-Y m) ≤ 2*(1-(D m*A m).trace.re)) := by
  have hm (m : μ) : mass (spectralFactor (hA m).1)=1 := by
    dsimp [mass]
    rw [spectralFactor_gram,(hA m).2,Complex.one_re]
  have hy (m : μ) := exists_projected_factor (blockProjection_isProjection m)
    (naimark D hD*spectralFactor (hA m).1) (blockInjection (ι := ι) m*spectralFactor (hA m).1)
    (by rw [mass_isometry _ (naimark_isometry D hD hDs),hm])
    (by rw [mass_isometry _ (blockInjection_isometry m),hm])
    (blockProjection_injection m _)
  choose Y hY hPY hd using hy
  refine ⟨Y,hY,hPY,fun m ↦ ?_⟩
  simpa only [naimark_success,spectralFactor_gram] using hd m

end

open scoped BigOperators ComplexOrder MatrixOrder
open Matrix
variable {ι : Type*} {κ : Type*} {μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]

def concatenate (w : μ → ℝ) (X : μ → Matrix ι κ ℂ) : Matrix ι (μ × κ) ℂ :=
  fun i mk ↦ (Real.sqrt (w mk.1):ℂ)*X mk.1 i mk.2

omit [Fintype ι] in
theorem gram_concatenate (w : μ → ℝ) (X : μ → Matrix ι κ ℂ) (hw : ∀ m, 0 ≤ w m) :
    gram (concatenate w X)=∑ m, w m • gram (X m) := by
  ext i j
  simp only [gram,Matrix.mul_apply,Matrix.conjTranspose_apply,concatenate,
    Fintype.sum_prod_type,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,
    star_mul,Complex.star_def,Complex.conj_ofReal,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro k _
  have hs : (Real.sqrt (w m):ℂ)^2=(w m:ℂ) := by exact_mod_cast Real.sq_sqrt (hw m)
  linear_combination X m i k*(starRingEnd ℂ) (X m j k)*hs

theorem mass_concatenate (w : μ → ℝ) (X : μ → Matrix ι κ ℂ) (hw : ∀ m, 0 ≤ w m) :
    mass (concatenate w X)=∑ m, w m*mass (X m) := by
  simp only [mass,gram_concatenate w X hw,Matrix.trace_sum,Matrix.trace_smul,
    Complex.re_sum,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]

omit [Fintype ι] [Fintype κ] [Fintype μ] in
theorem concatenate_sub (w : μ → ℝ) (X Y : μ → Matrix ι κ ℂ) :
    concatenate w X-concatenate w Y=concatenate w (fun m ↦ X m-Y m) := by
  ext i mk
  simp [concatenate,mul_sub]

theorem concatenate_mass_one (w : μ → ℝ) (X : μ → Matrix ι κ ℂ)
    (hw : ∀ m, 0 ≤ w m) (hws : ∑ m, w m=1) (hX : ∀ m, mass (X m)=1) :
    mass (concatenate w X)=1 := by
  rw [mass_concatenate w X hw]
  simp only [hX,mul_one,hws]

variable [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]

theorem orthogonal_factor_entropy (w : μ → ℝ) (Y : μ → Matrix (ι × μ) κ ℂ)
    (hY : ∀ m, mass (Y m)=1) (hPY : ∀ m, blockProjection (ι := ι) m*Y m=Y m) :
    entropy (∑ m, w m • gram (Y m))=
      ∑ m, (w m*entropy (gram (Y m))+Real.negMulLog (w m)) := by
  let Z : μ → Matrix ι κ ℂ := fun m i k ↦ Y m (i,m) k
  have hZ (m : μ) : blockInjection (ι := ι) m*Z m=Y m := blockProjection_range (hPY m)
  have hmZ (m : μ) : mass (Z m)=1 := by
    rw [← mass_isometry _ (blockInjection_isometry m),hZ,hY]
  have he : (∑ m, w m • gram (Y m))=Matrix.blockDiagonal (fun m ↦ w m • gram (Z m)) := by
    ext ia jb
    simp only [Matrix.sum_apply,Matrix.smul_apply,← hZ,gram_blockInjection,Matrix.blockDiagonal_apply]
    by_cases h : ia.2=jb.2
    · simp only [h,and_self]
      simp
    · have hf (m : μ) : ¬(ia.2=m ∧ jb.2=m) := by intro hm; exact h (hm.1.trans hm.2.symm)
      simp [hf,h]
  rw [he,entropy_blockDiagonal _ (fun m ↦ (gram_posSemidef (Z m)).isHermitian.smul (IsSelfAdjoint.all (w m)))]
  apply Finset.sum_congr rfl
  intro m _
  rw [entropy_smul _ (gram_posSemidef (Z m)).isHermitian,gram_trace,hmZ]
  simp only [Complex.ofReal_one,Complex.one_re,mul_one]
  rw [← hZ,block_factor_entropy]

end

section

section
open scoped BigOperators ComplexOrder MatrixOrder
open Matrix

def factorError (ε d : ℝ) (D : ℕ) : ℝ :=
  (d/(4*ε)+ε)*Real.log D+(1+d/(4*ε)+ε)*Real.log 2

theorem factorError_mono {ε d e : ℝ} {D : ℕ} (hε : 0 < ε) (hD : 0 < D) (hde : d ≤ e) :
    factorError ε d D ≤ factorError ε e D := by
  have hd := div_le_div_of_nonneg_right hde (show 0 ≤ 4*ε by positivity)
  have hlog : 0 ≤ Real.log D := Real.log_nonneg (by exact_mod_cast hD)
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  dsimp [factorError]
  exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) hlog)
    (mul_le_mul_of_nonneg_right (by linarith) hlog2)

theorem factorError_average {μ : Type*} [Fintype μ] (ε : ℝ) (D : ℕ)
    (w d : μ → ℝ) (hws : ∑ m, w m=1) :
    (∑ m, w m*factorError ε (d m) D)=factorError ε (∑ m, w m*d m) D := by
  let c := (Real.log D+Real.log 2)/(4*ε)
  let v := ε*Real.log D+(1+ε)*Real.log 2
  have he (x : ℝ) : factorError ε x D=x*c+v := by dsimp [factorError,c,v]; ring
  simp only [he,mul_add,← mul_assoc,Finset.sum_add_distrib,← Finset.sum_mul,hws,one_mul]

variable {ι : Type*} {κ : Type*} {μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] [Nonempty ι] [Nonempty μ]

theorem orthogonal_cq_bound (w : μ → ℝ) (hw : ∀ m, 0 ≤ w m) (hws : ∑ m, w m=1)
    (X Y : μ → Matrix (ι × μ) κ ℂ) (hX : ∀ m, mass (X m)=1) (hY : ∀ m, mass (Y m)=1)
    (hPY : ∀ m, blockProjection (ι := ι) m*Y m=Y m) {ε : ℝ} (hε : 0 < ε) :
    (∑ m, Real.negMulLog (w m)) ≤
      entropy (gram (concatenate w X))-(∑ m, w m*entropy (gram (X m)))+
        2*factorError ε (∑ m, w m*mass (X m-Y m)) (Fintype.card (ι × μ)) := by
  have havg := factor_entropy_bound (concatenate w Y) (concatenate w X)
    (concatenate_mass_one w Y hw hws hY) (concatenate_mass_one w X hw hws hX) hε
  have hmn : mass (concatenate w Y-concatenate w X)=∑ m, w m*mass (X m-Y m) := by
    rw [concatenate_sub,mass_concatenate w _ hw]
    apply Finset.sum_congr rfl
    intro m _
    congr 1
    rw [mass_sub,mass_sub,real_inner_comm]
    ring
  rw [hmn] at havg
  change entropy (gram (concatenate w Y))-entropy (gram (concatenate w X)) ≤
    factorError ε (∑ m, w m*mass (X m-Y m)) (Fintype.card (ι × μ)) at havg
  have hind := Finset.sum_le_sum (s := Finset.univ) (fun m _ ↦
    mul_le_mul_of_nonneg_left (factor_entropy_bound (X m) (Y m) (hX m) (hY m) hε) (hw m))
  change (∑ m, w m*(entropy (gram (X m))-entropy (gram (Y m)))) ≤
    (∑ m, w m*factorError ε (mass (X m-Y m)) (Fintype.card (ι × μ))) at hind
  rw [factorError_average ε _ w _ hws] at hind
  simp only [mul_sub,Finset.sum_sub_distrib] at hind
  rw [gram_concatenate w Y hw,orthogonal_factor_entropy w Y hY hPY,Finset.sum_add_distrib] at havg
  linarith

end

open scoped BigOperators ComplexOrder MatrixOrder
open Matrix
variable {ι : Type*} {μ : Type*} [Fintype ι] [Fintype μ] [DecidableEq ι] [DecidableEq μ]
  [Nonempty ι] [Nonempty μ]

def uniformWeight (μ : Type*) [Fintype μ] (_ : μ) : ℝ := (Fintype.card μ : ℝ)⁻¹

omit [DecidableEq μ] in
theorem uniformWeight_nonneg (m : μ) : 0 ≤ uniformWeight μ m := by
  dsimp [uniformWeight]; positivity

omit [DecidableEq μ] in
theorem uniformWeight_sum : (∑ m : μ, uniformWeight μ m)=1 := by
  simp only [uniformWeight,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_inv_cancel₀ (by exact_mod_cast (Fintype.card_pos (α := μ)).ne')

omit [DecidableEq μ] in
theorem uniformWeight_entropy : (∑ m : μ, Real.negMulLog (uniformWeight μ m))=Real.log (Fintype.card μ) := by
  have hc : (Fintype.card μ : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := μ)).ne'
  simp only [uniformWeight,Real.negMulLog,Real.log_inv,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  field_simp

theorem cq_decoding_entropy_bound (A D : μ → Matrix ι ι ℂ)
    (hA : ∀ m, IsDensityMatrix (A m)) (hD : ∀ m, (D m).PosSemidef) (hDs : ∑ m, D m=1)
    {ε : ℝ} (hε : 0 < ε) :
    Real.log (Fintype.card μ) ≤
      entropy (∑ m, uniformWeight μ m • A m)-(∑ m, uniformWeight μ m*entropy (A m))+
      2*factorError ε (2*(1-∑ m, uniformWeight μ m*(D m*A m).trace.re)) (Fintype.card (ι × μ)) := by
  let W := naimark D hD
  let F := fun m ↦ spectralFactor (hA m).1
  let X := fun m ↦ W*F m
  have hW : Wᴴ*W=1 := naimark_isometry D hD hDs
  have hF (m : μ) : mass (F m)=1 := by dsimp [F,mass]; rw [spectralFactor_gram,(hA m).2]; rfl
  have hX (m : μ) : mass (X m)=1 := by rw [mass_isometry W hW,hF]
  obtain ⟨Y,hY,hPY,hd⟩ := exists_orthogonal_factors A D hA hD hDs
  have hb := orthogonal_cq_bound (uniformWeight μ) uniformWeight_nonneg uniformWeight_sum X Y hX hY hPY hε
  rw [uniformWeight_entropy] at hb
  have hc : concatenate (uniformWeight μ) X=W*concatenate (uniformWeight μ) F := by
    ext i mk
    dsimp [concatenate,X]
    simp only [Matrix.mul_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [concatenate]
    ring
  have hi (m : μ) : entropy (gram (X m))=entropy (A m) := by
    rw [entropy_gram_isometry W hW,spectralFactor_gram]
  have ha : entropy (gram (concatenate (uniformWeight μ) X))=
      entropy (∑ m, uniformWeight μ m • A m) := by
    rw [hc,entropy_gram_isometry W hW,gram_concatenate _ _ uniformWeight_nonneg]
    simp only [F,spectralFactor_gram]
  rw [ha] at hb
  simp only [hi] at hb
  have hd' : (∑ m, uniformWeight μ m*mass (X m-Y m)) ≤
      2*(1-∑ m, uniformWeight μ m*(D m*A m).trace.re) := by
    calc
      _ ≤ ∑ m, uniformWeight μ m*(2*(1-(D m*A m).trace.re)) :=
        Finset.sum_le_sum (fun m _ ↦ mul_le_mul_of_nonneg_left (hd m) (uniformWeight_nonneg m))
      _ = _ := by
        simp only [mul_sub,mul_one,Finset.sum_sub_distrib,← Finset.mul_sum,
          show ∀ a b : ℝ, a*(2*b)=2*(a*b) by intros; ring,← Finset.sum_mul,uniformWeight_sum]
        ring
  exact hb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (factorError_mono hε (Fintype.card_pos (α := ι × μ)) hd') (by norm_num)))

end

end

end QubitAdditivity.Packing
