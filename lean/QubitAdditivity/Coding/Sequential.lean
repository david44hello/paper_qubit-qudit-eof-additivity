/- Adapted from https://github.com/openai/math (commit 25d68c071b48, folder
lean/OAI/InformationTheory/AmplitudeDamping), files SequentialProjections, SequentialMatrices,
TypicalProjectors, SequentialDecoder. Licensed under the Apache License 2.0; see LICENSE and NOTICE.
Changed: imports, namespaces, the name of the predicate for density matrices, and only the
declarations that are used are kept. -/
module

public import QubitAdditivity.Core
public import QubitAdditivity.Coding.Projections

/-!
# The sequential decoder

Projections are tried one after the other. The error is at most a sum of traces.
-/

@[expose] public section

namespace QubitAdditivity.Packing

noncomputable section

section
open scoped BigOperators InnerProductSpace

/-- The elementary sequential-projector union bound. -/
theorem sequential_union_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : ℕ → E → E) (hP : ∀ i x y, ⟪P i x, y-P i y⟫_ℝ = 0)
    (u : ℕ → E) (hu : ∀ i, u (i+1)=P i (u i)) (n : ℕ) :
    ‖u 0‖^2-‖u n‖^2 ≤ 4 * ∑ i ∈ Finset.range n, ‖u 0-P i (u 0)‖^2 := by
  let d : ℕ → E := fun i ↦ u i-u (i+1)
  have hi (i : ℕ) : ⟪P i (u 0), d i⟫_ℝ=0 := by
    dsimp [d]; rw [hu]; exact hP i _ _
  have hd (i : ℕ) : ‖d i‖^2=‖u i‖^2-‖u (i+1)‖^2 := by
    have horth : ⟪u (i+1),d i⟫_ℝ=0 := by dsimp only [d]; rw [hu]; exact hP i _ _
    have he : u i=u (i+1)+d i := by dsimp [d]; abel
    rw [he,norm_add_sq_real,horth]
    ring
  have hsum : (∑ i ∈ Finset.range n, ‖d i‖^2) = ‖u 0‖^2-‖u n‖^2 := by
    simp_rw [hd]
    exact Finset.sum_range_sub' (fun i ↦ ‖u i‖^2) n
  have hdsum : (∑ i ∈ Finset.range n, d i)=u 0-u n :=
    Finset.sum_range_sub' u n
  have hin : ⟪u 0,u 0-u n⟫_ℝ = ∑ i ∈ Finset.range n, ⟪u 0-P i (u 0),d i⟫_ℝ := by
    rw [← hdsum,inner_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [inner_sub_left,hi,sub_zero]
  let a : ℝ := ∑ i ∈ Finset.range n, ‖u 0-P i (u 0)‖*‖d i‖
  have ha0 : 0 ≤ a := Finset.sum_nonneg (fun i _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hia : ⟪u 0,u 0-u n⟫_ℝ ≤ a := by
    rw [hin]
    exact Finset.sum_le_sum (fun i _ ↦ real_inner_le_norm _ _)
  have henergy : ‖u 0‖^2-‖u n‖^2 ≤ 2*a := by
    have he := norm_sub_sq_real (u 0) (u n)
    have hh : ⟪u 0,u 0-u n⟫_ℝ = ‖u 0‖^2-⟪u 0,u n⟫_ℝ := by
      rw [inner_sub_right,real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ‖u 0-u n‖]
  have hc : a^2 ≤ (∑ i ∈ Finset.range n, ‖u 0-P i (u 0)‖^2)*
      (‖u 0‖^2-‖u n‖^2) := by
    rw [← hsum]
    exact Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) _ _
  have hS0 : 0 ≤ ‖u 0‖^2-‖u n‖^2 := by
    rw [← hsum]; exact Finset.sum_nonneg (fun i _ ↦ sq_nonneg _)
  by_cases hS : ‖u 0‖^2-‖u n‖^2=0
  · rw [hS]; positivity
  · have hSpos : 0 < ‖u 0‖^2-‖u n‖^2 := lt_of_le_of_ne hS0 (Ne.symm hS)
    have hsquare : (‖u 0‖^2-‖u n‖^2)^2 ≤ 4*a^2 := by nlinarith
    nlinarith

end

section
open scoped BigOperators ComplexOrder MatrixOrder InnerProductSpace
open Matrix
variable {ι : Type*} {κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

def projectionAction (P : Matrix ι ι ℂ) (v : EuclideanSpace ℂ (ι × κ)) :
    EuclideanSpace ℂ (ι × κ) := frobVector (P*(show Matrix ι κ ℂ from fun i k ↦ v (i,k)))

omit [Fintype κ] [DecidableEq ι] in
theorem projectionAction_frob (P : Matrix ι ι ℂ) (X : Matrix ι κ ℂ) :
    projectionAction P (frobVector X)=frobVector (P*X) := rfl

omit [DecidableEq ι] in
theorem projectionAction_orthogonal {P : Matrix ι ι ℂ} (hP : IsProjection P)
    (v w : EuclideanSpace ℂ (ι × κ)) :
    ⟪projectionAction P v,w-projectionAction P w⟫_ℝ=0 := by
  exact projection_orthogonal hP (fun i k ↦ v (i,k)) (fun i k ↦ w (i,k))

omit [DecidableEq ι] in
theorem matrix_sequential_union_bound (P : ℕ → Matrix ι ι ℂ) (hP : ∀ i, IsProjection (P i))
    (X : ℕ → Matrix ι κ ℂ) (hX : ∀ i, X (i+1)=P i*X i) (n : ℕ) :
    mass (X 0)-mass (X n) ≤ 4*∑ i ∈ Finset.range n, mass (X 0-P i*X 0) := by
  have h := sequential_union_bound (fun i ↦ projectionAction (P i))
    (fun i ↦ projectionAction_orthogonal (hP i)) (fun i ↦ frobVector (X i))
    (fun i ↦ by rw [hX]; rfl) n
  simpa only [projectionAction_frob,← frobVector_sub,frobVector_norm] using h

def rejectProduct (Q : ℕ → Matrix ι ι ℂ) : ℕ → Matrix ι ι ℂ
  | 0 => 1
  | k+1 => (1-Q k)*rejectProduct Q k

theorem rejectProduct_loss (Q : ℕ → Matrix ι ι ℂ) (hQ : ∀ k, IsProjection (Q k)) (k : ℕ) :
    (rejectProduct Q k)ᴴ*rejectProduct Q k-
      (rejectProduct Q (k+1))ᴴ*rejectProduct Q (k+1)=
      (rejectProduct Q k)ᴴ*Q k*rejectProduct Q k := by
  rw [rejectProduct,Matrix.conjTranspose_mul,(hQ k).complement.1.eq]
  have he : (rejectProduct Q k)ᴴ*(1-Q k)*((1-Q k)*rejectProduct Q k)=
      (rejectProduct Q k)ᴴ*(1-Q k)*rejectProduct Q k := by
    rw [← Matrix.mul_assoc _ (1-Q k),Matrix.mul_assoc (rejectProduct Q k)ᴴ,
      (hQ k).complement.2]
  rw [he,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul]
  abel

theorem rejectProduct_sum (Q : ℕ → Matrix ι ι ℂ) (hQ : ∀ k, IsProjection (Q k)) (n : ℕ) :
    (∑ k ∈ Finset.range n, (rejectProduct Q k)ᴴ*Q k*rejectProduct Q k)=
      1-(rejectProduct Q n)ᴴ*rejectProduct Q n := by
  simp_rw [← rejectProduct_loss Q hQ]
  rw [Finset.sum_range_sub']
  simp [rejectProduct]

theorem sequential_projector_success (Q : ℕ → Matrix ι ι ℂ)
    (hQ : ∀ k, IsProjection (Q k)) (Y : Matrix ι κ ℂ) (m : ℕ) :
    mass Y-mass (Q m*rejectProduct Q m*Y) ≤
      4*(mass (Y-Q m*Y)+∑ j ∈ Finset.range m, mass (Q j*Y)) := by
  let P : ℕ → Matrix ι ι ℂ := fun k ↦ if k=m then Q m else 1-Q k
  have hp (k : ℕ) : IsProjection (P k) := by
    dsimp [P]; split_ifs
    · exact hQ m
    · exact (hQ k).complement
  -- Only the first m+1 recurrence steps matter; use a genuine recursively defined sequence.
  let Z : ℕ → Matrix ι κ ℂ := fun k ↦ Nat.rec Y (fun j A ↦ P j*A) k
  have hz (k : ℕ) : Z (k+1)=P k*Z k := rfl
  have hZ (k : ℕ) (hk : k ≤ m) : Z k=rejectProduct Q k*Y := by
    induction k with
    | zero => simp [Z,rejectProduct]
    | succ k ih =>
      rw [hz,ih (by omega)]
      have hkm : k ≠ m := by omega
      simp only [P,ite_eq_right hkm,rejectProduct,Matrix.mul_assoc]
  have hZend : Z (m+1)=Q m*rejectProduct Q m*Y := by
    rw [hz,hZ m le_rfl]; simp only [P,ite_eq_left rfl,Matrix.mul_assoc]
  have h := matrix_sequential_union_bound P hp Z hz (m+1)
  have hZ0 : Z 0=Y := rfl
  rw [hZ0,hZend,Finset.sum_range_succ] at h
  have hs : (∑ j ∈ Finset.range m, mass (Y-P j*Y))=∑ j ∈ Finset.range m, mass (Q j*Y) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hjm : j ≠ m := by have := Finset.mem_range.mp hj; omega
    simp only [P,ite_eq_right hjm,Matrix.sub_mul,Matrix.one_mul,sub_sub_cancel]
  rw [hs] at h
  simpa only [P,ite_eq_left rfl,add_comm] using h

omit [DecidableEq ι] in
theorem mass_triangle_sq (X Y : Matrix ι κ ℂ) : mass (X+Y) ≤ 2*mass X+2*mass Y := by
  have h := norm_sub_sq_real (frobVector X) (frobVector Y)
  rw [mass_add,← frobVector_norm X,← frobVector_norm Y]
  nlinarith [sq_nonneg ‖frobVector X-frobVector Y‖]

theorem projected_self_failure {P Q : Matrix ι ι ℂ} (hQ : IsProjection Q)
    (F : Matrix ι κ ℂ) : mass (P*F-Q*(P*F)) ≤ 2*mass (F-Q*F)+2*mass (F-P*F) := by
  have he : P*F-Q*(P*F)=(F-Q*F)+(-(1-Q)*(F-P*F)) := by
    simp only [Matrix.neg_mul,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub]
    abel
  rw [he]
  have hb := mass_triangle_sq (F-Q*F) (-(1-Q)*(F-P*F))
  have hn : mass (-(1-Q)*(F-P*F))=mass ((1-Q)*(F-P*F)) := by
    rw [Matrix.neg_mul,← neg_one_smul ℝ ((1-Q)*(F-P*F)),mass_real_smul]
    norm_num
  rw [hn] at hb
  have hc := projection_mass_le hQ.complement (F-P*F)
  linarith

end

section
open scoped BigOperators ComplexOrder MatrixOrder InnerProductSpace
open Matrix

theorem projection_gram_mass {ι : Type*} {κ : Type*} [Fintype ι] [Fintype κ]
    {P : Matrix ι ι ℂ} (hP : IsProjection P) (F : Matrix ι κ ℂ) :
    mass (P*F)=(P*gram F).trace.re := by
  rw [← projection_inner hP F,frobVector_inner]
  dsimp [gram]
  rw [← Matrix.mul_assoc,Matrix.trace_mul_cycle,Matrix.trace_mul_comm (F*Fᴴ)]

end

section
open scoped BigOperators ComplexOrder MatrixOrder
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def finiteProjectors {M : ℕ} (Q : Fin M → Matrix ι ι ℂ) (k : ℕ) : Matrix ι ι ℂ :=
  if h : k<M then Q ⟨k,h⟩ else 0

omit [DecidableEq ι] in
theorem finiteProjectors_projection {M : ℕ} (Q : Fin M → Matrix ι ι ℂ)
    (hQ : ∀ m, IsProjection (Q m)) (k : ℕ) : IsProjection (finiteProjectors Q k) := by
  dsimp [finiteProjectors]
  split_ifs with h
  · exact hQ _
  · exact ⟨Matrix.isHermitian_zero, Matrix.zero_mul _⟩

omit [Fintype ι] [DecidableEq ι] in
theorem finiteProjectors_apply {M : ℕ} (Q : Fin M → Matrix ι ι ℂ) (m : Fin M) :
    finiteProjectors Q m=Q m := by simp [finiteProjectors,m.isLt]

def sequentialMeasurement {M : ℕ} (P : Matrix ι ι ℂ) (Q : Fin M → Matrix ι ι ℂ)
    (m : Fin M) : Matrix ι ι ℂ :=
  (rejectProduct (finiteProjectors Q) m*P)ᴴ*Q m*(rejectProduct (finiteProjectors Q) m*P)

theorem sequentialMeasurement_pos {M : ℕ} (P : Matrix ι ι ℂ) (Q : Fin M → Matrix ι ι ℂ)
    (hQ : ∀ m, IsProjection (Q m)) (m : Fin M) : (sequentialMeasurement P Q m).PosSemidef :=
  (hQ m).posSemidef.conjTranspose_mul_mul_same _

theorem sequentialMeasurement_sum {M : ℕ} (P : Matrix ι ι ℂ) (hP : IsProjection P)
    (Q : Fin M → Matrix ι ι ℂ) (hQ : ∀ m, IsProjection (Q m)) :
    (∑ m, sequentialMeasurement P Q m)=
      P-P*(rejectProduct (finiteProjectors Q) M)ᴴ*rejectProduct (finiteProjectors Q) M*P := by
  let R := rejectProduct (finiteProjectors Q)
  have he : (∑ m, sequentialMeasurement P Q m)=
      P*(∑ m : Fin M, (R m)ᴴ*finiteProjectors Q m*R m)*P := by
    simp only [Matrix.mul_sum,Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro m _
    rw [finiteProjectors_apply,sequentialMeasurement,Matrix.conjTranspose_mul,hP.1.eq]
    simp only [Matrix.mul_assoc,R]
  rw [he,Fin.sum_univ_eq_sum_range (fun k ↦ (R k)ᴴ*finiteProjectors Q k*R k) M]
  have ht := rejectProduct_sum (finiteProjectors Q) (finiteProjectors_projection Q hQ) M
  dsimp only [R]
  rw [ht,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,hP.2]
  simp only [Matrix.mul_assoc]

theorem sequentialMeasurement_remainder {M : ℕ} (P : Matrix ι ι ℂ) (hP : IsProjection P)
    (Q : Fin M → Matrix ι ι ℂ) (hQ : ∀ m, IsProjection (Q m)) :
    (1-∑ m, sequentialMeasurement P Q m).PosSemidef := by
  rw [sequentialMeasurement_sum P hP Q hQ]
  have he : 1-(P-P*(rejectProduct (finiteProjectors Q) M)ᴴ*rejectProduct (finiteProjectors Q) M*P)=
      (1-P)+(rejectProduct (finiteProjectors Q) M*P)ᴴ*(rejectProduct (finiteProjectors Q) M*P) := by
    rw [Matrix.conjTranspose_mul,hP.1.eq]
    simp only [← Matrix.mul_assoc]
    abel
  rw [he]
  exact hP.complement.posSemidef.add (Matrix.posSemidef_conjTranspose_mul_self _)

omit [Fintype ι] in
theorem complete_submeasurement {M : ℕ} (hM : 0 < M) (D : Fin M → Matrix ι ι ℂ)
    (hD : ∀ m, (D m).PosSemidef) (hR : (1-∑ m, D m).PosSemidef) :
    ∃ E : Fin M → Matrix ι ι ℂ, (∀ m, (E m).PosSemidef) ∧ (∑ m, E m=1) ∧
      (∀ m, (E m-D m).PosSemidef) := by
  let m0 : Fin M := ⟨0,hM⟩
  let R := 1-∑ m, D m
  let E := fun m ↦ D m+if m=m0 then R else 0
  refine ⟨E,?_,?_,?_⟩
  · intro m
    dsimp [E]
    split_ifs
    · exact (hD m).add hR
    · simpa only [add_zero] using hD m
  · dsimp [E]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    dsimp [R]
    abel
  · intro m
    dsimp [E]
    split_ifs
    · convert hR using 1; dsimp [R]; abel
    · simp only [add_zero,sub_self]; exact Matrix.PosSemidef.zero

theorem sequentialMeasurement_success {M : ℕ} (P : Matrix ι ι ℂ) (Q : Fin M → Matrix ι ι ℂ)
    (hQ : ∀ m, IsProjection (Q m)) (F : Matrix ι ι ℂ) (m : Fin M) :
    (sequentialMeasurement P Q m*gram F).trace.re=
      mass (Q m*rejectProduct (finiteProjectors Q) m*P*F) := by
  have he : Q m*rejectProduct (finiteProjectors Q) m*P*F=
      Q m*((rejectProduct (finiteProjectors Q) m*P)*F) := by simp only [Matrix.mul_assoc]
  rw [he,← projection_inner (hQ m),frobVector_inner]
  have ht := Matrix.trace_mul_cycle
    ((rejectProduct (finiteProjectors Q) m*P)ᴴ*Q m*(rejectProduct (finiteProjectors Q) m*P)) F Fᴴ
  simpa only [sequentialMeasurement,gram,Matrix.conjTranspose_mul,Matrix.mul_assoc] using congrArg Complex.re ht

/-- Sequential decoding preceded by a global typical-subspace test. -/
theorem sequential_decoder_bound {M : ℕ} (hM : 0 < M) (P : Matrix ι ι ℂ) (hP : IsProjection P)
    (Q A : Fin M → Matrix ι ι ℂ) (hQ : ∀ m, IsProjection (Q m)) (hA : ∀ m, IsDensityMatrix (A m)) :
    ∃ D : Fin M → Matrix ι ι ℂ, (∀ m, (D m).PosSemidef) ∧ (∑ m, D m=1) ∧
      ∀ m, 1-(D m*A m).trace.re ≤
        9*(1-(P*A m).trace.re)+8*(1-(Q m*A m).trace.re)+
          4*∑ j : Fin M, if j=m then 0 else (Q j*(P*A m*P)).trace.re := by
  obtain ⟨D,hD,hDs,hDb⟩ := complete_submeasurement hM (sequentialMeasurement P Q)
    (sequentialMeasurement_pos P Q hQ) (sequentialMeasurement_remainder P hP Q hQ)
  refine ⟨D,hD,hDs,fun m ↦ ?_⟩
  let F := spectralFactor (hA m).1
  have hF : gram F=A m := spectralFactor_gram (hA m).1
  have hmF : mass F=1 := by dsimp [mass]; rw [hF,(hA m).2]; rfl
  have hb := sequential_projector_success (finiteProjectors Q) (finiteProjectors_projection Q hQ) (P*F) m
  rw [finiteProjectors_apply] at hb
  have hself := projected_self_failure (P := P) (hQ m) F
  have hfailP := projection_mass_decomposition hP F
  have hfailQ := projection_mass_decomposition (hQ m) F
  rw [projection_gram_mass hP F,hF] at hfailP
  rw [projection_gram_mass (hQ m) F,hF] at hfailQ
  have hcross : (∑ j ∈ Finset.range (m:ℕ), mass (finiteProjectors Q j*(P*F))) ≤
      ∑ j : Fin M, if j=m then 0 else (Q j*(P*A m*P)).trace.re := by
    have hgp : gram (P*F)=P*A m*P := by
      dsimp only [gram]
      rw [Matrix.conjTranspose_mul,hP.1.eq,← Matrix.mul_assoc,Matrix.mul_assoc P F Fᴴ]
      change P*gram F*P=P*A m*P
      rw [hF]
    calc
      _ = ∑ j ∈ Finset.range (m:ℕ), if j=(m:ℕ) then 0 else mass (finiteProjectors Q j*(P*F)) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [ite_eq_right (by have := Finset.mem_range.mp hj; omega)]
      _ ≤ ∑ j ∈ Finset.range M, if j=(m:ℕ) then 0 else mass (finiteProjectors Q j*(P*F)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono m.isLt.le)
        intro j _ _
        split_ifs
        · exact le_rfl
        · exact mass_nonneg _
      _ = _ := by
        rw [← Fin.sum_univ_eq_sum_range (fun j ↦ if j=(m:ℕ) then 0 else mass (finiteProjectors Q j*(P*F))) M]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j=m
        · subst j; simp
        · have hjv : (j:ℕ) ≠ (m:ℕ) := by intro h; exact hj (Fin.ext h)
          rw [ite_eq_right hjv,ite_eq_right hj,finiteProjectors_apply,projection_gram_mass (hQ j),hgp]

  have hsucc := sequentialMeasurement_success P Q hQ F m
  rw [hF] at hsucc
  have hmono := trace_product_mono (hA m).1 (hDb m)
  rw [Matrix.trace_mul_comm (A m) (sequentialMeasurement P Q m),Matrix.trace_mul_comm (A m) (D m)] at hmono
  rw [hsucc] at hmono
  have hpm : mass (P*F)=(P*A m).trace.re := by rw [projection_gram_mass hP,hF]
  rw [hmF] at hfailP hfailQ
  rw [← Matrix.mul_assoc (Q m*rejectProduct (finiteProjectors Q) m) P F] at hb
  linarith

end

end

end QubitAdditivity.Packing
