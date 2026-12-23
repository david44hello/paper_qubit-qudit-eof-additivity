/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import QubitAdditivity.EnergyConstrained
public import QubitAdditivity.Regularized

/-!
# Codes for blocks of uses

A code for `j` uses of `N^{⊗k}` is a code for `k j + s` uses of `N` with the same messages and the same
error.
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder

variable {dA dB dE dA' dB' dE' : ℕ}

lemma cpApply_cpTensorFin (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ)
    (W : Matrix (Fin dB' × Fin dE') (Fin dA') ℂ) (ρ : Matrix (Fin dA) (Fin dA) ℂ)
    (σ : Matrix (Fin dA') (Fin dA') ℂ) :
    cpApply (cpTensorFin V W)
      (Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.kronecker ρ σ)) =
      Matrix.reindex finProdFinEquiv finProdFinEquiv
        (Matrix.kronecker (cpApply V ρ) (cpApply W σ)) := by
  ext b b'
  simp only [cpApply, ptraceR, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Matrix.kronecker, Matrix.kroneckerMap_apply, cpTensorFin]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => ?_
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
  simp only [Equiv.symm_apply_apply]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply, star_mul']
  conv_rhs => rw [mul_mul_mul_comm, Finset.sum_mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => by ring

lemma cpApply_reindex (eA : Fin dA ≃ Fin dA') (eB : Fin dB ≃ Fin dB') (eE : Fin dE ≃ Fin dE')
    {V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ} {W : Matrix (Fin dB' × Fin dE') (Fin dA') ℂ}
    (hW : ∀ p a, W p a = V (eB.symm p.1, eE.symm p.2) (eA.symm a)) (X : Matrix (Fin dA) (Fin dA) ℂ) :
    cpApply W (Matrix.reindex eA eA X) = Matrix.reindex eB eB (cpApply V X) := by
  ext b b'
  simp only [cpApply, ptraceR, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, hW]
  refine Fintype.sum_equiv eE.symm _ _ fun e => Fintype.sum_equiv eA.symm _ _ fun a' => ?_
  congr 1
  exact Fintype.sum_equiv eA.symm _ _ fun a => rfl

lemma trace_reindex_mul {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (A B : Matrix ι ι ℂ) :
    (Matrix.reindex e e A * Matrix.reindex e e B).trace = (A * B).trace := by
  rw [← sr_reindex_mul, reindex_trace]

/-- Powers of powers. -/
lemma isStinespringReindex_pow_mul (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ) (k j : ℕ) :
    IsStinespringReindex (cpTensorPow (cpTensorPow V k) j) (cpTensorPow V (k * j)) := by
  induction j with
  | zero =>
    refine ⟨finCongr (by simp), finCongr (by simp), finCongr (by simp), fun p a => ?_⟩
    rfl
  | succ j ih =>
    exact sr_isStinespringReindex_trans
      (sr_isStinespringReindex_cpTensorFin ih (sr_isStinespringReindex_refl _))
      (isStinespringReindex_pow_add V (k * j) k)

/-- A code for `j` blocks of `k` uses is a code for `k j + s` uses: the last `s` inputs are any fixed
state, and the measurement does not look at their outputs. -/
lemma exists_code_of_blocks {V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ} (hV : IsCPTP V) (hdA : 0 < dA)
    (k j s : ℕ) (C : Code (cpTensorPow V k) j) :
    ∃ C' : Code V (k * j + s), C'.messages = C.messages ∧ C'.errorProb = C.errorProb := by
  obtain ⟨σ, hσ⟩ := exists_densityMatrix_fin (pow_pos hdA s)
  obtain ⟨eA, eB, eE, he⟩ := sr_isStinespringReindex_trans
    (sr_isStinespringReindex_cpTensorFin (isStinespringReindex_pow_mul V k j)
      (sr_isStinespringReindex_refl (cpTensorPow V s))) (isStinespringReindex_pow_add V (k * j) s)
  have hτ := cpApply_isDensityMatrix (cpTensorPow_isCPTP hV s) hσ
  refine ⟨⟨C.messages, C.messages_pos,
    fun m => Matrix.reindex eA eA (Matrix.reindex finProdFinEquiv finProdFinEquiv
      (Matrix.kronecker (C.encoding m) σ)), fun m => ?_,
    fun m => Matrix.reindex eB eB (Matrix.reindex finProdFinEquiv finProdFinEquiv
      (Matrix.kronecker (C.decoding m) 1)), fun m => ?_, ?_⟩, rfl, ?_⟩
  · refine reindex_isDensityMatrix eA (reindex_isDensityMatrix finProdFinEquiv
      ⟨kronecker_posSemidef (C.encoding_state m).1 hσ.1, ?_⟩)
    rw [sr_trace_kronecker, (C.encoding_state m).2, hσ.2, mul_one]
  · exact reindex_posSemidef eB (reindex_posSemidef finProdFinEquiv
      (kronecker_posSemidef (C.decoding_pos m) Matrix.PosSemidef.one))
  · have h1 : ∑ m, Matrix.kronecker (C.decoding m) (1 : Matrix (Fin (dB ^ s)) (Fin (dB ^ s)) ℂ) =
        1 := by
      have h2 : ∑ m, Matrix.kronecker (C.decoding m) (1 : Matrix (Fin (dB ^ s)) (Fin (dB ^ s)) ℂ) =
          Matrix.kronecker (∑ m, C.decoding m) 1 := by
        ext x y
        simp only [Matrix.sum_apply, Matrix.kronecker, Matrix.kroneckerMap_apply, Finset.sum_mul]
      rw [h2, C.decoding_sum]
      exact Matrix.one_kronecker_one
    have h3 : ∑ m, Matrix.reindex eB eB (Matrix.reindex finProdFinEquiv finProdFinEquiv
        (Matrix.kronecker (C.decoding m) (1 : Matrix (Fin (dB ^ s)) (Fin (dB ^ s)) ℂ))) =
        Matrix.reindex eB eB (Matrix.reindex finProdFinEquiv finProdFinEquiv
          (∑ m, Matrix.kronecker (C.decoding m) (1 : Matrix (Fin (dB ^ s)) (Fin (dB ^ s)) ℂ))) := by
      ext x y
      simp only [Matrix.sum_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [h3, h1]
    simp
  · simp only [Code.errorProb]
    congr 2
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [cpApply_reindex eA eB eE he, trace_reindex_mul, cpApply_cpTensorFin, trace_reindex_mul]
    have h1 : Matrix.kronecker (C.decoding m) (1 : Matrix (Fin (dB ^ s)) (Fin (dB ^ s)) ℂ) *
        Matrix.kronecker (cpApply (cpTensorPow (cpTensorPow V k) j) (C.encoding m))
          (cpApply (cpTensorPow V s) σ) =
        Matrix.kronecker (C.decoding m * cpApply (cpTensorPow (cpTensorPow V k) j) (C.encoding m))
          (cpApply (cpTensorPow V s) σ) := by
      have h2 := Matrix.mul_kronecker_mul (C.decoding m)
        (cpApply (cpTensorPow (cpTensorPow V k) j) (C.encoding m))
        (1 : Matrix (Fin (dB ^ s)) (Fin (dB ^ s)) ℂ) (cpApply (cpTensorPow V s) σ)
      rw [Matrix.one_mul] at h2
      exact h2.symm
    rw [h1, sr_trace_kronecker, hτ.2, mul_one]

end QubitAdditivity
