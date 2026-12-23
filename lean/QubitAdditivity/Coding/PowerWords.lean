/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import QubitAdditivity.EnergyConstrained
public import QubitAdditivity.Coding.WordCode
public import QubitAdditivity.Separable.FiniteDimension

/-!
# Product inputs for the powers of a channel

`Fin (d ^ n)` is the type of the words of length `n` in `Fin d`. The powers of the channel act on
product states letter by letter, and the energies add up.
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder

variable {d dA dB dE n : ℕ}

/-- The product state `σ_1 ⊗ ... ⊗ σ_n` with the indices of `Core`. -/
def wordState (σ : Fin n → Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ :=
  (Packing.wordMatrix σ).submatrix (powEquiv d n) (powEquiv d n)

lemma wordState_isDensityMatrix {σ : Fin n → Matrix (Fin d) (Fin d) ℂ}
    (hσ : ∀ k, IsDensityMatrix (σ k)) : IsDensityMatrix (wordState σ) :=
  reindex_isDensityMatrix (powEquiv d n).symm (Packing.wordMatrix_state hσ)

/-- The entries of the powers of `V` are products over the letters. -/
lemma cpTensorPow_apply (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ) (n : ℕ)
    (p : Fin (dB ^ n) × Fin (dE ^ n)) (a : Fin (dA ^ n)) :
    cpTensorPow V n p a =
      ∏ k, V (powEquiv dB n p.1 k, powEquiv dE n p.2 k) (powEquiv dA n a k) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [cpTensorPow, cpTensorFin, ih, Fin.prod_univ_castSucc, powEquiv_succ_castSucc,
      powEquiv_succ_last]

/-- The power of the channel acts letter by letter. -/
lemma cpApply_wordState (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ)
    (σ : Fin n → Matrix (Fin dA) (Fin dA) ℂ) :
    cpApply (cpTensorPow V n) (wordState σ) = wordState fun k => cpApply V (σ k) := by
  ext b b'
  simp only [wordState, Matrix.submatrix_apply, Packing.wordMatrix, cpApply, ptraceR,
    Matrix.mul_apply, Matrix.conjTranspose_apply, cpTensorPow_apply]
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (powEquiv dE n) _ _ fun e => ?_
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (powEquiv dA n) _ _ fun a' => ?_
  rw [Finset.prod_mul_distrib, Fintype.prod_sum, star_prod]
  congr 1
  refine Fintype.sum_equiv (powEquiv dA n) _ _ fun a => ?_
  rw [Finset.prod_mul_distrib]

lemma wordState_succ (σ : Fin (n + 1) → Matrix (Fin d) (Fin d) ℂ) :
    wordState σ = Matrix.reindex (finProdFinEquiv (m := d ^ n) (n := d)) finProdFinEquiv
      (Matrix.kronecker (wordState fun k : Fin n => σ k.castSucc) (σ (Fin.last n))) := by
  ext i j
  simp only [wordState, Matrix.submatrix_apply, Packing.wordMatrix, Fin.prod_univ_castSucc,
    powEquiv_succ_castSucc, powEquiv_succ_last, Matrix.reindex_apply, Matrix.kronecker]
  rfl

/-- The energies of the letters add up. -/
lemma trace_additiveHamPow_wordState (H : Matrix (Fin d) (Fin d) ℂ) :
    ∀ (n : ℕ) (σ : Fin n → Matrix (Fin d) (Fin d) ℂ), (∀ k, IsDensityMatrix (σ k)) →
      (additiveHamPow H n * wordState σ).trace.re = ∑ k, (H * σ k).trace.re
  | 0, σ, _ => by
    change ((0 : Matrix (Fin (d ^ 0)) (Fin (d ^ 0)) ℂ) * wordState σ).trace.re = _
    rw [Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re, Finset.univ_eq_empty, Finset.sum_empty]
  | n + 1, σ, hσ => by
    have ih := trace_additiveHamPow_wordState H n (fun k => σ k.castSucc) fun k => hσ _
    have hτ := wordState_isDensityMatrix (σ := fun k : Fin n => σ k.castSucc) fun k => hσ _
    have key : (additiveHamFin (additiveHamPow H n) H *
        Matrix.reindex finProdFinEquiv finProdFinEquiv
          (Matrix.kronecker (wordState fun k : Fin n => σ k.castSucc) (σ (Fin.last n)))).trace.re =
        ∑ k, (H * σ k).trace.re := by
      have hH : additiveHamFin (additiveHamPow H n) H = Matrix.reindex finProdFinEquiv
          finProdFinEquiv (additiveHam (additiveHamPow H n) H) := rfl
      rw [hH, ← sr_reindex_mul, reindex_trace,
        trace_re_additiveHam_kronecker _ _ hτ.2 (hσ _).2, ih, Fin.sum_univ_castSucc]
    rw [wordState_succ]
    exact key

/-- A measurement of the words of outputs, with the indices of `Core`. -/
lemma trace_submatrix_mul_wordState (D : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    (σ : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    (D.submatrix (powEquiv d n) (powEquiv d n) * wordState σ).trace =
      (D * Packing.wordMatrix σ).trace := by
  rw [wordState, Matrix.submatrix_mul_equiv]
  exact (powEquiv d n).sum_comp fun i => (D * Packing.wordMatrix σ) i i

end QubitAdditivity
