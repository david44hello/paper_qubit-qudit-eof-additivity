/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import QubitAdditivity.Separable.NormTensor
public import QubitAdditivity.Separable.Overlap

/-!
# Entropy and norms of states of finite dimension

On a finite index type `entropy` and `stateNorm` are the von Neumann entropy and the Schatten norm of
`Core`. For a state of at most two dimensions, `S` its entropy and `0 < t`,
`e ^ (-t S) ≤ ‖A‖_{1 / (1 - t)}` for `t ≤ 1` and `‖A‖_{1 / (1 - t)} ≤ 1 - t S + 30 t ^ 2` for
`t ≤ 1 / 4`.
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder ENNReal

variable {α : Type*} [Fintype α] [DecidableEq α] {A : Matrix α α ℂ} {r : ℝ≥0∞}

lemma exists_finite_purification (hA : IsDensityMatrix A) :
    ∃ φ : α × α → ℂ, isUnitVec φ ∧ ptraceR (pureProj φ) = A := by
  obtain ⟨z, hz⟩ := exists_sum_pureProj hA.1
  have h1 : ptraceR (pureProj fun p : α × α => z p.2 p.1) = A := by
    rw [← hz]
    ext a c
    rw [Matrix.sum_apply]
    rfl
  refine ⟨fun p => z p.2 p.1, ?_, h1⟩
  rw [isUnitVec, ← trace_ptraceR_pureProj_re, h1, hA.2, Complex.one_re]

lemma traceRight_eq_ptraceR {β : Type*} [Fintype β] (M : Matrix (α × β) (α × β) ℂ) :
    traceRight M = ptraceR M := by
  ext a c
  rw [traceRight, tsum_fintype]
  rfl

lemma isUnitVec.hasSum {ι : Type*} [Fintype ι] {φ : ι → ℂ} (h : isUnitVec φ) :
    HasSum (fun p => ‖φ p‖ ^ 2) 1 := by
  rw [← show ∑ p, ‖φ p‖ ^ 2 = 1 from h]
  exact hasSum_fintype _

/-- The norm of a state of finite dimension is the Schatten norm of `Core`. -/
theorem stateNorm_eq_ofReal (hr : 1 ≤ r) (hA : IsDensityMatrix A) :
    stateNorm r A = ENNReal.ofReal (matNorm r A) := by
  obtain ⟨φ, hφ, rfl⟩ := exists_finite_purification hA
  rw [← traceRight_eq_ptraceR, stateNorm_eq_iSup hr hφ.hasSum, traceRight_eq_ptraceR]
  refine le_antisymm (iSup_le fun p => ENNReal.ofReal_le_ofReal ?_) ?_
  · exact pureNorm_comp_le hr φ Subtype.val_injective Subtype.val_injective
  · refine le_iSup_of_le (Finset.univ, Finset.univ) (ENNReal.ofReal_le_ofReal ?_)
    exact pureNorm_comp_le hr (fun p : ↥(Finset.univ : Finset α) × ↥(Finset.univ : Finset α) =>
      φ (p.1, p.2)) (f := fun a => ⟨a, Finset.mem_univ a⟩) (g := fun a => ⟨a, Finset.mem_univ a⟩)
      (fun a c h => congrArg Subtype.val h) fun a c h => congrArg Subtype.val h

/-- The entropy of a state of finite dimension is the entropy of `Core`. -/
theorem entropy_eq_ofReal (hA : IsDensityMatrix A) : entropy A = ENNReal.ofReal (vnEntropy A) := by
  have htr : A.trace.re = 1 := by rw [hA.2, Complex.one_re]
  obtain ⟨φ, hφ, rfl⟩ := exists_finite_purification hA
  rw [← homEntropy_of_trace_one htr, ← traceRight_eq_ptraceR, entropy_eq_iSup hφ.hasSum,
    traceRight_eq_ptraceR]
  refine le_antisymm (iSup_le fun p => ENNReal.ofReal_le_ofReal ?_) ?_
  · exact pureEnt_comp_le φ Subtype.val_injective Subtype.val_injective
  · refine le_iSup_of_le (Finset.univ, Finset.univ) (ENNReal.ofReal_le_ofReal ?_)
    exact pureEnt_comp_le (fun p : ↥(Finset.univ : Finset α) × ↥(Finset.univ : Finset α) =>
      φ (p.1, p.2)) (f := fun a => ⟨a, Finset.mem_univ a⟩) (g := fun a => ⟨a, Finset.mem_univ a⟩)
      (fun a c h => congrArg Subtype.val h) fun a c h => congrArg Subtype.val h

lemma matNorm_one_eq (hA : IsDensityMatrix A) : matNorm 1 A = 1 := by
  rw [matNorm, if_neg ENNReal.one_ne_top, ENNReal.toReal_one,
    schattenNorm_eq_of_posSemidef hA.1 le_rfl]
  simp only [Real.rpow_one, div_one]
  have htr : A.trace.re = 1 := by rw [hA.2, Complex.one_re]
  rw [hermEigenvalues_eq_eigenvalues hA.1.isHermitian]
  exact (herm_trace_re_eq_sum_eigs hA.1.isHermitian).symm.trans htr

/-! ### States of at most two dimensions -/

/-- A vector on `Fin d × Fin d` whose reduced matrix is `A` in other names. -/
lemma exists_fin_purification (hA : IsDensityMatrix A) :
    ∃ φ : Fin (Fintype.card α) × Fin (Fintype.card α) → ℂ, isUnitVec φ ∧
      vnEntropy (ptraceR (pureProj φ)) = vnEntropy A ∧
      (∀ s : ℝ, 1 ≤ s → schattenNorm s (ptraceR (pureProj φ)) = schattenNorm s A) ∧
      schattenInftyNorm (ptraceR (pureProj φ)) = schattenInftyNorm A := by
  let e := Fintype.equivFin α
  obtain ⟨φ, hφ, h⟩ := exists_finite_purification (reindex_isDensityMatrix e hA)
  refine ⟨φ, hφ, ?_, fun s hs => ?_, ?_⟩
  · rw [h, vnEntropy_reindex e hA.1.isHermitian]
  · rw [h, schattenNorm_reindex e e A (by linarith)]
  · rw [h, schattenInftyNorm_reindex e e A]

/-- `e ^ (-t S(A)) ≤ ‖A‖_{1 / (1 - t)}`. -/
lemma exp_entropy_le_matNorm (hα : Fintype.card α ≤ 2) (hA : IsDensityMatrix A) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) :
    Real.exp (-(t * vnEntropy A)) ≤ matNorm (dilutionOrder t) A := by
  obtain ⟨φ, hφ, h1, h2, h3⟩ := exists_fin_purification hA
  obtain ⟨h4, h5⟩ := pure_qubit_schatten_jensen hα φ hφ
  rcases ht1.eq_or_lt with h | h
  · subst h
    rw [dilutionOrder_one, matNorm_top, one_mul, ← h1, ← h3]
    exact h5
  · have h6 := h4 t ht0 h
    rw [h1, h2 _ (by rw [one_div]; exact (one_le_inv₀ (by linarith)).mpr (by linarith))] at h6
    rw [matNorm, if_neg (dilutionOrder_ne_top h), dilutionOrder_toReal h.le, ← one_div]
    rwa [neg_mul] at h6

/-- `‖A‖_{1 / (1 - t)} ≤ 1 - t S(A) + 30 t ^ 2` for `t ≤ 1 / 4`. -/
lemma matNorm_le_entropy (hα : Fintype.card α ≤ 2) (hA : IsDensityMatrix A) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1 / 4) :
    matNorm (dilutionOrder t) A ≤ 1 - t * vnEntropy A + 30 * t ^ 2 := by
  obtain ⟨φ, hφ, h1, h2, -⟩ := exists_fin_purification hA
  have h := pure_qubit_schatten_upper hα φ hφ t ht0 ht1
  rw [h1, h2 _ (by rw [one_div]; exact (one_le_inv₀ (by linarith)).mpr (by linarith))] at h
  rwa [matNorm, if_neg (dilutionOrder_ne_top (by linarith)), dilutionOrder_toReal (by linarith),
    ← one_div]

end QubitAdditivity
