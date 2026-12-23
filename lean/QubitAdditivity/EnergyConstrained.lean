/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib
public import QubitAdditivity.Regularized

/-!
# The energy-constrained Holevo quantity of tensor powers

For a channel with output or environment dimension at most `2`,
`χ(N^{⊗n}; H^{(n)}, n E) = n χ(N; H, E)` for every `n ≥ 1`.
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

/-- `Ŝ_N(ρ) ≤ S(N(ρ))`, so the Holevo information of a state is nonnegative. -/
lemma holevoAt_nonneg {dA dB dE : ℕ} {V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ} (hV : IsCPTP V)
    {ρ : Matrix (Fin dA) (Fin dA) ℂ} (hρ : IsDensityMatrix ρ) : 0 ≤ holevoAt V ρ := by
  obtain ⟨k, t, ψ, hdec⟩ := exists_pureDecomp_of_isDensityMatrix hρ
  have hbdd : BddBelow { v : ℝ | ∃ (k : ℕ) (t : Fin k → ℝ) (ψ : Fin k → Fin dA → ℂ),
      IsPureDecomp ρ k t ψ ∧ v = ∑ j, t j * vnEntropy (cpApply V (pureProj (ψ j))) } := by
    refine ⟨0, ?_⟩
    rintro v ⟨k, t, ψ, hdec, rfl⟩
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hdec.1 j) (vnEntropy_nonneg_of_isDensityMatrix
      (cpApply_isDensityMatrix hV (pureProj_isDensityMatrix (hdec.2.2.1 j))))
  have h1 : outputEntropyRoof V ρ ≤ ∑ j, t j * vnEntropy (cpApply V (pureProj (ψ j))) :=
    csInf_le hbdd ⟨k, t, ψ, hdec, rfl⟩
  have hdm := fun j => cpApply_isDensityMatrix hV (pureProj_isDensityMatrix (hdec.2.2.1 j))
  have h2 := vnEntropy_concave t (fun j => cpApply V (pureProj (ψ j))) hdec.1 hdec.2.1
    (fun j => (hdm j).1) (fun j => by rw [(hdm j).2, Complex.one_re])
  have h3 : ∑ j, (t j : ℂ) • cpApply V (pureProj (ψ j)) = cpApply V ρ := by
    rw [← hdec.2.2.2, cpApply_sum_smul]
  rw [h3] at h2
  unfold holevoAt
  linarith

/-- The state `ρ^{⊗n}` has energy `n Tr(H ρ)` and Holevo information at least `n χ(N, ρ)`. -/
lemma exists_power_state {dA dB dE : ℕ} {V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ} (hV : IsCPTP V)
    (H : Matrix (Fin dA) (Fin dA) ℂ) {ρ : Matrix (Fin dA) (Fin dA) ℂ} (hρ : IsDensityMatrix ρ)
    (n : ℕ) :
    ∃ τ : Matrix (Fin (dA ^ n)) (Fin (dA ^ n)) ℂ, IsDensityMatrix τ ∧
      (additiveHamPow H n * τ).trace.re = n * (H * ρ).trace.re ∧
      n * holevoAt V ρ ≤ holevoAt (cpTensorPow V n) τ := by
  induction n with
  | zero =>
      obtain ⟨τ, hτ⟩ := exists_densityMatrix_fin (d := dA ^ 0) (by simp)
      refine ⟨τ, hτ, ?_, ?_⟩
      · change ((0 : Matrix (Fin (dA ^ 0)) (Fin (dA ^ 0)) ℂ) * τ).trace.re =
          ((0 : ℕ) : ℝ) * (H * ρ).trace.re
        rw [Matrix.zero_mul, Matrix.trace_zero, Nat.cast_zero, zero_mul, Complex.zero_re]
      · simpa using holevoAt_nonneg (cpTensorPow_isCPTP hV 0) hτ
  | succ n ih =>
      obtain ⟨τ, hτ, hE, hχ⟩ := ih
      have hkr : IsDensityMatrix (Matrix.kronecker τ ρ) := by
        refine ⟨kronecker_posSemidef hτ.1 hρ.1, ?_⟩
        rw [sr_trace_kronecker, hτ.2, hρ.2, mul_one]
      have key : ∃ τ' : Matrix (Fin (dA ^ n * dA)) (Fin (dA ^ n * dA)) ℂ, IsDensityMatrix τ' ∧
          (additiveHamFin (additiveHamPow H n) H * τ').trace.re =
            ((n + 1 : ℕ) : ℝ) * (H * ρ).trace.re ∧
          ((n + 1 : ℕ) : ℝ) * holevoAt V ρ ≤ holevoAt (cpTensorFin (cpTensorPow V n) V) τ' := by
        refine ⟨Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.kronecker τ ρ),
          reindex_isDensityMatrix finProdFinEquiv hkr, ?_, ?_⟩
        · have hH : additiveHamFin (additiveHamPow H n) H = Matrix.reindex finProdFinEquiv
              finProdFinEquiv (additiveHam (additiveHamPow H n) H) := rfl
          rw [hH, ← sr_reindex_mul, reindex_trace, trace_re_additiveHam_kronecker _ _ hτ.2 hρ.2, hE]
          push_cast; ring
        · have heq : cpTensorFin (cpTensorPow V n) V =
              Matrix.reindex (finProdFinEquiv.prodCongr finProdFinEquiv) finProdFinEquiv
                (cpTensor (cpTensorPow V n) V) := by
            ext ⟨b, e⟩ a
            simp [cpTensorFin, cpTensor, Equiv.prodCongr_symm, Equiv.prodCongr_apply]
          rw [heq, holevoAt_reindex finProdFinEquiv finProdFinEquiv finProdFinEquiv _ _ hkr.1]
          have h := holevoAt_kronecker (cpTensorPow_isCPTP hV n) hV hτ hρ
          push_cast
          linarith
      exact key

/-- `χ(N^{⊗(n+1)}; H^{(n+1)}, (n+1) E) = (n+1) χ(N; H, E)`. -/
theorem holevoCapConstrained_pow (hVuong : VuongTwoRowCompression) {dA dB dE : ℕ}
    {V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ} (hV : IsCPTP V) (hdim : dB ≤ 2 ∨ dE ≤ 2)
    (hdA : 0 < dA) {H : Matrix (Fin dA) (Fin dA) ℂ} (hH : H.IsHermitian) {E : ℝ}
    (hE : minEig H ≤ E) (n : ℕ) :
    holevoCapConstrained (cpTensorPow V (n + 1)) (additiveHamPow H (n + 1)) ((n + 1 : ℝ) * E) =
      (n + 1 : ℝ) * holevoCapConstrained V H E := by
  have hpos : (0 : ℝ) < n + 1 := by positivity
  obtain ⟨ρ0, hρ0, hρ0E⟩ := minEig_attained hH hdA
  have hVn := cpTensorPow_isCPTP hV (n + 1)
  have hge : ∀ ρ, IsDensityMatrix ρ → (H * ρ).trace.re ≤ E →
      (n + 1 : ℝ) * holevoAt V ρ ≤
        holevoCapConstrained (cpTensorPow V (n + 1)) (additiveHamPow H (n + 1)) ((n + 1 : ℝ) * E) := by
    intro ρ hρ hρE
    obtain ⟨τ, hτ, hτE, hχ⟩ := exists_power_state hV H hρ (n + 1)
    push_cast at hτE hχ
    refine le_trans hχ (le_csSup (holevoCapConstrained_bddAbove hVn _ _) ⟨τ, hτ, ?_, rfl⟩)
    rw [hτE]
    exact mul_le_mul_of_nonneg_left hρE hpos.le
  obtain ⟨τ0, hτ0, hτ0E, _⟩ := exists_power_state hV H hρ0 (n + 1)
  apply le_antisymm
  · refine csSup_le ⟨_, τ0, hτ0, ?_, rfl⟩ ?_
    · rw [hτ0E, hρ0E]; push_cast
      exact mul_le_mul_of_nonneg_left hE hpos.le
    · rintro u ⟨ρ, hρ, hρE, rfl⟩
      obtain ⟨ρbar, hbar, hbarE, hbarχ⟩ := holevoAt_pow_avg_exists hVuong hV hdim H n ρ hρ
      refine le_trans hbarχ (mul_le_mul_of_nonneg_left ?_ hpos.le)
      refine le_csSup (holevoCapConstrained_bddAbove hV H E) ⟨ρbar, hbar, ?_, rfl⟩
      rw [hbarE, inv_mul_le_iff₀ hpos]
      exact hρE
  · rw [← le_div_iff₀' hpos]
    refine csSup_le ⟨_, ρ0, hρ0, by rw [hρ0E]; exact hE, rfl⟩ ?_
    rintro u ⟨ρ, hρ, hρE, rfl⟩
    rw [le_div_iff₀' hpos]
    exact hge ρ hρ hρE

end QubitAdditivity
