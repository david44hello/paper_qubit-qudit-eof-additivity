/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import QubitAdditivity.EnergyConstrained
public import QubitAdditivity.Formulas
public import QubitAdditivity.FullRank

/-!
# Theorem 1.4 with codes

The strong-converse exponent of a channel is the rate of decay of the best success probability of codes
with at least `⌈e ^ (n R)⌉` messages. By the theorem of Cheng and Tomamichel it is given by a
regularized formula, and by Theorem 1.4 this formula has a single letter for a channel with a qubit.
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder Topology
open Filter

variable {dA dB dE : ℕ}

/-- **Theorem 1.4 with codes:** for a channel with output or environment dimension at most `2` the
strong-converse exponent is `sup_{α > 1} ((α - 1)/α)(R - χ_α^*(N))`. -/
theorem tendsto_bestSuccess (hVuong : VuongTwoRowCompression) (hBeigi : BeigiSuperadditivity)
    (hRadius : MosonyiOgawaRadius) (hExponent : StrongConverseExponentTheorem)
    {V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ} (hV : IsCPTP V) (hdim : dB ≤ 2 ∨ dE ≤ 2) (hdA : 0 < dA)
    {R : ℝ} (hR : 0 ≤ R) :
    Tendsto (fun n : ℕ => -Real.log (bestSuccess V n R) / n) atTop
      (𝓝 (sSup { u : ℝ | ∃ α : ℝ, 1 < α ∧ u = ((α - 1) / α) * (R - sandwichedHolevo α V) })) := by
  obtain ⟨hlim, hadd⟩ := theorem_1_4_formula hVuong hBeigi hRadius.fullRank
  refine hExponent V hV hdA (fun α => sandwichedHolevo α V) (fun α hα => ?_) R hR
  have h := hlim α hα dA dB dE V hV hdA
  rwa [((hadd dA dB dE dA dB dE V V hV hV hdim hdA hdA).1 α hα).2.1] at h

/-! ### The success probability is a number in `(0, 1]` -/

/-- The code that always guesses the first message. -/
noncomputable def guessCode (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ) {n : ℕ}
    {ρ : Matrix (Fin (dA ^ n)) (Fin (dA ^ n)) ℂ} (hρ : IsDensityMatrix ρ) {M : ℕ} (hM : 0 < M) :
    Code V n where
  messages := M
  messages_pos := hM
  encoding := fun _ => ρ
  encoding_state := fun _ => hρ
  decoding := fun m => if m = ⟨0, hM⟩ then 1 else 0
  decoding_pos := fun m => by
    split_ifs
    · exact Matrix.PosSemidef.one
    · exact Matrix.PosSemidef.zero
  decoding_sum := by simp

lemma guessCode_success {V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ} (hV : IsCPTP V) {n : ℕ}
    {ρ : Matrix (Fin (dA ^ n)) (Fin (dA ^ n)) ℂ} (hρ : IsDensityMatrix ρ) {M : ℕ} (hM : 0 < M) :
    1 - (guessCode V hρ hM).errorProb = 1 / M := by
  have h := (cpApply_isDensityMatrix (cpTensorPow_isCPTP hV n) hρ).2
  have h1 : ∑ m : Fin M, ((if m = ⟨0, hM⟩ then (1 : Matrix (Fin (dB ^ n)) (Fin (dB ^ n)) ℂ) else 0) *
      cpApply (cpTensorPow V n) ρ).trace.re = 1 := by
    rw [Finset.sum_eq_single ⟨0, hM⟩]
    · rw [if_pos rfl, Matrix.one_mul, h, Complex.one_re]
    · intro m _ hm
      rw [if_neg hm, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re]
    · intro hm
      exact absurd (Finset.mem_univ _) hm
  change 1 - (1 - (∑ m : Fin M, ((if m = ⟨0, hM⟩ then
    (1 : Matrix (Fin (dB ^ n)) (Fin (dB ^ n)) ℂ) else 0) *
      cpApply (cpTensorPow V n) ρ).trace.re) / (M : ℝ)) = 1 / M
  rw [h1, sub_sub_cancel]

end QubitAdditivity
