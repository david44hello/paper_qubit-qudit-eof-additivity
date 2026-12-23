/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import QubitAdditivity.EnergyConstrained
public import QubitAdditivity.Coding.HolevoBound

/-!
# The converse of the coding theorem

The rate of codes whose error tends to `0` is asymptotically at most the Holevo information of the
mean input state, per use (Appendix D.1, first part).
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder Topology
open Filter

/-- The entropy of the ported files is the one of `Core`. -/
lemma packing_entropy_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA : A.PosSemidef) : Packing.entropy A = vnEntropy A := by
  rw [Packing.entropy_eq_sum hA.isHermitian, vnEntropy, hermEigenvalues_eq_eigenvalues hA.isHermitian,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases (hA.eigenvalues_nonneg i).eq_or_lt with h | h
  · simp [xLogx, ← h]
  · simp [xLogx, not_le.mpr h, Real.negMulLog]

lemma isDensityMatrix_mixture {ι μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype μ] {w : μ → ℝ}
    (hw : ∀ m, 0 ≤ w m) (hws : ∑ m, w m = 1) {ρ : μ → Matrix ι ι ℂ}
    (hρ : ∀ m, IsDensityMatrix (ρ m)) : IsDensityMatrix (∑ m, (w m : ℂ) • ρ m) := by
  refine ⟨posSemidef_sum Finset.univ _ fun m _ => (hρ m).1.smul (by exact_mod_cast hw m), ?_⟩
  simp only [Matrix.trace_sum, Matrix.trace_smul, (hρ _).2, smul_eq_mul, mul_one]
  exact_mod_cast hws

/-- The Holevo quantity of any ensemble of states is at most the Holevo information of its mean. -/
lemma ensemble_le_holevoAt {dA dB dE : ℕ} {V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ} (hV : IsCPTP V)
    {μ : Type*} [Fintype μ] {w : μ → ℝ} (hw : ∀ m, 0 ≤ w m) (hws : ∑ m, w m = 1)
    {ρ : μ → Matrix (Fin dA) (Fin dA) ℂ} (hρ : ∀ m, IsDensityMatrix (ρ m)) :
    vnEntropy (cpApply V (∑ m, (w m : ℂ) • ρ m)) - ∑ m, w m * vnEntropy (cpApply V (ρ m)) ≤
      holevoAt V (∑ m, (w m : ℂ) • ρ m) := by
  have h1 := entanglementOfFormation_convex w (fun m => V * ρ m * Vᴴ) hw hws
    (fun m => ⟨posSemidef_conj_matrix (hρ m).1 V,
      by rw [Matrix.trace_mul_cycle, hV, Matrix.one_mul, (hρ m).2]⟩)
  have h2 : ∑ m, (w m : ℂ) • (V * ρ m * Vᴴ) = V * (∑ m, (w m : ℂ) • ρ m) * Vᴴ := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun m _ => by simp [Matrix.mul_smul, Matrix.smul_mul]
  rw [h2, ← outputEntropyRoof_eq_eof_stinespring V _ hV (isDensityMatrix_mixture hw hws hρ)] at h1
  have h3 : ∀ m, entanglementOfFormation (V * ρ m * Vᴴ) ≤ vnEntropy (cpApply V (ρ m)) := fun m => by
    have h := holevoAt_nonneg hV (hρ m)
    rw [← outputEntropyRoof_eq_eof_stinespring V _ hV (hρ m)]
    unfold holevoAt at h
    linarith
  have h4 := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) => mul_le_mul_of_nonneg_left (h3 m) (hw m)
  unfold holevoAt
  linarith

variable {dA dB dE : ℕ} {V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ} {n : ℕ}

namespace Code

/-- The mean of the codewords. -/
noncomputable def mean (C : Code V n) : Matrix (Fin (dA ^ n)) (Fin (dA ^ n)) ℂ :=
  ∑ m, (((C.messages : ℝ)⁻¹ : ℝ) : ℂ) • C.encoding m

lemma messages_pos' (C : Code V n) : (0 : ℝ) < C.messages := by exact_mod_cast C.messages_pos

lemma sum_inv_messages (C : Code V n) : ∑ _m : Fin C.messages, (C.messages : ℝ)⁻¹ = 1 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_inv_cancel₀ C.messages_pos'.ne']

lemma mean_state (C : Code V n) : IsDensityMatrix C.mean :=
  isDensityMatrix_mixture (fun _ => inv_nonneg.mpr C.messages_pos'.le) C.sum_inv_messages
    C.encoding_state

/-- The energy of the mean is the mean energy. -/
lemma mean_energy (H : Matrix (Fin dA) (Fin dA) ℂ) (C : Code V n) :
    (additiveHamPow H n * C.mean).trace.re = (∑ m, C.energy H m) / C.messages := by
  simp only [mean, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
    Complex.re_sum, smul_eq_mul, Complex.re_ofReal_mul, energy]
  rw [← Finset.mul_sum, div_eq_inv_mul]

/-- **Holevo's bound for a code.** -/
theorem log_messages_le (hV : IsCPTP V) (C : Code V n) {ε : ℝ} (hε : 0 < ε) :
    Real.log C.messages ≤ holevoAt (cpTensorPow V n) C.mean +
      2 * Packing.factorError ε (2 * C.errorProb) (dB ^ n * C.messages) := by
  have hVn := cpTensorPow_isCPTP hV n
  have hstate := fun m => cpApply_isDensityMatrix hVn (C.encoding_state m)
  have : Nonempty (Fin C.messages) := Fin.pos_iff_nonempty.mp C.messages_pos
  have : Nonempty (Fin (dB ^ n)) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have h := (hstate ⟨0, C.messages_pos⟩).2
    simp [Matrix.trace] at h
  have h := Packing.cq_decoding_entropy_bound (fun m => cpApply (cpTensorPow V n) (C.encoding m))
    C.decoding hstate C.decoding_pos C.decoding_sum hε
  have hw : ∀ m, Packing.uniformWeight (Fin C.messages) m = (C.messages : ℝ)⁻¹ := fun m => by
    simp only [Packing.uniformWeight, Fintype.card_fin]
  have he : 1 - ∑ m, Packing.uniformWeight (Fin C.messages) m *
      (C.decoding m * cpApply (cpTensorPow V n) (C.encoding m)).trace.re = C.errorProb := by
    simp only [hw, ← Finset.mul_sum, errorProb, div_eq_inv_mul]
  rw [he, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
  have hmean : cpApply (cpTensorPow V n) C.mean =
      ∑ m, (C.messages : ℝ)⁻¹ • cpApply (cpTensorPow V n) (C.encoding m) := by
    rw [mean, cpApply_sum_smul]
    simp only [Complex.coe_smul]
  have hu := ensemble_le_holevoAt hVn (fun _ => inv_nonneg.mpr C.messages_pos'.le)
    C.sum_inv_messages C.encoding_state
  change vnEntropy (cpApply (cpTensorPow V n) C.mean) - _ ≤ holevoAt (cpTensorPow V n) C.mean at hu
  rw [← packing_entropy_eq (cpApply_isDensityMatrix hVn C.mean_state).1, hmean] at hu
  simp only [hw] at h
  simp only [← packing_entropy_eq (hstate _).1] at hu
  linarith

/-- With an error of at most `1/2` there are at most `2 d_B^n` messages. -/
lemma messages_le (hV : IsCPTP V) (C : Code V n) (he : C.errorProb ≤ 1 / 2) :
    (C.messages : ℝ) ≤ 2 * (dB : ℝ) ^ n := by
  have hVn := cpTensorPow_isCPTP hV n
  have h1 : ∑ m, (C.decoding m * cpApply (cpTensorPow V n) (C.encoding m)).trace.re ≤
      (dB : ℝ) ^ n := by
    calc _ ≤ ∑ m, (C.decoding m).trace.re := Finset.sum_le_sum fun m _ =>
          Packing.state_measurement_prob_le_trace
            (cpApply_isDensityMatrix hVn (C.encoding_state m)) (C.decoding_pos m)
      _ = _ := by
          rw [← Complex.re_sum, ← Matrix.trace_sum, C.decoding_sum, Matrix.trace_one,
            Fintype.card_fin, Complex.natCast_re, Nat.cast_pow]
  have h2 : (1 / 2 : ℝ) * C.messages ≤
      ∑ m, (C.decoding m * cpApply (cpTensorPow V n) (C.encoding m)).trace.re := by
    unfold errorProb at he
    exact (le_div_iff₀ C.messages_pos').mp (by linarith)
  linarith

lemma log_dimension_le (hV : IsCPTP V) (C : Code V n) (he : C.errorProb ≤ 1 / 2) :
    Real.log ((dB ^ n * C.messages : ℕ) : ℝ) ≤ 2 * n * Real.log dB + Real.log 2 := by
  have h1 := C.messages_le hV he
  have h2 : (0 : ℝ) < (dB : ℝ) ^ n := by linarith [C.messages_pos']
  have h3 := Real.log_le_log C.messages_pos' h1
  rw [Real.log_mul two_ne_zero h2.ne', Real.log_pow] at h3
  rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul h2.ne' C.messages_pos'.ne', Real.log_pow]
  linarith

/-- The bound for a code of small error, with all terms explicit. -/
theorem log_messages_le_of_error (hV : IsCPTP V) (C : Code V n) {ε : ℝ} (hε : 0 < ε)
    (he : C.errorProb ≤ 1 / 2) (heε : C.errorProb ≤ 2 * ε ^ 2) :
    Real.log C.messages ≤ holevoAt (cpTensorPow V n) C.mean + 8 * ε * n * Real.log dB +
      (2 + 8 * ε) * Real.log 2 := by
  have h1 := C.log_messages_le hV hε
  have hD : 0 < dB ^ n * C.messages := by
    have h2 : (0 : ℝ) < (dB : ℝ) ^ n := by linarith [C.messages_pos', C.messages_le hV he]
    exact Nat.mul_pos (by exact_mod_cast h2) C.messages_pos
  have h2 := Packing.factorError_mono hε hD (show 2 * C.errorProb ≤ 4 * ε ^ 2 by linarith)
  have h3 : Packing.factorError ε (4 * ε ^ 2) (dB ^ n * C.messages) =
      2 * ε * Real.log ((dB ^ n * C.messages : ℕ) : ℝ) + (1 + 2 * ε) * Real.log 2 := by
    dsimp [Packing.factorError]
    field_simp
    ring
  rw [h3] at h2
  have h4 := mul_le_mul_of_nonneg_left (C.log_dimension_le hV he) (show 0 ≤ 2 * ε by positivity)
  nlinarith

end Code

/-- **The converse:** if the Holevo information of the mean input is asymptotically at most `n χ` for
all codes in the class `P`, then every achievable rate of the class is at most `χ`. -/
theorem IsAchievableRate.le (hV : IsCPTP V) {P : ∀ n, Code V n → Prop} {R χ : ℝ}
    (hχ : ∀ᶠ n : ℕ in atTop, ∀ C : Code V n, P n C → holevoAt (cpTensorPow V n) C.mean ≤ n * χ)
    (hR : IsAchievableRate V P R) : R ≤ χ := by
  obtain ⟨C, hP, herr, hrate⟩ := hR
  by_contra! hbad
  have hL : 0 ≤ Real.log dB := Real.log_natCast_nonneg dB
  set ε := (R - χ) / (8 * Real.log dB + 4) with hεdef
  have hε : 0 < ε := div_pos (by linarith) (by linarith)
  have hεR : ε * (8 * Real.log dB + 4) = R - χ := div_mul_cancel₀ _ (by linarith)
  have h1 : ∀ᶠ n : ℕ in atTop, (C n).errorProb < 1 / 2 := herr.eventually (gt_mem_nhds (by norm_num))
  have h2 : ∀ᶠ n : ℕ in atTop, (C n).errorProb < 2 * ε ^ 2 :=
    herr.eventually (gt_mem_nhds (by positivity))
  obtain ⟨N, hN⟩ := exists_nat_gt (((2 + 8 * ε) * Real.log 2) / ε)
  obtain ⟨n, hn1, hn2, hn3, hn4, hn5⟩ := (h1.and (h2.and ((hrate ε hε).and
    (hχ.and (eventually_ge_atTop (max N 1)))))).exists
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (le_trans (le_max_right N 1) hn5)
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast (le_trans (le_max_left N 1) hn5)
  have hsmall : (2 + 8 * ε) * Real.log 2 ≤ ε * n := by
    have h := (div_lt_iff₀ hε).mp hN
    nlinarith
  have hup := (C n).log_messages_le_of_error hV hε hn1.le hn2.le
  have hlow := (le_div_iff₀ hn0).mp hn3
  have hmean := hn4 (C n) (hP n)
  have hf : (R - χ - ε * (8 * Real.log dB + 2)) * n ≤ 0 := by nlinarith
  have hg : 0 < R - χ - ε * (8 * Real.log dB + 2) := by
    rw [← hεR]
    nlinarith
  exact absurd hf (not_le.mpr (mul_pos hg hn0))

/-- The converse for the budget of the mean energy, for a channel with a qubit. -/
theorem IsAchievableRate.le_holevoCapConstrained (hVuong : VuongTwoRowCompression) (hV : IsCPTP V)
    (hdim : dB ≤ 2 ∨ dE ≤ 2) (hdA : 0 < dA) {H : Matrix (Fin dA) (Fin dA) ℂ} (hH : H.IsHermitian)
    {E : ℝ} (hE : minEig H ≤ E) {R : ℝ}
    (hR : IsAchievableRate V (fun _ C => C.MeetsMeanBudget H E) R) :
    R ≤ holevoCapConstrained V H E := by
  refine IsAchievableRate.le hV ?_ hR
  filter_upwards [eventually_ge_atTop 1] with n hn C hC
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := holevoCapConstrained_pow hVuong hV hdim hdA hH hE n
  push_cast
  rw [← h]
  refine le_csSup (holevoCapConstrained_bddAbove (cpTensorPow_isCPTP hV _) _ _)
    ⟨C.mean, C.mean_state, ?_, rfl⟩
  rw [C.mean_energy]
  have h2 := hC
  unfold Code.MeetsMeanBudget at h2
  push_cast at h2
  exact h2

lemma Code.MeetsBudget.mean {H : Matrix (Fin dA) (Fin dA) ℂ} {E : ℝ} {C : Code V n}
    (h : C.MeetsBudget H E) : C.MeetsMeanBudget H E := by
  unfold Code.MeetsMeanBudget
  rw [div_le_iff₀ C.messages_pos']
  calc _ ≤ ∑ _m : Fin C.messages, (n * E : ℝ) := Finset.sum_le_sum fun m _ => h m
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

lemma IsAchievableRate.mono {P Q : ∀ n, Code V n → Prop} (hPQ : ∀ n C, P n C → Q n C) {R : ℝ}
    (hR : IsAchievableRate V P R) : IsAchievableRate V Q R := by
  obtain ⟨C, hP, h⟩ := hR
  exact ⟨C, fun n => hPQ n _ (hP n), h⟩

end QubitAdditivity
