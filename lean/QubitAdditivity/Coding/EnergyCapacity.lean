/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import QubitAdditivity.Coding.Achievability

/-!
# The capacity with a budget for the energy, by codes

For a channel with output or environment dimension at most `2` the capacity by codes is
`χ(N; H, E)`, for the budget of every codeword and for the budget of the mean (Theorem 1.3 (3),
Appendix D.1).
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder Topology
open Filter

variable {dA dB dE : ℕ} {V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ}

lemma trace_energy_mixture {X : Type*} [Fintype X] (H : Matrix (Fin dA) (Fin dA) ℂ) (p : X → ℝ)
    (σ : X → Matrix (Fin dA) (Fin dA) ℂ) :
    (H * ∑ x, (p x : ℂ) • σ x).trace.re = ∑ x, p x * (H * σ x).trace.re := by
  simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, Complex.re_sum,
    smul_eq_mul, Complex.re_ofReal_mul]

/-- The energy of a state is at least the lowest eigenvalue. -/
lemma minEig_le_energy {H : Matrix (Fin dA) (Fin dA) ℂ} (hH : H.IsHermitian)
    {ρ : Matrix (Fin dA) (Fin dA) ℂ} (hρ : IsDensityMatrix ρ) : minEig H ≤ (H * ρ).trace.re := by
  have h1 : H = Packing.spectralMatrix hH.eigenvectorUnitary hH.eigenvalues := hH.spectral_theorem
  have h2 : minEig H • (1 : Matrix (Fin dA) (Fin dA) ℂ) =
      Packing.spectralMatrix hH.eigenvectorUnitary (fun _ => minEig H) := by
    have h3 : Packing.spectralMatrix hH.eigenvectorUnitary (fun _ => (1 : ℝ)) = 1 := by
      simp [Packing.spectralMatrix]
    rw [← h3, Packing.spectralMatrix_smul]
    simp only [mul_one]
  have h4 : (H - minEig H • (1 : Matrix (Fin dA) (Fin dA) ℂ)).PosSemidef := by
    rw [h2]
    nth_rewrite 1 [h1]
    rw [Packing.spectralMatrix_sub]
    refine Packing.spectralMatrix_posSemidef _ _ fun i => sub_nonneg.mpr ?_
    refine csInf_le (Set.finite_range _).bddBelow ⟨i, ?_⟩
    rw [hermEigenvalues_eq_eigenvalues hH]
  have h5 := Packing.trace_product_nonneg h4 hρ.1
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul, hρ.2,
    Complex.sub_re, Complex.real_smul, mul_one, Complex.ofReal_re] at h5
  linarith

/-- A state whose Holevo information is above `r` has a pure ensemble with Holevo quantity above
`r`. -/
lemma exists_ensemble_of_lt_holevoAt {ρ : Matrix (Fin dA) (Fin dA) ℂ} (hρ : IsDensityMatrix ρ)
    {r : ℝ} (hr : r < holevoAt V ρ) :
    ∃ (k : ℕ) (p : Fin k → ℝ) (σ : Fin k → Matrix (Fin dA) (Fin dA) ℂ), (∀ x, 0 ≤ p x) ∧
      ∑ x, p x = 1 ∧ (∀ x, IsDensityMatrix (σ x)) ∧ ∑ x, (p x : ℂ) • σ x = ρ ∧
      r < ensembleHolevo V p σ := by
  have hne : { v : ℝ | ∃ (k : ℕ) (t : Fin k → ℝ) (ψ : Fin k → Fin dA → ℂ),
      IsPureDecomp ρ k t ψ ∧ v = ∑ j, t j * vnEntropy (cpApply V (pureProj (ψ j))) }.Nonempty := by
    obtain ⟨k, t, ψ, hdec⟩ := exists_pureDecomp_of_isDensityMatrix hρ
    exact ⟨_, k, t, ψ, hdec, rfl⟩
  have h1 : outputEntropyRoof V ρ < vnEntropy (cpApply V ρ) - r := by
    unfold holevoAt at hr
    linarith
  obtain ⟨v, ⟨k, t, ψ, hdec, rfl⟩, hv⟩ := exists_lt_of_csInf_lt hne h1
  refine ⟨k, t, fun j => pureProj (ψ j), hdec.1, hdec.2.1,
    fun j => pureProj_isDensityMatrix (hdec.2.2.1 j), hdec.2.2.2, ?_⟩
  unfold ensembleHolevo
  rw [hdec.2.2.2]
  linarith

/-- At the lowest budget every letter of positive weight has the lowest energy. -/
lemma letter_energy_of_minEig {X : Type*} [Fintype X] {H : Matrix (Fin dA) (Fin dA) ℂ}
    (hH : H.IsHermitian) {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) (hps : ∑ x, p x = 1)
    {σ : X → Matrix (Fin dA) (Fin dA) ℂ} (hσ : ∀ x, IsDensityMatrix (σ x))
    (hE : ∑ x, p x * (H * σ x).trace.re ≤ minEig H) (x : X) (hx : 0 < p x) :
    (H * σ x).trace.re ≤ minEig H := by
  have h1 : ∀ y, 0 ≤ p y * ((H * σ y).trace.re - minEig H) := fun y =>
    mul_nonneg (hp y) (sub_nonneg.mpr (minEig_le_energy hH (hσ y)))
  have h2 : ∑ y, p y * ((H * σ y).trace.re - minEig H) ≤ 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hps, one_mul]
    linarith
  have h3 := (Finset.single_le_sum (fun y _ => h1 y) (Finset.mem_univ x)).trans h2
  nlinarith

/-- Mixing an ensemble with one more state: the Holevo quantity loses at most the factor of the
mixture. -/
lemma ensembleHolevo_option (hV : IsCPTP V) {X : Type*} [Fintype X] {p : X → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hps : ∑ x, p x = 1) {σ : X → Matrix (Fin dA) (Fin dA) ℂ} (hσ : ∀ x, IsDensityMatrix (σ x))
    {ρ0 : Matrix (Fin dA) (Fin dA) ℂ} (hρ0 : IsDensityMatrix ρ0) {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    (1 - w) * ensembleHolevo V p σ ≤
      ensembleHolevo V (fun o : Option X => o.elim w fun x => (1 - w) * p x)
        (fun o => o.elim ρ0 σ) := by
  have hρ : IsDensityMatrix (∑ x, (p x : ℂ) • σ x) := isDensityMatrix_mixture hp hps hσ
  have h1 := vnEntropy_concave ![w, 1 - w]
    ![cpApply V ρ0, cpApply V (∑ x, (p x : ℂ) • σ x)]
    (fun i => by fin_cases i <;> simp <;> linarith) (by simp [Fin.sum_univ_two])
    (fun i => by
      fin_cases i
      · exact cpApply_posSemidef V hρ0.1
      · exact cpApply_posSemidef V hρ.1)
    (fun i => by
      fin_cases i
      · change (cpApply V ρ0).trace.re = 1
        rw [(cpApply_isDensityMatrix hV hρ0).2, Complex.one_re]
      · change (cpApply V (∑ x, (p x : ℂ) • σ x)).trace.re = 1
        rw [(cpApply_isDensityMatrix hV hρ).2, Complex.one_re])
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
  have h2 : ∑ o : Option X, ((o.elim w fun x => (1 - w) * p x : ℝ) : ℂ) • (o.elim ρ0 σ) =
      (w : ℂ) • ρ0 + ((1 - w : ℝ) : ℂ) • ∑ x, (p x : ℂ) • σ x := by
    rw [Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some, Finset.smul_sum, smul_smul, Complex.ofReal_mul]
  have h3 : cpApply V ((w : ℂ) • ρ0 + ((1 - w : ℝ) : ℂ) • ∑ x, (p x : ℂ) • σ x) =
      (w : ℂ) • cpApply V ρ0 + ((1 - w : ℝ) : ℂ) • cpApply V (∑ x, (p x : ℂ) • σ x) := by
    have h := cpApply_sum_smul V Finset.univ ![(w : ℂ), ((1 - w : ℝ) : ℂ)]
      ![ρ0, ∑ x, (p x : ℂ) • σ x]
    simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using h
  unfold ensembleHolevo
  rw [h2, h3, Fintype.sum_option]
  simp only [Option.elim_none, Option.elim_some, mul_assoc, ← Finset.mul_sum]
  linarith

/-- **Achievability:** every rate below `χ(N; H, E)` is achievable by codewords that all keep the
budget. The lowest budget `E = minEig H` is included. -/
theorem isAchievableRate_of_lt_holevoCapConstrained (hV : IsCPTP V) (hdA : 0 < dA)
    {H : Matrix (Fin dA) (Fin dA) ℂ} (hH : H.IsHermitian) {E : ℝ} (hE : minEig H ≤ E) {r : ℝ}
    (hr : 0 ≤ r) (hrχ : r < holevoCapConstrained V H E) :
    IsAchievableRate V (fun _ C => C.MeetsBudget H E) r := by
  classical
  obtain ⟨ρ0, hρ0, hρ0E⟩ := minEig_attained hH hdA
  have hE0 : (H * ρ0).trace.re ≤ E := by rw [hρ0E]; exact hE
  have hne : { u : ℝ | ∃ ρ : Matrix (Fin dA) (Fin dA) ℂ, IsDensityMatrix ρ ∧
      (H * ρ).trace.re ≤ E ∧ u = holevoAt V ρ }.Nonempty := ⟨_, ρ0, hρ0, hE0, rfl⟩
  obtain ⟨u, ⟨ρ, hρ, hρE, rfl⟩, hu⟩ := exists_lt_of_lt_csSup hne hrχ
  obtain ⟨k, p, σ, hp, hps, hσ, hmean, hχ⟩ := exists_ensemble_of_lt_holevoAt hρ hu
  have henergy : ∑ x, p x * (H * σ x).trace.re ≤ E := by
    rw [← trace_energy_mixture, hmean]
    exact hρE
  rcases hE.eq_or_lt with hE1 | hE1
  · refine isAchievableRate_of_ensemble hV hp hps hσ (Eventually.of_forall fun n => ?_) hρ0 hE0 hr hχ
    rw [goodWeight_of_letters hp hps (fun x hx => ?_) n]
    · norm_num
    · rw [← hE1] at henergy ⊢
      exact letter_energy_of_minEig hH hp hps hσ henergy x hx
  · set v := ensembleHolevo V p σ with hv
    have hv0 : 0 < v := lt_of_le_of_lt hr hχ
    set w := (v - r) / (2 * v) with hw
    have hw0 : 0 < w := div_pos (by linarith) (by linarith)
    have hwv : w * (2 * v) = v - r := div_mul_cancel₀ _ (by linarith)
    have hw1 : w < 1 := by
      rw [hw, div_lt_one (by linarith)]
      linarith
    have hmix := ensembleHolevo_option hV hp hps hσ hρ0 hw0.le hw1.le
    have hp' : ∀ o : Option (Fin k), 0 ≤ (o.elim w fun x => (1 - w) * p x : ℝ) := by
      rintro (_ | x)
      · exact hw0.le
      · exact mul_nonneg (by linarith) (hp x)
    refine isAchievableRate_of_ensemble hV hp' ?_ (σ := fun o => o.elim ρ0 σ) ?_
      (eventually_goodWeight hp' ?_ ?_) hρ0 hE0 hr (lt_of_lt_of_le ?_ hmix)
    · rw [Fintype.sum_option]
      simp only [Option.elim_none, Option.elim_some, ← Finset.mul_sum, hps]
      ring
    · rintro (_ | x)
      · exact hρ0
      · exact hσ x
    · rw [Fintype.sum_option]
      simp only [Option.elim_none, Option.elim_some, ← Finset.mul_sum, hps]
      ring
    · rw [Fintype.sum_option]
      simp only [Option.elim_none, Option.elim_some, mul_assoc, ← Finset.mul_sum, hρ0E]
      nlinarith
    · rw [← hv]
      nlinarith

section Capacity

/-- The set of achievable rates is not empty and bounded, so its supremum is a real number. -/
lemma achievableRates_nonempty (hV : IsCPTP V) (hdA : 0 < dA) {H : Matrix (Fin dA) (Fin dA) ℂ}
    (hH : H.IsHermitian) {E : ℝ} (hE : minEig H ≤ E) :
    IsAchievableRate V (fun _ C => C.MeetsBudget H E) 0 := by
  obtain ⟨ρ0, hρ0, hρ0E⟩ := minEig_attained hH hdA
  exact isAchievableRate_zero hV hρ0 (by rw [hρ0E]; exact hE)

/-- Between the two budgets nothing changes: a class of codes between them has the capacity
`χ(N; H, E)`. -/
theorem codingCapacity_eq_of_between (hVuong : VuongTwoRowCompression) (hV : IsCPTP V)
    (hdim : dB ≤ 2 ∨ dE ≤ 2) (hdA : 0 < dA) {H : Matrix (Fin dA) (Fin dA) ℂ} (hH : H.IsHermitian)
    {E : ℝ} (hE : minEig H ≤ E) {P : ∀ n, Code V n → Prop}
    (h1 : ∀ n C, C.MeetsBudget H E → P n C) (h2 : ∀ n C, P n C → C.MeetsMeanBudget H E) :
    IsLUB { R : ℝ | IsAchievableRate V P R } (holevoCapConstrained V H E) ∧
      codingCapacity V P = holevoCapConstrained V H E := by
  have hup : ∀ R ∈ { R : ℝ | IsAchievableRate V P R }, R ≤ holevoCapConstrained V H E :=
    fun R hR => (hR.mono h2).le_holevoCapConstrained hVuong hV hdim hdA hH hE
  have h0 : IsAchievableRate V P 0 := (achievableRates_nonempty hV hdA hH hE).mono h1
  have hlub : IsLUB { R : ℝ | IsAchievableRate V P R } (holevoCapConstrained V H E) := by
    refine ⟨hup, fun b hb => le_of_forall_lt fun c hc => ?_⟩
    have hb0 : 0 ≤ b := hb h0
    rcases lt_or_ge c 0 with hc0 | hc0
    · linarith
    · obtain ⟨r, hcr, hr⟩ := exists_between hc
      exact lt_of_lt_of_le hcr (hb ((isAchievableRate_of_lt_holevoCapConstrained hV hdA hH hE
        (hc0.trans hcr.le) hr).mono h1))
  exact ⟨hlub, hlub.csSup_eq ⟨0, h0⟩⟩

/-- **Theorem 1.3 (3) by codes, the budget of every codeword:** `C(N; H, E) = χ(N; H, E)`. -/
theorem codingCapacity_budget_eq (hVuong : VuongTwoRowCompression) (hV : IsCPTP V)
    (hdim : dB ≤ 2 ∨ dE ≤ 2) (hdA : 0 < dA) {H : Matrix (Fin dA) (Fin dA) ℂ} (hH : H.IsHermitian)
    {E : ℝ} (hE : minEig H ≤ E) :
    codingCapacity V (fun _ C => C.MeetsBudget H E) = holevoCapConstrained V H E :=
  (codingCapacity_eq_of_between hVuong hV hdim hdA hH hE (fun _ _ h => h) fun _ _ h => h.mean).2

/-- **Theorem 1.3 (3) by codes, the budget of the mean over the messages.** -/
theorem codingCapacity_meanBudget_eq (hVuong : VuongTwoRowCompression) (hV : IsCPTP V)
    (hdim : dB ≤ 2 ∨ dE ≤ 2) (hdA : 0 < dA) {H : Matrix (Fin dA) (Fin dA) ℂ} (hH : H.IsHermitian)
    {E : ℝ} (hE : minEig H ≤ E) :
    codingCapacity V (fun _ C => C.MeetsMeanBudget H E) = holevoCapConstrained V H E :=
  (codingCapacity_eq_of_between hVuong hV hdim hdA hH hE (fun _ _ h => h.mean) fun _ _ h => h).2

end Capacity

end QubitAdditivity
