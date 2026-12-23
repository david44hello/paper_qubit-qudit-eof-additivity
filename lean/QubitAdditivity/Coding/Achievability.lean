/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import QubitAdditivity.Coding.PowerWords
public import QubitAdditivity.Coding.Converse

/-!
# Achievable rates, with a budget for every codeword

The rate of every ensemble with energy below the budget is achievable, and every codeword can keep the
budget. The words are drawn from the good words only, those of energy at most `n E`, so no codeword has
to be removed (Appendix D.1, second part).
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder Topology
open Filter

variable {dA dB dE : ℕ} {V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ}

/-! ### The code with one message -/

/-- One message, sent as `ρ ⊗ ... ⊗ ρ`. -/
noncomputable def trivialCode (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ)
    {ρ : Matrix (Fin dA) (Fin dA) ℂ} (hρ : IsDensityMatrix ρ) (n : ℕ) : Code V n where
  messages := 1
  messages_pos := one_pos
  encoding := fun _ => wordState fun _ : Fin n => ρ
  encoding_state := fun _ => wordState_isDensityMatrix fun _ => hρ
  decoding := fun _ => 1
  decoding_pos := fun _ => Matrix.PosSemidef.one
  decoding_sum := by simp

lemma trivialCode_errorProb (hV : IsCPTP V) {ρ : Matrix (Fin dA) (Fin dA) ℂ}
    (hρ : IsDensityMatrix ρ) (n : ℕ) : (trivialCode V hρ n).errorProb = 0 := by
  have h := (cpApply_isDensityMatrix (cpTensorPow_isCPTP hV n)
    (wordState_isDensityMatrix fun _ : Fin n => hρ)).2
  change 1 - (∑ _m : Fin 1, (1 * cpApply (cpTensorPow V n)
    (wordState fun _ : Fin n => ρ)).trace.re) / ((1 : ℕ) : ℝ) = 0
  rw [Fin.sum_univ_one, Matrix.one_mul, h]
  simp

lemma trivialCode_meetsBudget {H ρ : Matrix (Fin dA) (Fin dA) ℂ} (hρ : IsDensityMatrix ρ) {E : ℝ}
    (hE : (H * ρ).trace.re ≤ E) (n : ℕ) : (trivialCode V hρ n).MeetsBudget H E := by
  intro m
  change (additiveHamPow H n * wordState fun _ : Fin n => ρ).trace.re ≤ n * E
  rw [trace_additiveHamPow_wordState H n _ fun _ => hρ, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg n)

lemma isAchievableRate_zero (hV : IsCPTP V) {H ρ : Matrix (Fin dA) (Fin dA) ℂ}
    (hρ : IsDensityMatrix ρ) {E : ℝ} (hE : (H * ρ).trace.re ≤ E) :
    IsAchievableRate V (fun _ C => C.MeetsBudget H E) 0 := by
  refine ⟨trivialCode V hρ, trivialCode_meetsBudget hρ hE, ?_, fun ε hε => ?_⟩
  · simp only [trivialCode_errorProb hV hρ]
    exact tendsto_const_nhds
  · refine Eventually.of_forall fun n => ?_
    change 0 - ε ≤ Real.log ((1 : ℕ) : ℝ) / n
    rw [Nat.cast_one, Real.log_one, zero_div]
    linarith

lemma Code.errorProb_nonneg (hV : IsCPTP V) {n : ℕ} (C : Code V n) : 0 ≤ C.errorProb := by
  have hVn := cpTensorPow_isCPTP hV n
  have h1 : ∀ m, (C.decoding m * cpApply (cpTensorPow V n) (C.encoding m)).trace.re ≤ 1 := by
    intro m
    have hstate := cpApply_isDensityMatrix hVn (C.encoding_state m)
    have h2 : (1 - C.decoding m).PosSemidef := by
      rw [← C.decoding_sum, ← Finset.sum_erase_eq_sub (Finset.mem_univ m)]
      exact posSemidef_sum _ _ fun j _ => C.decoding_pos j
    have h3 := Packing.trace_product_nonneg h2 hstate.1
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hstate.2, Complex.sub_re,
      Complex.one_re] at h3
    linarith
  have h4 := Finset.sum_le_sum fun m (_ : m ∈ (Finset.univ : Finset (Fin C.messages))) => h1 m
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h4
  exact sub_nonneg.mpr ((div_le_one C.messages_pos').mpr h4)

/-! ### Random codes for an ensemble -/

section Ensemble

variable {X : Type*} [Fintype X]

/-- The Holevo quantity `S(N(ρ)) - Σ p_x S(N(σ_x))` of an ensemble with mean `ρ`. -/
noncomputable def ensembleHolevo (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ) (p : X → ℝ)
    (σ : X → Matrix (Fin dA) (Fin dA) ℂ) : ℝ :=
  vnEntropy (cpApply V (∑ x, (p x : ℂ) • σ x)) - ∑ x, p x * vnEntropy (cpApply V (σ x))

/-- The energy of a word of letters is at most `n E`. -/
def IsGoodWord (H : Matrix (Fin dA) (Fin dA) ℂ) (σ : X → Matrix (Fin dA) (Fin dA) ℂ) (E : ℝ) {n : ℕ}
    (x : Fin n → X) : Prop := ∑ k, (H * σ (x k)).trace.re ≤ n * E

open scoped Classical in
/-- Codes of `M` good words, once the good words have a weight of at least `1/2`. -/
theorem exists_code_of_ensemble (hV : IsCPTP V) {p : X → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hps : ∑ x, p x = 1) {σ : X → Matrix (Fin dA) (Fin dA) ℂ} (hσ : ∀ x, IsDensityMatrix (σ x))
    (H : Matrix (Fin dA) (Fin dA) ℂ) (E : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, ∀ n : ℕ, 0 < n →
      1 / 2 ≤ (∑ x : Fin n → X, if IsGoodWord H σ E x then Packing.iidWeight p n x else 0) →
      ∀ M : ℕ, 0 < M → ∃ C : Code V n, C.messages = M ∧ C.MeetsBudget H E ∧
        C.errorProb ≤ K / (n * δ ^ 2) +
          8 * M * Real.exp (-n * (ensembleHolevo V p σ - 2 * δ)) := by
  have hτ := fun x => cpApply_isDensityMatrix hV (hσ x)
  obtain ⟨K, hK⟩ := Packing.exists_word_code p hp hps (fun x => cpApply V (σ x)) hτ hδ
  refine ⟨K, fun n hn hgood M hM => ?_⟩
  obtain ⟨x, D, hx, hD, hDs, herr⟩ := hK n hn (IsGoodWord H σ E) hgood M hM
  have hent : Packing.entropy (∑ x, p x • cpApply V (σ x)) -
      ∑ x, p x * Packing.entropy (cpApply V (σ x)) = ensembleHolevo V p σ := by
    have h1 : ∑ x, p x • cpApply V (σ x) = cpApply V (∑ x, (p x : ℂ) • σ x) := by
      rw [cpApply_sum_smul]
      simp only [Complex.coe_smul]
    rw [ensembleHolevo, ← h1, packing_entropy_eq (Packing.mixture_state hp hps hτ).1]
    simp only [packing_entropy_eq (hτ _).1]
  rw [hent] at herr
  refine ⟨⟨M, hM, fun m => wordState fun k => σ (x m k),
    fun m => wordState_isDensityMatrix fun k => hσ _,
    fun m => (D m).submatrix (powEquiv dB n) (powEquiv dB n), fun m => (hD m).submatrix _, ?_⟩,
    rfl, fun m => ?_, ?_⟩
  · have h1 : ∑ m, (D m).submatrix (powEquiv dB n) (powEquiv dB n) =
        (∑ m, D m).submatrix (powEquiv dB n) (powEquiv dB n) := by
      ext i j
      simp [Matrix.sum_apply]
    rw [h1, hDs, Matrix.submatrix_one_equiv]
  · change (additiveHamPow H n * wordState fun k => σ (x m k)).trace.re ≤ n * E
    rw [trace_additiveHamPow_wordState H n _ fun _ => hσ _]
    exact hx m
  · refine le_of_eq_of_le ?_ herr
    simp only [Code.errorProb, cpApply_wordState, trace_submatrix_mul_wordState]

/-! ### The weight of the good words -/

open scoped Classical in
/-- If all letters of positive weight keep the budget, all words do, up to weight `0`. -/
lemma goodWeight_of_letters {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) (hps : ∑ x, p x = 1)
    {σ : X → Matrix (Fin dA) (Fin dA) ℂ} {H : Matrix (Fin dA) (Fin dA) ℂ} {E : ℝ}
    (hE : ∀ x, 0 < p x → (H * σ x).trace.re ≤ E) (n : ℕ) :
    ∑ x : Fin n → X, (if IsGoodWord H σ E x then Packing.iidWeight p n x else 0) = 1 := by
  rw [← Packing.iidWeight_total p hps n]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs with hx
  · rfl
  · by_contra hne
    refine hx ?_
    have h1 : ∀ k, 0 < p (x k) := fun k => lt_of_le_of_ne (hp _) fun h0 =>
      hne (Finset.prod_eq_zero (Finset.mem_univ k) h0.symm).symm
    calc ∑ k, (H * σ (x k)).trace.re ≤ ∑ _k : Fin n, E := Finset.sum_le_sum fun k _ => hE _ (h1 k)
      _ = n * E := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

open scoped Classical in
/-- If the mean energy is below the budget, almost all words keep it. -/
lemma eventually_goodWeight {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) (hps : ∑ x, p x = 1)
    {σ : X → Matrix (Fin dA) (Fin dA) ℂ} {H : Matrix (Fin dA) (Fin dA) ℂ} {E : ℝ}
    (hE : ∑ x, p x * (H * σ x).trace.re < E) :
    ∀ᶠ n : ℕ in atTop, 1 / 2 ≤
      ∑ x : Fin n → X, (if IsGoodWord H σ E x then Packing.iidWeight p n x else 0) := by
  set e := ∑ x, p x * (H * σ x).trace.re with he
  set f : X → ℝ := fun x => (H * σ x).trace.re - e with hf
  have hf0 : ∑ x, p x * f x = 0 := by
    simp only [hf, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hps, one_mul, ← he, sub_self]
  have hη : 0 < E - e := by linarith
  set W := ∑ x, p x * f x ^ 2 with hW
  have h1 : Tendsto (fun n : ℕ => W / (E - e) ^ 2 / n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  filter_upwards [h1.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
    eventually_ge_atTop 1] with n hn hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have h2 := Packing.iid_chebyshev p f hp hps hf0 n (mul_pos hn0 hη)
  have h3 : (n : ℝ) * W / (n * (E - e)) ^ 2 = W / (E - e) ^ 2 / n := by
    field_simp
  rw [h3] at h2
  have h4 := Packing.iidWeight_total p hps n
  have h5 : ∑ x : Fin n → X, Packing.iidWeight p n x ≤
      (∑ x : Fin n → X, (if IsGoodWord H σ E x then Packing.iidWeight p n x else 0)) +
        ∑ x : Fin n → X, if n * (E - e) < |Packing.iidSum f n x| then Packing.iidWeight p n x
          else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have hw := Packing.iidWeight_nonneg p hp n x
    by_cases hx : IsGoodWord H σ E x
    · rw [if_pos hx]
      split_ifs <;> linarith
    · have h6 : (n : ℝ) * (E - e) < |Packing.iidSum f n x| := by
        refine lt_of_lt_of_le ?_ (le_abs_self _)
        have h7 := not_le.mp hx
        simp only [Packing.iidSum, hf, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        linarith
      rw [if_neg hx, if_pos h6, zero_add]
  linarith

/-! ### The rate of an ensemble -/

/-- `⌈e ^ (n r)⌉` messages. -/
lemma ceil_exp_le {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    ((⌈Real.exp (n * r)⌉₊ : ℕ) : ℝ) ≤ 2 * Real.exp (n * r) := by
  have h1 := Nat.ceil_lt_add_one (Real.exp_pos (n * r)).le
  have h2 : 1 ≤ Real.exp (n * r) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hr)
  linarith

lemma tendsto_code_error (K : ℝ) {δ b : ℝ} (hb : 0 < b) :
    Tendsto (fun n : ℕ => K / (n * δ ^ 2) + 16 * Real.exp (-n * b)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => K / (n * δ ^ 2)) atTop (𝓝 0) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat K).div_const (δ ^ 2)
    simpa only [div_div, zero_div] using h
  have h2 : Tendsto (fun n : ℕ => 16 * Real.exp (-n * b)) atTop (𝓝 0) := by
    have he := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-b)).le
      (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hb))
    have h := he.const_mul (16 : ℝ)
    simpa only [mul_zero, ← Real.exp_nat_mul, mul_neg, neg_mul] using h
  simpa only [zero_add] using h1.add h2

open scoped Classical in
/-- **Achievability:** every rate below the Holevo quantity of an ensemble is achievable with codewords
that all keep the budget, if the good words have an eventual weight of at least `1/2`. -/
theorem isAchievableRate_of_ensemble (hV : IsCPTP V) {p : X → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hps : ∑ x, p x = 1) {σ : X → Matrix (Fin dA) (Fin dA) ℂ} (hσ : ∀ x, IsDensityMatrix (σ x))
    {H : Matrix (Fin dA) (Fin dA) ℂ} {E : ℝ}
    (hgood : ∀ᶠ n : ℕ in atTop, 1 / 2 ≤
      ∑ x : Fin n → X, (if IsGoodWord H σ E x then Packing.iidWeight p n x else 0))
    {ρ0 : Matrix (Fin dA) (Fin dA) ℂ} (hρ0 : IsDensityMatrix ρ0) (hE0 : (H * ρ0).trace.re ≤ E)
    {r : ℝ} (hr : 0 ≤ r) (hrχ : r < ensembleHolevo V p σ) :
    IsAchievableRate V (fun _ C => C.MeetsBudget H E) r := by
  set δ := (ensembleHolevo V p σ - r) / 4 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  have hb : 0 < ensembleHolevo V p σ - 2 * δ - r := by rw [hδdef]; linarith
  obtain ⟨K, hK⟩ := exists_code_of_ensemble hV hp hps hσ H E hδ
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hgood.and (eventually_ge_atTop 1))
  have hex : ∀ n : ℕ, ∃ C : Code V n, C.MeetsBudget H E ∧ (N ≤ n →
      C.messages = ⌈Real.exp (n * r)⌉₊ ∧ C.errorProb ≤ K / (n * δ ^ 2) +
        8 * (⌈Real.exp (n * r)⌉₊ : ℕ) * Real.exp (-n * (ensembleHolevo V p σ - 2 * δ))) := by
    intro n
    by_cases hn : N ≤ n
    · obtain ⟨C, h1, h2, h3⟩ := hK n (hN n hn).2 (hN n hn).1 ⌈Real.exp (n * r)⌉₊
        (Nat.ceil_pos.mpr (Real.exp_pos _))
      exact ⟨C, h2, fun _ => ⟨h1, h3⟩⟩
    · exact ⟨trivialCode V hρ0 n, trivialCode_meetsBudget hρ0 hE0 n, fun h => absurd h hn⟩
  choose C hC hCn using hex
  refine ⟨C, hC, ?_, fun ε hε => ?_⟩
  · refine squeeze_zero' (Eventually.of_forall fun n => (C n).errorProb_nonneg hV) ?_
      (tendsto_code_error K (δ := δ) hb)
    filter_upwards [eventually_ge_atTop N] with n hn
    refine (hCn n hn).2.trans (add_le_add le_rfl ?_)
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ceil_exp_le hr n)
      (show (0 : ℝ) ≤ 8 by norm_num)) (Real.exp_pos (-n * (ensembleHolevo V p σ - 2 * δ))).le
    refine h1.trans (le_of_eq ?_)
    rw [show 8 * (2 * Real.exp (n * r)) * Real.exp (-n * (ensembleHolevo V p σ - 2 * δ)) =
      16 * (Real.exp (n * r) * Real.exp (-n * (ensembleHolevo V p σ - 2 * δ))) by ring,
      ← Real.exp_add]
    congr 2
    ring
  · filter_upwards [eventually_ge_atTop N] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (hN n hn).2
    rw [(hCn n hn).1]
    have h1 := Real.log_le_log (Real.exp_pos (n * r)) (Nat.le_ceil (Real.exp (n * r)))
    rw [Real.log_exp] at h1
    rw [le_div_iff₀ hn0]
    nlinarith

end Ensemble

end QubitAdditivity
