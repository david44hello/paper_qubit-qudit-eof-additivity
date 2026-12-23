/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import QubitAdditivity.Coding.EnergyCapacity
public import QubitAdditivity.Coding.Blocks
public import QubitAdditivity.Formulas

/-!
# The coding theorem without a budget, for every channel

The capacity by codes of every channel is the limit of `n⁻¹ χ(N^{⊗n})` (Holevo 1998; Schumacher and
Westmoreland 1997). So the capacities of Theorem 1.3 (2) are the ones by codes, also `C(M)` of an
arbitrary channel `M`.
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder Topology
open Filter

variable {dA dB dE : ℕ} {V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ}

/-! ### The two bounds -/

/-- The limit of a superadditive sequence bounds each term. -/
lemma le_mul_of_superadditive {a : ℕ → ℝ} (hsup : ∀ m n : ℕ, a m + a n ≤ a (m + n)) {L : ℝ}
    (hL : Tendsto (fun n : ℕ => ((n + 1 : ℝ)⁻¹) * a (n + 1)) atTop (𝓝 L)) (n : ℕ) :
    a (n + 1) ≤ (n + 1 : ℝ) * L := by
  have hmul : ∀ k : ℕ, ((k : ℝ) + 1) * a (n + 1) ≤ a ((k + 1) * (n + 1)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h := hsup ((k + 1) * (n + 1)) (n + 1)
      rw [show (k + 1) * (n + 1) + (n + 1) = (k + 1 + 1) * (n + 1) by ring] at h
      push_cast
      linarith
  have hsub : Tendsto (fun k : ℕ => (k + 1) * (n + 1) - 1) atTop atTop :=
    tendsto_atTop_mono (fun k => by
      have : k + 1 ≤ (k + 1) * (n + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
      exact Nat.le_sub_one_of_lt this) tendsto_id
  have hpos : (0 : ℝ) < n + 1 := by positivity
  have h2 : ((n + 1 : ℝ)⁻¹) * a (n + 1) ≤ L := by
    refine ge_of_tendsto' (hL.comp hsub) fun k => ?_
    have h1 : (k + 1) * (n + 1) - 1 + 1 = (k + 1) * (n + 1) :=
      Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos n))
    have h3 : (((k + 1) * (n + 1) - 1 : ℕ) : ℝ) + 1 = (k + 1) * (n + 1) := by
      exact_mod_cast h1
    simp only [Function.comp_apply]
    rw [h1, h3, inv_mul_le_iff₀ hpos, ← mul_assoc, mul_inv, mul_comm (((k : ℝ) + 1)⁻¹), ← mul_assoc,
      mul_inv_cancel₀ hpos.ne', one_mul, le_inv_mul_iff₀ (by positivity)]
    exact hmul k
  rwa [inv_mul_le_iff₀ hpos] at h2

lemma holevoCap_pow_le (hV : IsCPTP V) (hdA : 0 < dA) (n : ℕ) :
    holevoCap (cpTensorPow V (n + 1)) ≤ (n + 1 : ℝ) * classicalCapacity V := by
  refine le_mul_of_superadditive (a := fun n => holevoCap (cpTensorPow V n)) (fun m n => ?_)
    (classicalCapacity_tendsto V hV hdA) n
  rw [holevoCap_of_isStinespringReindex (isStinespringReindex_pow_add V m n)]
  exact holevoCap_superadd (cpTensorPow_isCPTP hV m) (cpTensorPow_isCPTP hV n) (pow_pos hdA m)
    (pow_pos hdA n)

/-- The converse, for every channel. -/
theorem IsAchievableRate.le_classicalCapacity (hV : IsCPTP V) (hdA : 0 < dA) {R : ℝ}
    (hR : IsAchievableRate V (fun _ _ => True) R) : R ≤ classicalCapacity V := by
  refine IsAchievableRate.le hV ?_ hR
  filter_upwards [eventually_ge_atTop 1] with n hn C _
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  push_cast
  exact (le_csSup (holevoCap_bddAbove (cpTensorPow_isCPTP hV _)) ⟨C.mean, C.mean_state, rfl⟩).trans
    (holevoCap_pow_le hV hdA n)

/-- With the energy `0` everywhere there is no budget. -/
lemma isAchievableRate_of_lt_holevoCap (hV : IsCPTP V) (hdA : 0 < dA) {r : ℝ} (hr : 0 ≤ r)
    (hrχ : r < holevoCap V) : IsAchievableRate V (fun _ _ => True) r := by
  have hH : (0 : Matrix (Fin dA) (Fin dA) ℂ).IsHermitian := Matrix.isHermitian_zero
  have hE : minEig (0 : Matrix (Fin dA) (Fin dA) ℂ) ≤ 0 := by
    obtain ⟨ρ0, _, h⟩ := minEig_attained hH hdA
    rw [← h, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re]
  have hχ : holevoCapConstrained V 0 0 = holevoCap V := by
    unfold holevoCapConstrained holevoCap
    simp only [Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re, le_refl, true_and]
  exact (isAchievableRate_of_lt_holevoCapConstrained hV hdA hH hE hr (by rwa [hχ])).mono
    fun _ _ _ => trivial

/-- Achievable rates of blocks: a rate `r'` for `N^{⊗k}` gives the rate `r < r' / k` for `N`. -/
lemma IsAchievableRate.of_blocks (hV : IsCPTP V) (hdA : 0 < dA) {k : ℕ} (hk : 0 < k) {r r' : ℝ}
    (hr : 0 ≤ r) (hrr' : k * r < r')
    (h : IsAchievableRate (cpTensorPow V k) (fun _ _ => True) r') :
    IsAchievableRate V (fun _ _ => True) r := by
  obtain ⟨C, _, herr, hrate⟩ := h
  have hdiv : ∀ n : ℕ, ∃ C' : Code V n, C'.messages = (C (n / k)).messages ∧
      C'.errorProb = (C (n / k)).errorProb := by
    intro n
    have h1 := exists_code_of_blocks hV hdA k (n / k) (n % k) (C (n / k))
    rwa [Nat.div_add_mod] at h1
  choose C' hM herr' using hdiv
  have hto : Tendsto (fun n : ℕ => n / k) atTop atTop := Nat.tendsto_div_const_atTop hk.ne'
  refine ⟨C', fun _ => trivial, ?_, fun ε hε => ?_⟩
  · simp only [herr']
    exact herr.comp hto
  · have h1 := hto.eventually (hrate (r' - k * r) (by linarith))
    obtain ⟨N, hN⟩ := exists_nat_gt (k * r / ε)
    filter_upwards [h1, hto.eventually (eventually_ge_atTop 1), eventually_ge_atTop (max N 1)]
      with n hn1 hn2 hn3
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (le_trans (le_max_right N 1) hn3)
    have hNn : (N : ℝ) ≤ n := by exact_mod_cast (le_trans (le_max_left N 1) hn3)
    have hj0 : (0 : ℝ) < (n / k : ℕ) := by exact_mod_cast hn2
    rw [hM, le_div_iff₀ hn0]
    rw [sub_sub_cancel, le_div_iff₀ hj0] at hn1
    have h2 : (n : ℝ) ≤ k * (n / k : ℕ) + k := by
      have h3 := Nat.div_add_mod n k
      have h4 := Nat.mod_lt n hk
      exact_mod_cast (by omega : n ≤ k * (n / k) + k)
    have h5 : k * r ≤ ε * n := by
      have h6 := (div_lt_iff₀ hε).mp hN
      nlinarith
    have h7 := mul_le_mul_of_nonneg_right h2 hr
    nlinarith

/-- Every rate below the regularized Holevo quantity is achievable, for every channel. -/
theorem isAchievableRate_of_lt_classicalCapacity (hV : IsCPTP V) (hdA : 0 < dA) {r : ℝ} (hr : 0 ≤ r)
    (hrC : r < classicalCapacity V) : IsAchievableRate V (fun _ _ => True) r := by
  obtain ⟨n, hn⟩ := ((classicalCapacity_tendsto V hV hdA).eventually (lt_mem_nhds hrC)).exists
  have hpos : (0 : ℝ) < n + 1 := by positivity
  rw [lt_inv_mul_iff₀ hpos] at hn
  obtain ⟨r', h1, h2⟩ := exists_between hn
  have hr' : 0 ≤ r' := (mul_nonneg hpos.le hr).trans h1.le
  exact (isAchievableRate_of_lt_holevoCap (cpTensorPow_isCPTP hV (n + 1)) (pow_pos hdA _) hr'
    h2).of_blocks hV hdA (Nat.succ_pos n) hr (by push_cast; exact h1)

/-- The achievable rates have the least upper bound `lim_n n⁻¹ χ(N^{⊗n})`. -/
theorem isLUB_achievableRates (hV : IsCPTP V) (hdA : 0 < dA) :
    IsLUB { R : ℝ | IsAchievableRate V (fun _ _ => True) R } (classicalCapacity V) := by
  have h0 : IsAchievableRate V (fun _ _ => True) 0 := by
    obtain ⟨ρ0, hρ0⟩ := exists_densityMatrix_fin hdA
    exact (isAchievableRate_zero (H := 0) (E := 0) hV hρ0 (by simp)).mono fun _ _ _ => trivial
  refine ⟨fun R hR => IsAchievableRate.le_classicalCapacity hV hdA hR,
    fun b hb => le_of_forall_lt fun c hc => ?_⟩
  have hb0 : 0 ≤ b := hb h0
  rcases lt_or_ge c 0 with hc0 | hc0
  · linarith
  · obtain ⟨r, hcr, hr⟩ := exists_between hc
    exact lt_of_lt_of_le hcr (hb (isAchievableRate_of_lt_classicalCapacity hV hdA
      (hc0.trans hcr.le) hr))

/-- **The coding theorem:** the capacity by codes of every channel is the limit of `n⁻¹ χ(N^{⊗n})`. -/
theorem operationalCapacity_eq (hV : IsCPTP V) (hdA : 0 < dA) :
    operationalCapacity V = classicalCapacity V := by
  obtain ⟨ρ0, hρ0⟩ := exists_densityMatrix_fin hdA
  exact (isLUB_achievableRates hV hdA).csSup_eq ⟨0,
    (isAchievableRate_zero (H := 0) (E := 0) hV hρ0 (by simp)).mono fun _ _ _ => trivial⟩

/-- **Theorem 1.3 (2) by codes:** `C(N) = χ(N)` and `C(N ⊗ M) = χ(N) + C(M)`, for `N` with output or
environment dimension at most `2` and an arbitrary channel `M`. -/
theorem operationalCapacity_additive (hVuong : VuongTwoRowCompression) {dA' dB' dE' : ℕ}
    {W : Matrix (Fin dB' × Fin dE') (Fin dA') ℂ} (hV : IsCPTP V) (hW : IsCPTP W)
    (hdim : dB ≤ 2 ∨ dE ≤ 2) (hdA : 0 < dA) (hdA' : 0 < dA') :
    operationalCapacity V = holevoCap V ∧
      operationalCapacity (cpTensorFin V W) = holevoCap V + operationalCapacity W := by
  obtain ⟨_, h1, h2⟩ := theorem_1_3_capacity_formula.2 hVuong dA dB dE dA'
    dB' dE' V W hV hW hdim hdA hdA'
  rw [operationalCapacity_eq hV hdA, operationalCapacity_eq hW hdA',
    operationalCapacity_eq (cpTensorFin_isCPTP hV hW) (Nat.mul_pos hdA hdA')]
  exact ⟨h1, h2⟩

end QubitAdditivity
