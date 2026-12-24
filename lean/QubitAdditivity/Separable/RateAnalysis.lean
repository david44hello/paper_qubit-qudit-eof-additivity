/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib

/-!
# The exponent of a supermultiplicative array

Let `F n k ∈ (0, 1]` grow with `k`, with `F n k * F m l ≤ F (n + m) (k l)`. If
`F n k ≤ k ^ t e ^ (-n a(t))` and `e ^ (-n a(t)) ≤ ∑_{i ≤ n} 2 ^ (-i t) F n (2 ^ i)` for `0 ≤ t ≤ 1`,
then `-(1 / n) log F n ⌊e ^ (n R)⌋` tends to `sup_{0 ≤ t ≤ 1} (a(t) - t R)` for every `R ≥ 0`.

The limit exists by Fekete's lemma and is convex in `R` by time sharing. A supporting line with the
slope `-t` gives the upper bound.
-/

@[expose] public section

namespace QubitAdditivity

open Filter Topology

/-- The assumptions on the array `F` and the function `a`. -/
structure RateArray (F : ℕ → ℕ → ℝ) (a : ℝ → ℝ) : Prop where
  pos : ∀ n k, 0 < k → 0 < F n k
  le_one : ∀ n k, F n k ≤ 1
  mono : ∀ n, Monotone (F n)
  mul_le : ∀ n m k l, F n k * F m l ≤ F (n + m) (k * l)
  upper : ∀ (n k : ℕ) (t : ℝ), 0 ≤ t → t ≤ 1 → F n k ≤ (k : ℝ) ^ t * Real.exp (-(n * a t))
  lower : ∀ (n : ℕ) (t : ℝ), 0 ≤ t → t ≤ 1 → Real.exp (-(n * a t)) ≤
    ∑ i ∈ Finset.range (n + 1), (2 : ℝ) ^ (-(i * t)) * F n (2 ^ i)
  lower_one : ∀ n : ℕ, Real.exp (-(n * a 1)) ≤ F n 1

namespace RateArray

variable {F : ℕ → ℕ → ℝ} {a : ℝ → ℝ}

/-- `-log F n ⌊e ^ (n R)⌋`. -/
noncomputable def cost (F : ℕ → ℕ → ℝ) (R : ℝ) (n : ℕ) : ℝ :=
  -Real.log (F n ⌊Real.exp (n * R)⌋₊)

/-- The limit of `cost F R n / n`. -/
noncomputable def rate (F : ℕ → ℕ → ℝ) (R : ℝ) : ℝ :=
  sInf ((fun n : ℕ => cost F R n / n) '' Set.Ici 1)

lemma floor_pos {x : ℝ} (hx : 0 ≤ x) : 0 < ⌊Real.exp x⌋₊ :=
  Nat.floor_pos.mpr (Real.one_le_exp hx)

lemma floor_mul_floor_le (x y : ℝ) :
    ⌊Real.exp x⌋₊ * ⌊Real.exp y⌋₊ ≤ ⌊Real.exp (x + y)⌋₊ := by
  refine Nat.le_floor ?_
  rw [Nat.cast_mul, Real.exp_add]
  exact mul_le_mul (Nat.floor_le (Real.exp_pos x).le) (Nat.floor_le (Real.exp_pos y).le)
    (Nat.cast_nonneg _) (Real.exp_pos x).le

variable (h : RateArray F a)

include h

lemma cost_nonneg {R : ℝ} (hR : 0 ≤ R) (n : ℕ) : 0 ≤ cost F R n :=
  neg_nonneg.mpr (Real.log_nonpos (h.pos n _ (floor_pos (by positivity))).le (h.le_one n _))

/-- **Time sharing.** -/
lemma cost_add_le {x y R : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {m n : ℕ}
    (hR : m * x + n * y ≤ ((m + n : ℕ) : ℝ) * R) :
    cost F R (m + n) ≤ cost F x m + cost F y n := by
  have h1 := h.pos m _ (floor_pos (x := m * x) (by positivity))
  have h2 := h.pos n _ (floor_pos (x := n * y) (by positivity))
  have h3 : F m ⌊Real.exp (m * x)⌋₊ * F n ⌊Real.exp (n * y)⌋₊ ≤
      F (m + n) ⌊Real.exp ((m + n : ℕ) * R)⌋₊ :=
    (h.mul_le m n _ _).trans (h.mono _ ((floor_mul_floor_le _ _).trans
      (Nat.floor_mono (Real.exp_le_exp.mpr hR))))
  have h4 := Real.log_le_log (mul_pos h1 h2) h3
  rw [Real.log_mul h1.ne' h2.ne'] at h4
  simp only [cost]
  linarith

lemma subadditive {R : ℝ} (hR : 0 ≤ R) : Subadditive (cost F R) := fun m n =>
  h.cost_add_le hR hR (le_of_eq (by push_cast; ring))

lemma bddBelow {R : ℝ} (hR : 0 ≤ R) : BddBelow (Set.range fun n : ℕ => cost F R n / n) :=
  ⟨0, by
    rintro _ ⟨n, rfl⟩
    exact div_nonneg (h.cost_nonneg hR n) (Nat.cast_nonneg n)⟩

lemma lim_eq {R : ℝ} (hR : 0 ≤ R) : (h.subadditive hR).lim = rate F R := by
  rw [Subadditive.lim]
  rfl

lemma tendsto_rate {R : ℝ} (hR : 0 ≤ R) :
    Tendsto (fun n : ℕ => cost F R n / n) atTop (𝓝 (rate F R)) := by
  rw [← h.lim_eq hR]
  exact (h.subadditive hR).tendsto_lim (h.bddBelow hR)

lemma rate_le {R : ℝ} (hR : 0 ≤ R) {n : ℕ} (hn : n ≠ 0) : rate F R ≤ cost F R n / n := by
  rw [← h.lim_eq hR]
  exact (h.subadditive hR).lim_le_div (h.bddBelow hR) hn

lemma rate_antitone {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : rate F y ≤ rate F x := by
  refine le_of_tendsto_of_tendsto' (h.tendsto_rate (hx.trans hxy)) (h.tendsto_rate hx) fun n => ?_
  refine div_le_div_of_nonneg_right (neg_le_neg ?_) (Nat.cast_nonneg n)
  exact Real.log_le_log (h.pos n _ (floor_pos (by positivity))) (h.mono n
    (Nat.floor_mono (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy (Nat.cast_nonneg n)))))

lemma rate_convex_aux {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpq : p + q = 1) : rate F (p * x + q * y) ≤ p * rate F x + q * rate F y := by
  have hy := hx.trans hxy
  have hR : 0 ≤ p * x + q * y := by positivity
  let n' : ℕ → ℕ := fun n => ⌊q * n⌋₊
  let m : ℕ → ℕ := fun n => n - n' n
  have hn'le : ∀ n : ℕ, (n' n : ℝ) ≤ q * n := fun n => Nat.floor_le (by positivity)
  have hn' : ∀ n, n' n ≤ n := by
    intro n
    have h1 : (n' n : ℝ) ≤ n := (hn'le n).trans (by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith)
    exact_mod_cast h1
  have hm : ∀ n : ℕ, (m n : ℝ) = n - n' n := fun n => Nat.cast_sub (hn' n)
  have hadd : ∀ n, m n + n' n = n := fun n => Nat.sub_add_cancel (hn' n)
  have hle : ∀ n : ℕ, cost F (p * x + q * y) n ≤ cost F x (m n) + cost F y (n' n) := by
    intro n
    have h1 := h.cost_add_le (R := p * x + q * y) (m := m n) (n := n' n) hx hy (by
      rw [hadd, hm]
      have h2 := hn'le n
      have h3 : p = 1 - q := by linarith
      subst h3
      nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr hxy)])
    rwa [hadd] at h1
  have hq1 : Tendsto (fun n : ℕ => (n' n : ℝ) / n) atTop (𝓝 q) :=
    (tendsto_nat_floor_mul_div_atTop hq.le).comp tendsto_natCast_atTop_atTop
  have hp1 : Tendsto (fun n : ℕ => (m n : ℝ) / n) atTop (𝓝 p) := by
    have h1 : Tendsto (fun n : ℕ => 1 - (n' n : ℝ) / n) atTop (𝓝 (1 - q)) :=
      tendsto_const_nhds.sub hq1
    rw [show 1 - q = p by linarith] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    rw [hm, sub_div, div_self (by exact_mod_cast hn)]
  have hinf : ∀ {f : ℕ → ℕ} {c : ℝ}, 0 < c →
      Tendsto (fun n : ℕ => (f n : ℝ) / n) atTop (𝓝 c) → Tendsto f atTop atTop := by
    intro f c hc hf
    have h1 := hf.pos_mul_atTop hc (tendsto_natCast_atTop_atTop (R := ℝ))
    refine tendsto_natCast_atTop_iff.mp (h1.congr' ?_)
    filter_upwards [eventually_ne_atTop 0] with n hn
    exact div_mul_cancel₀ _ (by exact_mod_cast hn)
  have h1 := hp1.mul ((h.tendsto_rate hx).comp (hinf hp hp1))
  have h2 := hq1.mul ((h.tendsto_rate hy).comp (hinf hq hq1))
  refine le_of_tendsto_of_tendsto (h.tendsto_rate hR) (h1.add h2) ?_
  filter_upwards [eventually_ne_atTop 0, (hinf hp hp1).eventually_ne_atTop 0,
    (hinf hq hq1).eventually_ne_atTop 0] with n h3 h4 h5
  have h3' : (n : ℝ) ≠ 0 := by exact_mod_cast h3
  have h4' : (m n : ℝ) ≠ 0 := by exact_mod_cast h4
  have h5' : (n' n : ℝ) ≠ 0 := by exact_mod_cast h5
  refine (div_le_div_of_nonneg_right (hle n) (Nat.cast_nonneg n)).trans (le_of_eq ?_)
  simp only [Function.comp_apply]
  field_simp

lemma rate_convexOn : ConvexOn ℝ (Set.Ici 0) (rate F) :=
  LinearOrder.convexOn_of_lt (convex_Ici 0) fun _ hx _ _ hxy _ _ hp hq hpq =>
    h.rate_convex_aux hx hxy.le hp hq hpq

/-- The rate is at least every line `a(t) - t R`. -/
lemma sub_le_rate {R t : ℝ} (hR : 0 ≤ R) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : a t - t * R ≤ rate F R := by
  refine ge_of_tendsto (h.tendsto_rate hR) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk := floor_pos (x := n * R) (by positivity)
  have hk' : (0 : ℝ) < ⌊Real.exp (n * R)⌋₊ := by exact_mod_cast hk
  have h1 := Real.log_le_log (h.pos n _ hk) (h.upper n _ t ht0 ht1)
  rw [Real.log_mul (Real.rpow_pos_of_pos hk' t).ne' (Real.exp_pos _).ne', Real.log_exp,
    Real.log_rpow hk'] at h1
  have h2 : Real.log ⌊Real.exp (n * R)⌋₊ ≤ n * R := by
    have h3 := Real.log_le_log hk' (Nat.floor_le (Real.exp_pos (n * R)).le)
    rwa [Real.log_exp] at h3
  rw [le_div_iff₀ hn', cost]
  nlinarith [mul_le_mul_of_nonneg_left h2 ht0]

lemma rate_zero_le : rate F 0 ≤ a 1 := by
  refine (h.rate_le le_rfl one_ne_zero).trans ?_
  have h1 := Real.log_le_log (Real.exp_pos _) (h.lower_one 1)
  rw [Real.log_exp, Nat.cast_one, one_mul] at h1
  simp only [cost, mul_zero, Real.exp_zero, Nat.floor_one, Nat.cast_one, div_one]
  linarith

/-- For each `n`, one of the `n + 1` terms of the lower bound is large. -/
lemma exists_rate_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {n : ℕ} (hn : 0 < n) :
    ∃ R, 0 ≤ R ∧ rate F R + t * R ≤ a t + Real.log (n + 1) / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < n + 1 := by linarith
  obtain ⟨i, -, hi⟩ : ∃ i ∈ Finset.range (n + 1), Real.exp (-(n * a t)) / (n + 1) ≤
      (2 : ℝ) ^ (-(i * t)) * F n (2 ^ i) := by
    refine Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero n)) ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_succ,
      mul_div_cancel₀ _ hn1.ne']
    exact h.lower n t ht0 ht1
  have hF := h.pos n (2 ^ i) (by positivity)
  have h1 := Real.log_le_log (by positivity) hi
  rw [Real.log_div (Real.exp_pos _).ne' hn1.ne', Real.log_exp,
    Real.log_mul (by positivity) hF.ne', Real.log_rpow two_pos] at h1
  have hR : 0 ≤ i * Real.log 2 / n := by positivity
  refine ⟨i * Real.log 2 / n, hR, ?_⟩
  have h2 := h.rate_le hR hn.ne'
  have h3 : ⌊Real.exp (n * (i * Real.log 2 / n))⌋₊ = 2 ^ i := by
    rw [mul_div_cancel₀ _ hn'.ne', Real.exp_nat_mul, Real.exp_log two_pos]
    exact_mod_cast Nat.floor_natCast (R := ℝ) (2 ^ i)
  rw [cost, h3] at h2
  have h4 : (-Real.log (F n (2 ^ i))) / n + t * (i * Real.log 2 / n) ≤
      a t + Real.log (n + 1) / n := by
    have h5 : (-Real.log (F n (2 ^ i))) / n + t * (i * Real.log 2 / n) =
        (-Real.log (F n (2 ^ i)) + t * i * Real.log 2) / n := by ring
    have h6 : a t + Real.log (n + 1) / n = (n * a t + Real.log (n + 1)) / n := by
      field_simp
    rw [h5, h6]
    refine div_le_div_of_nonneg_right ?_ hn'.le
    linarith
  linarith

omit h in
lemma tendsto_log_div : Tendsto (fun n : ℕ => Real.log (n + 1) / n) atTop (𝓝 0) := by
  have h1 := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds (C := 1))
  have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / n) atTop (𝓝 1) := by
    have h3 : Tendsto (fun n : ℕ => 1 + 1 / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
    rw [add_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    rw [add_div, div_self (by exact_mod_cast hn)]
  have h4 := h1.mul h2
  rw [zero_mul] at h4
  refine h4.congr fun n => ?_
  have h5 : (n : ℝ) + 1 ≠ 0 := by positivity
  simp only [Function.comp_apply, id_eq]
  field_simp

omit h in
/-- A supporting line of a convex function. -/
lemma exists_supporting_line {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f) {x : ℝ} (hx : 0 < x) :
    ∃ s, ∀ y, 0 ≤ y → f x + s * (y - x) ≤ f y := by
  have hint : x ∈ interior (Set.Ici (0 : ℝ)) := by rwa [interior_Ici]
  refine ⟨derivWithin f (Set.Ioi x) x, fun y hy => ?_⟩
  rcases lt_trichotomy y x with hyx | rfl | hyx
  · have h1 := (hf.slope_le_leftDeriv_of_mem_interior hy hint hyx).trans
      (hf.leftDeriv_le_rightDeriv_of_mem_interior hint)
    rw [slope_def_field, div_le_iff₀ (by linarith)] at h1
    linarith
  · simp
  · have h1 := hf.rightDeriv_le_slope_of_mem_interior hint hy hyx
    rw [slope_def_field, le_div_iff₀ (by linarith)] at h1
    linarith

/-- The rate is reached by one of the lines. -/
lemma exists_rate_le_line {R : ℝ} (hR : 0 ≤ R) : ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ rate F R ≤ a t - t * R := by
  rcases hR.eq_or_lt with rfl | hR
  · exact ⟨1, zero_le_one, le_rfl, by simpa using h.rate_zero_le⟩
  obtain ⟨s, hs⟩ := exists_supporting_line h.rate_convexOn hR
  have hs0 : s ≤ 0 := by
    have h1 := hs (R + 1) (by linarith)
    have h2 := h.rate_antitone hR.le (by linarith : R ≤ R + 1)
    linarith
  by_cases hs1 : -s ≤ 1
  · refine ⟨-s, neg_nonneg.mpr hs0, hs1, ?_⟩
    have h1 : ∀ᶠ n : ℕ in atTop, rate F R + -s * R ≤ a (-s) + Real.log (n + 1) / n := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      obtain ⟨R', hR', h2⟩ := h.exists_rate_le (neg_nonneg.mpr hs0) hs1 hn
      have h3 := hs R' hR'
      linarith
    have h2 := ge_of_tendsto (tendsto_const_nhds.add tendsto_log_div) h1
    linarith
  · refine ⟨1, zero_le_one, le_rfl, ?_⟩
    have h1 := hs 0 le_rfl
    have h2 := h.rate_zero_le
    nlinarith

/-- **The exponent is the Legendre transform of `a`.** -/
theorem rate_eq {R : ℝ} (hR : 0 ≤ R) :
    rate F R = ⨆ t : Set.Icc (0 : ℝ) 1, (a t - t * R) := by
  have hbdd : BddAbove (Set.range fun t : Set.Icc (0 : ℝ) 1 => a t - t * R) :=
    ⟨rate F R, by
      rintro _ ⟨t, rfl⟩
      exact h.sub_le_rate hR t.2.1 t.2.2⟩
  haveI : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, by simp⟩⟩
  refine le_antisymm ?_ (ciSup_le fun t => h.sub_le_rate hR t.2.1 t.2.2)
  obtain ⟨t, ht0, ht1, h1⟩ := h.exists_rate_le_line hR
  exact h1.trans (le_ciSup hbdd ⟨t, ht0, ht1⟩)

theorem tendsto_exponent {R : ℝ} (hR : 0 ≤ R) :
    Tendsto (fun n : ℕ => -Real.log (F n ⌊Real.exp (n * R)⌋₊) / n) atTop
      (𝓝 (⨆ t : Set.Icc (0 : ℝ) 1, (a t - t * R))) := by
  rw [← h.rate_eq hR]
  exact h.tendsto_rate hR

end RateArray

end QubitAdditivity
