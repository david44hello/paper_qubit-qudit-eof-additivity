/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import QubitAdditivity.Separable.Achieve

/-!
# The norm roofs of the powers and the fidelity of dilution

If the system `A` has at most two dimensions, then
`L_{1 / (1 - t)}(ρ^{⊗n}) ≤ ∑_{i ≤ n} 2 ^ (-i t) F_ρ^*(n, 2 ^ i)` for `0 ≤ t ≤ 1`, and
`L_∞(ρ^{⊗n}) ≤ F_ρ^*(n, 1)`. The eigenvalues are sorted into blocks of the lengths `1, 2, 4, ...`.
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder ENNReal
open MeasureTheory

/-! ### Dyadic blocks of a sorted finite sequence -/

section Sorted

variable {D : ℕ} {lam : Fin D → ℝ}

/-- The sum of the `2 ^ i` first members. -/
noncomputable def dyadicSum (lam : Fin D → ℝ) (i : ℕ) : ℝ :=
  ∑ m with m.val < 2 ^ i, lam m

lemma dyadicSum_nonneg (h0 : ∀ m, 0 ≤ lam m) (i : ℕ) : 0 ≤ dyadicSum lam i :=
  Finset.sum_nonneg fun m _ => h0 m

lemma pow_mul_le_dyadicSum (hanti : Antitone lam) {m : Fin D} {i : ℕ} (hi : 2 ^ i ≤ m.val + 1) :
    2 ^ i * lam m ≤ dyadicSum lam i := by
  have h1 : (Finset.univ.filter fun m' : Fin D => m'.val < 2 ^ i).card = 2 ^ i := by
    rw [Fin.card_filter_val_lt]
    have := m.isLt
    omega
  have h2 := Finset.card_nsmul_le_sum (Finset.univ.filter fun m' : Fin D => m'.val < 2 ^ i) lam
    (lam m) fun m' hm' => hanti (Fin.le_def.mpr (by
      have := (Finset.mem_filter.mp hm').2
      omega))
  rw [h1, nsmul_eq_mul] at h2
  exact_mod_cast h2

lemma le_dyadicSum_log (hanti : Antitone lam) (m : Fin D) :
    lam m ≤ dyadicSum lam (Nat.log 2 (m.val + 1)) / 2 ^ Nat.log 2 (m.val + 1) := by
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact pow_mul_le_dyadicSum hanti (Nat.pow_log_le_self 2 (Nat.succ_ne_zero _))

lemma card_log_eq_le (i : ℕ) :
    (Finset.univ.filter fun m : Fin D => Nat.log 2 (m.val + 1) = i).card ≤ 2 ^ i := by
  have h1 : (Finset.univ.filter fun m : Fin D => Nat.log 2 (m.val + 1) = i).card ≤
      (Finset.Ico (2 ^ i - 1) (2 ^ (i + 1) - 1)).card := by
    refine Finset.card_le_card_of_injOn Fin.val (fun m hm => ?_) Fin.val_injective.injOn
    have h2 : Nat.log 2 (m.val + 1) = i := (Finset.mem_filter.mp hm).2
    have h3 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero m.val)
    have h4 := Nat.lt_pow_succ_log_self one_lt_two (m.val + 1)
    rw [Nat.succ_eq_add_one, h2] at h3
    rw [h2] at h4
    exact Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
  refine h1.trans ?_
  rw [Nat.card_Ico, pow_succ]
  omega

lemma sum_rpow_le_rpow_sum {I : Type*} (s : Finset I) {c : I → ℝ} (hc : ∀ i ∈ s, 0 ≤ c i) {r : ℝ}
    (hr : 1 ≤ r) : ∑ i ∈ s, c i ^ r ≤ (∑ i ∈ s, c i) ^ r := by
  have hC : 0 ≤ ∑ i ∈ s, c i := Finset.sum_nonneg hc
  have h1 : ∀ x : ℝ, 0 ≤ x → x ^ r = x * x ^ (r - 1) := by
    intro x hx
    conv_lhs => rw [show r = 1 + (r - 1) by ring, Real.rpow_add_of_nonneg hx zero_le_one
      (by linarith), Real.rpow_one]
  rw [h1 _ hC, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [h1 _ (hc i hi)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hc i hi)
    (Finset.single_le_sum hc hi) (by linarith)) (hc i hi)

lemma block_rpow_eq {S t : ℝ} (hS : 0 ≤ S) (ht : t < 1) (i : ℕ) :
    2 ^ i * (S / 2 ^ i) ^ (1 - t)⁻¹ = ((2 : ℝ) ^ (-(i * t)) * S) ^ (1 - t)⁻¹ := by
  have h1 : (1 - t) ≠ 0 := by linarith
  have h2 : (2 : ℝ) ^ i = ((2 : ℝ) ^ (i * (1 - t))) ^ (1 - t)⁻¹ := by
    rw [← Real.rpow_mul zero_le_two, mul_assoc, mul_inv_cancel₀ h1, mul_one, Real.rpow_natCast]
  have h3 : (2 : ℝ) ^ (i * (1 - t)) * (S / 2 ^ i) = (2 : ℝ) ^ (-(i * t)) * S := by
    rw [show (i : ℝ) * (1 - t) = -(i * t) + i by ring, Real.rpow_add two_pos, Real.rpow_natCast]
    field_simp
  conv_lhs => rw [show (2 : ℝ) ^ i * (S / 2 ^ i) ^ (1 - t)⁻¹ =
    ((2 : ℝ) ^ (i * (1 - t))) ^ (1 - t)⁻¹ * (S / 2 ^ i) ^ (1 - t)⁻¹ by rw [← h2]]
  rw [← Real.mul_rpow (by positivity) (by positivity), h3]

lemma sum_comp_log_le {n : ℕ} (hD : D ≤ 2 ^ n) {F : ℕ → ℝ} (hF : ∀ i, 0 ≤ F i) :
    ∑ m : Fin D, F (Nat.log 2 (m.val + 1)) ≤ ∑ i ∈ Finset.range (n + 1), 2 ^ i * F i := by
  have hlog : ∀ m ∈ (Finset.univ : Finset (Fin D)),
      Nat.log 2 (m.val + 1) ∈ Finset.range (n + 1) := by
    intro m _
    have h1 : Nat.log 2 (m.val + 1) ≤ Nat.log 2 (2 ^ n) :=
      Nat.log_mono_right (by have := m.isLt; omega)
    rw [Nat.log_pow one_lt_two] at h1
    exact Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_fiberwise_of_maps_to hlog]
  refine Finset.sum_le_sum fun i _ => ?_
  have h2 : ∑ m : Fin D with Nat.log 2 (m.val + 1) = i, F (Nat.log 2 (m.val + 1)) =
      ∑ m : Fin D with Nat.log 2 (m.val + 1) = i, F i :=
    Finset.sum_congr rfl fun m hm => by rw [(Finset.mem_filter.mp hm).2]
  rw [h2, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hF i)
  exact_mod_cast card_log_eq_le i

/-- **The dyadic bound of a norm of finite order.** -/
theorem rpow_sum_le_dyadic {n : ℕ} (hD : D ≤ 2 ^ n) (h0 : ∀ m, 0 ≤ lam m) (hanti : Antitone lam)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (∑ m, lam m ^ (1 - t)⁻¹) ^ (1 / (1 - t)⁻¹) ≤
      ∑ i ∈ Finset.range (n + 1), (2 : ℝ) ^ (-(i * t)) * dyadicSum lam i := by
  set r := (1 - t)⁻¹
  have hr : 1 ≤ r := (one_le_inv₀ (by linarith)).mpr (by linarith)
  have hc : ∀ i ∈ Finset.range (n + 1), 0 ≤ (2 : ℝ) ^ (-(i * t)) * dyadicSum lam i := fun i _ =>
    mul_nonneg (by positivity) (dyadicSum_nonneg h0 i)
  have h1 : ∑ m, lam m ^ r ≤ ∑ i ∈ Finset.range (n + 1),
      ((2 : ℝ) ^ (-(i * t)) * dyadicSum lam i) ^ r := by
    have h2 := sum_comp_log_le hD (F := fun i => (dyadicSum lam i / 2 ^ i) ^ r) fun i =>
      Real.rpow_nonneg (div_nonneg (dyadicSum_nonneg h0 i) (by positivity)) _
    refine (Finset.sum_le_sum fun m _ => Real.rpow_le_rpow (h0 m) (le_dyadicSum_log hanti m)
      (by linarith)).trans (h2.trans (le_of_eq ?_))
    exact Finset.sum_congr rfl fun i _ => block_rpow_eq (dyadicSum_nonneg h0 i) ht1 i
  have h3 := Real.rpow_le_rpow (Finset.sum_nonneg fun m _ => Real.rpow_nonneg (h0 m) r)
    (h1.trans (sum_rpow_le_rpow_sum _ hc hr)) (by positivity : 0 ≤ 1 / r)
  rwa [one_div, Real.rpow_rpow_inv (Finset.sum_nonneg hc) (by positivity), ← one_div] at h3

lemma le_dyadicSum_zero (h0 : ∀ m, 0 ≤ lam m) (hanti : Antitone lam) (m : Fin D) :
    lam m ≤ dyadicSum lam 0 := by
  have hD : 0 < D := m.pos
  have h1 : lam m ≤ lam ⟨0, hD⟩ := hanti (Fin.le_def.mpr (Nat.zero_le _))
  exact h1.trans (Finset.single_le_sum (f := lam) (fun m _ => h0 m)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩))

end Sorted

/-! ### Dyadic sets of eigenvalues -/

section Matrix

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- Sets of `2 ^ i` largest eigenvalues that bound all norms. -/
lemma exists_dyadic_sets {A : Matrix σ σ ℂ} (hA : A.PosSemidef) :
    ∃ T : ℕ → Finset σ, (∀ i, (T i).card ≤ 2 ^ i) ∧
      matNorm ⊤ A ≤ ∑ x ∈ T 0, hermEigenvalues A x ∧
      ∀ n, Fintype.card σ ≤ 2 ^ n → ∀ t : ℝ, 0 ≤ t → t ≤ 1 → matNorm (dilutionOrder t) A ≤
        ∑ i ∈ Finset.range (n + 1), (2 : ℝ) ^ (-(i * t)) * ∑ x ∈ T i, hermEigenvalues A x := by
  have h0 := hermEigenvalues_nonneg hA
  obtain ⟨π, hπ⟩ := exists_antitone_perm (hermEigenvalues A ∘ (Fintype.equivFin σ).symm)
  let e : Fin (Fintype.card σ) ≃ σ := π.trans (Fintype.equivFin σ).symm
  let lam : Fin (Fintype.card σ) → ℝ := fun m => hermEigenvalues A (e m)
  have hanti : Antitone lam := hπ
  have hlam : ∀ m, 0 ≤ lam m := fun m => h0 _
  let T : ℕ → Finset σ := fun i =>
    (Finset.univ.filter fun m : Fin (Fintype.card σ) => m.val < 2 ^ i).map e.toEmbedding
  have hT : ∀ i, ∑ x ∈ T i, hermEigenvalues A x = dyadicSum lam i := fun i => Finset.sum_map _ _ _
  have htop : matNorm ⊤ A ≤ ∑ x ∈ T 0, hermEigenvalues A x := by
    rw [hT, matNorm_top, schattenInftyNorm_le_iff hA (dyadicSum_nonneg hlam 0)]
    intro x
    have h1 := le_dyadicSum_zero hlam hanti (e.symm x)
    simp only [lam, Equiv.apply_symm_apply] at h1
    exact h1
  refine ⟨T, fun i => ?_, htop, fun n hn t ht0 ht1 => ?_⟩
  · rw [Finset.card_map, Fin.card_filter_val_lt]
    omega
  · rcases ht1.eq_or_lt with h | h
    · subst h
      rw [dilutionOrder_one]
      refine htop.trans ?_
      have h1 := Finset.single_le_sum (s := Finset.range (n + 1)) (f := fun i : ℕ =>
        (2 : ℝ) ^ (-(i * (1 : ℝ))) * ∑ x ∈ T i, hermEigenvalues A x) (fun i _ =>
        mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => h0 x))
        (Finset.mem_range.mpr (Nat.succ_pos n))
      simpa using h1
    · have hr : 1 ≤ (dilutionOrder t).toReal := by
        rw [dilutionOrder_toReal h.le]
        exact (one_le_inv₀ (by linarith)).mpr (by linarith)
      simp only [matNorm, if_neg (dilutionOrder_ne_top h), hT]
      rw [schattenNorm_eq_of_posSemidef hA hr, dilutionOrder_toReal h.le,
        ← e.sum_comp fun x => hermEigenvalues A x ^ (1 - t)⁻¹]
      exact rpow_sum_le_dyadic hn hlam hanti ht0 h

end Matrix

/-! ### The norm roofs of the powers -/

section Roof

variable {α β : Type} [Countable α] [Countable β]

open scoped Classical in
/-- If a norm is at most a combination of sums of the `k i` largest eigenvalues, then the norm roof
of `ρ^{⊗n}` is at most the same combination of the fidelities `F_ρ^*(n, k i)`. -/
lemma normRoof_le_sum_dilutionFidelity {r : ℝ≥0∞} (hr : 1 ≤ r) {ρ : Matrix (α × β) (α × β) ℂ}
    (hρ : IsState ρ) (n : ℕ) {I : Finset ℕ} {c : ℕ → ℝ} (hc : ∀ i, 0 ≤ c i) {k : ℕ → ℕ}
    (hk : ∀ i, 0 < k i) (h : ∀ (s : Finset (Fin n → α)) (u : Finset (Fin n → β)) (v : s × u → ℂ),
      ∃ T : ℕ → Finset s, (∀ i, (T i).card ≤ k i) ∧ pureNorm r v ≤ ∑ i ∈ I, c i *
        ∑ x ∈ T i, hermEigenvalues (ptraceR (pureProj v)) x) :
    normRoof r (tensorPower ρ n) ≤ ∑ i ∈ I, ENNReal.ofReal (c i) * dilutionFidelity ρ n (k i) := by
  refine iSup₂_le fun μ hμ => ?_
  rw [lintegral_stateNorm_eq hr hμ]
  refine iSup_le fun p => ?_
  have := hμ.prob
  obtain ⟨m, v, hv1, hv2⟩ := exists_finite_ensemble (μ := μ)
    (X := fun ψ (q : p.1 × p.2) => ψ (q.1, q.2)) (fun a b => hμ.integrable (by fun_prop))
    (g := pureNorm r) (fun a v ha => pureNorm_sqrt_smul hr a v ha)
    (hμ.integrable (continuous_blockNorm hr p.1 p.2))
  have hv : ∀ a b, ∑ l, v l a * star (v l b) = tensorPower ρ n (a.1, a.2) (b.1, b.2) :=
    fun a b => by rw [hv1]; exact hμ.barycenter _ _
  choose T hT hle using fun l => h p.1 p.2 (v l)
  have h1 : ∫ ψ, blockNorm r p.1 p.2 ψ ∂μ ≤ ∑ i ∈ I, c i *
      ∑ l, ∑ x ∈ T l i, hermEigenvalues (ptraceR (pureProj (v l))) x := by
    refine le_trans (le_of_eq hv2.symm) ((Finset.sum_le_sum fun l _ => hle l).trans (le_of_eq ?_))
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  have h2 : ∀ l i, 0 ≤ ∑ x ∈ T l i, hermEigenvalues (ptraceR (pureProj (v l))) x := fun l i =>
    Finset.sum_nonneg fun x _ => hermEigenvalues_nonneg (ptraceR_pureProj_posSemidef' (v l)) x
  refine (ENNReal.ofReal_le_ofReal h1).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ =>
    mul_nonneg (hc i) (Finset.sum_nonneg fun l _ => h2 l i)]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [ENNReal.ofReal_mul (hc i)]
  gcongr
  exact ofReal_sum_eigenvalues_le_dilutionFidelity hρ n (hk i) Subtype.val_injective
    Subtype.val_injective v hv (fun l => T l i) fun l => hT l i

/-- `L_∞(ρ^{⊗n}) ≤ F_ρ^*(n, 1)`. -/
theorem normRoof_top_le {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsState ρ) (n : ℕ) :
    normRoof ⊤ (tensorPower ρ n) ≤ dilutionFidelity ρ n 1 := by
  classical
  have h1 := normRoof_le_sum_dilutionFidelity le_top hρ n (I := {0}) (c := fun _ => 1)
    (fun _ => zero_le_one) (k := fun i => 2 ^ i) (fun i => by positivity) fun s u v => by
      obtain ⟨T, hT, h2, -⟩ := exists_dyadic_sets (ptraceR_pureProj_posSemidef' v)
      refine ⟨T, hT, ?_⟩
      rw [Finset.sum_singleton, one_mul]
      refine h2.trans (le_of_eq ?_)
      congr!
  simpa using h1

/-- **The norm roofs of the powers are at most a sum of `n + 1` fidelities.** -/
theorem normRoof_tensorPower_le_sum [Fintype α] (hα : Fintype.card α ≤ 2)
    {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsState ρ) (n : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    normRoof (dilutionOrder t) (tensorPower ρ n) ≤ ∑ i ∈ Finset.range (n + 1),
      ENNReal.ofReal ((2 : ℝ) ^ (-(i * t))) * dilutionFidelity ρ n (2 ^ i) := by
  classical
  refine normRoof_le_sum_dilutionFidelity (one_le_dilutionOrder ht0) hρ n
    (c := fun i => (2 : ℝ) ^ (-(i * t))) (fun i => by positivity) (k := fun i => 2 ^ i)
    (fun i => by positivity) fun s u v => ?_
  obtain ⟨T, hT, -, h2⟩ := exists_dyadic_sets (ptraceR_pureProj_posSemidef' v)
  have hcard : Fintype.card s ≤ 2 ^ n := by
    refine (Fintype.card_subtype_le _).trans ?_
    rw [Fintype.card_fun, Fintype.card_fin]
    exact Nat.pow_le_pow_left hα n
  refine ⟨T, hT, (h2 n hcard t ht0 ht1).trans (le_of_eq ?_)⟩
  congr!

end Roof

end QubitAdditivity
