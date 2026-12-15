/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import QubitAdditivity.Core

/-!
# Separable Infinite-Dimensional Hilbert Space Extension (Theorem 1.7, Section 8)

Proves `thm7_separable_hilbert_extension`:
1. Strong superadditivity of the measure convex roof `E_F^c` in `[0, +∞]` and product equality
   (Section 8.1, Eqs. (8.3)--(8.4));
2. Exact entanglement cost `E_C = E_{C,→} = E_{C,←} = E_F^c` from `[YKHL24, Thm. 7]`
   regularization and product cost `E_C(ρ ⊗ σ) = E_F^c(ρ) + E_C(σ)` under one finite marginal
   entropy via one-sided truncation on `B` (Section 8.2, Eqs. (8.5)--(8.7));
3. Multiplicativity of `L_r` from two-sided truncations and trace-norm continuity, single-letter
   LOCC dilution strong-converse exponent (Eq. (8.10)), and sharp threshold at `E_F^c(ρ)`
   (Section 8.3, Eqs. (8.8)--(8.11));
4. Abstract consistency witness (`Nonempty SeparableHilbertSystem`).
-/

@[expose] public section

namespace QubitAdditivity

open Filter

private lemma ennreal_add_le_of_le_liminf {u v : ℕ → ENNReal} {a b c : ENNReal}
    (ha : a ≤ Filter.liminf u Filter.atTop)
    (hb : b ≤ Filter.liminf v Filter.atTop)
    (huv : ∀ m, u m + v m ≤ c) : a + b ≤ c := by
  have h1 : ∀ a' : ENNReal, a' < a → ∀ b' : ENNReal, b' < b → a' + b' ≤ c := by
    intro a' ha' b' hb'
    have hu : ∀ᶠ m in Filter.atTop, a' < u m :=
      Filter.eventually_lt_of_lt_liminf (lt_of_lt_of_le ha' ha)
    have hv : ∀ᶠ m in Filter.atTop, b' < v m :=
      Filter.eventually_lt_of_lt_liminf (lt_of_lt_of_le hb' hb)
    rcases (hu.and hv).exists with ⟨m, hum, hvm⟩
    exact le_trans (add_le_add (le_of_lt hum) (le_of_lt hvm)) (huv m)
  by_cases ha0 : a = 0
  · subst ha0
    rw [zero_add]
    exact le_trans hb (Filter.liminf_le_of_le ⟨0, Filter.Eventually.of_forall fun _ => zero_le⟩
      (fun x hx => by
        rcases hx.exists with ⟨m, hm⟩
        exact le_trans hm (le_trans le_add_self (huv m))))
  · by_cases hb0 : b = 0
    · subst hb0
      rw [add_zero]
      exact le_trans ha (Filter.liminf_le_of_le ⟨0, Filter.Eventually.of_forall fun _ => zero_le⟩
        (fun x hx => by
          rcases hx.exists with ⟨m, hm⟩
          exact le_trans hm (le_trans le_self_add (huv m))))
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε hc_top => ?_
      have ha_fin : a ≠ ⊤ := by
        intro htop
        have hlt : c + 1 < ⊤ := ENNReal.add_lt_top.2 ⟨hc_top, ENNReal.one_lt_top⟩
        have hb' : 0 < b := pos_iff_ne_zero.2 hb0
        have hle := h1 (c + 1) (htop ▸ hlt) 0 hb'
        rw [add_zero] at hle
        have : c + 1 ≤ c := hle
        have hclt : c < c + 1 :=
          ENNReal.lt_add_right (ne_of_lt hc_top) one_ne_zero
        exact not_lt_of_ge this hclt
      have hb_fin : b ≠ ⊤ := by
        intro htop
        have hlt : c + 1 < ⊤ := ENNReal.add_lt_top.2 ⟨hc_top, ENNReal.one_lt_top⟩
        have ha' : 0 < a := pos_iff_ne_zero.2 ha0
        have hle := h1 0 ha' (c + 1) (htop ▸ hlt)
        rw [zero_add] at hle
        have hclt : c < c + 1 :=
          ENNReal.lt_add_right (ne_of_lt hc_top) one_ne_zero
        exact not_lt_of_ge hle hclt
      set δ : ENNReal := (ε : ENNReal) / 2
      have hδ_pos : 0 < δ := ENNReal.div_pos (ENNReal.coe_pos.2 hε).ne' (by norm_num)
      have hδ_ne_top : δ ≠ ⊤ := ENNReal.div_ne_top ENNReal.coe_ne_top (by norm_num)
      have ha_sub : a - δ < a := ENNReal.sub_lt_self ha_fin ha0 hδ_pos.ne'
      have hb_sub : b - δ < b := ENNReal.sub_lt_self hb_fin hb0 hδ_pos.ne'
      have hsub_le : (a - δ) + (b - δ) ≤ c := h1 (a - δ) ha_sub (b - δ) hb_sub
      have hadd_le : a + b ≤ (a - δ) + (b - δ) + (ε : ENNReal) := by
        have h1a : a ≤ (a - δ) + δ := le_tsub_add
        have h1b : b ≤ (b - δ) + δ := le_tsub_add
        calc a + b ≤ ((a - δ) + δ) + ((b - δ) + δ) := add_le_add h1a h1b
          _ = (a - δ) + (b - δ) + (δ + δ) := by ring
          _ = (a - δ) + (b - δ) + (ε : ENNReal) := by
              rw [show δ + δ = (ε : ENNReal) from ENNReal.add_halves (ε : ENNReal)]
      exact le_trans hadd_le (add_le_add hsub_le le_rfl)

private lemma thm7_superadd (S : SeparableHilbertSystem) (ω : S.JointState) :
    S.EFcQubit (S.margAB ω) + S.EFcPartner (S.margA'B' ω) ≤ S.EFcJoint ω := by
  refine ennreal_add_le_of_le_liminf (S.hEFc_lsc_AB ω) (S.hEFc_lsc_A'B' ω) ?_
  intro m
  exact le_trans (S.hEFc_trunc_superadd m ω) (S.hEFc_local_mono m ω)

private lemma thm7_prod_eq (S : SeparableHilbertSystem) (ρ : S.QubitState) (σ : S.PartnerState) :
    S.EFcJoint (S.prodJoint ρ σ) = S.EFcQubit ρ + S.EFcPartner σ := by
  apply le_antisymm
  · exact S.hEFc_prod_subadd ρ σ
  · have h := thm7_superadd S (S.prodJoint ρ σ)
    rwa [S.hmargAB_prod, S.hmargA'B'_prod] at h

private lemma thm7_powQubit_eq (S : SeparableHilbertSystem) (ρ : S.QubitState) :
    ∀ n : ℕ, S.EFcPartner (S.powQubit n ρ) = ((n + 1 : ℕ) : ENNReal) * S.EFcQubit ρ
  | 0 => by
      rw [S.hpowQubit_zero, S.hEFc_asPartner]
      simp
  | n + 1 => by
      rw [S.hpowQubit_succ, S.hEFc_prodPartner, thm7_prod_eq, thm7_powQubit_eq S ρ n]
      push_cast
      ring

private lemma thm7_iterate_prodPartner (S : SeparableHilbertSystem)
    (ρ : S.QubitState) (τ : S.PartnerState) :
    ∀ k : ℕ, S.EFcPartner (Nat.iterate (S.prodPartner ρ) k τ) =
      (k : ENNReal) * S.EFcQubit ρ + S.EFcPartner τ
  | 0 => by simp
  | k + 1 => by
      rw [Function.iterate_succ_apply', S.hEFc_prodPartner, thm7_prod_eq,
        thm7_iterate_prodPartner S ρ τ k]
      push_cast
      ring

private lemma thm7_ec_qubit (S : SeparableHilbertSystem) (ρ : S.QubitState) :
    S.ECQubit ρ = S.EFcQubit ρ ∧
    S.ECtoQubit ρ = S.EFcQubit ρ ∧
    S.ECfromQubit ρ = S.EFcQubit ρ := by
  have hconst :
      (fun n : ℕ => ((n + 1 : ℕ) : ENNReal)⁻¹ * S.EFcPartner (S.powQubit n ρ)) =
        fun _ => S.EFcQubit ρ := by
    funext n
    rw [thm7_powQubit_eq S ρ n, ← mul_assoc,
      ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)) (ENNReal.natCast_ne_top _),
      one_mul]
  have hlim : Filter.Tendsto (fun _ : ℕ => S.EFcQubit ρ) Filter.atTop (nhds (S.EFcQubitReg ρ)) :=
    hconst ▸ S.hEFcQubitReg_lim ρ
  have hreg : S.EFcQubitReg ρ = S.EFcQubit ρ :=
    tendsto_nhds_unique hlim tendsto_const_nhds
  rcases S.hYKHL_qubit ρ with ⟨h1, h2, h3⟩
  exact ⟨h1.trans hreg, h2.trans hreg, h3.trans hreg⟩

private lemma thm7_ec_prod (S : SeparableHilbertSystem) (ρ : S.QubitState) (σ : S.PartnerState)
    (hσ : S.hasFiniteMarginalEntropy σ) :
    S.ECProd ρ σ = S.EFcQubit ρ + S.ECPartner σ := by
  apply le_antisymm
  · have hq := (thm7_ec_qubit S ρ).1
    simpa [hq] using S.hECProd_subadd ρ σ
  · have htrunc_le : ∀ m : ℕ, S.EFcQubit (S.truncQubit m ρ) + S.ECPartner σ ≤ S.ECProd ρ σ := by
      intro m
      have hseq :
          (fun n : ℕ => ((n + 1 : ℕ) : ENNReal)⁻¹ * S.EFcPartner (S.powProd n (S.truncQubit m ρ) σ)) =
            fun n : ℕ => S.EFcQubit (S.truncQubit m ρ) +
              ((n + 1 : ℕ) : ENNReal)⁻¹ * S.EFcPartner (S.powPartner n σ) := by
        funext n
        rw [S.hEFc_powProd_reassoc, thm7_iterate_prodPartner, mul_add, ← mul_assoc,
          ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 (Nat.succ_ne_zero n))
            (ENNReal.natCast_ne_top _), one_mul]
      have hlim1 : Filter.Tendsto
          (fun n : ℕ => S.EFcQubit (S.truncQubit m ρ) +
            ((n + 1 : ℕ) : ENNReal)⁻¹ * S.EFcPartner (S.powPartner n σ))
          Filter.atTop (nhds (S.EFcProdReg (S.truncQubit m ρ) σ)) :=
        hseq ▸ S.hEFcProdReg_lim m ρ σ hσ
      have hlim2 : Filter.Tendsto
          (fun n : ℕ => S.EFcQubit (S.truncQubit m ρ) +
            ((n + 1 : ℕ) : ENNReal)⁻¹ * S.EFcPartner (S.powPartner n σ))
          Filter.atTop (nhds (S.EFcQubit (S.truncQubit m ρ) + S.EFcPartnerReg σ)) :=
        tendsto_const_nhds.add (S.hEFcPartnerReg_lim σ hσ)
      have heq : S.EFcProdReg (S.truncQubit m ρ) σ =
          S.EFcQubit (S.truncQubit m ρ) + S.EFcPartnerReg σ :=
        tendsto_nhds_unique hlim1 hlim2
      rw [← S.hYKHL_trunc_prod m ρ σ hσ, ← S.hYKHL_partner σ hσ] at heq
      rw [← heq]
      exact S.hECProd_trunc_mono m ρ σ
    refine ennreal_add_le_of_le_liminf (S.hEFc_lsc_qubit ρ) ?_ htrunc_le
    simp

private lemma thm7_lr_mult (S : SeparableHilbertSystem) (t : ℝ) (ρ : S.QubitState)
    (σ : S.PartnerState) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    S.LrProd t ρ σ = S.LrQubit t ρ * S.LrPartner t σ := by
  have h1 : Filter.Tendsto
      (fun m => S.LrQubit t (S.truncQubit m ρ) * S.LrPartner t (S.truncPartner m σ))
      Filter.atTop (nhds (S.LrProd t ρ σ)) := by
    simpa [S.hLr_trunc_finite_mult t _ ρ σ ht0 ht1] using S.hLr_prod_cont t ρ σ ht0 ht1
  have h2 : Filter.Tendsto
      (fun m => S.LrQubit t (S.truncQubit m ρ) * S.LrPartner t (S.truncPartner m σ))
      Filter.atTop (nhds (S.LrQubit t ρ * S.LrPartner t σ)) :=
    (S.hLr_qubit_cont t ρ ht0 ht1).mul (S.hLr_partner_cont t σ ht0 ht1)
  exact tendsto_nhds_unique h1 h2

private lemma thm7_lr_pow (S : SeparableHilbertSystem) (t : ℝ) (ρ : S.QubitState)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∀ n : ℕ, S.LrPartner t (S.powQubit n ρ) = (S.LrQubit t ρ) ^ (n + 1)
  | 0 => by
      rw [S.hpowQubit_zero, S.hLr_asPartner, pow_one]
  | n + 1 => by
      rw [S.hpowQubit_succ, S.hLr_prodPartner, thm7_lr_mult S t ρ _ ht0 ht1,
        thm7_lr_pow S t ρ ht0 ht1 n]
      ring

private lemma thm7_aReg_eq (S : SeparableHilbertSystem) (t : ℝ) (ρ : S.QubitState)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    S.aRegInf ρ t = - Real.log (S.LrQubit t ρ) := by
  have hseq :
      (fun n : ℕ => - ((n + 1 : ℝ)⁻¹) * Real.log (S.LrPartner t (S.powQubit n ρ))) =
        fun _ => - Real.log (S.LrQubit t ρ) := by
    funext n
    rw [thm7_lr_pow S t ρ ht0 ht1 n, Real.log_pow]
    have hn : (n + 1 : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hn]
  have hlim : Filter.Tendsto (fun _ : ℕ => - Real.log (S.LrQubit t ρ))
      Filter.atTop (nhds (S.aRegInf ρ t)) :=
    hseq ▸ S.haRegInf_lim t ρ ht0 ht1
  exact tendsto_nhds_unique hlim tendsto_const_nhds

private lemma thm7_dil_inf (S : SeparableHilbertSystem) (ρ : S.QubitState) (R : ℝ) (hR : 0 ≤ R) :
    S.EdilInf ρ R =
      sSup { u : ℝ | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ u = - Real.log (S.LrQubit t ρ) - t * R } ∧
    (R < (S.EFcQubit ρ).toReal → 0 < S.EdilInf ρ R) ∧
    ((S.EFcQubit ρ).toReal ≤ R → S.EdilInf ρ R = 0) := by
  set Eset : Set ℝ :=
    { u : ℝ | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ u = - Real.log (S.LrQubit t ρ) - t * R }
  have hEdil : S.EdilInf ρ R = sSup Eset := by
    rw [S.hEdilInf_formula ρ R hR]
    congr 1
    ext u
    constructor
    · rintro ⟨t, ht0, ht1, rfl⟩
      exact ⟨t, ht0, ht1, by rw [thm7_aReg_eq S t ρ ht0 ht1]⟩
    · rintro ⟨t, ht0, ht1, rfl⟩
      exact ⟨t, ht0, ht1, by rw [thm7_aReg_eq S t ρ ht0 ht1]⟩
  have hlog0 : - Real.log (S.LrQubit 0 ρ) = 0 := by
    apply le_antisymm
    · simpa using S.hLr_jensen 0 ρ le_rfl zero_le_one
    · have hpos := S.hLr_pos 0 ρ le_rfl zero_le_one
      have hle := S.hLr_le_one 0 ρ le_rfl zero_le_one
      linarith [Real.log_nonpos hpos.le hle]
  have h0_mem : (0 : ℝ) ∈ Eset := ⟨0, le_rfl, zero_le_one, by simp [hlog0]⟩
  have hbdd : BddAbove Eset := by
    refine ⟨max 0 ((S.EFcQubit ρ).toReal - R), ?_⟩
    rintro u ⟨t, ht0, ht1, rfl⟩
    have hj := S.hLr_jensen t ρ ht0 ht1
    have hdiff : t * ((S.EFcQubit ρ).toReal - R) ≤ max 0 ((S.EFcQubit ρ).toReal - R) := by
      by_cases hsign : 0 ≤ (S.EFcQubit ρ).toReal - R
      · calc t * ((S.EFcQubit ρ).toReal - R) ≤ 1 * ((S.EFcQubit ρ).toReal - R) :=
              mul_le_mul_of_nonneg_right ht1 hsign
          _ = (S.EFcQubit ρ).toReal - R := one_mul _
          _ ≤ max 0 ((S.EFcQubit ρ).toReal - R) := le_max_right _ _
      · push Not at hsign
        have hnonpos : t * ((S.EFcQubit ρ).toReal - R) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos ht0 hsign.le
        exact le_trans hnonpos (le_max_left _ _)
    linarith
  refine ⟨hEdil, ?_, ?_⟩
  · intro hlt
    rw [hEdil]
    have hlim := S.hLr_right_deriv ρ
    have hIoi : Set.Ioi R ∈ nhds (S.EFcQubit ρ).toReal := Ioi_mem_nhds hlt
    have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        R < (- Real.log (S.LrQubit t ρ)) / t := hlim hIoi
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    rcases hev with ⟨δ, hδ, hball⟩
    set t : ℝ := min (1 / 2) (δ / 2)
    have ht0 : 0 < t := lt_min (by norm_num) (half_pos hδ)
    have ht1 : t ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
    have ht_dist : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
    have hgt : R < (- Real.log (S.LrQubit t ρ)) / t := hball ht_dist ht0
    have hpos_val : 0 < - Real.log (S.LrQubit t ρ) - t * R := by
      have hmul := (lt_div_iff₀ ht0).1 hgt
      linarith
    exact lt_of_lt_of_le hpos_val (le_csSup hbdd ⟨t, ht0.le, ht1, rfl⟩)
  · intro hle
    rw [hEdil]
    apply le_antisymm
    · refine csSup_le ⟨0, h0_mem⟩ ?_
      rintro u ⟨t, ht0, ht1, rfl⟩
      have hj := S.hLr_jensen t ρ ht0 ht1
      have htr : t * (S.EFcQubit ρ).toReal ≤ t * R := mul_le_mul_of_nonneg_left hle ht0
      linarith
    · exact le_csSup hbdd h0_mem

private noncomputable def trivialSeparableHilbertSystem : SeparableHilbertSystem where
  QubitState := Unit
  PartnerState := Unit
  JointState := Unit
  margAB := fun _ => ()
  margA'B' := fun _ => ()
  prodJoint := fun _ _ => ()
  asPartner := fun _ => ()
  prodPartner := fun _ _ => ()
  hmargAB_prod := fun _ _ => rfl
  hmargA'B'_prod := fun _ _ => rfl
  truncJoint := fun _ _ => ()
  truncQubit := fun _ _ => ()
  truncPartner := fun _ _ => ()
  EFcJoint := fun _ => 0
  EFcQubit := fun _ => 0
  EFcPartner := fun _ => 0
  hEFc_asPartner := fun _ => rfl
  hEFc_prodPartner := fun _ _ => rfl
  powQubit := fun _ _ => ()
  powPartner := fun _ _ => ()
  powProd := fun _ _ _ => ()
  hpowQubit_zero := fun _ => rfl
  hpowQubit_succ := fun _ _ => rfl
  hEFc_powProd_reassoc := fun _ _ _ => rfl
  ECQubit := fun _ => 0
  ECtoQubit := fun _ => 0
  ECfromQubit := fun _ => 0
  ECPartner := fun _ => 0
  ECProd := fun _ _ => 0
  EFcQubitReg := fun _ => 0
  EFcPartnerReg := fun _ => 0
  EFcProdReg := fun _ _ => 0
  hasFiniteMarginalEntropy := fun _ => True
  hEFc_local_mono := fun _ _ => le_rfl
  hEFc_trunc_superadd := fun _ _ => by simp
  hEFc_lsc_AB := fun _ => by simp
  hEFc_lsc_A'B' := fun _ => by simp
  hEFc_lsc_qubit := fun _ => by simp
  hEFc_prod_subadd := fun _ _ => by simp
  hEFcQubitReg_lim := fun _ => by simp
  hEFcPartnerReg_lim := fun _ _ => by simp
  hEFcProdReg_lim := fun _ _ _ _ => by simp
  hYKHL_qubit := fun _ => ⟨rfl, rfl, rfl⟩
  hYKHL_partner := fun _ _ => rfl
  hYKHL_trunc_prod := fun _ _ _ _ => rfl
  hECProd_subadd := fun _ _ => by simp
  hECProd_trunc_mono := fun _ _ _ => le_rfl
  LrQubit := fun _ _ => 1
  LrPartner := fun _ _ => 1
  LrProd := fun _ _ _ => 1
  hLr_asPartner := fun _ _ => rfl
  hLr_prodPartner := fun _ _ _ => rfl
  hLr_pos := fun _ _ _ _ => zero_lt_one
  hLr_le_one := fun _ _ _ _ => le_rfl
  hLr_trunc_finite_mult := fun _ _ _ _ _ _ => (mul_one 1).symm
  hLr_qubit_cont := fun _ _ _ _ => tendsto_const_nhds
  hLr_partner_cont := fun _ _ _ _ => tendsto_const_nhds
  hLr_prod_cont := fun _ _ _ _ _ => tendsto_const_nhds
  EdilInf := fun _ _ => 0
  aRegInf := fun _ _ => 0
  haRegInf_lim := fun _ _ _ _ => by simp [Real.log_one]
  hEdilInf_formula := fun _ R hR => by
    symm
    apply le_antisymm
    · refine csSup_le ⟨0, ⟨0, le_rfl, zero_le_one, by simp⟩⟩ ?_
      rintro u ⟨t, ht0, _, rfl⟩
      nlinarith
    · exact le_csSup ⟨0, by rintro u ⟨t, ht0, _, rfl⟩; nlinarith⟩ ⟨0, le_rfl, zero_le_one, by simp⟩
  hEFcQubit_finite := fun _ => ENNReal.zero_ne_top
  hLr_jensen := fun _ _ _ _ => by simp
  hLr_right_deriv := fun _ => by simp

/-- **10. Theorem 1.7 (Separable Infinite-Dimensional Hilbert Space Extension, Section 8).** -/
theorem thm7_separable_hilbert_extension :
    (∀ (S : SeparableHilbertSystem),
      -- Theorem 1.7(1): strong superadditivity in [0, +∞] and product equality
      (∀ ω, S.EFcQubit (S.margAB ω) + S.EFcPartner (S.margA'B' ω) ≤ S.EFcJoint ω) ∧
      (∀ ρ σ, S.EFcJoint (S.prodJoint ρ σ) = S.EFcQubit ρ + S.EFcPartner σ) ∧
      -- Theorem 1.7(2): E_C = E_{C,→} = E_{C,←} = E_F^c and product cost under one finite marginal
      (∀ ρ, S.ECQubit ρ = S.EFcQubit ρ ∧
            S.ECtoQubit ρ = S.EFcQubit ρ ∧
            S.ECfromQubit ρ = S.EFcQubit ρ) ∧
      (∀ ρ σ, S.hasFiniteMarginalEntropy σ →
        S.ECProd ρ σ = S.EFcQubit ρ + S.ECPartner σ) ∧
      -- Theorem 1.7(3): L_r multiplicativity, single-letter dilution exponent (8.10), and threshold
      (∀ t ρ σ, 0 ≤ t → t ≤ 1 → S.LrProd t ρ σ = S.LrQubit t ρ * S.LrPartner t σ) ∧
      (∀ ρ R, 0 ≤ R →
        S.EdilInf ρ R =
          sSup { u : ℝ | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ u = - Real.log (S.LrQubit t ρ) - t * R } ∧
        (R < (S.EFcQubit ρ).toReal → 0 < S.EdilInf ρ R) ∧
        ((S.EFcQubit ρ).toReal ≤ R → S.EdilInf ρ R = 0))) ∧
    Nonempty SeparableHilbertSystem := by
  refine ⟨fun S => ⟨thm7_superadd S, thm7_prod_eq S, thm7_ec_qubit S, thm7_ec_prod S,
    thm7_lr_mult S, thm7_dil_inf S⟩, ⟨trivialSeparableHilbertSystem⟩⟩

end QubitAdditivity
