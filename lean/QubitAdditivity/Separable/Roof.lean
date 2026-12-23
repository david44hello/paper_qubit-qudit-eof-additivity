/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import QubitAdditivity.Separable.Entropy
public import QubitAdditivity.Separable.Ensemble
public import QubitAdditivity.Separable.Limit

/-!
# The measure convex roof of the entanglement entropy

1. The mean entropy of a measure on pure states is the supremum of its finite blocks.
2. **Lower semicontinuity:** `E_F^c(ρ) ≤ liminf ∫ S dμ_n` if the barycenters of `μ_n` tend to `ρ`.
3. A finite block of a state, normalized, has at most the entanglement of formation of the state,
   up to the factor of the normalization.
4. A state on a finite block has at most its finite entanglement of formation.
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder ENNReal Topology
open MeasureTheory Filter

variable {α β : Type*} [Countable α] [Countable β]

section Decidable

variable [DecidableEq α] [DecidableEq β]

/-- The mean entropy is the supremum of the mean entropies of the finite blocks. -/
theorem lintegral_entropy_eq {μ : Measure (α × β → ℂ)} {ρ : Matrix (α × β) (α × β) ℂ}
    (h : Represents μ ρ) :
    ∫⁻ ψ, entropy (traceRight (pureProj ψ)) ∂μ =
      ⨆ p : Finset α × Finset β, ENNReal.ofReal (∫ ψ, blockEnt p.1 p.2 ψ ∂μ) := by
  have h1 : ∫⁻ ψ, entropy (traceRight (pureProj ψ)) ∂μ =
      ∫⁻ ψ, ⨆ p : Finset α × Finset β, ENNReal.ofReal (blockEnt p.1 p.2 ψ) ∂μ :=
    lintegral_congr_ae (h.unit.mono fun ψ hψ => entropy_eq_iSup hψ)
  rw [h1, lintegral_iSup_directed]
  · refine iSup_congr fun p => ?_
    exact (ofReal_integral_eq_lintegral_ofReal (h.integrable (continuous_blockEnt p.1 p.2))
      (Eventually.of_forall fun ψ => blockEnt_nonneg _ _ ψ)).symm
  · intro p
    exact (continuous_blockEnt p.1 p.2).measurable.ennreal_ofReal.aemeasurable
  · intro p q
    refine ⟨(p.1 ∪ q.1, p.2 ∪ q.2), fun ψ => ?_, fun ψ => ?_⟩
    · exact ENNReal.ofReal_le_ofReal
        (blockEnt_mono Finset.subset_union_left Finset.subset_union_left ψ)
    · exact ENNReal.ofReal_le_ofReal
        (blockEnt_mono Finset.subset_union_right Finset.subset_union_right ψ)

end Decidable

lemma formationRoof_le {μ : Measure (α × β → ℂ)} {ρ : Matrix (α × β) (α × β) ℂ}
    (h : Represents μ ρ) : formationRoof ρ ≤ ∫⁻ ψ, entropy (traceRight (pureProj ψ)) ∂μ :=
  iInf₂_le μ h

/-- **Lower semicontinuity of the measure convex roof.** -/
theorem formationRoof_le_liminf {ρn : ℕ → Matrix (α × β) (α × β) ℂ}
    {ρ : Matrix (α × β) (α × β) ℂ} (hρ : HasSum (fun i => ρ i i) 1)
    (hlim : ∀ i j, Tendsto (fun n => ρn n i j) atTop (𝓝 (ρ i j)))
    {μ : ℕ → Measure (α × β → ℂ)} (hμ : ∀ n, Represents (μ n) (ρn n)) :
    formationRoof ρ ≤ liminf (fun n => ∫⁻ ψ, entropy (traceRight (pureProj ψ)) ∂(μ n)) atTop := by
  classical
  by_contra hlt
  obtain ⟨c, hc1, hc2⟩ := exists_between (not_le.mp hlt)
  obtain ⟨φ₀, hφ₀, hφ₀c⟩ := extraction_of_frequently_atTop (frequently_lt_of_liminf_lt (by isBoundedDefault) hc1)
  obtain ⟨ν, hν, φ, _, hconv⟩ := exists_limit_measure hρ
    (fun i j => (hlim i j).comp hφ₀.tendsto_atTop) (fun n => hμ (φ₀ n))
  refine absurd ((formationRoof_le hν).trans ?_) (not_le.mpr hc2)
  rw [lintegral_entropy_eq hν]
  refine iSup_le fun p => ?_
  refine le_of_tendsto (ENNReal.tendsto_ofReal (hconv _ (continuous_blockEnt p.1 p.2)))
    (Eventually.of_forall fun n => ?_)
  refine le_trans ?_ (hφ₀c (φ n)).le
  rw [lintegral_entropy_eq (hμ (φ₀ (φ n)))]
  exact le_iSup (fun p : Finset α × Finset β =>
    ENNReal.ofReal (∫ ψ, blockEnt p.1 p.2 ψ ∂(μ (φ₀ (φ n))))) p

/-! ### From the roof to a finite block -/

section Block

variable {σ κ : Type*} [Fintype σ] [Fintype κ] [DecidableEq σ] [DecidableEq κ]

omit [Countable α] [Countable β] in
lemma ofReal_pureEnt_comp_le {i : σ → α} {j : κ → β} (hi : Function.Injective i)
    (hj : Function.Injective j) {ψ : α × β → ℂ} (hψ : HasSum (fun p => ‖ψ p‖ ^ 2) 1) :
    ENNReal.ofReal (pureEnt fun p : σ × κ => ψ (i p.1, j p.2)) ≤
      entropy (traceRight (pureProj ψ)) := by
  classical
  rw [entropy_eq_iSup hψ]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (le_iSup (fun p : Finset α × Finset β =>
    ENNReal.ofReal (blockEnt p.1 p.2 ψ)) (Finset.univ.image i, Finset.univ.image j))
  let f : σ → Finset.univ.image i := fun a => ⟨i a, Finset.mem_image_of_mem i (Finset.mem_univ a)⟩
  let g : κ → Finset.univ.image j := fun a => ⟨j a, Finset.mem_image_of_mem j (Finset.mem_univ a)⟩
  exact pureEnt_comp_le (fun p : Finset.univ.image i × Finset.univ.image j => ψ (p.1, p.2))
    (f := f) (g := g) (fun a b h => hi (congrArg Subtype.val h))
    (fun a b h => hj (congrArg Subtype.val h))

/-- **Compression to a finite block.** If `t ρ₀` is a block of `ρ` and `ρ₀` is a state, then
`t E_F(ρ₀)` is at most the mean entropy of every measure with barycenter `ρ`. -/
theorem mul_eof_le_lintegral {i : σ → α} {j : κ → β} (hi : Function.Injective i)
    (hj : Function.Injective j) {μ : Measure (α × β → ℂ)} {ρ : Matrix (α × β) (α × β) ℂ}
    (h : Represents μ ρ) {ρ₀ : Matrix (σ × κ) (σ × κ) ℂ} (hρ₀ : IsDensityMatrix ρ₀) {t : ℝ}
    (ht : 0 < t) (hblock : ∀ p q, ρ (i p.1, j p.2) (i q.1, j q.2) = (t : ℂ) * ρ₀ p q) :
    ENNReal.ofReal (t * entanglementOfFormation ρ₀) ≤
      ∫⁻ ψ, entropy (traceRight (pureProj ψ)) ∂μ := by
  have := h.prob
  let X : (α × β → ℂ) → σ × κ → ℂ := fun ψ p => ψ (i p.1, j p.2)
  have hXc : Continuous X := by fun_prop
  have hint : Integrable (fun ψ => pureEnt (X ψ)) μ := h.integrable (continuous_pureEnt.comp hXc)
  obtain ⟨k, v, hv1, hv2⟩ := exists_finite_ensemble (μ := μ) (X := X)
    (fun p q => h.integrable (by fun_prop)) (g := pureEnt) (fun a v ha => pureEnt_sqrt_smul a v ha)
    hint
  have h1 := eof_le_sum_pureEnt hρ₀ ht v fun p q => by
    rw [hv1, ← hblock]
    exact h.barycenter _ _
  rw [hv2] at h1
  calc ENNReal.ofReal (t * entanglementOfFormation ρ₀)
      ≤ ENNReal.ofReal (∫ ψ, pureEnt (X ψ) ∂μ) := ENNReal.ofReal_le_ofReal h1
    _ = ∫⁻ ψ, ENNReal.ofReal (pureEnt (X ψ)) ∂μ :=
        ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun ψ => pureEnt_nonneg _)
    _ ≤ ∫⁻ ψ, entropy (traceRight (pureProj ψ)) ∂μ :=
        lintegral_mono_ae (h.unit.mono fun ψ hψ => ofReal_pureEnt_comp_le hi hj hψ)

/-! ### From a finite block to the roof -/

omit [Countable α] [Countable β] [DecidableEq σ] [DecidableEq κ] in
lemma extend_apply_of_notMem_fst {i : σ → α} {j : κ → β} (v : σ × κ → ℂ) {p : α × β}
    (hp : p.1 ∉ Set.range i) : Function.extend (Prod.map i j) v 0 p = 0 := by
  rw [Function.extend_apply']
  · rfl
  · rintro ⟨q, rfl⟩
    exact hp ⟨q.1, rfl⟩

omit [Countable α] [Countable β] [DecidableEq σ] [DecidableEq κ] in
lemma extend_apply_of_notMem_snd {i : σ → α} {j : κ → β} (v : σ × κ → ℂ) {p : α × β}
    (hp : p.2 ∉ Set.range j) : Function.extend (Prod.map i j) v 0 p = 0 := by
  rw [Function.extend_apply']
  · rfl
  · rintro ⟨q, rfl⟩
    exact hp ⟨q.2, rfl⟩

/-- Zero columns do not change the entropy. -/
lemma pureEnt_comp_snd_eq {κ' : Type*} [Fintype κ'] [DecidableEq κ'] (v : σ × κ' → ℂ) {f : κ → κ'}
    (hf : Function.Injective f) (h0 : ∀ a b, b ∉ Set.range f → v (a, b) = 0) :
    pureEnt v = pureEnt fun p : σ × κ => v (p.1, f p.2) := by
  have h : ptraceR (pureProj v) = ptraceR (pureProj fun p : σ × κ => v (p.1, f p.2)) := by
    ext a b
    simp only [ptraceR, pureProj]
    rw [← Finset.sum_image (f := fun k => v (a, k) * star (v (b, k))) fun x _ y _ hxy => hf hxy]
    refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_).symm
    have hk' : k ∉ Set.range f := by simpa using hk
    rw [h0 a k hk', zero_mul]
  rw [pureEnt, h, pureEnt]

lemma pureEnt_comp_fst_eq {σ' : Type*} [Fintype σ'] [DecidableEq σ'] (v : σ' × κ → ℂ) {f : σ → σ'}
    (hf : Function.Injective f) (h0 : ∀ a b, a ∉ Set.range f → v (a, b) = 0) :
    pureEnt v = pureEnt fun p : σ × κ => v (f p.1, p.2) := by
  have h := pureEnt_comp_snd_eq (fun p : κ × σ' => v (p.2, p.1)) hf fun a b hb => h0 b a hb
  rw [pureEnt_swap v] at h
  rw [h]
  exact pureEnt_swap fun p : σ × κ => v (f p.1, p.2)

omit [Countable α] [Countable β] in
/-- The entropy of a vector on a finite block, seen as a vector of the whole space. -/
lemma entropy_extend_le {i : σ → α} {j : κ → β} (hi : Function.Injective i)
    (hj : Function.Injective j) {v : σ × κ → ℂ}
    (hv : HasSum (fun p => ‖Function.extend (Prod.map i j) v 0 p‖ ^ 2) 1) :
    entropy (traceRight (pureProj (Function.extend (Prod.map i j) v 0))) ≤
      ENNReal.ofReal (pureEnt v) := by
  classical
  rw [entropy_eq_iSup hv]
  refine iSup_le fun p => ENNReal.ofReal_le_ofReal ?_
  set w := Function.extend (Prod.map i j) v 0
  let s := p.1 ∪ Finset.univ.image i
  let t := p.2 ∪ Finset.univ.image j
  refine (blockEnt_mono (s' := s) (t' := t) Finset.subset_union_left Finset.subset_union_left
    w).trans (le_of_eq ?_)
  let f : σ → s := fun a =>
    ⟨i a, Finset.mem_union_right _ (Finset.mem_image_of_mem i (Finset.mem_univ a))⟩
  let g : κ → t := fun a =>
    ⟨j a, Finset.mem_union_right _ (Finset.mem_image_of_mem j (Finset.mem_univ a))⟩
  have hf : Function.Injective f := fun a b h => hi (congrArg Subtype.val h)
  have hg : Function.Injective g := fun a b h => hj (congrArg Subtype.val h)
  rw [blockEnt, pureEnt_comp_snd_eq _ hg, pureEnt_comp_fst_eq _ hf]
  · congr 1
    funext q
    exact (hi.prodMap hj).extend_apply v 0 q
  · intro a b ha
    exact extend_apply_of_notMem_fst v fun ⟨x, hx⟩ => ha ⟨x, Subtype.ext hx⟩
  · intro a b hb
    exact extend_apply_of_notMem_snd v fun ⟨x, hx⟩ => hb ⟨x, Subtype.ext hx⟩

/-- **A finite state in the whole space.** For every `ε > 0` there is a measure whose barycenter is
the finite state `ρ₀`, extended by zero, with mean entropy at most `E_F(ρ₀) + ε`. -/
theorem exists_represents_extend {i : σ → α} {j : κ → β} (hi : Function.Injective i)
    (hj : Function.Injective j) {ρ₀ : Matrix (σ × κ) (σ × κ) ℂ} (hρ₀ : IsDensityMatrix ρ₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (μ : Measure (α × β → ℂ)) (ρ : Matrix (α × β) (α × β) ℂ), Represents μ ρ ∧
      (∀ p q, ρ (Prod.map i j p) (Prod.map i j q) = ρ₀ p q) ∧
      ∫⁻ ψ, entropy (traceRight (pureProj ψ)) ∂μ ≤
        ENNReal.ofReal (entanglementOfFormation ρ₀ + ε) := by
  classical
  obtain ⟨_, ⟨k, t, ψ, ⟨ht, htsum, hψ, hdec⟩, rfl⟩, hlt⟩ :=
    exists_lt_of_csInf_lt (entanglementOfFormation_nonempty hρ₀)
      (lt_add_of_pos_right (entanglementOfFormation ρ₀) hε)
  have hij : Function.Injective (Prod.map i j) := hi.prodMap hj
  let w : Fin k → α × β → ℂ := fun l => Function.extend (Prod.map i j) (ψ l) 0
  have hw : ∀ l, HasSum (fun p => ‖w l p‖ ^ 2) 1 := by
    intro l
    have h1 : HasSum (fun q => ‖ψ l q‖ ^ 2) 1 := by
      rw [← hψ l]; exact hasSum_fintype _
    refine (hij.hasSum_iff (f := fun p => ‖w l p‖ ^ 2) (a := 1) fun p hp => ?_).mp ?_
    · simp only [w]
      rw [Function.extend_apply' _ _ _ hp]
      simp
    · refine h1.congr_fun fun q => ?_
      simp only [w, Function.comp_apply]
      rw [hij.extend_apply]
  let μ : Measure (α × β → ℂ) := ∑ l, ENNReal.ofReal (t l) • Measure.dirac (w l)
  have hint : ∀ f : (α × β → ℂ) → ℂ, Continuous f → ∫ φ, f φ ∂μ = ∑ l, (t l : ℂ) * f (w l) := by
    intro f hf
    have hfi : ∀ l, Integrable f (ENNReal.ofReal (t l) • Measure.dirac (w l)) := fun l =>
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
    rw [integral_finset_sum_measure fun l _ => hfi l]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (ht l), Complex.real_smul]
  refine ⟨μ, fun p q => ∑ l, (t l : ℂ) * (w l p * star (w l q)), ⟨⟨?_⟩, ?_, ?_⟩, ?_, ?_⟩
  · simp only [μ, Measure.coe_finset_sum, Finset.sum_apply, Measure.smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun l _ => ht l, htsum, ENNReal.ofReal_one]
  · rw [ae_finsetSum_measure_iff]
    intro l _
    refine Measure.ae_smul_measure ?_ _
    rw [ae_dirac_eq]
    exact hw l
  · intro p q
    exact hint _ (by fun_prop)
  · intro p q
    rw [← hdec, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [w, Matrix.smul_apply, pureProj, smul_eq_mul]
    rw [hij.extend_apply, hij.extend_apply]
  · rw [lintegral_finset_sum_measure]
    simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal hlt.le)
    rw [ENNReal.ofReal_sum_of_nonneg fun l _ => mul_nonneg (ht l)
      (vnEntropy_nonneg_of_isDensityMatrix (ptraceR_isDensityMatrix
        (pureProj_isDensityMatrix (hψ l))))]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [ENNReal.ofReal_mul (ht l), ← pureEnt_of_unit (hψ l)]
    gcongr
    exact entropy_extend_le hi hj (hw l)

end Block

end QubitAdditivity
