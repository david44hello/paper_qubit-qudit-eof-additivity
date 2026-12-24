/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import QubitAdditivity.Separable.NormLift
public import QubitAdditivity.Separable.NormTail

/-!
# The norm roof is continuous

`L_r` is lower semicontinuous, because finite ensembles can be lifted along a convergent sequence of
states, and upper semicontinuous, because the norm of a unit vector is the norm of a finite block up
to the squared length outside the block.
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder ENNReal Topology
open MeasureTheory Filter

variable {α β : Type*} [Countable α] [Countable β] {r : ℝ≥0∞}

/-- The mean norm is the supremum of the mean norms of the finite blocks. -/
theorem lintegral_stateNorm_eq [DecidableEq α] [DecidableEq β] (hr : 1 ≤ r)
    {μ : Measure (α × β → ℂ)} {ρ : Matrix (α × β) (α × β) ℂ} (h : Represents μ ρ) :
    ∫⁻ ψ, stateNorm r (traceRight (pureProj ψ)) ∂μ =
      ⨆ p : Finset α × Finset β, ENNReal.ofReal (∫ ψ, blockNorm r p.1 p.2 ψ ∂μ) := by
  have h1 : ∫⁻ ψ, stateNorm r (traceRight (pureProj ψ)) ∂μ =
      ∫⁻ ψ, ⨆ p : Finset α × Finset β, ENNReal.ofReal (blockNorm r p.1 p.2 ψ) ∂μ :=
    lintegral_congr_ae (h.unit.mono fun ψ hψ => stateNorm_eq_iSup hr hψ)
  rw [h1, lintegral_iSup_directed]
  · refine iSup_congr fun p => ?_
    exact (ofReal_integral_eq_lintegral_ofReal (h.integrable (continuous_blockNorm hr p.1 p.2))
      (Eventually.of_forall fun ψ => blockNorm_nonneg hr _ _ ψ)).symm
  · intro p
    exact (continuous_blockNorm hr p.1 p.2).measurable.ennreal_ofReal.aemeasurable
  · intro p q
    refine ⟨(p.1 ∪ q.1, p.2 ∪ q.2), fun ψ => ?_, fun ψ => ?_⟩
    · exact ENNReal.ofReal_le_ofReal
        (blockNorm_mono hr Finset.subset_union_left Finset.subset_union_left ψ)
    · exact ENNReal.ofReal_le_ofReal
        (blockNorm_mono hr Finset.subset_union_right Finset.subset_union_right ψ)

/-- **Lower semicontinuity of the norm roof.** -/
theorem normRoof_le_liminf (hr : 1 ≤ r) {ρn : ℕ → Matrix (α × β) (α × β) ℂ}
    {ρ : Matrix (α × β) (α × β) ℂ} (hρn : ∀ n, IsState (ρn n))
    (hlim : ∀ p q, Tendsto (fun n => ρn n p q) atTop (𝓝 (ρ p q))) :
    normRoof r ρ ≤ liminf (fun n => normRoof r (ρn n)) atTop := by
  classical
  refine iSup₂_le fun μ hμ => ?_
  rw [lintegral_stateNorm_eq hr hμ]
  refine iSup_le fun p => ?_
  have := hμ.prob
  obtain ⟨k, v, hv1, hv2⟩ := exists_finite_ensemble (μ := μ)
    (X := fun ψ (q : p.1 × p.2) => ψ (q.1, q.2)) (fun a b => hμ.integrable (by fun_prop))
    (g := pureNorm r) (fun a v ha => pureNorm_sqrt_smul hr a v ha)
    (hμ.integrable (continuous_blockNorm hr p.1 p.2))
  have h := ofReal_sum_pureNorm_le_liminf hr hρn hlim Subtype.val_injective Subtype.val_injective v
    fun a b => by rw [hv1]; exact hμ.barycenter _ _
  rwa [hv2] at h

lemma integral_block_normSq {μ : Measure (α × β → ℂ)} {ρ : Matrix (α × β) (α × β) ℂ}
    (h : Represents μ ρ) (s : Finset α) (t : Finset β) :
    ∫ ψ, ∑ p : s × t, ‖ψ (p.1, p.2)‖ ^ 2 ∂μ = squareTrace ρ s t := by
  rw [integral_finset_sum _ fun p _ => h.integrable (by fun_prop), squareTrace]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [h.diag_eq, Complex.ofReal_re]

/-- The mean norm is at most the mean norm of a block plus the trace outside the block. -/
lemma lintegral_stateNorm_le [DecidableEq α] [DecidableEq β] (hr : 1 ≤ r)
    {μ : Measure (α × β → ℂ)} {ρ : Matrix (α × β) (α × β) ℂ} (h : Represents μ ρ) (s : Finset α)
    (t : Finset β) : ∫⁻ ψ, stateNorm r (traceRight (pureProj ψ)) ∂μ ≤
      ENNReal.ofReal (∫ ψ, tailBound r s t ψ ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal (h.integrable (continuous_tailBound hr s t))
    (h.unit.mono fun ψ hψ => tailBound_nonneg hr hψ s t)]
  exact lintegral_mono_ae (h.unit.mono fun ψ hψ => stateNorm_le_tailBound hr hψ s t)

lemma ofReal_integral_tailBound_le [DecidableEq α] [DecidableEq β] (hr : 1 ≤ r)
    {μ : Measure (α × β → ℂ)} {ρ : Matrix (α × β) (α × β) ℂ} (h : Represents μ ρ) (s : Finset α)
    (t : Finset β) : ENNReal.ofReal (∫ ψ, tailBound r s t ψ ∂μ) ≤
      normRoof r ρ + ENNReal.ofReal (1 - squareTrace ρ s t) := by
  have := h.prob
  have h1 : ∫ ψ, tailBound r s t ψ ∂μ =
      ∫ ψ, blockNorm r s t ψ ∂μ + (1 - squareTrace ρ s t) := by
    have hi : Integrable (fun ψ : α × β → ℂ => ∑ p : s × t, ‖ψ (p.1, p.2)‖ ^ 2) μ :=
      h.integrable (by fun_prop)
    have hi1 : Integrable (fun ψ : α × β → ℂ => 1 - ∑ p : s × t, ‖ψ (p.1, p.2)‖ ^ 2) μ :=
      (integrable_const 1).sub hi
    simp only [tailBound]
    rw [integral_add (h.integrable (continuous_blockNorm hr s t)) hi1,
      integral_sub (integrable_const 1) hi, integral_block_normSq h]
    simp
  rw [h1]
  refine ENNReal.ofReal_add_le.trans (add_le_add_left ?_ _)
  refine le_trans ?_ (le_normRoof (r := r) h)
  rw [lintegral_stateNorm_eq hr h]
  exact le_iSup (fun p : Finset α × Finset β => ENNReal.ofReal (∫ ψ, blockNorm r p.1 p.2 ψ ∂μ))
    (s, t)

/-- **Upper semicontinuity of the norm roof.** -/
theorem limsup_normRoof_le (hr : 1 ≤ r) {ρn : ℕ → Matrix (α × β) (α × β) ℂ}
    {ρ : Matrix (α × β) (α × β) ℂ} (hρ : HasSum (fun i => ρ i i) 1)
    (hlim : ∀ p q, Tendsto (fun n => ρn n p q) atTop (𝓝 (ρ p q))) :
    limsup (fun n => normRoof r (ρn n)) atTop ≤ normRoof r ρ := by
  classical
  by_contra hlt
  obtain ⟨c, hc1, hc2⟩ := exists_between (not_le.mp hlt)
  obtain ⟨φ₀, hφ₀, hφ₀c⟩ :=
    extraction_of_frequently_atTop (frequently_lt_of_lt_limsup (by isBoundedDefault) hc2)
  simp only [normRoof, lt_iSup_iff] at hφ₀c
  choose μ hμ hμc using hφ₀c
  obtain ⟨ν, hν, φ, _, hconv⟩ := exists_limit_measure hρ
    (fun i j => (hlim i j).comp hφ₀.tendsto_atTop) hμ
  refine absurd ?_ (not_le.mpr hc1)
  have key : ∀ s t, c ≤ normRoof r ρ + ENNReal.ofReal (1 - squareTrace ρ s t) := by
    intro s t
    refine le_trans ?_ (ofReal_integral_tailBound_le hr hν s t)
    refine ge_of_tendsto (ENNReal.tendsto_ofReal (hconv _ (continuous_tailBound hr s t)))
      (Eventually.of_forall fun n => ?_)
    exact (hμc (φ n)).le.trans (lintegral_stateNorm_le hr (hμ (φ n)) s t)
  obtain ⟨s, hs⟩ := exists_seq_tendsto (atTop : Filter (Finset α))
  obtain ⟨t, ht⟩ := exists_seq_tendsto (atTop : Filter (Finset β))
  have h1 : Tendsto (fun n => normRoof r ρ + ENNReal.ofReal (1 - squareTrace ρ (s n) (t n))) atTop
      (𝓝 (normRoof r ρ + ENNReal.ofReal (1 - 1))) :=
    tendsto_const_nhds.add (ENNReal.tendsto_ofReal
      (tendsto_const_nhds.sub (tendsto_squareTrace hρ hs ht)))
  rw [sub_self, ENNReal.ofReal_zero, add_zero] at h1
  exact ge_of_tendsto h1 (Eventually.of_forall fun n => key (s n) (t n))

/-- **The norm roof `L_r` is continuous on the states**, for the convergence of all entries. The
convergence in trace norm implies the convergence of all entries. -/
theorem tendsto_normRoof (hr : 1 ≤ r) {ρn : ℕ → Matrix (α × β) (α × β) ℂ}
    {ρ : Matrix (α × β) (α × β) ℂ} (hρn : ∀ n, IsState (ρn n)) (hρ : IsState ρ)
    (hlim : ∀ p q, Tendsto (fun n => ρn n p q) atTop (𝓝 (ρ p q))) :
    Tendsto (fun n => normRoof r (ρn n)) atTop (𝓝 (normRoof r ρ)) :=
  tendsto_of_le_liminf_of_limsup_le (normRoof_le_liminf hr hρn hlim)
    (limsup_normRoof_le hr hρ.2 hlim)

end QubitAdditivity
