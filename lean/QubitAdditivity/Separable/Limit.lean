/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib
public import QubitAdditivity.LimitFormulas

/-!
# Limits of measures on unit vectors

If states `ρ_n` converge entrywise to a state `ρ` and `μ_n` has barycenter `ρ_n`, then a subsequence
of `μ_n` converges weakly to a measure with barycenter `ρ`. No mass is lost, because the trace of
`ρ` is `1`. This is the compactness behind the lower semicontinuity of the measure convex roof
(Shirokov 2010).
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder ENNReal Topology
open MeasureTheory Filter

variable {ι : Type*}

/-- The compact set of all `ψ` with `‖ψ i‖ ≤ 1` for all `i`. -/
def coordBall (ι : Type*) : Set (ι → ℂ) := Set.univ.pi fun _ => Metric.closedBall (0 : ℂ) 1

lemma isCompact_coordBall : IsCompact (coordBall ι) :=
  isCompact_univ_pi fun _ => isCompact_closedBall _ _

lemma mem_coordBall {ψ : ι → ℂ} : ψ ∈ coordBall ι ↔ ∀ i, ‖ψ i‖ ≤ 1 := by
  simp [coordBall]

lemma mem_coordBall_of_hasSum {ψ : ι → ℂ} (h : HasSum (fun i => ‖ψ i‖ ^ 2) 1) :
    ψ ∈ coordBall ι := by
  rw [mem_coordBall]
  intro i
  have h1 : ‖ψ i‖ ^ 2 ≤ 1 := le_hasSum h i fun j _ => by positivity
  exact (sq_le_one_iff₀ (norm_nonneg _)).mp h1

/-- Every coordinate is moved to the unit disc. -/
noncomputable def clip (ψ : ι → ℂ) : ι → ℂ := fun i => ((max 1 ‖ψ i‖ : ℝ) : ℂ)⁻¹ * ψ i

lemma continuous_clip : Continuous (clip : (ι → ℂ) → ι → ℂ) := by
  refine continuous_pi fun i => ?_
  unfold clip
  refine Continuous.mul (Continuous.inv₀ (by fun_prop) fun ψ => ?_) (continuous_apply i)
  exact_mod_cast (lt_of_lt_of_le one_pos (le_max_left 1 ‖ψ i‖)).ne'

lemma clip_mem (ψ : ι → ℂ) : clip ψ ∈ coordBall ι := by
  rw [mem_coordBall]
  intro i
  have h0 : 0 < max 1 ‖ψ i‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  rw [clip, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg h0.le, inv_mul_le_iff₀ h0,
    mul_one]
  exact le_max_right _ _

lemma clip_eq_self {ψ : ι → ℂ} (h : ψ ∈ coordBall ι) : clip ψ = ψ := by
  rw [mem_coordBall] at h
  funext i
  simp [clip, max_eq_left (h i)]

/-- A continuous function is bounded on the unit vectors. -/
lemma exists_bound_coordBall {f : (ι → ℂ) → ℝ} (hf : Continuous f) :
    ∃ C : ℝ, ∀ ψ ∈ coordBall ι, ‖f ψ‖ ≤ C :=
  isCompact_coordBall.exists_bound_of_continuousOn hf.continuousOn

variable [Countable ι]

lemma Represents.integrable {μ : Measure (ι → ℂ)} {ρ : Matrix ι ι ℂ} (h : Represents μ ρ)
    {E : Type*} [NormedAddCommGroup E] [SecondCountableTopologyEither (ι → ℂ) E]
    {f : (ι → ℂ) → E} (hf : Continuous f) : Integrable f μ := by
  have := h.prob
  obtain ⟨C, hC⟩ := exists_bound_coordBall (ι := ι) hf.norm
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [h.unit] with ψ hψ
  simpa using hC ψ (mem_coordBall_of_hasSum hψ)

/-- **Compactness.** Measures `μ n` with barycenters `ρn n → ρ`, where `ρ` has trace `1`, have a
subsequence that converges to a measure with barycenter `ρ`, tested on all continuous functions. -/
theorem exists_limit_measure {ρn : ℕ → Matrix ι ι ℂ} {ρ : Matrix ι ι ℂ}
    (hρ : HasSum (fun i => ρ i i) 1)
    (hlim : ∀ i j, Tendsto (fun n => ρn n i j) atTop (𝓝 (ρ i j)))
    {μ : ℕ → Measure (ι → ℂ)} (hμ : ∀ n, Represents (μ n) (ρn n)) :
    ∃ ν : Measure (ι → ℂ), Represents ν ρ ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ f : (ι → ℂ) → ℝ, Continuous f →
        Tendsto (fun n => ∫ ψ, f ψ ∂(μ (φ n))) atTop (𝓝 (∫ ψ, f ψ ∂ν)) := by
  classical
  have hprob : ∀ n, IsProbabilityMeasure (μ n) := fun n => (hμ n).prob
  let P : ℕ → ProbabilityMeasure (ι → ℂ) := fun n => ⟨μ n, hprob n⟩
  have hball : ∀ n, ∀ᵐ ψ ∂(μ n), ψ ∈ coordBall ι := fun n =>
    (hμ n).unit.mono fun ψ hψ => mem_coordBall_of_hasSum hψ
  have htight : IsTightMeasureSet
      {((m : ProbabilityMeasure (ι → ℂ)) : Measure (ι → ℂ)) | m ∈ Set.range P} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε _
    refine ⟨coordBall ι, isCompact_coordBall, ?_⟩
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    have : μ n (coordBall ι)ᶜ = 0 := hball n
    exact this.le.trans zero_le
  obtain ⟨N, -, φ, hφ, hN⟩ := (isCompact_closure_of_isTightMeasureSet htight).tendsto_subseq
    (fun n => subset_closure (Set.mem_range_self n) : ∀ n, P n ∈ closure (Set.range P))
  let ν : Measure (ι → ℂ) := N
  have hν : IsProbabilityMeasure ν := N.2
  -- closed sets that carry all `μ n` carry `ν`
  have hclosed : ∀ F : Set (ι → ℂ), IsClosed F → (∀ n, ∀ᵐ ψ ∂(μ n), ψ ∈ F) →
      ∀ᵐ ψ ∂ν, ψ ∈ F := by
    intro F hF hall
    have h1 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hN hF
    have h2 : ∀ n, ((P ∘ φ) n : Measure (ι → ℂ)) F = 1 := fun n =>
      (prob_compl_eq_zero_iff hF.measurableSet).mp (hall (φ n))
    simp only [h2, limsup_const] at h1
    exact (prob_compl_eq_zero_iff (μ := ν) hF.measurableSet).mpr (le_antisymm prob_le_one h1)
  have hνball : ∀ᵐ ψ ∂ν, ψ ∈ coordBall ι := hclosed _ isCompact_coordBall.isClosed hball
  have hcont : ∀ f : (ι → ℂ) → ℝ, Continuous f →
      Tendsto (fun n => ∫ ψ, f ψ ∂(μ (φ n))) atTop (𝓝 (∫ ψ, f ψ ∂ν)) := by
    intro f hf
    obtain ⟨C, hC⟩ := exists_bound_coordBall hf
    let F : BoundedContinuousFunction (ι → ℂ) ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup (fun ψ => f (clip ψ))
        (hf.comp continuous_clip) C fun ψ => hC _ (clip_mem ψ)
    have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hN) F
    have h2 : ∀ n, ∫ ψ, F ψ ∂((P ∘ φ) n : Measure (ι → ℂ)) = ∫ ψ, f ψ ∂(μ (φ n)) := fun n =>
      integral_congr_ae ((hball (φ n)).mono fun ψ hψ => by
        change f (clip ψ) = f ψ
        rw [clip_eq_self hψ])
    have h3 : ∫ ψ, F ψ ∂(N : Measure (ι → ℂ)) = ∫ ψ, f ψ ∂ν :=
      integral_congr_ae (hνball.mono fun ψ hψ => by
        change f (clip ψ) = f ψ
        rw [clip_eq_self hψ])
    simp only [h2, h3] at h1
    exact h1
  have hint : ∀ f : (ι → ℂ) → ℂ, Continuous f → Integrable f ν := by
    intro f hf
    obtain ⟨C, hC⟩ := exists_bound_coordBall (ι := ι) hf.norm
    refine Integrable.of_bound hf.aestronglyMeasurable C ?_
    filter_upwards [hνball] with ψ hψ
    simpa using hC ψ hψ
  -- the barycenter
  have hbary : ∀ i j, ∫ ψ, ψ i * star (ψ j) ∂ν = ρ i j := by
    intro i j
    have hc : Continuous fun ψ : ι → ℂ => ψ i * star (ψ j) := by fun_prop
    have hre := hcont _ (Complex.continuous_re.comp hc)
    have him := hcont _ (Complex.continuous_im.comp hc)
    have e1 : ∀ n, ∫ ψ, (Complex.re ∘ fun ψ : ι → ℂ => ψ i * star (ψ j)) ψ ∂(μ (φ n)) =
        (ρn (φ n) i j).re := fun n => by
      rw [← (hμ (φ n)).barycenter i j]
      exact integral_re ((hμ (φ n)).integrable hc)
    have e2 : ∀ n, ∫ ψ, (Complex.im ∘ fun ψ : ι → ℂ => ψ i * star (ψ j)) ψ ∂(μ (φ n)) =
        (ρn (φ n) i j).im := fun n => by
      rw [← (hμ (φ n)).barycenter i j]
      exact integral_im ((hμ (φ n)).integrable hc)
    simp only [e1] at hre
    simp only [e2] at him
    have hl := (hlim i j).comp hφ.tendsto_atTop
    have hr' := (Complex.continuous_re.tendsto _).comp hl
    have hi' := (Complex.continuous_im.tendsto _).comp hl
    apply Complex.ext
    · rw [← tendsto_nhds_unique hre hr']
      exact (integral_re (hint _ hc)).symm
    · rw [← tendsto_nhds_unique him hi']
      exact (integral_im (hint _ hc)).symm
  -- the limit measure lives on unit vectors
  have hle : ∀ᵐ ψ ∂ν, ∀ s : Finset ι, ∑ i ∈ s, ‖ψ i‖ ^ 2 ≤ 1 := by
    rw [ae_all_iff]
    intro s
    refine hclosed {ψ | ∑ i ∈ s, ‖ψ i‖ ^ 2 ≤ 1} (isClosed_le (by fun_prop) continuous_const) ?_
    intro n
    filter_upwards [(hμ n).unit] with ψ hψ
    exact sum_le_hasSum s (fun i _ => by positivity) hψ
  have hterm : ∀ i, ∫⁻ ψ, ENNReal.ofReal (‖ψ i‖ ^ 2) ∂ν = ENNReal.ofReal (ρ i i).re := by
    intro i
    have hc : Continuous fun ψ : ι → ℂ => ψ i * star (ψ i) := by fun_prop
    have hre : ∀ ψ : ι → ℂ, (ψ i * star (ψ i)).re = ‖ψ i‖ ^ 2 := fun ψ => by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have h2 : Integrable (fun ψ : ι → ℂ => ‖ψ i‖ ^ 2) ν :=
      (hint _ hc).re.congr (Eventually.of_forall hre)
    rw [← ofReal_integral_eq_lintegral_ofReal h2 (Eventually.of_forall fun ψ => by positivity),
      ← hbary i i]
    congr 1
    rw [← integral_congr_ae (Eventually.of_forall hre)]
    exact integral_re (hint _ hc)
  have hρre : HasSum (fun i => (ρ i i).re) 1 := by simpa using Complex.hasSum_re hρ
  have hρnn : ∀ i, 0 ≤ (ρ i i).re := by
    intro i
    rw [← hbary i i]
    have hc : Continuous fun ψ : ι → ℂ => ψ i * star (ψ i) := by fun_prop
    rw [show (∫ ψ, ψ i * star (ψ i) ∂ν).re = ∫ ψ, (ψ i * star (ψ i)).re ∂ν from
      (integral_re (hint _ hc)).symm]
    refine integral_nonneg fun ψ => ?_
    change 0 ≤ (ψ i * star (ψ i)).re
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  have htot : ∫⁻ ψ, ∑' i, ENNReal.ofReal (‖ψ i‖ ^ 2) ∂ν = 1 := by
    rw [lintegral_tsum fun i => (by fun_prop :
      Measurable fun ψ : ι → ℂ => ENNReal.ofReal (‖ψ i‖ ^ 2)).aemeasurable]
    simp only [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg hρnn hρre.summable, hρre.tsum_eq, ENNReal.ofReal_one]
  have hsum_le : ∀ᵐ ψ ∂ν, ∑' i, ENNReal.ofReal (‖ψ i‖ ^ 2) ≤ 1 := by
    filter_upwards [hle] with ψ hψ
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
    exact ENNReal.ofReal_le_one.mpr (hψ s)
  have hsum_eq : ∀ᵐ ψ ∂ν, ∑' i, ENNReal.ofReal (‖ψ i‖ ^ 2) = 1 := by
    have := ae_eq_of_ae_le_of_lintegral_le hsum_le (by rw [htot]; exact ENNReal.one_ne_top)
      aemeasurable_const (by rw [htot, lintegral_const, measure_univ, mul_one])
    exact this
  refine ⟨ν, ⟨hν, ?_, hbary⟩, φ, hφ, hcont⟩
  filter_upwards [hsum_eq] with ψ hψ
  have hnn : ∀ i, 0 ≤ ‖ψ i‖ ^ 2 := fun i => by positivity
  have hs : Summable fun i => ‖ψ i‖ ^ 2 := by
    have h1 : ∑' i, ENNReal.ofReal (‖ψ i‖ ^ 2) ≠ ⊤ := by rw [hψ]; exact ENNReal.one_ne_top
    simpa [ENNReal.toReal_ofReal (hnn _)] using ENNReal.summable_toReal h1
  have : ∑' i, ‖ψ i‖ ^ 2 = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hs] at hψ
    have h2 := congrArg ENNReal.toReal hψ
    rwa [ENNReal.toReal_ofReal (tsum_nonneg hnn), ENNReal.toReal_one] at h2
  exact this ▸ hs.hasSum

end QubitAdditivity
