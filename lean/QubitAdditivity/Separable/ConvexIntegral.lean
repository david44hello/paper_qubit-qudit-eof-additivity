/- Copyright (c) 2026 Google DeepMind and the contributors of Formal Papers. Licensed under the
Apache License 2.0; see LICENSE. Three statements with their proofs from
`PaperLib/MeasureTheory/Function/ConvexCondExp.lean` of github.com/google-deepmind/formal-papers,
commit bad099820035. Changed here: imports, namespace,
and two names of Mathlib lemmas. -/
module

public import Mathlib

/-!
# The mean of a random vector in a convex set of finite dimension

For a probability measure and an integrable map into a finite-dimensional space with values in a
convex set `S`, the integral lies in `S`, also if `S` is not closed.
-/

public section

noncomputable section

namespace QubitAdditivity

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

private lemma integrable_to_submodule_of_ae_mem {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {ν : Measure Ω}
    (V : Submodule ℝ E) {g : Ω → E} (hg_int : Integrable g ν) (hgV : ∀ᵐ ω ∂ν, g ω ∈ V) :
    ∃ gV : Ω → V, Integrable gV ν ∧ (V.subtypeL ∘ gV =ᵐ[ν] g) := by
  classical
  borelize E
  let gV : Ω → V := fun ω ↦ if h : g ω ∈ V then ⟨g ω, h⟩ else 0
  have hV_closed : IsClosed (V : Set E) := V.closed_of_finiteDimensional
  have hV_meas : MeasurableSet (V : Set E) := hV_closed.measurableSet
  have haesm : AEStronglyMeasurable gV ν := by
    obtain ⟨g₀, hg₀_sm, hg₀_range, hg₀_ae⟩ :=
      hg_int.1.exists_stronglyMeasurable_range_subset hV_meas ⟨0, V.zero_mem⟩ hgV
    refine ⟨codRestrict g₀ V hg₀_range, ?_, ?_⟩
    · exact (hg₀_sm.measurable.codRestrict hg₀_range).stronglyMeasurable
    · filter_upwards [hg₀_ae, hgV] with ω hω₁ hω₂
      simp only [gV, codRestrict]
      split_ifs
      exact Subtype.ext hω₁
  have hgV_int : Integrable gV ν := by
    refine hg_int.norm.mono' haesm ?_
    filter_upwards with ω
    by_cases hω : g ω ∈ V
    · simp [gV, hω]
    · simp [gV, hω]
  have hcomp : V.subtypeL ∘ gV =ᵐ[ν] g := by
    filter_upwards [hgV] with ω hω
    simp [gV, hω]
  exact ⟨gV, hgV_int, hcomp⟩

private lemma integral_mem_of_isProbabilityMeasure_aux (n : ℕ) :
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
      Module.finrank ℝ E ≤ n →
        ∀ {Ω : Type*} {_mΩ : MeasurableSpace Ω} {ν : Measure Ω} [IsProbabilityMeasure ν]
          {S : Set E}, Convex ℝ S →
            ∀ {f : Ω → E}, Integrable f ν → (∀ᵐ ω ∂ν, f ω ∈ S) →
              (∫ ω, f ω ∂ν) ∈ S := by
  induction n with
  | zero =>
    intro E _ _ _ hfin Ω mΩ ν _ S _ f _ hf
    have hfin0 : Module.finrank ℝ E = 0 := Nat.le_zero.mp hfin
    have hsub : Subsingleton E := Module.finrank_zero_iff.mp hfin0
    obtain ⟨ω₀, hω₀⟩ := hf.exists
    rwa [Subsingleton.elim (∫ ω, f ω ∂ν) (f ω₀)]
  | succ n ih =>
    intro E _ _ _ hfin Ω mΩ ν _ S hS f hf_int hf
    rcases le_or_gt (Module.finrank ℝ E) n with hle | hgt
    · exact ih hle hS hf_int hf
    have hdim : Module.finrank ℝ E = n + 1 := Nat.le_antisymm hfin hgt
    have : CompleteSpace E := FiniteDimensional.complete ℝ E
    set x₀ : E := ∫ ω, f ω ∂ν
    by_cases hx₀ : x₀ ∈ S
    · exact hx₀
    obtain ⟨ω₀, hω₀⟩ := hf.exists
    set s₀ : E := f ω₀
    have hs₀ : s₀ ∈ S := hω₀
    by_cases hspan : affineSpan ℝ S = ⊤
    · have hint_ne : (interior S).Nonempty :=
        hS.interior_nonempty_iff_affineSpan_eq_top.mpr hspan
      have hx₀_not_int : x₀ ∉ interior S := fun h ↦ hx₀ (interior_subset h)
      obtain ⟨L, hL⟩ := geometric_hahn_banach_point_open hS.interior isOpen_interior hx₀_not_int
      have hL_ne : L ≠ 0 := by
        intro hzero
        obtain ⟨y, hy⟩ := hint_ne
        have hy_lt := hL y hy
        simp [hzero] at hy_lt
      have hL_le : ∀ y ∈ S, L x₀ ≤ L y := by
        intro y hy
        have hcl : closure (interior S) = closure S :=
          hS.closure_interior_eq_closure_of_nonempty_interior hint_ne
        have hy_cl : y ∈ closure (interior S) := hcl ▸ subset_closure hy
        have hclosed : IsClosed {z : E | L x₀ ≤ L z} := isClosed_Ici.preimage L.continuous
        exact closure_minimal (fun z hz ↦ (hL z hz).le) hclosed hy_cl
      have hdiff_nonneg : 0 ≤ᵐ[ν] fun ω ↦ L (f ω) - L x₀ := by
        filter_upwards [hf] with ω hω
        exact sub_nonneg.mpr (hL_le (f ω) hω)
      have hdiff_int : Integrable (fun ω ↦ L (f ω) - L x₀) ν :=
        (L.integrable_comp hf_int).sub (integrable_const (L x₀))
      have hdiff_integral : ∫ ω, (L (f ω) - L x₀) ∂ν = 0 := by
        rw [integral_sub (L.integrable_comp hf_int) (integrable_const (L x₀)),
          L.integral_comp_comm hf_int, integral_const, probReal_univ, one_smul, sub_self]
      have hdiff_ae_zero : (fun ω ↦ L (f ω) - L x₀) =ᵐ[ν] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae hdiff_nonneg hdiff_int).mp hdiff_integral
      set K : Submodule ℝ E := LinearMap.ker (L : E →ₗ[ℝ] ℝ)
      have hK_ne_top : K ≠ ⊤ := by
        intro htop
        apply hL_ne
        ext x
        have hx : x ∈ K := htop ▸ Submodule.mem_top
        simpa [K] using hx
      have hK_fin : Module.finrank ℝ K ≤ n := by
        have hlt := Submodule.finrank_lt hK_ne_top
        omega
      have hg_int : Integrable (fun ω ↦ f ω - x₀) ν := hf_int.sub (integrable_const x₀)
      have hgK : ∀ᵐ ω ∂ν, f ω - x₀ ∈ K := by
        filter_upwards [hdiff_ae_zero] with ω hω
        have hsub : L (f ω) - L x₀ = 0 := hω
        change L (f ω - x₀) = 0
        rw [map_sub, hsub]
      obtain ⟨gK, hgK_int, hgK_comp⟩ := integrable_to_submodule_of_ae_mem K hg_int hgK
      set SK : Set K := {u : K | x₀ + (u : E) ∈ S}
      have hSK : Convex ℝ SK := by
        intro u₁ hu₁ u₂ hu₂ a b ha hb hab
        have hmem := hS hu₁ hu₂ ha hb hab
        have hcomb : a • (x₀ + (u₁ : E)) + b • (x₀ + (u₂ : E)) =
            x₀ + ((a • u₁ + b • u₂ : K) : E) := by
          simp only [smul_add, Submodule.coe_add, Submodule.coe_smul]
          calc a • x₀ + a • (u₁ : E) + (b • x₀ + b • (u₂ : E))
              = (a + b) • x₀ + (a • (u₁ : E) + b • (u₂ : E)) := by
                  rw [add_smul]; abel
            _ = x₀ + (a • (u₁ : E) + b • (u₂ : E)) := by rw [hab, one_smul]
        change x₀ + ((a • u₁ + b • u₂ : K) : E) ∈ S
        rw [← hcomb]
        exact hmem
      have hgK_mem : ∀ᵐ ω ∂ν, gK ω ∈ SK := by
        filter_upwards [hf, hgK_comp] with ω hω₁ hω₂
        have hcomp : (gK ω : E) = f ω - x₀ := hω₂
        change x₀ + (gK ω : E) ∈ S
        simpa [hcomp, add_sub_cancel] using hω₁
      have h_int_mem : (∫ ω, gK ω ∂ν) ∈ SK := ih hK_fin hSK hgK_int hgK_mem
      have h_int_K : K.subtypeL (∫ ω, gK ω ∂ν) = 0 := by
        have : CompleteSpace K := FiniteDimensional.complete ℝ K
        rw [← K.subtypeL.integral_comp_comm hgK_int]
        change ∫ ω, (K.subtypeL ∘ gK) ω ∂ν = 0
        rw [integral_congr_ae hgK_comp, integral_sub hf_int (integrable_const x₀),
          integral_const, probReal_univ, one_smul, sub_self]
      have h_int_zero : ∫ ω, gK ω ∂ν = 0 := Subtype.ext h_int_K
      have h0_mem : (0 : K) ∈ SK := h_int_zero ▸ h_int_mem
      have hx₀_mem : x₀ ∈ S := by simpa [SK] using h0_mem
      exact absurd hx₀_mem hx₀
    · set V : Submodule ℝ E := vectorSpan ℝ S
      have hV_ne_top : V ≠ ⊤ := by
        intro htop
        apply hspan
        rw [eq_top_iff]
        intro x _
        have hxV : x - s₀ ∈ V := htop ▸ Submodule.mem_top
        have hx_dir : x - s₀ ∈ (affineSpan ℝ S).direction := by
          simpa [V, direction_affineSpan] using hxV
        have hs₀_aff : s₀ ∈ affineSpan ℝ S := subset_affineSpan ℝ S hs₀
        simpa [vadd_eq_add, sub_add_cancel] using
          AffineSubspace.vadd_mem_of_mem_direction hx_dir hs₀_aff
      have hV_fin : Module.finrank ℝ V ≤ n := by
        have hlt := Submodule.finrank_lt hV_ne_top
        omega
      have hg_int : Integrable (fun ω ↦ f ω - s₀) ν := hf_int.sub (integrable_const s₀)
      have hgV : ∀ᵐ ω ∂ν, f ω - s₀ ∈ V := by
        filter_upwards [hf] with ω hω
        exact vsub_mem_vectorSpan ℝ hω hs₀
      obtain ⟨gV, hgV_int, hgV_comp⟩ := integrable_to_submodule_of_ae_mem V hg_int hgV
      set SV : Set V := {u : V | s₀ + (u : E) ∈ S}
      have hSV : Convex ℝ SV := by
        intro u₁ hu₁ u₂ hu₂ a b ha hb hab
        have hmem := hS hu₁ hu₂ ha hb hab
        have hcomb : a • (s₀ + (u₁ : E)) + b • (s₀ + (u₂ : E)) =
            s₀ + ((a • u₁ + b • u₂ : V) : E) := by
          simp only [smul_add, Submodule.coe_add, Submodule.coe_smul]
          calc a • s₀ + a • (u₁ : E) + (b • s₀ + b • (u₂ : E))
              = (a + b) • s₀ + (a • (u₁ : E) + b • (u₂ : E)) := by
                  rw [add_smul]; abel
            _ = s₀ + (a • (u₁ : E) + b • (u₂ : E)) := by rw [hab, one_smul]
        change s₀ + ((a • u₁ + b • u₂ : V) : E) ∈ S
        rw [← hcomb]
        exact hmem
      have hgV_mem : ∀ᵐ ω ∂ν, gV ω ∈ SV := by
        filter_upwards [hf, hgV_comp] with ω hω₁ hω₂
        have hcomp : (gV ω : E) = f ω - s₀ := hω₂
        change s₀ + (gV ω : E) ∈ S
        simpa [hcomp, add_sub_cancel] using hω₁
      have h_int_mem : (∫ ω, gV ω ∂ν) ∈ SV := ih hV_fin hSV hgV_int hgV_mem
      have h_int_V : V.subtypeL (∫ ω, gV ω ∂ν) = x₀ - s₀ := by
        have : CompleteSpace V := FiniteDimensional.complete ℝ V
        rw [← V.subtypeL.integral_comp_comm hgV_int]
        change ∫ ω, (V.subtypeL ∘ gV) ω ∂ν = x₀ - s₀
        rw [integral_congr_ae hgV_comp, integral_sub hf_int (integrable_const s₀),
          integral_const, probReal_univ, one_smul]
      have hx₀_eq : s₀ + ((∫ ω, gV ω ∂ν : V) : E) = x₀ := by
        have : ((∫ ω, gV ω ∂ν : V) : E) = x₀ - s₀ := h_int_V
        rw [this, add_sub_cancel]
      change s₀ + ((∫ ω, gV ω ∂ν : V) : E) ∈ S at h_int_mem
      rwa [hx₀_eq] at h_int_mem

/-- In a finite-dimensional real normed space `E`, the Bochner integral of an integrable
function `f` with respect to a probability measure `ν` belongs to any convex set `S`
containing `f ω` almost everywhere, with no closedness or measurability assumption on `S`. -/
theorem Convex.integral_mem_of_isProbabilityMeasure {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {S : Set E} (hS : Convex ℝ S) {f : Ω → E}
    (hf_int : Integrable f ν) (hf : ∀ᵐ ω ∂ν, f ω ∈ S) : (∫ ω, f ω ∂ν) ∈ S :=
  integral_mem_of_isProbabilityMeasure_aux (Module.finrank ℝ E) le_rfl hS hf_int hf


end QubitAdditivity
