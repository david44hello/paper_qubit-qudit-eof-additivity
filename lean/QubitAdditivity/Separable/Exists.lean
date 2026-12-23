/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import QubitAdditivity.Separable.Formation

/-!
# Every state is the barycenter of a measure on pure states

So the infimum in `formationRoof` and the supremum in `normRoof` run over a set that is not empty.
The finite blocks of the state have finite ensembles, and a limit of these measures represents the
state.
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder ENNReal Topology
open MeasureTheory Filter

variable {α β : Type*} [Countable α] [Countable β]

/-- The trace of the block `s × t`. -/
noncomputable def squareTrace (ρ : Matrix (α × β) (α × β) ℂ) (s : Finset α) (t : Finset β) : ℝ :=
  ∑ p : s × t, (ρ (p.1, p.2) (p.1, p.2)).re

omit [Countable α] [Countable β] in
/-- A block of a state, normalized, is a state. -/
lemma isDensityMatrix_block {ρ : Matrix (α × β) (α × β) ℂ} (hρ : ρ.PosSemidef) {s : Finset α}
    {t : Finset β} (h : 0 < squareTrace ρ s t) :
    IsDensityMatrix ((((squareTrace ρ s t)⁻¹ : ℝ) : ℂ) •
      ρ.submatrix (Prod.map Subtype.val Subtype.val : s × t → α × β)
        (Prod.map Subtype.val Subtype.val)) := by
  classical
  have h1 : (ρ.submatrix (Prod.map Subtype.val Subtype.val : s × t → α × β)
      (Prod.map Subtype.val Subtype.val)).PosSemidef := hρ.submatrix _
  refine ⟨posSemidef_smul_real h1 (inv_nonneg.mpr h.le), ?_⟩
  have htr : (ρ.submatrix (Prod.map Subtype.val Subtype.val : s × t → α × β)
      (Prod.map Subtype.val Subtype.val)).trace.re = squareTrace ρ s t := by
    rw [Matrix.trace, Complex.re_sum]; rfl
  rw [Matrix.trace_smul, trace_eq_ofReal h1, htr, smul_eq_mul, ← Complex.ofReal_mul,
    inv_mul_cancel₀ h.ne', Complex.ofReal_one]

omit [Countable α] [Countable β] in
lemma tendsto_squareTrace {ρ : Matrix (α × β) (α × β) ℂ} (hρ : HasSum (fun i => ρ i i) 1)
    {s : ℕ → Finset α} {t : ℕ → Finset β} (hs : Tendsto s atTop atTop)
    (ht : Tendsto t atTop atTop) :
    Tendsto (fun n => squareTrace ρ (s n) (t n)) atTop (𝓝 1) := by
  have h1 := (Complex.hasSum_re hρ).comp (tendsto_product hs ht)
  refine h1.congr fun n => ?_
  simp only [Function.comp_apply]
  rw [Finset.sum_product, squareTrace, Fintype.sum_prod_type, ← Finset.sum_coe_sort (s n)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_coe_sort (t n)]

/-- **Every state has a representing measure.** -/
theorem exists_represents {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsState ρ) :
    ∃ μ, Represents μ ρ := by
  classical
  obtain ⟨s, hs⟩ := exists_seq_tendsto (atTop : Filter (Finset α))
  obtain ⟨t, ht⟩ := exists_seq_tendsto (atTop : Filter (Finset β))
  have h1 := tendsto_squareTrace hρ.2 hs ht
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h1.eventually (lt_mem_nhds (zero_lt_one' ℝ)))
  choose μ ρ' hμ hρ' _ using fun n : ℕ =>
    exists_represents_extend (i := (Subtype.val : s (n + N) → α))
      (j := (Subtype.val : t (n + N) → β)) Subtype.val_injective Subtype.val_injective
      (isDensityMatrix_block hρ.1 (hN _ (Nat.le_add_left N n))) one_pos
  have hshift := tendsto_add_atTop_nat N
  have hinv : Tendsto (fun n => (((squareTrace ρ (s (n + N)) (t (n + N)))⁻¹ : ℝ) : ℂ)) atTop
      (𝓝 1) := by
    have h2 := (h1.comp hshift).inv₀ one_ne_zero
    have h3 := (Complex.continuous_ofReal.tendsto _).comp h2
    rwa [inv_one, Complex.ofReal_one] at h3
  have hlim : ∀ p q, Tendsto (fun n => ρ' n p q) atTop (𝓝 (ρ p q)) := by
    intro p q
    have h2 := hinv.mul_const (ρ p q)
    rw [one_mul] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_mem (hs.comp hshift) p.1, eventually_mem (hs.comp hshift) q.1,
      eventually_mem (ht.comp hshift) p.2, eventually_mem (ht.comp hshift) q.2] with n h3 h4 h5 h6
    exact (hρ' n (⟨p.1, h3⟩, ⟨p.2, h5⟩) (⟨q.1, h4⟩, ⟨q.2, h6⟩)).symm
  obtain ⟨ν, hν, -⟩ := exists_limit_measure hρ.2 hlim hμ
  exact ⟨ν, hν⟩

/-- A matrix is a state if and only if it is such a barycenter. -/
theorem isState_iff_exists_represents {ρ : Matrix (α × β) (α × β) ℂ} :
    IsState ρ ↔ ∃ μ, Represents μ ρ :=
  ⟨exists_represents, fun ⟨_, h⟩ => h.isState⟩

end QubitAdditivity
