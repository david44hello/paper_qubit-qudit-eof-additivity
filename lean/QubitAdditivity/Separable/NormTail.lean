/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import QubitAdditivity.SchattenMultiplicativity
public import QubitAdditivity.Separable.Norms
public import QubitAdditivity.Separable.Formation

/-!
# The norm outside a finite block

The norm of order `r` of the reduced matrix of a vector `v` is at most the norm of a block of `v`
plus the squared length of `v` outside the block.
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder ENNReal Topology
open Filter

section Finite

variable {α β α' β' : Type*} [Fintype α] [Fintype β] [Fintype α'] [Fintype β'] [DecidableEq α]
  [DecidableEq β] [DecidableEq α'] [DecidableEq β'] {r : ℝ≥0∞}

omit [Fintype β] [DecidableEq β] in
lemma matNorm_add_le {A B : Matrix α α ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) (hr : 1 ≤ r) :
    matNorm r (A + B) ≤ matNorm r A + matNorm r B := by
  have h : ∀ k : Bool, (cond k A B).PosSemidef := by rintro (_ | _); exacts [hB, hA]
  by_cases htop : r = ⊤
  · rw [htop, matNorm_top, matNorm_top, matNorm_top]
    simpa using schattenInftyNorm_sum_le_psd (fun k : Bool => cond k A B) h
  · simp only [matNorm, if_neg htop]
    simpa using schattenNorm_sum_le_psd (fun k : Bool => cond k A B) h
      (by simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top htop).mpr hr : 1 ≤ r.toReal)

omit [Fintype β] [DecidableEq β] in
lemma matNorm_le_trace {A : Matrix α α ℂ} (hA : A.PosSemidef) (hr : 1 ≤ r) :
    matNorm r A ≤ A.trace.re := by
  by_cases htop : r = ⊤
  · rw [htop, matNorm_top]; exact schattenInftyNorm_le_trace_re hA
  · simp only [matNorm, if_neg htop]
    exact schattenNorm_le_trace_re hA
      (by simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top htop).mpr hr)

omit [DecidableEq α] [DecidableEq β] in
lemma trace_ptraceR_pureProj_re (v : α × β → ℂ) :
    (ptraceR (pureProj v)).trace.re = ∑ p, ‖v p‖ ^ 2 := by
  rw [Matrix.trace, Complex.re_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.diag_apply, ptraceR, Complex.re_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [pureProj, mul_star_re, Complex.ofReal_re]

lemma pureNorm_le_normSq (hr : 1 ≤ r) (v : α × β → ℂ) : pureNorm r v ≤ ∑ p, ‖v p‖ ^ 2 := by
  rw [← trace_ptraceR_pureProj_re]
  exact matNorm_le_trace (ptraceR_pureProj_posSemidef' v) hr

omit [DecidableEq α] [DecidableEq β'] in
/-- The reduced matrix is the reduced matrix of some columns plus that of the others. -/
lemma exists_ptraceR_split (v : α × β → ℂ) {f : β' → β} (hf : Function.Injective f) :
    ∃ w : α × β → ℂ, ptraceR (pureProj v) =
      ptraceR (pureProj fun p : α × β' => v (p.1, f p.2)) + ptraceR (pureProj w) := by
  classical
  refine ⟨fun p => if p.2 ∈ Set.range f then 0 else v p, ?_⟩
  ext i j
  simp only [ptraceR, pureProj, Matrix.add_apply]
  have h1 : ∑ k', v (i, f k') * star (v (j, f k')) =
      ∑ k ∈ Finset.univ.image f, v (i, k) * star (v (j, k)) := by
    rw [Finset.sum_image fun a _ b _ hab => hf hab]
  rw [h1, ← Finset.sum_add_sum_compl (Finset.univ.image f) (fun k => v (i, k) * star (v (j, k)))]
  congr 1
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)ᶜ)]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ∉ Set.range f := by simpa using hk
    simp [hk']
  · intro k _ hk
    have hk' : k ∈ Set.range f := by simpa using hk
    simp [hk']

lemma pureNorm_le_comp_snd_add (hr : 1 ≤ r) (v : α × β → ℂ) {f : β' → β}
    (hf : Function.Injective f) :
    pureNorm r v ≤ pureNorm r (fun p : α × β' => v (p.1, f p.2)) +
      (∑ p, ‖v p‖ ^ 2 - ∑ p : α × β', ‖v (p.1, f p.2)‖ ^ 2) := by
  obtain ⟨w, hw⟩ := exists_ptraceR_split v hf
  have h1 := congrArg (fun M : Matrix α α ℂ => M.trace.re) hw
  simp only [Matrix.trace_add, Complex.add_re, trace_ptraceR_pureProj_re] at h1
  have h2 : pureNorm r v ≤ pureNorm r (fun p : α × β' => v (p.1, f p.2)) + pureNorm r w := by
    rw [pureNorm, hw]
    exact matNorm_add_le (ptraceR_pureProj_posSemidef' _) (ptraceR_pureProj_posSemidef' _) hr
  have h3 := pureNorm_le_normSq hr w
  linarith

lemma pureNorm_le_comp_fst_add (hr : 1 ≤ r) (v : α × β → ℂ) {f : α' → α}
    (hf : Function.Injective f) :
    pureNorm r v ≤ pureNorm r (fun p : α' × β => v (f p.1, p.2)) +
      (∑ p, ‖v p‖ ^ 2 - ∑ p : α' × β, ‖v (f p.1, p.2)‖ ^ 2) := by
  have h := pureNorm_le_comp_snd_add hr (fun p : β × α => v (p.2, p.1)) hf
  rw [pureNorm_swap hr v, pureNorm_swap hr (fun p : α' × β => v (f p.1, p.2))] at h
  have h1 : ∑ p : β × α, ‖v (p.2, p.1)‖ ^ 2 = ∑ p, ‖v p‖ ^ 2 :=
    (Equiv.prodComm β α).sum_comp fun p => ‖v p‖ ^ 2
  have h2 : ∑ p : β × α', ‖v (f p.2, p.1)‖ ^ 2 = ∑ p : α' × β, ‖v (f p.1, p.2)‖ ^ 2 :=
    (Equiv.prodComm β α').sum_comp fun p : α' × β => ‖v (f p.1, p.2)‖ ^ 2
  rwa [h1, h2] at h

/-- **The norm of a vector is at most the norm of a block plus the squared length outside.** -/
theorem pureNorm_le_comp_add (hr : 1 ≤ r) (v : α × β → ℂ) {f : α' → α} {g : β' → β}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    pureNorm r v ≤ pureNorm r (fun p : α' × β' => v (f p.1, g p.2)) +
      (∑ p, ‖v p‖ ^ 2 - ∑ p : α' × β', ‖v (f p.1, g p.2)‖ ^ 2) := by
  have h1 := pureNorm_le_comp_snd_add hr v hg
  have h2 := pureNorm_le_comp_fst_add hr (fun p : α × β' => v (p.1, g p.2)) hf
  simp only at h2
  linarith

end Finite

section Infinite

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {ψ : α × β → ℂ} {r : ℝ≥0∞}

/-- The bound of the norm of a unit vector from the block `s × t`. -/
noncomputable def tailBound (r : ℝ≥0∞) (s : Finset α) (t : Finset β) (ψ : α × β → ℂ) : ℝ :=
  blockNorm r s t ψ + (1 - ∑ p : s × t, ‖ψ (p.1, p.2)‖ ^ 2)

lemma continuous_tailBound (hr : 1 ≤ r) (s : Finset α) (t : Finset β) :
    Continuous (tailBound r s t : (α × β → ℂ) → ℝ) :=
  (continuous_blockNorm hr s t).add (by fun_prop)

lemma tailBound_nonneg (hr : 1 ≤ r) (hψ : HasSum (fun p => ‖ψ p‖ ^ 2) 1) (s : Finset α)
    (t : Finset β) : 0 ≤ tailBound r s t ψ :=
  add_nonneg (blockNorm_nonneg hr s t ψ) (sub_nonneg.mpr (sum_block_le hψ s t))

/-- **The norm of a reduced state from one block.** -/
theorem stateNorm_le_tailBound (hr : 1 ≤ r) (hψ : HasSum (fun p => ‖ψ p‖ ^ 2) 1) (s : Finset α)
    (t : Finset β) :
    stateNorm r (traceRight (pureProj ψ)) ≤ ENNReal.ofReal (tailBound r s t ψ) := by
  rw [stateNorm_eq_iSup hr hψ]
  refine iSup_le fun p => ENNReal.ofReal_le_ofReal ?_
  refine (blockNorm_mono hr (s' := s ∪ p.1) (t' := t ∪ p.2) Finset.subset_union_right
    Finset.subset_union_right ψ).trans ?_
  have h1 := pureNorm_le_comp_add hr
    (fun q : (s ∪ p.1 : Finset α) × (t ∪ p.2 : Finset β) => ψ (q.1, q.2))
    (Set.inclusion_injective (Finset.subset_union_left : s ⊆ s ∪ p.1))
    (Set.inclusion_injective (Finset.subset_union_left : t ⊆ t ∪ p.2))
  have h2 := sum_block_le hψ (s ∪ p.1) (t ∪ p.2)
  refine h1.trans ?_
  rw [tailBound]
  refine add_le_add le_rfl ?_
  exact sub_le_sub_right h2 _

end Infinite

end QubitAdditivity
