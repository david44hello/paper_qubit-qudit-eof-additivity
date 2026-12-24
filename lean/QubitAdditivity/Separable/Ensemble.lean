/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib
public import QubitAdditivity.Core
public import QubitAdditivity.Separable.ConvexIntegral

/-!
# From a measure on vectors to a finite ensemble

Let `X` be a random vector of `ℂ^ι` with `ι` finite, and let `g` be a function with
`g (√a • v) = a g(v)`. There are finitely many vectors `v_l` with
`∑ |v_l⟩⟨v_l| = 𝔼 |X⟩⟨X|` and `∑ g(v_l) = 𝔼 g(X)`.
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder
open MeasureTheory

variable {ι : Type*} [Fintype ι]

/-- The pairs `(∑ |v_l⟩⟨v_l|, ∑ g(v_l))` over all finite families of vectors. -/
def ensembleSet (g : (ι → ℂ) → ℝ) : Set ((ι × ι → ℂ) × ℝ) :=
  {z | ∃ (κ : Type) (_ : Fintype κ) (v : κ → ι → ℂ),
    (∀ p, z.1 p = ∑ l, v l p.1 * star (v l p.2)) ∧ z.2 = ∑ l, g (v l)}

omit [Fintype ι] in
lemma convex_ensembleSet {g : (ι → ℂ) → ℝ}
    (hg : ∀ (a : ℝ) (v : ι → ℂ), 0 ≤ a → g ((Real.sqrt a : ℂ) • v) = a * g v) :
    Convex ℝ (ensembleSet g) := by
  rintro ⟨x1, x2⟩ ⟨κ, _, v, hv1, hv2⟩ ⟨y1, y2⟩ ⟨κ', _, w, hw1, hw2⟩ a b ha hb _
  have hsq : ∀ c : ℝ, 0 ≤ c → ((Real.sqrt c : ℝ) : ℂ) * star ((Real.sqrt c : ℝ) : ℂ) = (c : ℂ) := by
    intro c hc
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hc]
  refine ⟨κ ⊕ κ', inferInstance,
    Sum.elim (fun l => (Real.sqrt a : ℂ) • v l) (fun l => (Real.sqrt b : ℂ) • w l), ?_, ?_⟩
  · intro p
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul,
      star_mul', Prod.smul_mk, Prod.mk_add_mk, Pi.add_apply]
    simp only at hv1 hw1
    rw [hv1 p, hw1 p, Complex.real_smul, Complex.real_smul, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [← hsq a ha]; ring
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [← hsq b hb]; ring
  · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Prod.smul_mk, Prod.mk_add_mk,
      smul_eq_mul]
    simp only at hv2 hw2
    rw [hv2, hw2, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun l _ => (hg a (v l) ha).symm
    · exact Finset.sum_congr rfl fun l _ => (hg b (w l) hb).symm

/-- **A measure on vectors of a finite-dimensional space can be replaced by a finite ensemble**,
with the same second moments and the same mean of a function of degree two. -/
theorem exists_finite_ensemble {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ι → ℂ}
    (hX : ∀ i j, Integrable (fun ω => X ω i * star (X ω j)) μ) {g : (ι → ℂ) → ℝ}
    (hg : ∀ (a : ℝ) (v : ι → ℂ), 0 ≤ a → g ((Real.sqrt a : ℂ) • v) = a * g v)
    (hgX : Integrable (fun ω => g (X ω)) μ) :
    ∃ (k : ℕ) (v : Fin k → ι → ℂ),
      (∀ i j, ∑ l, v l i * star (v l j) = ∫ ω, X ω i * star (X ω j) ∂μ) ∧
      ∑ l, g (v l) = ∫ ω, g (X ω) ∂μ := by
  let f1 : Ω → ι × ι → ℂ := fun ω p => X ω p.1 * star (X ω p.2)
  have hf1 : Integrable f1 μ := Integrable.of_eval fun p => hX p.1 p.2
  have hf : Integrable (fun ω => (f1 ω, g (X ω))) μ := hf1.prodMk hgX
  have hmem : ∫ ω, (f1 ω, g (X ω)) ∂μ ∈ ensembleSet g := by
    refine Convex.integral_mem_of_isProbabilityMeasure (convex_ensembleSet hg) hf
      (Filter.Eventually.of_forall fun ω => ⟨Unit, inferInstance, fun _ => X ω, ?_, ?_⟩)
    · intro p; simp [f1]
    · simp
  rw [integral_pair hf1 hgX] at hmem
  obtain ⟨κ, _, v, hv1, hv2⟩ := hmem
  simp only at hv1 hv2
  let e : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  refine ⟨Fintype.card κ, fun l => v (e.symm l), fun i j => ?_, ?_⟩
  · rw [e.symm.sum_comp fun l => v l i * star (v l j), ← hv1 (i, j)]
    exact eval_integral (f := f1) (fun p => hX p.1 p.2) (i, j)
  · rw [e.symm.sum_comp fun l => g (v l), ← hv2]

end QubitAdditivity
