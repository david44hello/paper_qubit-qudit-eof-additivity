/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import QubitAdditivity.Formulas

/-!
# Theorem 1.6 with protocols

The parallel simulation cost of a channel, defined by protocols of local operations and classical
communication (LOCC) as in Berta, Brandão, Christandl and Wehner, arXiv:1108.5357, Definitions 5, 10
and 11. All spaces are finite-dimensional, as in the source.
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder ENNReal Topology
open Filter

variable {dA dB dE : ℕ}

lemma parallelCostFormula_nonneg {V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ} (hV : IsCPTP V)
    (hdA : 0 < dA) : 0 ≤ parallelCostFormula V :=
  ge_of_tendsto' (parallelCostFormula_tendsto V hV hdA) fun n =>
    mul_nonneg (by positivity) (maxChannelEoF_nonneg _)

lemma parallelSimulationCost_eq_formula (hCost : ParallelCostTheorem)
    {V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ} (hV : IsCPTP V) (hdA : 0 < dA) :
    parallelSimulationCost V = ENNReal.ofReal (parallelCostFormula V) :=
  tendsto_nhds_unique (hCost V hV hdA)
    (ENNReal.tendsto_ofReal (parallelCostFormula_tendsto V hV hdA))

/-- **Theorem 1.6 with protocols:** for a channel `N` with input or output dimension at most `2` the
parallel simulation cost is `max_ψ E_F((N ⊗ I)(ψ))`, and it is additive on `N ⊗ M` for every channel
`M`. -/
theorem parallelSimulationCost_eq (hVuong : VuongTwoRowCompression) (hCost : ParallelCostTheorem)
    {dA' dB' dE' : ℕ} {V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ}
    {W : Matrix (Fin dB' × Fin dE') (Fin dA') ℂ} (hV : IsCPTP V) (hW : IsCPTP W)
    (hdim : dA ≤ 2 ∨ dB ≤ 2) (hdA : 0 < dA) (hdA' : 0 < dA') :
    parallelSimulationCost V = ENNReal.ofReal (maxChannelEoF V) ∧
      parallelSimulationCost (cpTensorFin V W) =
        parallelSimulationCost V + parallelSimulationCost W := by
  obtain ⟨h1, h2⟩ := theorem_1_6_formula.2 hVuong dA dB dE dA' dB' dE' V W hV hW hdim hdA hdA'
  refine ⟨by rw [parallelSimulationCost_eq_formula hCost hV hdA, h1], ?_⟩
  rw [parallelSimulationCost_eq_formula hCost hV hdA, parallelSimulationCost_eq_formula hCost hW hdA',
    parallelSimulationCost_eq_formula hCost (cpTensorFin_isCPTP hV hW) (Nat.mul_pos hdA hdA'), h2,
    ENNReal.ofReal_add (parallelCostFormula_nonneg hV hdA) (parallelCostFormula_nonneg hW hdA')]

/-! ### The simulations are channels -/

lemma sum_measured {α α' ι Y : Type} [Fintype α] [DecidableEq α] [Fintype α'] [Fintype Y]
    (A : Matrix α ι ℂ) {K : Y → Matrix α' α ℂ} (hK : ∑ y, (K y)ᴴ * K y = 1) (i j : ι) :
    ∑ y, ((K y * A)ᴴ * (K y * A)) i j = (Aᴴ * A) i j := by
  have h : ∑ y, (K y * A)ᴴ * (K y * A) = Aᴴ * A := by
    calc ∑ y, (K y * A)ᴴ * (K y * A) = Aᴴ * (∑ y, (K y)ᴴ * K y) * A := by
          rw [Matrix.mul_sum, Matrix.sum_mul]
          exact Finset.sum_congr rfl fun y _ => by
            rw [Matrix.conjTranspose_mul]
            simp only [Matrix.mul_assoc]
      _ = Aᴴ * A := by rw [hK, Matrix.mul_one]
  rw [← h, Matrix.sum_apply]

/-- The Kraus operators of a protocol are complete: `∑ (A x ⊗ B x)* (A x ⊗ B x) = 1`. -/
theorem LoccProtocol.complete {α₀ β₀ : Type} [Fintype α₀] [Fintype β₀] [DecidableEq α₀]
    [DecidableEq β₀] {α β X : Type} {A : X → Matrix α α₀ ℂ} {B : X → Matrix β β₀ ℂ}
    (h : LoccProtocol A B) : ∀ [Fintype α] [Fintype β] [Fintype X] (i j : α₀) (k l : β₀),
      ∑ x, ((A x)ᴴ * A x) i j * ((B x)ᴴ * B x) k l = if i = j ∧ k = l then 1 else 0 := by
  induction h with
  | start =>
    intro i1 i2 i3 i j k l
    by_cases h1 : i = j <;> by_cases h2 : k = l <;> simp [h1, h2]
  | @rename α β X X' A B h e ih =>
    intro i1 i2 i3 i j k l
    have : Fintype X := Fintype.ofEquiv X' e
    rw [← ih i j k l]
    exact Fintype.sum_equiv e _ _ fun x => rfl
  | @alice α β X α' Y i4 i5 i6 i7 i8 A B h K hK ih =>
    intro i1 i2 i3 i j k l
    obtain rfl : i1 = i6 := Subsingleton.elim _ _
    obtain rfl : i3 = instFintypeProd X Y := Subsingleton.elim _ _
    rw [← ih i j k l, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only
    rw [← Finset.sum_mul, sum_measured (A x) (hK x)]
  | @bob α β X β' Y i4 i5 i6 i7 i8 A B h L hL ih =>
    intro i1 i2 i3 i j k l
    obtain rfl : i2 = i6 := Subsingleton.elim _ _
    obtain rfl : i3 = instFintypeProd X Y := Subsingleton.elim _ _
    rw [← ih i j k l, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only
    rw [← Finset.mul_sum, sum_measured (B x) (hL x)]

/-- A simulation by LOCC with a state `Φ_k` is a channel. -/
theorem IsLoccSimulation.isCPTP {k : ℕ} (hk : 0 < k) {m : ℕ}
    {W : Matrix (Fin dB × Fin m) (Fin dA) ℂ} (h : IsLoccSimulation k W) : IsCPTP W := by
  obtain ⟨A, B, hAB, hW⟩ := h
  set s : ℂ := ((Real.sqrt k : ℝ) : ℂ)⁻¹ with hs
  have hss : star s * s * k = 1 := by
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have h1 : (Real.sqrt k) * Real.sqrt k = k := Real.mul_self_sqrt hk'.le
    have h2 : ((Real.sqrt k : ℝ) : ℂ) * ((Real.sqrt k : ℝ) : ℂ) = (k : ℂ) := by exact_mod_cast h1
    have h3 : star s = s := by rw [hs, star_inv₀, Complex.star_def, Complex.conj_ofReal]
    have h4 : ((Real.sqrt k : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hk').ne'
    rw [h3, ← h2, hs]
    field_simp
  have hx : ∀ x a a', ∑ b, star (W (b, x) a) * W (b, x) a' =
      star s * s * ∑ i, ∑ j, ((A x)ᴴ * A x) (a, i) (a', j) * ((B x)ᴴ * B x) i j := by
    intro x a a'
    have hA : ∀ i j, ((A x)ᴴ * A x) (a, i) (a', j) = star (A x () (a, i)) * A x () (a', j) :=
      fun i j => by simp [Matrix.mul_apply]
    have hL : ∀ b, star (W (b, x) a) * W (b, x) a' = star s * s * ∑ i, ∑ j,
        (star (A x () (a, i)) * A x () (a', j)) * (star (B x b i) * B x b j) := by
      intro b
      rw [hW, hW, star_mul', star_sum, mul_mul_mul_comm, Finset.sum_mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [star_mul']
        ring
    simp only [hL, hA]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
  ext a a'
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Matrix.conjTranspose_apply, hx, ← Finset.mul_sum]
  have h1 : ∑ x, ∑ i, ∑ j, ((A x)ᴴ * A x) (a, i) (a', j) * ((B x)ᴴ * B x) i j =
      if a = a' then (k : ℂ) else 0 := by
    calc _ = ∑ i, ∑ j, ∑ x, ((A x)ᴴ * A x) (a, i) (a', j) * ((B x)ᴴ * B x) i j := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = _ := by
          simp only [hAB.complete, Prod.mk.injEq]
          by_cases h : a = a' <;> simp [h]
  rw [h1, Matrix.one_apply]
  split_ifs
  · exact hss
  · rw [mul_zero]

end QubitAdditivity
