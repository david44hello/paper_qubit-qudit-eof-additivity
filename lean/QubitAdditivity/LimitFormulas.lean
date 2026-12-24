/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import QubitAdditivity.Core

/-!
# Regularized formulas and objects of Section 3

Definitions that no compared statement uses: limits over many copies, given by formulas, and the matrices of
Section 3.
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

/-- Bipartite tensor product on `Fin` indices via `finProdFinEquiv`. -/
def bipartiteTensorFin {dA dB dA' dB' : ℕ}
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
    (σ : Matrix (Fin dA' × Fin dB') (Fin dA' × Fin dB') ℂ) :
    Matrix (Fin (dA * dA') × Fin (dB * dB')) (Fin (dA * dA') × Fin (dB * dB')) ℂ :=
  fun p q =>
    let a1 := finProdFinEquiv.symm p.1
    let b1 := finProdFinEquiv.symm p.2
    let a2 := finProdFinEquiv.symm q.1
    let b2 := finProdFinEquiv.symm q.2
    ρ (a1.1, b1.1) (a2.1, b2.1) * σ (a1.2, b1.2) (a2.2, b2.2)

/-- `n`-fold bipartite tensor power `ρ^{\otimes n}` on `Fin (dA ^ n) × Fin (dB ^ n)`. -/
def bipartiteTensorPow {dA dB : ℕ}
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    (n : ℕ) → Matrix (Fin (dA ^ n) × Fin (dB ^ n)) (Fin (dA ^ n) × Fin (dB ^ n)) ℂ
  | 0 => fun _ _ => 1
  | n + 1 => bipartiteTensorFin (bipartiteTensorPow ρ n) ρ

/-- Entanglement cost of a state, defined by the regularized formula
`E_C(ω) = lim_n n⁻¹ E_F(ω^{⊗n})` in nats (Hayden, Horodecki and Terhal 2001, Theorem 1). -/
noncomputable def entanglementCost {dA dB : ℕ}
    (ω : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) : ℝ :=
  limUnder atTop fun n : ℕ =>
    ((n + 1 : ℝ)⁻¹) * entanglementOfFormation (bipartiteTensorPow ω (n + 1))

/-- Classical capacity of a channel, defined by the regularized formula
`C(N) = lim_n n⁻¹ χ(N^{⊗n})` in nats (Holevo 1998; Schumacher and Westmoreland 1997). -/
noncomputable def classicalCapacity {dIn dOut dE : ℕ}
    (V : Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ) : ℝ :=
  limUnder atTop fun n : ℕ => ((n + 1 : ℝ)⁻¹) * holevoCap (cpTensorPow V (n + 1))

/-- Regularized Rényi-`α` capacity `C_α(N) = lim_n n⁻¹ χ_α^*(N^{⊗n})`. -/
noncomputable def sandwichedCapacity (α : ℝ) {dIn dOut dE : ℕ}
    (V : Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ) : ℝ :=
  limUnder atTop fun n : ℕ => ((n + 1 : ℝ)⁻¹) * sandwichedHolevo α (cpTensorPow V (n + 1))

/-- Regularized formula `sup_{α > 1} ((α - 1)/α) (R - C_α(N))` for the strong-converse exponent at
rate `R` (Cheng and Tomamichel 2026, Theorem 5). The exponent itself is defined by codes, see
`bestSuccess`. -/
noncomputable def strongConverseExponentFormula (R : ℝ) {dIn dOut dE : ℕ}
    (V : Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ) : ℝ :=
  sSup { u : ℝ | ∃ α : ℝ, 1 < α ∧ u = ((α - 1) / α) * (R - sandwichedCapacity α V) }

/-- Regularized exponent `a(t) = lim_n -n⁻¹ log L_{1/(1-t)}(ρ^{⊗n})`. -/
noncomputable def regularizedRoofExponent {dA dB : ℕ}
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) (t : ℝ) : ℝ :=
  limUnder atTop fun n : ℕ => ((n + 1 : ℝ)⁻¹) * roofExponent (bipartiteTensorPow ρ (n + 1)) t

/-- Regularized formula `sup_{0 ≤ t ≤ 1} (a(t) - t R)` for the strong-converse exponent of
entanglement dilution at rate `R` (Gao and Adesso 2026, Eq. (3)). The exponent itself is defined by
protocols, see `dilutionFidelity`. -/
noncomputable def dilutionExponentFormula {dA dB : ℕ}
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) (R : ℝ) : ℝ :=
  sSup { u : ℝ | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ u = regularizedRoofExponent ρ t - t * R }

/-- Regularized formula `lim_n n⁻¹ max_ψ E_F((N^{⊗n} ⊗ I)(ψ))` for the parallel simulation cost of
a channel (Berta, Brandão, Christandl and Wehner 2013, Theorem 12). The cost itself is defined by
protocols, see `parallelSimulationCost`. -/
noncomputable def parallelCostFormula {dIn dOut dE : ℕ}
    (V : Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ) : ℝ :=
  limUnder atTop fun n : ℕ => ((n + 1 : ℝ)⁻¹) * maxChannelEoF (cpTensorPow V (n + 1))

section Section3Objects

/-- Given `|Ψ⟩ = |0⟩ ⊗ |u_0⟩ + |1⟩ ⊗ |u_1⟩` with coefficient matrices `U_0, U_1 : C → B`,
the conditional operators `P_i = U_i U_i*`, scalars `p_i = Tr(P_i)`, trace norm
`f = ‖√P_0 √P_1‖_1`, and `2 × 2` Gram matrix `G = [[p_0, f], [f, p_1]]` (Eqs. (3.3)--(3.4)). -/
noncomputable def gramMatrixG {dB dC : ℕ}
    (U0 U1 : Matrix (Fin dB) (Fin dC) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let P0 := U0 * U0ᴴ
  let P1 := U1 * U1ᴴ
  let p0 : ℂ := P0.trace
  let p1 : ℂ := P1.trace
  let f : ℂ := (schattenNorm 1 (psdPower (1 / 2) P0 * psdPower (1 / 2) P1) : ℂ)
  !![p0, f; f, p1]

/-- Reduced bipartite operator `ρ_{AB} = Tr_C |Ψ⟩⟨Ψ|` in `2 × 2` block form `[U_i U_j*]`
(Eq. (3.2)). -/
def reducedRhoAB {dB dC : ℕ}
    (U0 U1 : Matrix (Fin dB) (Fin dC) ℂ) :
    Matrix (Fin 2 × Fin dB) (Fin 2 × Fin dB) ℂ :=
  fun p q =>
    match p.1.val, q.1.val with
    | 0, 0 => (U0 * U0ᴴ) p.2 q.2
    | 0, _ => (U0 * U1ᴴ) p.2 q.2
    | _, 0 => (U1 * U0ᴴ) p.2 q.2
    | _, _ => (U1 * U1ᴴ) p.2 q.2

end Section3Objects

/-- The divergence radius with full-rank states `σ` only. It is the same number as `sandwichedRadius`
(Eq. (6.16)), proved in `FullRank.lean`. -/
noncomputable def fullRankRadius (α : ℝ) {dIn dOut dE : ℕ}
    (V : Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ) : ℝ :=
  sInf { u : ℝ | ∃ σ : Matrix (Fin dOut) (Fin dOut) ℂ,
    IsDensityMatrix σ ∧ σ.PosDef ∧
    u = sSup { v : ℝ | ∃ ρ : Matrix (Fin dIn) (Fin dIn) ℂ,
      IsDensityMatrix ρ ∧ v = sandwichedRenyiDiv α (cpApply V ρ) σ } }

/-- `χ_α^*(N)` is the radius with full-rank states. It follows from `MosonyiOgawaRadius`. -/
def FullRankRadiusFormula : Prop :=
  ∀ (α : ℝ), 1 < α →
    ∀ {dIn dOut dE : ℕ} (V : Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ),
      IsCPTP V → 0 < dIn → sandwichedHolevo α V = fullRankRadius α V

end QubitAdditivity
