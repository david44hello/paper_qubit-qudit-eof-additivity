/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import QubitAdditivity.LimitFormulas

/-!
# Auxiliary definitions for the proofs

Nothing in this file occurs in a compared statement. The four structures collect the laws of a
regularized quantity that a proof uses. `Regularized.lean` proves these laws for the definitions of
`Core.lean`.
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder

section Maps

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

/-- Swap the two factors of a bipartite operator. -/
def swapBipartite (ρ : Matrix (α × β) (α × β) ℂ) : Matrix (β × α) (β × α) ℂ :=
  fun p q => ρ (p.2, p.1) (q.2, q.1)


/-- Complementary completely positive map `Φ_V^c(X) = Tr_β(V X V*)`. -/
def cpComp (V : Matrix (β × γ) α ℂ) (X : Matrix α α ℂ) : Matrix γ γ ℂ :=
  ptraceL (V * X * Vᴴ)


/-- Input-filtered partial-trace CP map `Φ_H(X) = Tr_B(H^{-1/2} X H^{-1/2})` represented by
its Stinespring operator `V_H : (A × B) → (A × B)` equal to `H^{-1/2}` (Eq. (A.3)). -/
noncomputable def dualFilterStinespring (H : Matrix (α × β) (α × β) ℂ) :
    Matrix (α × β) (α × β) ℂ :=
  psdPower (-(1 / 2 : ℝ)) H

end Maps

section Laws

/-- Law of the entanglement cost: `E_C(ω) = lim_{n → ∞} n⁻¹ E_F(ω^{\otimes n})`. -/
structure CostLaws where
  /-- The entanglement cost. -/
  EC : ∀ {dA dB : ℕ}, Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ → ℝ
  hEC_reg : ∀ {dA dB : ℕ} (ω : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ),
    IsDensityMatrix ω →
    Filter.Tendsto
      (fun n : ℕ => ((n + 1 : ℝ)⁻¹) * entanglementOfFormation (bipartiteTensorPow ω (n + 1)))
      Filter.atTop (nhds (EC ω))

/-- Law of the regularized classical capacity of finite-dimensional quantum channels. -/
structure CapacityLaws where
  /-- The regularized capacity `C(V)`. -/
  C : ∀ {dIn dOut dE : ℕ}, Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ → ℝ
  /-- The limit `C(V) = lim_{n → ∞} n⁻¹ χ(V^{\otimes n})`. -/
  hC_reg : ∀ {dIn dOut dE : ℕ} (V : Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ),
    IsCPTP V → 0 < dIn →
    Filter.Tendsto
      (fun n : ℕ => ((n + 1 : ℝ)⁻¹) * holevoCap (cpTensorPow V (n + 1)))
      Filter.atTop (nhds (C V))

/-- Laws of the sandwiched Rényi-`α` Holevo information (`α > 1`) and of the classical
strong-converse exponent (Mosonyi--Ogawa 2017, Beigi 2013, Cheng--Tomamichel 2026). -/
structure SandwichedLaws where
  /-- One-shot sandwiched Rényi-`α` Holevo quantity `χ_α^*(V)` (Eq. (6.13)). -/
  chiStar : ℝ → ∀ {dIn dOut dE : ℕ}, Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ → ℝ
  /-- Regularized Rényi-`α` classical capacity `C_α(V) = lim n⁻¹ χ_α^*(V^{\otimes n})`. -/
  CAlpha : ℝ → ∀ {dIn dOut dE : ℕ}, Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ → ℝ
  /-- The formula for the strong-converse exponent. -/
  Esc : ℝ → ∀ {dIn dOut dE : ℕ}, Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ → ℝ
  /-- Radius representation (Mosonyi--Ogawa 2017, Proposition IV.2): `χ_α^*(V) = inf_{σ > 0} sup_ρ D̃_α(V(ρ) ‖ σ)`. -/
  hChiStar_radius : ∀ (α : ℝ), 1 < α →
    ∀ {dIn dOut dE : ℕ} (V : Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ),
      IsCPTP V → 0 < dIn →
      chiStar α V =
        sInf { u : ℝ | ∃ σ : Matrix (Fin dOut) (Fin dOut) ℂ,
          IsDensityMatrix σ ∧ σ.PosDef ∧
          u = sSup { v : ℝ | ∃ ρ : Matrix (Fin dIn) (Fin dIn) ℂ,
            IsDensityMatrix ρ ∧ v = sandwichedRenyiDiv α (cpApply V ρ) σ } }
  /-- Superadditivity of `χ_α^*` on tensor products (Beigi 2013, Theorem 12). -/
  hChiStar_superadd : ∀ (α : ℝ), 1 < α →
    ∀ {dIn dOut dE dIn' dOut' dE' : ℕ}
      (V : Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ)
      (W : Matrix (Fin dOut' × Fin dE') (Fin dIn') ℂ),
      IsCPTP V → IsCPTP W → 0 < dIn → 0 < dIn' →
      chiStar α V + chiStar α W ≤ chiStar α (cpTensorFin V W)
  /-- Regularized capacity limit `C_α(V) = lim_{n → ∞} n⁻¹ χ_α^*(V^{\otimes n})`. -/
  hCAlpha_reg : ∀ (α : ℝ), 1 < α →
    ∀ {dIn dOut dE : ℕ} (V : Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ),
      IsCPTP V → 0 < dIn →
      Filter.Tendsto
        (fun n : ℕ => ((n + 1 : ℝ)⁻¹) * chiStar α (cpTensorPow V (n + 1)))
        Filter.atTop (nhds (CAlpha α V))
  /-- Cheng--Tomamichel (2026, Theorem 5): exact regularized strong-converse exponent
  `E_{sc,c}(R, V) = sup_{α > 1} ((α - 1)/α)(R - C_α(V))`. -/
  hEsc_formula : ∀ (R : ℝ), 0 ≤ R →
    ∀ {dIn dOut dE : ℕ} (V : Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ),
      IsCPTP V → 0 < dIn →
      Esc R V = sSup { u : ℝ | ∃ α : ℝ, 1 < α ∧ u = ((α - 1) / α) * (R - CAlpha α V) }

/-- Laws of the regularized dilution exponent of one state `ρ`. -/
structure DilutionLaws {dA dB : ℕ} (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) where
  /-- The exponent as a function of the rate. -/
  Edil : ℝ → ℝ
  /-- The regularized intercept `a(t)`. -/
  aReg : ℝ → ℝ
  haReg_zero : aReg 0 = 0
  haReg_finite : ∀ (t : ℝ), 0 < t → t < 1 →
    Filter.Tendsto
      (fun n : ℕ =>
        - ((n + 1 : ℝ)⁻¹) * Real.log (concaveRoofL (1 / (1 - t)) (bipartiteTensorPow ρ (n + 1))))
      Filter.atTop (nhds (aReg t))
  haReg_one :
    Filter.Tendsto
      (fun n : ℕ =>
        - ((n + 1 : ℝ)⁻¹) * Real.log (concaveRoofLInfty (bipartiteTensorPow ρ (n + 1))))
      Filter.atTop (nhds (aReg 1))
  hEdil_formula : ∀ (R : ℝ), 0 ≤ R →
    Edil R = sSup { u : ℝ | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ u = aReg t - t * R }

/-- Laws of the parallel simulation cost (Berta--Brandão--Christandl--Wehner
2013, Theorem 12 and Corollary 17). -/
structure SimulationLaws where
  /-- The law of the entanglement cost. -/
  ec : CostLaws
  /-- The formula for the parallel simulation cost. -/
  ECpar : ∀ {dIn dOut dE : ℕ}, Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ → ℝ
  /-- Regularized formula (Eq. (A.12), `[BBCW13, Thm. 12]`). -/
  hECpar_reg : ∀ {dIn dOut dE : ℕ} (V : Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ),
    IsCPTP V → 0 < dIn →
    Filter.Tendsto
      (fun n : ℕ => ((n + 1 : ℝ)⁻¹) * maxChannelEoF (cpTensorPow V (n + 1)))
      Filter.atTop (nhds (ECpar V))
  /-- Single-copy sandwich (Eq. (A.13), `[BBCW13, Cor. 17]`). -/
  hECpar_lower : ∀ {dIn dOut dE : ℕ} (V : Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ)
    (ψ : Fin dIn × Fin dIn → ℂ),
    IsCPTP V → 0 < dIn → isUnitVec ψ →
    ec.EC (channelWithRef V (pureProj ψ)) ≤ ECpar V
  hECpar_upper : ∀ {dIn dOut dE : ℕ} (V : Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ),
    IsCPTP V → 0 < dIn → ECpar V ≤ maxChannelEoF V
  /-- Subadditivity under parallel execution (diamond-norm stability). -/
  hECpar_subadd : ∀ {dIn dOut dE dIn' dOut' dE' : ℕ}
    (V : Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ)
    (W : Matrix (Fin dOut' × Fin dE') (Fin dIn') ℂ),
    IsCPTP V → IsCPTP W → 0 < dIn → 0 < dIn' →
    ECpar (cpTensorFin V W) ≤ ECpar V + ECpar W

end Laws

end QubitAdditivity
