/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib

/-!
# Core Definitions and Typed Interfaces for One-Qubit Quantum Additivity

Concrete finite-dimensional complex matrix definitions (`Matrix (Fin d) (Fin d) ℂ`) for:
- Density matrices, pure projectors, partial traces, Kronecker and bipartite tensor products,
  and `n`-fold tensor powers;
- Spectral eigenvalues, functional-calculus powers `psdPower s A` (supported on `supp(A)`),
  Schatten `p`-norms (`1 ≤ p ≤ ∞`), von Neumann entropy, and Rényi-`r` entropy;
- Entanglement of formation `E_F`, concave-roof Schatten functional `L_r` (`1 ≤ r ≤ ∞`),
  separable states, squared Uhlmann fidelity, `F_sep`, `E_G^{log}`, and `E_G`;
- Finite-dimensional Stinespring completely positive maps (`cpApply`, `cpComp`, `IsCPTP`),
  maximum output Schatten norms `ν_r`, minimum output Rényi entropies `S_{r,min}`,
  output-entropy convex closure `Shat_N`, and unconstrained/energy-constrained Holevo quantities;
- Explicit single matrix-analytic input `VuongTwoRowCompression` (Vuong 2026, Theorem 1.1) and
  minimal typed interfaces for cited asymptotic operational regularizations and the separable
  infinite-dimensional extension.
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder

section BasicMatrixOps

variable {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]

/-- Rank-one projector `|ψ⟩⟨ψ|` associated with a vector `ψ : α → ℂ`. -/
def pureProj (ψ : α → ℂ) : Matrix α α ℂ :=
  fun i j => ψ i * star (ψ j)

/-- Unit-norm predicate `∑ i, ‖ψ i‖² = 1`. -/
def isUnitVec (ψ : α → ℂ) : Prop :=
  ∑ i : α, ‖ψ i‖ ^ 2 = 1

/-- Density matrix predicate: positive semidefinite with trace `1`. -/
def IsDensityMatrix (ρ : Matrix α α ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- Partial trace over the right subsystem `β`, returning an operator on `α`. -/
def ptraceR (ρ : Matrix (α × β) (α × β) ℂ) : Matrix α α ℂ :=
  fun i j => ∑ k : β, ρ (i, k) (j, k)

/-- Partial trace over the left subsystem `α`, returning an operator on `β`. -/
def ptraceL (ρ : Matrix (α × β) (α × β) ℂ) : Matrix β β ℂ :=
  fun i j => ∑ k : α, ρ (k, i) (k, j)

/-- Swap the two factors of a bipartite operator. -/
def swapBipartite (ρ : Matrix (α × β) (α × β) ℂ) : Matrix (β × α) (β × α) ℂ :=
  fun p q => ρ (p.2, p.1) (q.2, q.1)

/-- Marginal on `A × B` of a four-party operator on `(A × A') × (B × B')`. -/
def marginalAB {α' β' : Type*} [Fintype α'] [Fintype β']
    (ρ : Matrix ((α × α') × (β × β')) ((α × α') × (β × β')) ℂ) :
    Matrix (α × β) (α × β) ℂ :=
  fun p q => ∑ a' : α', ∑ b' : β', ρ ((p.1, a'), (p.2, b')) ((q.1, a'), (q.2, b'))

/-- Marginal on `A' × B'` of a four-party operator on `(A × A') × (B × B')`. -/
def marginalA'B' {α' β' : Type*} [Fintype α'] [Fintype β']
    (ρ : Matrix ((α × α') × (β × β')) ((α × α') × (β × β')) ℂ) :
    Matrix (α' × β') (α' × β') ℂ :=
  fun p q => ∑ a : α, ∑ b : β, ρ ((a, p.1), (b, p.2)) ((a, q.1), (b, q.2))

/-- Bipartite tensor product `ρ_{AB} ⊗ σ_{A'B'}` grouped across the cut `(A × A') : (B × B')`. -/
def bipartiteTensor {α' β' : Type*}
    (ρ : Matrix (α × β) (α × β) ℂ) (σ : Matrix (α' × β') (α' × β') ℂ) :
    Matrix ((α × α') × (β × β')) ((α × α') × (β × β')) ℂ :=
  fun p q => ρ (p.1.1, p.2.1) (q.1.1, q.2.1) * σ (p.1.2, p.2.2) (q.1.2, q.2.2)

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

end BasicMatrixOps

section SpectralAndNorms

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- Real eigenvalues of a Hermitian matrix (and `0` otherwise), avoiding dependent proof arguments
in downstream theorem signatures. -/
noncomputable def hermEigenvalues (A : Matrix α α ℂ) : α → ℝ :=
  if h : A.IsHermitian then h.eigenvalues else 0

/-- Spectral real power `A^s` evaluated on `supp(A)` (strictly positive eigenvalues) and `0` on
`ker(A)`. For positive semidefinite `A` and `s > 0` this is the usual matrix power `A^s`; for
`s < 0` it is the Moore--Penrose power on `supp(A)`. -/
noncomputable def psdPower (s : ℝ) (A : Matrix α α ℂ) : Matrix α α ℂ :=
  if h : A.IsHermitian then
    (h.eigenvectorUnitary : Matrix α α ℂ) *
      Matrix.diagonal (fun i =>
        ((if 0 < h.eigenvalues i then (h.eigenvalues i) ^ s else 0 : ℝ) : ℂ)) *
      (star (h.eigenvectorUnitary : Matrix α α ℂ))
  else 0

/-- Schatten `p`-norm `‖X‖_p = (Tr |X|^p)^{1/p}` for `1 ≤ p < ∞`. -/
noncomputable def schattenNorm (p : ℝ) (X : Matrix α β ℂ) : ℝ :=
  (∑ j : β, (max 0 (hermEigenvalues (Xᴴ * X) j)) ^ (p / 2)) ^ (1 / p)

/-- Schatten `∞`-norm (operator norm, largest singular value) `‖X‖_∞`. -/
noncomputable def schattenInftyNorm (X : Matrix α β ℂ) : ℝ :=
  Real.sqrt (Finset.univ.fold max 0 (fun j : β => max 0 (hermEigenvalues (Xᴴ * X) j)))

/-- Scalar entropy summand `x log x` with convention `0 log 0 = 0`. -/
noncomputable def xLogx (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else x * Real.log x

/-- Von Neumann entropy `S(ρ) = -∑_i λ_i log λ_i` in nats. -/
noncomputable def vnEntropy (ρ : Matrix α α ℂ) : ℝ :=
  - ∑ i : α, xLogx (hermEigenvalues ρ i)

/-- Rényi-`r` entropy `S_r(ρ) = (1 - r)⁻¹ log(∑_i λ_i^r)` in nats for `r > 1`. -/
noncomputable def renyiEntropy (r : ℝ) (ρ : Matrix α α ℂ) : ℝ :=
  (1 / (1 - r)) * Real.log (∑ i : α, (max 0 (hermEigenvalues ρ i)) ^ r)

/-- Min-entropy `S_∞(ρ) = -log ‖ρ‖_∞` in nats. -/
noncomputable def minRenyiEntropy (ρ : Matrix α α ℂ) : ℝ :=
  - Real.log (schattenInftyNorm ρ)

/-- A finite pure-state ensemble decomposition `ρ = ∑_j t_j |ψ_j⟩⟨ψ_j|`. -/
def IsPureDecomp (ρ : Matrix α α ℂ) (k : ℕ) (t : Fin k → ℝ) (ψ : Fin k → α → ℂ) : Prop :=
  (∀ j, 0 ≤ t j) ∧ (∑ j, t j = 1) ∧ (∀ j, isUnitVec (ψ j)) ∧
    (∑ j, (t j : ℂ) • pureProj (ψ j) = ρ)

/-- Entanglement of formation `E_F(A : B)_ρ` (Eq. (2.2), in nats). -/
noncomputable def entanglementOfFormation (ρ : Matrix (α × β) (α × β) ℂ) : ℝ :=
  sInf { v : ℝ | ∃ (k : ℕ) (t : Fin k → ℝ) (ψ : Fin k → α × β → ℂ),
    IsPureDecomp ρ k t ψ ∧ v = ∑ j, t j * vnEntropy (ptraceR (pureProj (ψ j))) }

/-- Concave-roof Schatten functional `L_r(ρ)` for finite `1 ≤ r < ∞` (Eq. (1.12), (7.1)). -/
noncomputable def concaveRoofL (r : ℝ) (ρ : Matrix (α × β) (α × β) ℂ) : ℝ :=
  sSup { v : ℝ | ∃ (k : ℕ) (t : Fin k → ℝ) (ψ : Fin k → α × β → ℂ),
    IsPureDecomp ρ k t ψ ∧ v = ∑ j, t j * schattenNorm r (ptraceR (pureProj (ψ j))) }

/-- Concave-roof Schatten functional `L_∞(ρ)` (Eq. (1.12), (7.1)). -/
noncomputable def concaveRoofLInfty (ρ : Matrix (α × β) (α × β) ℂ) : ℝ :=
  sSup { v : ℝ | ∃ (k : ℕ) (t : Fin k → ℝ) (ψ : Fin k → α × β → ℂ),
    IsPureDecomp ρ k t ψ ∧ v = ∑ j, t j * schattenInftyNorm (ptraceR (pureProj (ψ j))) }

/-- Separable bipartite state predicate `τ ∈ SEP(A : B)`. -/
def IsSeparable (τ : Matrix (α × β) (α × β) ℂ) : Prop :=
  ∃ (k : ℕ) (q : Fin k → ℝ) (a : Fin k → α → ℂ) (b : Fin k → β → ℂ),
    (∀ j, 0 ≤ q j) ∧ (∑ j, q j = 1) ∧ (∀ j, isUnitVec (a j)) ∧ (∀ j, isUnitVec (b j)) ∧
      (∑ j, (q j : ℂ) • pureProj (fun p => a j p.1 * b j p.2) = τ)

/-- Squared Uhlmann fidelity `F(ρ, τ) = ‖√ρ √τ‖_1²`. -/
noncomputable def uhlmannSqFidelity (ρ τ : Matrix α α ℂ) : ℝ :=
  (schattenNorm 1 (psdPower (1 / 2) ρ * psdPower (1 / 2) τ)) ^ 2

/-- Maximum squared fidelity with separable states `F_sep(ρ) = sup_{τ ∈ SEP} F(ρ, τ)`. -/
noncomputable def sepFidelity (ρ : Matrix (α × β) (α × β) ℂ) : ℝ :=
  sSup { u : ℝ | ∃ τ : Matrix (α × β) (α × β) ℂ, IsSeparable τ ∧ u = uhlmannSqFidelity ρ τ }

/-- Logarithmic geometric measure of entanglement `E_G^{log}(ρ) = -log F_sep(ρ)`. -/
noncomputable def logGeomEntanglement (ρ : Matrix (α × β) (α × β) ℂ) : ℝ :=
  - Real.log (sepFidelity ρ)

/-- Standard geometric measure of entanglement `E_G(ρ) = 1 - F_sep(ρ)`. -/
noncomputable def geomEntanglement (ρ : Matrix (α × β) (α × β) ℂ) : ℝ :=
  1 - sepFidelity ρ

end SpectralAndNorms

section CPMapsAndChannels

variable {α β γ α' β' γ' : Type*}
  [Fintype α] [Fintype β] [Fintype γ] [Fintype α'] [Fintype β'] [Fintype γ']
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]
  [DecidableEq α'] [DecidableEq β'] [DecidableEq γ']

/-- Action of a completely positive map given in Stinespring form `V : α → β ⊗ γ`:
`Φ_V(X) = Tr_γ(V X V*)`. -/
def cpApply (V : Matrix (β × γ) α ℂ) (X : Matrix α α ℂ) : Matrix β β ℂ :=
  ptraceR (V * X * Vᴴ)

/-- Complementary completely positive map `Φ_V^c(X) = Tr_β(V X V*)`. -/
def cpComp (V : Matrix (β × γ) α ℂ) (X : Matrix α α ℂ) : Matrix γ γ ℂ :=
  ptraceL (V * X * Vᴴ)

/-- Trace-preserving (CPTP / quantum channel) condition `V* V = I`. -/
def IsCPTP (V : Matrix (β × γ) α ℂ) : Prop :=
  Vᴴ * V = 1

/-- Tensor product of two Stinespring operators `V ⊗ W` grouped as `(β × β') × (γ × γ') ← α × α'`. -/
def cpTensor (V : Matrix (β × γ) α ℂ) (W : Matrix (β' × γ') α' ℂ) :
    Matrix ((β × β') × (γ × γ')) (α × α') ℂ :=
  fun p q => V (p.1.1, p.2.1) q.1 * W (p.1.2, p.2.2) q.2

/-- Tensor product of two `Fin`-indexed Stinespring operators. -/
def cpTensorFin {dIn dOut dE dIn' dOut' dE' : ℕ}
    (V : Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ)
    (W : Matrix (Fin dOut' × Fin dE') (Fin dIn') ℂ) :
    Matrix (Fin (dOut * dOut') × Fin (dE * dE')) (Fin (dIn * dIn')) ℂ :=
  fun p q =>
    let b := finProdFinEquiv.symm p.1
    let e := finProdFinEquiv.symm p.2
    let a := finProdFinEquiv.symm q
    V (b.1, e.1) a.1 * W (b.2, e.2) a.2

/-- `n`-fold tensor power `V^{\otimes n}` on `Fin (dOut ^ n) × Fin (dE ^ n) ← Fin (dIn ^ n)`. -/
def cpTensorPow {dIn dOut dE : ℕ}
    (V : Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ) :
    (n : ℕ) → Matrix (Fin (dOut ^ n) × Fin (dE ^ n)) (Fin (dIn ^ n)) ℂ
  | 0 => fun _ _ => 1
  | n + 1 => cpTensorFin (cpTensorPow V n) V

/-- Maximum output Schatten `r`-norm `ν_r(Φ_V)` over unit pure inputs (`1 ≤ r < ∞`). -/
noncomputable def nuR (r : ℝ) (V : Matrix (β × γ) α ℂ) : ℝ :=
  sSup { u : ℝ | ∃ ψ : α → ℂ, isUnitVec ψ ∧ u = schattenNorm r (cpApply V (pureProj ψ)) }

/-- Maximum output Schatten `∞`-norm `ν_∞(Φ_V)` over unit pure inputs. -/
noncomputable def nuInfty (V : Matrix (β × γ) α ℂ) : ℝ :=
  sSup { u : ℝ | ∃ ψ : α → ℂ, isUnitVec ψ ∧ u = schattenInftyNorm (cpApply V (pureProj ψ)) }

/-- Minimum output Rényi-`r` entropy `S_{r,min}(Φ_V)` for `1 < r < ∞`. -/
noncomputable def minOutputRenyi (r : ℝ) (V : Matrix (β × γ) α ℂ) : ℝ :=
  sInf { u : ℝ | ∃ ψ : α → ℂ, isUnitVec ψ ∧ u = renyiEntropy r (cpApply V (pureProj ψ)) }

/-- Minimum output von Neumann entropy `S_{1,min}(Φ_V)`. -/
noncomputable def minOutputEntropy (V : Matrix (β × γ) α ℂ) : ℝ :=
  sInf { u : ℝ | ∃ ψ : α → ℂ, isUnitVec ψ ∧ u = vnEntropy (cpApply V (pureProj ψ)) }

/-- Minimum output min-entropy `S_{∞,min}(Φ_V)`. -/
noncomputable def minOutputRenyiInfty (V : Matrix (β × γ) α ℂ) : ℝ :=
  sInf { u : ℝ | ∃ ψ : α → ℂ, isUnitVec ψ ∧ u = minRenyiEntropy (cpApply V (pureProj ψ)) }

/-- Output-entropy convex closure `Shat_N(ρ)` (Eq. (6.1)). -/
noncomputable def outputEntropyRoof (V : Matrix (β × γ) α ℂ) (ρ : Matrix α α ℂ) : ℝ :=
  sInf { v : ℝ | ∃ (k : ℕ) (t : Fin k → ℝ) (ψ : Fin k → α → ℂ),
    IsPureDecomp ρ k t ψ ∧ v = ∑ j, t j * vnEntropy (cpApply V (pureProj (ψ j))) }

/-- Fixed-barycenter Holevo information `χ(N, ρ) = S(N(ρ)) - Shat_N(ρ)` (Eq. (6.2)). -/
noncomputable def holevoAt (V : Matrix (β × γ) α ℂ) (ρ : Matrix α α ℂ) : ℝ :=
  vnEntropy (cpApply V ρ) - outputEntropyRoof V ρ

/-- Unconstrained one-shot Holevo capacity `χ(N)`. -/
noncomputable def holevoCap (V : Matrix (β × γ) α ℂ) : ℝ :=
  sSup { u : ℝ | ∃ ρ : Matrix α α ℂ, IsDensityMatrix ρ ∧ u = holevoAt V ρ }

/-- Minimum eigenvalue of a Hermitian observable `H`. -/
noncomputable def minEig (H : Matrix α α ℂ) : ℝ :=
  sInf (Set.range (hermEigenvalues H))

/-- Energy-constrained one-shot Holevo capacity `χ(N; H, E)` (Eq. (6.3)). -/
noncomputable def holevoCapConstrained (V : Matrix (β × γ) α ℂ)
    (H : Matrix α α ℂ) (E : ℝ) : ℝ :=
  sSup { u : ℝ | ∃ ρ : Matrix α α ℂ,
    IsDensityMatrix ρ ∧ (H * ρ).trace.re ≤ E ∧ u = holevoAt V ρ }

/-- Additive two-party Hamiltonian `H ⊗ I + I ⊗ H'`. -/
def additiveHam (H : Matrix α α ℂ) (H' : Matrix α' α' ℂ) : Matrix (α × α') (α × α') ℂ :=
  Matrix.kronecker H (1 : Matrix α' α' ℂ) + Matrix.kronecker (1 : Matrix α α ℂ) H'

/-- Additive two-party Hamiltonian on `Fin` indices via `finProdFinEquiv`. -/
def additiveHamFin {dA dA' : ℕ}
    (H : Matrix (Fin dA) (Fin dA) ℂ) (H' : Matrix (Fin dA') (Fin dA') ℂ) :
    Matrix (Fin (dA * dA')) (Fin (dA * dA')) ℂ :=
  fun p q =>
    additiveHam H H' (finProdFinEquiv.symm p) (finProdFinEquiv.symm q)

/-- `n`-fold additive Hamiltonian `H^{(n)} = ∑_j I^{⊗(j-1)} ⊗ H ⊗ I^{⊗(n-j)}` on `Fin (dA ^ n)`. -/
def additiveHamPow {dA : ℕ} (H : Matrix (Fin dA) (Fin dA) ℂ) :
    (n : ℕ) → Matrix (Fin (dA ^ n)) (Fin (dA ^ n)) ℂ
  | 0 => 0
  | n + 1 => additiveHamFin (additiveHamPow H n) H

/-- Sandwiched Rényi-`α` divergence `D̃_α(ρ ‖ σ)` for full-rank `σ > 0` and `α > 1` (Eq. (6.12)). -/
noncomputable def sandwichedRenyiDivFullRank (α : ℝ) (ρ σ : Matrix β β ℂ) : ℝ :=
  let s := (1 - α) / (2 * α)
  (α / (α - 1)) * Real.log (schattenNorm α (psdPower s σ * ρ * psdPower s σ))

/-- Channel action `N ⊗ I_{A'}` applied to a bipartite state on `A × A'` (for Theorem 1.6). -/
def channelWithRef (V : Matrix (β × γ) α ℂ) (ρ : Matrix (α × α') (α × α') ℂ) :
    Matrix (β × α') (β × α') ℂ :=
  fun p q =>
    ∑ e : γ, ∑ a1 : α, ∑ a2 : α,
      V (p.1, e) a1 * ρ (a1, p.2) (a2, q.2) * star (V (q.1, e) a2)

/-- Maximum single-copy entanglement of formation over pure inputs `max_ψ E_F((N ⊗ I_{A'})(ψ))`
(Eq. (1.16), (7.14)). -/
noncomputable def maxChannelEoF {dA dB dE : ℕ}
    (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ) : ℝ :=
  sSup { u : ℝ | ∃ ψ : Fin dA × Fin dA → ℂ, isUnitVec ψ ∧
    u = entanglementOfFormation (channelWithRef V (pureProj ψ)) }

/-- Input-filtered partial-trace CP map `Φ_H(X) = Tr_B(H^{-1/2} X H^{-1/2})` represented by
its Stinespring operator `V_H : (A × B) → (A × B)` equal to `H^{-1/2}` (Eq. (7.3)). -/
noncomputable def dualFilterStinespring (H : Matrix (α × β) (α × β) ℂ) :
    Matrix (α × β) (α × β) ℂ :=
  psdPower (-(1 / 2 : ℝ)) H

end CPMapsAndChannels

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

section WernerHolevoObjects

/-- Three-dimensional alternating symbol `ε_{ijk}` with `ε_{012} = 1` (Section 9.1). -/
def eps3 (i j k : Fin 3) : ℂ :=
  if (i.val = 0 ∧ j.val = 1 ∧ k.val = 2) ∨
     (i.val = 1 ∧ j.val = 2 ∧ k.val = 0) ∨
     (i.val = 2 ∧ j.val = 0 ∧ k.val = 1) then 1
  else if (i.val = 0 ∧ j.val = 2 ∧ k.val = 1) ∨
          (i.val = 2 ∧ j.val = 1 ∧ k.val = 0) ∨
          (i.val = 1 ∧ j.val = 0 ∧ k.val = 2) then -1
  else 0

/-- Antisymmetric Stinespring isometry `V : ℂ³ → ℂ³ ⊗ ℂ³` of the Werner--Holevo channel `W_3`
(Eq. (9.1)). -/
noncomputable def wernerHolevoV : Matrix (Fin 3 × Fin 3) (Fin 3) ℂ :=
  fun p i => ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * eps3 i p.1 p.2

/-- Explicit closed form of the 3D Werner--Holevo channel `W_3(X) = (1/2)((Tr X) I_3 - X^T)`
(Eq. (9.2)). -/
noncomputable def wernerHolevoChannel (X : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  ((2 : ℂ)⁻¹) • (X.trace • (1 : Matrix (Fin 3) (Fin 3) ℂ) - X.transpose)

/-- Normalized projection `ρ_as = (1/3) V V*` onto the 3D antisymmetric subspace (Section 9.2). -/
noncomputable def antisymmetricState : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  ((3 : ℂ)⁻¹) • (wernerHolevoV * wernerHolevoVᴴ)

/-- Qutrit Kraus-rank-2 channel `N(X) = (1/2) X + (1/2) U X U*` from Remark 7.2, with
`U = diag(1, e^{2πi/3}, e^{4πi/3})`. -/
noncomputable def remark72QutritV : Matrix (Fin 3 × Fin 2) (Fin 3) ℂ :=
  fun p a =>
    let ζ := Complex.exp (2 * Real.pi * Complex.I / 3)
    if p.1 = a then
      if p.2.val = 0 then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
      else ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ζ ^ a.val
    else 0

end WernerHolevoObjects

section ExternalHypotheses

/-- **Single external matrix-analytic input:** Vuong's two-row Schatten norm compression
inequality (upper branch `p = 2r ≥ 2`, `1 ≤ r ≤ ∞`; Vuong 2026, Theorem 1.1, (1.2), §9.8). -/
def VuongTwoRowCompression : Prop :=
  ∀ (m n N : ℕ) (T : Matrix (Fin 2 × Fin m) (Fin N × Fin n) ℂ),
    (∀ r : ℝ, 1 ≤ r →
      schattenNorm (2 * r) T ≤
        schattenNorm (2 * r) (fun (i : Fin 2) (j : Fin N) =>
          (schattenNorm (2 * r) (fun a b => T (i, a) (j, b)) : ℂ))) ∧
    (schattenInftyNorm T ≤
      schattenInftyNorm (fun (i : Fin 2) (j : Fin N) =>
        (schattenInftyNorm (fun a b => T (i, a) (j, b)) : ℂ)))

/-- Regularization theorem of Hayden--Horodecki--Terhal (2001, Theorem 1) for finite-dimensional
asymptotic LOCC entanglement cost `E_C(ω) = lim_{n → ∞} n⁻¹ E_F(ω^{\otimes n})`. -/
structure EntanglementCostRegularization where
  EC : ∀ {dA dB : ℕ}, Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ → ℝ
  hEC_reg : ∀ {dA dB : ℕ} (ω : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ),
    IsDensityMatrix ω →
    Filter.Tendsto
      (fun n : ℕ => ((n + 1 : ℝ)⁻¹) * entanglementOfFormation (bipartiteTensorPow ω (n + 1)))
      Filter.atTop (nhds (EC ω))

/-- Holevo--Schumacher--Westmoreland (1998) operational classical capacity interface for
finite-dimensional quantum channels (unconstrained regularization plus energy-constrained
weak converse and random-coding achievability). -/
structure HolevoCodingInterface where
  /-- Operational unconstrained unassisted classical capacity `C(V)`. -/
  C : ∀ {dIn dOut dE : ℕ}, Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ → ℝ
  /-- HSW regularization `C(V) = lim_{n → ∞} n⁻¹ χ(V^{\otimes n})`. -/
  hC_reg : ∀ {dIn dOut dE : ℕ} (V : Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ),
    IsCPTP V → 0 < dIn →
    Filter.Tendsto
      (fun n : ℕ => ((n + 1 : ℝ)⁻¹) * holevoCap (cpTensorPow V (n + 1)))
      Filter.atTop (nhds (C V))
  /-- Operational energy-constrained classical capacity `C(V; H, E)`. -/
  CE : ∀ {dIn dOut dE : ℕ},
    Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ → Matrix (Fin dIn) (Fin dIn) ℂ → ℝ → ℝ
  /-- Weak converse (Fano + Holevo bound from Beigi 2013 data processing): if every `n`-use
  average state satisfying per-use budget `E` has `χ(V^{\otimes n}, ρ) ≤ n B`, then
  `CE V H E ≤ B`. -/
  hCE_converse : ∀ {dIn dOut dE : ℕ} (V : Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ)
    (H : Matrix (Fin dIn) (Fin dIn) ℂ) (E B : ℝ),
    IsCPTP V → 0 < dIn → H.IsHermitian → minEig H ≤ E →
    (∀ (n : ℕ) (ρ : Matrix (Fin (dIn ^ (n + 1))) (Fin (dIn ^ (n + 1))) ℂ),
      IsDensityMatrix ρ →
      ((additiveHamPow H (n + 1)) * ρ).trace.re ≤ (n + 1 : ℝ) * E →
      holevoAt (cpTensorPow V (n + 1)) ρ ≤ (n + 1 : ℝ) * B) →
    CE V H E ≤ B
  /-- Ground-subspace achievability (`E = E_min(H)`): HSW restricted to `ker(H - E_min I)`. -/
  hCE_achiev_min : ∀ {dIn dOut dE : ℕ} (V : Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ)
    (H : Matrix (Fin dIn) (Fin dIn) ℂ),
    IsCPTP V → 0 < dIn → H.IsHermitian →
    holevoCapConstrained V H (minEig H) ≤ CE V H (minEig H)
  /-- Interior strict-slack achievability (`E > E_min(H)`): for any `δ ∈ (0, E - E_min(H))`,
  random coding + expurgation achieves `χ(V; H, E - δ)`. -/
  hCE_achiev_slack : ∀ {dIn dOut dE : ℕ} (V : Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ)
    (H : Matrix (Fin dIn) (Fin dIn) ℂ) (E δ : ℝ),
    IsCPTP V → 0 < dIn → H.IsHermitian → 0 < δ → minEig H ≤ E - δ →
    holevoCapConstrained V H (E - δ) ≤ CE V H E

/-- Interface for sandwiched Rényi-`α` Holevo information (`α > 1`) and the classical
strong-converse exponent (Mosonyi--Ogawa 2018, Beigi 2013, Cheng--Tomamichel 2026). -/
structure SandwichedRenyiInterface where
  /-- One-shot sandwiched Rényi-`α` Holevo quantity `χ_α^*(V)` (Eq. (6.13)). -/
  chiStar : ℝ → ∀ {dIn dOut dE : ℕ}, Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ → ℝ
  /-- Regularized Rényi-`α` classical capacity `C_α(V) = lim n⁻¹ χ_α^*(V^{\otimes n})`. -/
  CAlpha : ℝ → ∀ {dIn dOut dE : ℕ}, Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ → ℝ
  /-- Operational unconstrained classical strong-converse exponent `E_{sc,c}(R, V)`. -/
  Esc : ℝ → ∀ {dIn dOut dE : ℕ}, Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ → ℝ
  /-- Radius representation with full-rank upper bound (Mosonyi--Ogawa 2018, Prop. IV.2
  and Lemma III.26(1)): `χ_α^*(V) = inf_{σ > 0} sup_ρ D̃_α(V(ρ) ‖ σ)`. -/
  hChiStar_radius : ∀ (α : ℝ), 1 < α →
    ∀ {dIn dOut dE : ℕ} (V : Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ),
      IsCPTP V → 0 < dIn →
      chiStar α V =
        sInf { u : ℝ | ∃ σ : Matrix (Fin dOut) (Fin dOut) ℂ,
          IsDensityMatrix σ ∧ σ.PosDef ∧
          u = sSup { v : ℝ | ∃ ρ : Matrix (Fin dIn) (Fin dIn) ℂ,
            IsDensityMatrix ρ ∧ v = sandwichedRenyiDivFullRank α (cpApply V ρ) σ } }
  /-- Superadditivity of `χ_α^*` on tensor products (Beigi 2013, Theorems 11 and 12). -/
  hChiStar_superadd : ∀ (α : ℝ), 1 < α →
    ∀ {dIn dOut dE dIn' dOut' dE' : ℕ}
      (V : Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ)
      (W : Matrix (Fin dOut' × Fin dE') (Fin dIn') ℂ),
      IsCPTP V → IsCPTP W → 0 < dIn → 0 < dIn' →
      chiStar α V + chiStar α W ≤ chiStar α (cpTensorFin V W)
  /-- Monotonicity `χ(V) ≤ χ_α^*(V)` for all `α > 1` (monotonicity of `D̃_α` in `α`). -/
  hChiStar_ge_holevo : ∀ (α : ℝ), 1 < α →
    ∀ {dIn dOut dE : ℕ} (V : Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ),
      IsCPTP V → 0 < dIn → holevoCap V ≤ chiStar α V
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

/-- Interface for the LOCC entanglement dilution strong-converse exponent (Gao--Adesso 2026,
Eq. (3) and Supplemental Material (S52), (S56)--(S57)). -/
structure DilutionExponentInterface where
  /-- Operational LOCC dilution strong-converse exponent `E_dil(ρ, R)`. -/
  Edil : ∀ {dA dB : ℕ}, Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ → ℝ → ℝ
  /-- Regularized intercept `a(t) = lim_{n → ∞} -n⁻¹ log L_{1/(1-t)}(ρ^{\otimes n})`. -/
  aReg : ∀ {dA dB : ℕ}, Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ → ℝ → ℝ
  haReg_zero : ∀ {dA dB : ℕ} (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ),
    IsDensityMatrix ρ → aReg ρ 0 = 0
  haReg_finite : ∀ {dA dB : ℕ} (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) (t : ℝ),
    IsDensityMatrix ρ → 0 < t → t < 1 →
    Filter.Tendsto
      (fun n : ℕ =>
        - ((n + 1 : ℝ)⁻¹) * Real.log (concaveRoofL (1 / (1 - t)) (bipartiteTensorPow ρ (n + 1))))
      Filter.atTop (nhds (aReg ρ t))
  haReg_one : ∀ {dA dB : ℕ} (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ),
    IsDensityMatrix ρ →
    Filter.Tendsto
      (fun n : ℕ =>
        - ((n + 1 : ℝ)⁻¹) * Real.log (concaveRoofLInfty (bipartiteTensorPow ρ (n + 1))))
      Filter.atTop (nhds (aReg ρ 1))
  hEdil_formula : ∀ {dA dB : ℕ} (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) (R : ℝ),
    IsDensityMatrix ρ → 0 ≤ R →
    Edil ρ R = sSup { u : ℝ | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ u = aReg ρ t - t * R }

/-- Interface for parallel LOCC channel simulation cost (Berta--Brandão--Christandl--Wehner
2015, Theorem 12 and Corollary 17). -/
structure ParallelSimCostInterface where
  /-- Entanglement cost regularization `[HHT01]`. -/
  ec : EntanglementCostRegularization
  /-- Operational parallel LOCC simulation cost `E_C^{par}(V)`. -/
  ECpar : ∀ {dIn dOut dE : ℕ}, Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ → ℝ
  /-- Regularized formula (Eq. (7.12), `[BBCW15, Thm. 12]`). -/
  hECpar_reg : ∀ {dIn dOut dE : ℕ} (V : Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ),
    IsCPTP V → 0 < dIn →
    Filter.Tendsto
      (fun n : ℕ => ((n + 1 : ℝ)⁻¹) * maxChannelEoF (cpTensorPow V (n + 1)))
      Filter.atTop (nhds (ECpar V))
  /-- Single-copy sandwich (Eq. (7.13), `[BBCW15, Cor. 17]`). -/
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

/-- Typed interface for the separable infinite-dimensional Hilbert space extension
(Theorem 1.7 / Section 8, packaging Shirokov 2008, Yamasaki--Kuroiwa--Hayden--Lami 2024,
Gao--Adesso 2026, and finite-rank local truncations `Λ_m`). -/
structure SeparableHilbertSystem where
  /-- Bipartite state on `A : B` with `dim A ≤ 2` and separable `B`. -/
  QubitState : Type
  /-- Arbitrary bipartite state on separable `A' : B'`. -/
  PartnerState : Type
  /-- Joint four-party state on `AA' : BB'`. -/
  JointState : Type
  /-- Marginals and product of states (including embedding a qubit state as a partner state
  for multi-copy tensor powers). -/
  margAB : JointState → QubitState
  margA'B' : JointState → PartnerState
  prodJoint : QubitState → PartnerState → JointState
  asPartner : QubitState → PartnerState
  prodPartner : QubitState → PartnerState → PartnerState
  hmargAB_prod : ∀ ρ σ, margAB (prodJoint ρ σ) = ρ
  hmargA'B'_prod : ∀ ρ σ, margA'B' (prodJoint ρ σ) = σ
  /-- Local truncation sequences `ω_m → ω`, one-sided truncation `ρ_m → ρ` on `B`, and
  partner truncation `σ_m → σ` on `A' B'`. -/
  truncJoint : ℕ → JointState → JointState
  truncQubit : ℕ → QubitState → QubitState
  truncPartner : ℕ → PartnerState → PartnerState
  /-- Measure convex roof `E_F^c` taking values in `[0, +∞]`. -/
  EFcJoint : JointState → ENNReal
  EFcQubit : QubitState → ENNReal
  EFcPartner : PartnerState → ENNReal
  hEFc_asPartner : ∀ ρ, EFcPartner (asPartner ρ) = EFcQubit ρ
  hEFc_prodPartner : ∀ ρ σ, EFcPartner (prodPartner ρ σ) = EFcJoint (prodJoint ρ σ)
  /-- `n + 1`-fold tensor powers: `powQubit n ρ` represents `ρ^{\otimes (n + 1)}`,
  `powPartner n σ` represents `σ^{\otimes (n + 1)}`, and `powProd n ρ σ` represents
  `(ρ ⊗ σ)^{\otimes (n + 1)}`. -/
  powQubit : ℕ → QubitState → PartnerState
  powPartner : ℕ → PartnerState → PartnerState
  powProd : ℕ → QubitState → PartnerState → PartnerState
  hpowQubit_zero : ∀ ρ, powQubit 0 ρ = asPartner ρ
  hpowQubit_succ : ∀ n ρ, powQubit (n + 1) ρ = prodPartner ρ (powQubit n ρ)
  /-- Reassociation of `(ρ ⊗ σ)^{\otimes (n + 1)}` into `n + 1` copies of `ρ` tensored with
  `σ^{\otimes (n + 1)}` (iterated `prodPartner`). -/
  hEFc_powProd_reassoc : ∀ n ρ σ,
    EFcPartner (powProd n ρ σ) =
      EFcPartner (Nat.iterate (prodPartner ρ) (n + 1) (powPartner n σ))
  /-- Entanglement costs (unrestricted, forward one-way, backward one-way) in `[0, +∞]`. -/
  ECQubit : QubitState → ENNReal
  ECtoQubit : QubitState → ENNReal
  ECfromQubit : QubitState → ENNReal
  ECPartner : PartnerState → ENNReal
  ECProd : QubitState → PartnerState → ENNReal
  /-- Regularized measure-roof limits `E_F^{c,∞}` (`[YKHL24, Thm. 7]`). -/
  EFcQubitReg : QubitState → ENNReal
  EFcPartnerReg : PartnerState → ENNReal
  EFcProdReg : QubitState → PartnerState → ENNReal
  /-- Finite-marginal-entropy predicate `min(S(σ_{A'}), S(σ_{B'})) < ∞`. -/
  hasFiniteMarginalEntropy : PartnerState → Prop
  /-- Local-channel monotonicity and finite-dimensional superadditivity on truncations (Eq. (8.3)). -/
  hEFc_local_mono : ∀ m ω, EFcJoint (truncJoint m ω) ≤ EFcJoint ω
  hEFc_trunc_superadd : ∀ m ω,
    EFcQubit (margAB (truncJoint m ω)) + EFcPartner (margA'B' (truncJoint m ω)) ≤
      EFcJoint (truncJoint m ω)
  /-- Lower semicontinuity of `E_F^c` along truncations (`[Shi08, Thm. 2(A-2)]`). -/
  hEFc_lsc_AB : ∀ ω,
    EFcQubit (margAB ω) ≤ Filter.liminf (fun m => EFcQubit (margAB (truncJoint m ω))) Filter.atTop
  hEFc_lsc_A'B' : ∀ ω,
    EFcPartner (margA'B' ω) ≤
      Filter.liminf (fun m => EFcPartner (margA'B' (truncJoint m ω))) Filter.atTop
  hEFc_lsc_qubit : ∀ ρ,
    EFcQubit ρ ≤ Filter.liminf (fun m => EFcQubit (truncQubit m ρ)) Filter.atTop
  /-- Subadditivity on product states (product of pure-state measures). -/
  hEFc_prod_subadd : ∀ ρ σ, EFcJoint (prodJoint ρ σ) ≤ EFcQubit ρ + EFcPartner σ
  /-- `[YKHL24, Thm. 7]`: regularization `E_C = E_{C,→} = E_{C,←} = E_F^{c,∞}` whenever at least
  one marginal has finite entropy (always true for `ρ` since `S(ρ_A) ≤ log 2`, for `σ` under
  `hasFiniteMarginalEntropy σ`, and for `truncQubit m ρ ⊗ σ` since both margins of `ρ_m` are finite). -/
  hEFcQubitReg_lim : ∀ ρ,
    Filter.Tendsto
      (fun n : ℕ => ((n + 1 : ℕ) : ENNReal)⁻¹ * EFcPartner (powQubit n ρ))
      Filter.atTop (nhds (EFcQubitReg ρ))
  hEFcPartnerReg_lim : ∀ σ, hasFiniteMarginalEntropy σ →
    Filter.Tendsto
      (fun n : ℕ => ((n + 1 : ℕ) : ENNReal)⁻¹ * EFcPartner (powPartner n σ))
      Filter.atTop (nhds (EFcPartnerReg σ))
  hEFcProdReg_lim : ∀ m ρ σ, hasFiniteMarginalEntropy σ →
    Filter.Tendsto
      (fun n : ℕ => ((n + 1 : ℕ) : ENNReal)⁻¹ * EFcPartner (powProd n (truncQubit m ρ) σ))
      Filter.atTop (nhds (EFcProdReg (truncQubit m ρ) σ))
  hYKHL_qubit : ∀ ρ,
    ECQubit ρ = EFcQubitReg ρ ∧ ECtoQubit ρ = EFcQubitReg ρ ∧ ECfromQubit ρ = EFcQubitReg ρ
  hYKHL_partner : ∀ σ, hasFiniteMarginalEntropy σ → ECPartner σ = EFcPartnerReg σ
  hYKHL_trunc_prod : ∀ m ρ σ, hasFiniteMarginalEntropy σ →
    ECProd (truncQubit m ρ) σ = EFcProdReg (truncQubit m ρ) σ
  /-- Subadditivity of `E_C` by parallel dilution protocols and local postprocessing monotonicity
  under one-sided truncation `ρ ↦ ρ_m` on `B`. -/
  hECProd_subadd : ∀ ρ σ, ECProd ρ σ ≤ ECQubit ρ + ECPartner σ
  hECProd_trunc_mono : ∀ m ρ σ, ECProd (truncQubit m ρ) σ ≤ ECProd ρ σ
  /-- Measure-roof Schatten functional `L_r` (`1 ≤ r ≤ ∞`, encoded by `t ∈ [0, 1]`). -/
  LrQubit : ℝ → QubitState → ℝ
  LrPartner : ℝ → PartnerState → ℝ
  LrProd : ℝ → QubitState → PartnerState → ℝ
  hLr_asPartner : ∀ t ρ, LrPartner t (asPartner ρ) = LrQubit t ρ
  hLr_prodPartner : ∀ t ρ σ, LrPartner t (prodPartner ρ σ) = LrProd t ρ σ
  hLr_pos : ∀ t ρ, 0 ≤ t → t ≤ 1 → 0 < LrQubit t ρ
  hLr_le_one : ∀ t ρ, 0 ≤ t → t ≤ 1 → LrQubit t ρ ≤ 1
  /-- Finite-rank multiplicativity on two-sided truncations (from Theorem 1.5(1)) and separate
  trace-norm continuities (`[Shi08, Cor. 2]`). -/
  hLr_trunc_finite_mult : ∀ t m ρ σ, 0 ≤ t → t ≤ 1 →
    LrProd t (truncQubit m ρ) (truncPartner m σ) =
      LrQubit t (truncQubit m ρ) * LrPartner t (truncPartner m σ)
  hLr_qubit_cont : ∀ t ρ, 0 ≤ t → t ≤ 1 →
    Filter.Tendsto (fun m => LrQubit t (truncQubit m ρ)) Filter.atTop (nhds (LrQubit t ρ))
  hLr_partner_cont : ∀ t σ, 0 ≤ t → t ≤ 1 →
    Filter.Tendsto (fun m => LrPartner t (truncPartner m σ)) Filter.atTop (nhds (LrPartner t σ))
  hLr_prod_cont : ∀ t ρ σ, 0 ≤ t → t ≤ 1 →
    Filter.Tendsto
      (fun m => LrProd t (truncQubit m ρ) (truncPartner m σ))
      Filter.atTop (nhds (LrProd t ρ σ))
  /-- Regularized LOCC dilution exponent in separable spaces (`[GA26, (3), (S50), (S52), (S56)--(S57)]`). -/
  EdilInf : QubitState → ℝ → ℝ
  aRegInf : QubitState → ℝ → ℝ
  haRegInf_lim : ∀ t ρ, 0 ≤ t → t ≤ 1 →
    Filter.Tendsto
      (fun n : ℕ => - ((n + 1 : ℝ)⁻¹) * Real.log (LrPartner t (powQubit n ρ)))
      Filter.atTop (nhds (aRegInf ρ t))
  hEdilInf_formula : ∀ ρ R, 0 ≤ R →
    EdilInf ρ R = sSup { u : ℝ | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ u = aRegInf ρ t - t * R }
  /-- Binary-simplex upper bound `-log L_{1/(1-t)}(ρ) ≤ t E_F^c(ρ)` and right derivative at `0`
  (Eq. (8.11)). -/
  hEFcQubit_finite : ∀ ρ, EFcQubit ρ ≠ ⊤
  hLr_jensen : ∀ t ρ, 0 ≤ t → t ≤ 1 →
    - Real.log (LrQubit t ρ) ≤ t * (EFcQubit ρ).toReal
  hLr_right_deriv : ∀ ρ,
    Filter.Tendsto
      (fun t : ℝ => (- Real.log (LrQubit t ρ)) / t)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (EFcQubit ρ).toReal)

end ExternalHypotheses

end QubitAdditivity
