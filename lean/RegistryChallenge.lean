/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib

/-!
# One Local Qubit Forces Universal Additivity and Single-Letter Classical Capacities

The definitions and the compared Theorems 1.1 to 1.8 of the formalization of the paper
https://doi.org/10.5281/zenodo.25243259. The proofs are open here and complete in the library
`QubitAdditivity`, which has the same definitions.

**The question.** Entanglement costs and classical capacities are limits over many copies, because
the one-copy quantities are not additive in general. When do these limits reduce to one copy?

**The answer of the paper.** As soon as one local system is a qubit, whatever the partner is. For
states this is a condition on one party, for channels one on the output or on the environment, and
for the simulation cost one on the input or the output. In dimension three it fails for the norms of
order at least 5 (Theorem 1.8).

**Representation.** States are positive semidefinite matrices of trace 1. A completely positive map
is given by a Stinespring operator `V`, as `X ↦ Tr_E(V X V*)`, and it is a channel if `V* V = 1`.
Input spaces have dimension at least 1. A condition on a dimension is for `N` or `ρ`, the partner
`M` or `σ` is arbitrary. In Theorem 1.7 a separable Hilbert space is `ℓ²` of a countable index type.
Logarithms are natural. Costs, capacities and exponents are defined by protocols and codes.

**What is a hypothesis.** `VuongTwoRowCompression` (a preprint of 2026) for the results on qubits.
Theorem 1.4 uses also cited inputs 2, 3 and 5, Theorem 1.6 cited input 6, and the entanglement cost
in Theorems 1.1 (3) and 1.7 (2) cited input 4. Theorem 1.8 needs no cited result, and the parts of
the other theorems that stand before `VuongTwoRowCompression →` need none.
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder

section BasicMatrixOps

variable {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]

/-- The positive operator `|ψ⟩⟨ψ|` of a vector `ψ : α → ℂ`. It is the projector onto `ψ` if `ψ` is a
unit vector. -/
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

/-- Concave-roof Schatten functional `L_r(ρ)` for finite `1 ≤ r < ∞` (Eq. (1.12), (A.1)). -/
noncomputable def concaveRoofL (r : ℝ) (ρ : Matrix (α × β) (α × β) ℂ) : ℝ :=
  sSup { v : ℝ | ∃ (k : ℕ) (t : Fin k → ℝ) (ψ : Fin k → α × β → ℂ),
    IsPureDecomp ρ k t ψ ∧ v = ∑ j, t j * schattenNorm r (ptraceR (pureProj (ψ j))) }

/-- Concave-roof Schatten functional `L_∞(ρ)` (Eq. (1.12), (A.1)). -/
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

/-- Stinespring operator of the complementary map `X ↦ Tr_β(V X V*)`: the two output factors are
exchanged. -/
def complementary (V : Matrix (β × γ) α ℂ) : Matrix (γ × β) α ℂ :=
  fun p a => V (p.2, p.1) a

/-- Trace-preserving (CPTP / quantum channel) condition `V* V = I`. -/
def IsCPTP (V : Matrix (β × γ) α ℂ) : Prop :=
  Vᴴ * V = 1

/-- Tensor product of two Stinespring operators `V ⊗ W` grouped as `(β × β') × (γ × γ') ← α × α'`.
-/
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

/-- The support of `ρ` lies in the support of `σ`: the kernel of `σ` lies in the kernel of `ρ`. -/
def SupportLe (ρ σ : Matrix β β ℂ) : Prop :=
  ∀ v : β → ℂ, σ *ᵥ v = 0 → ρ *ᵥ v = 0

/-- The finite formula for the sandwiched Rényi-`α` divergence `D̃_α(ρ ‖ σ)`, `α > 1` (Eq. (6.12)),
with the negative power of `σ` on its support. It is the divergence only if `supp ρ ⊆ supp σ`.
Otherwise the divergence is `∞`, and the infima over `σ` below leave these `σ` out. -/
noncomputable def sandwichedRenyiDiv (α : ℝ) (ρ σ : Matrix β β ℂ) : ℝ :=
  let s := (1 - α) / (2 * α)
  (α / (α - 1)) * Real.log (schattenNorm α (psdPower s σ * ρ * psdPower s σ))

/-- Channel action `N ⊗ I_{A'}` applied to a bipartite state on `A × A'` (for Theorem 1.6). -/
def channelWithRef (V : Matrix (β × γ) α ℂ) (ρ : Matrix (α × α') (α × α') ℂ) :
    Matrix (β × α') (β × α') ℂ :=
  fun p q =>
    ∑ e : γ, ∑ a1 : α, ∑ a2 : α,
      V (p.1, e) a1 * ρ (a1, p.2) (a2, q.2) * star (V (q.1, e) a2)

/-- Maximum single-copy entanglement of formation over pure inputs `max_ψ E_F((N ⊗ I_{A'})(ψ))`
(Eq. (1.16), (A.14)). Theorem 1.6 shows that the supremum is a maximum. -/
noncomputable def maxChannelEoF {dA dB dE : ℕ}
    (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ) : ℝ :=
  sSup { u : ℝ | ∃ ψ : Fin dA × Fin dA → ℂ, isUnitVec ψ ∧
    u = entanglementOfFormation (channelWithRef V (pureProj ψ)) }

end CPMapsAndChannels

section WernerHolevoObjects

/-- Three-dimensional alternating symbol `ε_{ijk}` with `ε_{012} = 1` (Appendix C.1). -/
def eps3 (i j k : Fin 3) : ℂ :=
  if (i.val = 0 ∧ j.val = 1 ∧ k.val = 2) ∨ (i.val = 1 ∧ j.val = 2 ∧ k.val = 0) ∨
      (i.val = 2 ∧ j.val = 0 ∧ k.val = 1) then 1
  else if (i.val = 0 ∧ j.val = 2 ∧ k.val = 1) ∨ (i.val = 2 ∧ j.val = 1 ∧ k.val = 0) ∨
      (i.val = 1 ∧ j.val = 0 ∧ k.val = 2) then -1
  else 0

/-- Antisymmetric Stinespring isometry `V : ℂ³ → ℂ³ ⊗ ℂ³` of the Werner--Holevo channel `W_3`
(Eq. (C.1)). -/
noncomputable def wernerHolevoV : Matrix (Fin 3 × Fin 3) (Fin 3) ℂ :=
  fun p i => ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * eps3 i p.1 p.2

/-- Explicit closed form of the 3D Werner--Holevo channel `W_3(X) = (1/2)((Tr X) I_3 - X^T)`
(Eq. (C.2)). -/
noncomputable def wernerHolevoChannel (X : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  ((2 : ℂ)⁻¹) • (X.trace • (1 : Matrix (Fin 3) (Fin 3) ℂ) - X.transpose)

/-- Normalized projection `ρ_as = (1/3) V V*` onto the 3D antisymmetric subspace (Appendix C.2). -/
noncomputable def antisymmetricState : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  ((3 : ℂ)⁻¹) • (wernerHolevoV * wernerHolevoVᴴ)

end WernerHolevoObjects

section RenyiQuantities

/-- Classical-quantum operator `∑_x p_x |x⟩⟨x| ⊗ τ_x`. -/
def cqOperator {k d : ℕ} (p : Fin k → ℝ) (τ : Fin k → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin k × Fin d) (Fin k × Fin d) ℂ :=
  fun a b => if a.1 = b.1 then (p a.1 : ℂ) * τ a.1 a.2 b.2 else 0

/-- Sandwiched Rényi-`α` information of an ensemble `{p_x, τ_x}`: the infimum over all states `σ` of
`D̃_α(∑_x p_x |x⟩⟨x| ⊗ τ_x ‖ (∑_x p_x |x⟩⟨x|) ⊗ σ)`. -/
noncomputable def ensembleRenyiInformation (α : ℝ) {k d : ℕ} (p : Fin k → ℝ)
    (τ : Fin k → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  sInf { u : ℝ | ∃ σ : Matrix (Fin d) (Fin d) ℂ, IsDensityMatrix σ ∧
    SupportLe (cqOperator p τ) (cqOperator p fun _ => σ) ∧
    u = sandwichedRenyiDiv α (cqOperator p τ) (cqOperator p fun _ => σ) }

/-- Sandwiched Rényi-`α` Holevo quantity `χ_α^*(N)` for `α > 1`: the supremum of the ensemble
information over all finite ensembles `{p_x, ρ_x}` of input states with `p_x > 0` (Eq. (6.13)). -/
noncomputable def sandwichedHolevo (α : ℝ) {dIn dOut dE : ℕ}
    (V : Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ) : ℝ :=
  sSup { u : ℝ | ∃ (k : ℕ) (p : Fin k → ℝ) (ρ : Fin k → Matrix (Fin dIn) (Fin dIn) ℂ),
    (∀ x, 0 < p x) ∧ ∑ x, p x = 1 ∧ (∀ x, IsDensityMatrix (ρ x)) ∧
    u = ensembleRenyiInformation α p fun x => cpApply V (ρ x) }

/-- Sandwiched Rényi-`α` divergence radius of a channel, `inf_σ sup_ρ D̃_α(N(ρ) ‖ σ)` over all
states `σ` and input states `ρ` (Eq. (6.15)). -/
noncomputable def sandwichedRadius (α : ℝ) {dIn dOut dE : ℕ}
    (V : Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ) : ℝ :=
  sInf { u : ℝ | ∃ σ : Matrix (Fin dOut) (Fin dOut) ℂ,
    IsDensityMatrix σ ∧ (∀ ρ, IsDensityMatrix ρ → SupportLe (cpApply V ρ) σ) ∧
    u = sSup { v : ℝ | ∃ ρ : Matrix (Fin dIn) (Fin dIn) ℂ,
      IsDensityMatrix ρ ∧ v = sandwichedRenyiDiv α (cpApply V ρ) σ } }

/-- The exponent `-log L_{1/(1-t)}(ρ)` for `0 ≤ t ≤ 1`, with `1/(1-t) = ∞` at `t = 1`. -/
noncomputable def roofExponent {dA dB : ℕ}
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) (t : ℝ) : ℝ :=
  if t = 1 then - Real.log (concaveRoofLInfty ρ) else - Real.log (concaveRoofL (1 / (1 - t)) ρ)

end RenyiQuantities

section SeparableSpaces

open scoped BigOperators Matrix ComplexOrder ENNReal
open MeasureTheory

variable {ι α β α' β' : Type*}

/-- A state on `ℓ²(ι)`: a positive semidefinite matrix with trace `1`. The matrices of the positive
trace-class operators of trace `1` are exactly these. -/
def IsState (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ HasSum (fun i => ρ i i) 1

/-- Partial trace over the right system, for matrices on countable index types. -/
noncomputable def traceRight (ρ : Matrix (α × β) (α × β) ℂ) : Matrix α α ℂ :=
  fun i j => ∑' k, ρ (i, k) (j, k)

/-- Marginal on `A : B` of a matrix on the cut `AA' : BB'`. -/
noncomputable def marginalFirst (ω : Matrix ((α × α') × (β × β')) ((α × α') × (β × β')) ℂ) :
    Matrix (α × β) (α × β) ℂ :=
  fun p q => ∑' e : α' × β', ω ((p.1, e.1), (p.2, e.2)) ((q.1, e.1), (q.2, e.2))

/-- Marginal on `A' : B'` of a matrix on the cut `AA' : BB'`. -/
noncomputable def marginalSecond (ω : Matrix ((α × α') × (β × β')) ((α × α') × (β × β')) ℂ) :
    Matrix (α' × β') (α' × β') ℂ :=
  fun p q => ∑' e : α × β, ω ((e.1, p.1), (e.2, p.2)) ((e.1, q.1), (e.2, q.2))

/-- The square-summable solutions `v` of `ρ v = x v`: the eigenspace of the operator `ρ` on `ℓ²(ι)`
for the real number `x`. -/
def eigenspaceOf (ρ : Matrix ι ι ℂ) (x : ℝ) : Submodule ℂ (ι → ℂ) where
  carrier := {v | Memℓp v 2 ∧ ∀ i, HasSum (fun j => ρ i j * v j) (x * v i)}
  zero_mem' := ⟨zero_memℓp, fun i => by simp⟩
  add_mem' := fun {v w} hv hw => ⟨hv.1.add hw.1, fun i => by
    simpa [mul_add] using (hv.2 i).add (hw.2 i)⟩
  smul_mem' := fun c v hv => ⟨hv.1.const_smul c, fun i => by
    simpa [mul_left_comm] using (hv.2 i).mul_left c⟩

/-- Von Neumann entropy `S(ρ) = -∑ x log x ∈ [0, ∞]` in nats, the sum over the eigenvalues `x` of
`ρ`, each as often as the dimension of its eigenspace. -/
noncomputable def entropy (ρ : Matrix ι ι ℂ) : ℝ≥0∞ :=
  ∑' x : ℝ, (Module.finrank ℂ (eigenspaceOf ρ x) : ℝ≥0∞) * ENNReal.ofReal (Real.negMulLog x)

/-- `μ` is a Borel probability measure on the unit vectors `ψ` of `ℓ²(ι)`, and the barycenter of the
pure states `|ψ⟩⟨ψ|` is `ρ`. The paper takes measures on the projectors `P`, which gives the same
infima and suprema, because `P ↦ P e_i / √P_ii` with the first `i` such that `P_ii ≠ 0` is a Borel
function. The Borel sets of the unit sphere are those of the product `ι → ℂ`, as `ι` is countable.
-/
structure Represents (μ : Measure (ι → ℂ)) (ρ : Matrix ι ι ℂ) : Prop where
  prob : IsProbabilityMeasure μ
  unit : ∀ᵐ ψ ∂μ, HasSum (fun i => ‖ψ i‖ ^ 2) 1
  barycenter : ∀ i j, ∫ ψ, ψ i * star (ψ j) ∂μ = ρ i j

/-- The measure convex roof `E_F^c(ρ) = inf ∫ S(Tr_B |ψ⟩⟨ψ|) dμ(ψ) ∈ [0, ∞]` over all Borel
probability measures `μ` on pure states with barycenter `ρ` (Shirokov 2010; Eq. (B.1)). -/
noncomputable def formationRoof (ρ : Matrix (α × β) (α × β) ℂ) : ℝ≥0∞ :=
  ⨅ (μ : Measure (α × β → ℂ)) (_ : Represents μ ρ),
    ∫⁻ ψ, entropy (traceRight (pureProj ψ)) ∂μ

/-- The Schatten norm of the order `r ∈ [1, ∞]` of a state `ρ`: `(∑ x ^ r) ^ (1 / r)` over the
eigenvalues `x` with their multiplicities, and the largest eigenvalue for `r = ∞`. -/
noncomputable def stateNorm (r : ℝ≥0∞) (ρ : Matrix ι ι ℂ) : ℝ≥0∞ :=
  if r = ⊤ then ⨆ (x : ℝ) (_ : Module.finrank ℂ (eigenspaceOf ρ x) ≠ 0), ENNReal.ofReal x
  else (∑' x : ℝ, (Module.finrank ℂ (eigenspaceOf ρ x) : ℝ≥0∞) * ENNReal.ofReal x ^ r.toReal) ^
    (1 / r.toReal)

/-- The norm roof `L_r(ρ) = sup ∫ ‖Tr_B |ψ⟩⟨ψ|‖_r dμ(ψ)` over all Borel probability measures `μ` on
pure states with barycenter `ρ` (Eq. (B.8)). -/
noncomputable def normRoof (r : ℝ≥0∞) (ρ : Matrix (α × β) (α × β) ℂ) : ℝ≥0∞ :=
  ⨆ (μ : Measure (α × β → ℂ)) (_ : Represents μ ρ),
    ∫⁻ ψ, stateNorm r (traceRight (pureProj ψ)) ∂μ

/-- Partial trace over the left system, for matrices on countable index types. -/
noncomputable def traceLeft (ρ : Matrix (α × β) (α × β) ℂ) : Matrix β β ℂ :=
  fun i j => ∑' k, ρ (k, i) (k, j)

/-- The state `ρ^{⊗n}` on the cut `Aⁿ : Bⁿ`. -/
def tensorPower (ρ : Matrix (α × β) (α × β) ℂ) (n : ℕ) :
    Matrix ((Fin n → α) × (Fin n → β)) ((Fin n → α) × (Fin n → β)) ℂ :=
  fun p q => ∏ m, ρ (p.1 m, p.2 m) (q.1 m, q.2 m)

open scoped Classical in
/-- The trace norm `‖M‖₁ ∈ [0, ∞]`: the supremum of the trace norms of the finite blocks of `M`. -/
noncomputable def traceNorm (M : Matrix ι ι ℂ) : ℝ≥0∞ :=
  ⨆ s : Finset ι, ENNReal.ofReal
    (schattenNorm 1 (M.submatrix (fun i : s => (i : ι)) fun i : s => (i : ι)))

/-! ### Local operations and classical communication

The definitions follow Section 2.2 of Yamasaki, Kuroiwa, Hayden and Lami, arXiv:2401.09554. A
protocol starts with the maximally entangled state `Φ_k`. All spaces are `ℓ²` spaces of countable
index types, also between two rounds. -/

section Protocols

variable {α₀ β₀ α β α' β' X Y : Type}

/-- The Kraus operators `K y` of a local measurement with countably many outcomes `y`:
`∑ K_y* K_y = 1`, entry by entry. -/
def IsInstrument (K : Y → Matrix α' α ℂ) : Prop :=
  (∀ i, HasSum (fun p : Y × α' => ‖K p.1 p.2 i‖ ^ 2) 1) ∧
    ∀ i j, i ≠ j → HasSum (fun p : Y × α' => K p.1 p.2 i * star (K p.1 p.2 j)) 0

/-- The vector `(K ⊗ 1) v`. -/
noncomputable def actFirst (K : Matrix α' α ℂ) (v : α × β → ℂ) : α' × β → ℂ :=
  fun p => ∑' a, K p.1 a * v (a, p.2)

/-- The vector `(1 ⊗ L) v`. -/
noncomputable def actSecond (L : Matrix β' β ℂ) (v : α × β → ℂ) : α × β' → ℂ :=
  fun p => ∑' b, L p.2 b * v (p.1, b)

/-- The maximally entangled unit vector `Φ_k` of Schmidt rank `k ≥ 1`. -/
noncomputable def maxEntangled (k : ℕ) : Fin k × Fin k → ℂ :=
  fun p => if p.1 = p.2 then ((Real.sqrt k : ℝ) : ℂ)⁻¹ else 0

/-- The families `v` of vectors that Alice and Bob can reach from the pure state `ψ` in finitely
many rounds. In each round one of them measures, with Kraus operators that depend on all former
outcomes `x`, and tells the other one the outcome `y`. The outcome `x` has the probability `‖v x‖²`.
If this is positive, it leaves the state `v x / ‖v x‖`. A local channel is a measurement whose
outcome nobody uses later. The outcomes may be renamed. -/
inductive Reachable (ψ : α₀ × β₀ → ℂ) : {α β X : Type} → (X → α × β → ℂ) → Prop
  | start : Reachable ψ fun _ : Unit => ψ
  | rename {α β X X' : Type} {v : X → α × β → ℂ} (h : Reachable ψ v) (e : X' ≃ X) :
      Reachable ψ fun x => v (e x)
  | alice {α β X α' Y : Type} [Countable α'] [Countable Y] {v : X → α × β → ℂ}
      (h : Reachable ψ v) (K : X → Y → Matrix α' α ℂ) (hK : ∀ x, IsInstrument (K x)) :
      Reachable ψ fun z : X × Y => actFirst (K z.1 z.2) (v z.1)
  | bob {α β X β' Y : Type} [Countable β'] [Countable Y] {v : X → α × β → ℂ}
      (h : Reachable ψ v) (L : X → Y → Matrix β' β ℂ) (hL : ∀ x, IsInstrument (L x)) :
      Reachable ψ fun z : X × Y => actSecond (L z.1 z.2) (v z.1)

/-- The mean state `∑ |v_x⟩⟨v_x|` of a family of vectors. -/
noncomputable def meanState (v : X → α × β → ℂ) : Matrix (α × β) (α × β) ℂ :=
  fun p q => ∑' x, v x p * star (v x q)

/-- The classes of protocols: one-way from Alice to Bob, one-way from Bob to Alice, and finitely
many rounds in both directions. The source also allows limits of such protocols (LOCC). The cost is
the same (Yamasaki, Kuroiwa, Hayden and Lami, Lemma 6). -/
inductive Communication
  | aliceToBob
  | bobToAlice
  | twoWay

/-- `ω` is the output of a protocol of the given class that starts with `Φ_k`. In a one-way protocol
the first party measures and tells the outcome `y`, and the other one applies a channel that depends
on `y`. -/
def Prepares (k : ℕ) (ω : Matrix (α × β) (α × β) ℂ) : Communication → Prop
  | .aliceToBob => ∃ (Y Z : Type) (_ : Countable Y) (_ : Countable Z) (K : Y → Matrix α (Fin k) ℂ)
      (L : Y → Z → Matrix β (Fin k) ℂ), IsInstrument K ∧ (∀ y, IsInstrument (L y)) ∧
      ω = meanState fun z : Y × Z => actSecond (L z.1 z.2) (actFirst (K z.1) (maxEntangled k))
  | .bobToAlice => ∃ (Y Z : Type) (_ : Countable Y) (_ : Countable Z) (L : Y → Matrix β (Fin k) ℂ)
      (K : Y → Z → Matrix α (Fin k) ℂ), IsInstrument L ∧ (∀ y, IsInstrument (K y)) ∧
      ω = meanState fun z : Y × Z => actFirst (K z.1 z.2) (actSecond (L z.1) (maxEntangled k))
  | .twoWay => ∃ (X : Type) (v : X → α × β → ℂ), Reachable (maxEntangled k) v ∧ ω = meanState v

/-- The entanglement cost of `ρ` in nats for a class of protocols: the infimum of `r log 2` over the
rates `r > 0` such that `⌊r n⌋` ebits, the state `Φ_k` with `k = 2 ^ ⌊r n⌋`, prepare `ρ^{⊗n}` with
an error in trace norm that tends to `0`. It is `∞` if there is no such rate. -/
noncomputable def dilutionCost (c : Communication) (ρ : Matrix (α × β) (α × β) ℂ) : ℝ≥0∞ :=
  ⨅ (r : ℝ) (_ : 0 < r) (_ : Filter.Tendsto (fun n : ℕ => ⨅ (ω) (_ : Prepares (2 ^ ⌊r * n⌋₊) ω c),
    traceNorm (ω - tensorPower ρ n)) Filter.atTop (nhds 0)), ENNReal.ofReal (r * Real.log 2)

/-- `ψ` is a purification of `ρ`, a vector of `ℓ²(ι × ℕ)` with the reduced matrix `ρ`. -/
def IsPurification {ι : Type} (ψ : ι × ℕ → ℂ) (ρ : Matrix ι ι ℂ) : Prop :=
  ∀ i j, HasSum (fun n => ψ (i, n) * star (ψ (j, n))) (ρ i j)

/-- The squared Uhlmann fidelity `F(ρ, ω)`: the supremum of `|⟨ψ, φ⟩|²` over the purifications `ψ`
of `ρ` and `φ` of `ω`. In finite dimension this is `‖√ρ √ω‖₁²` (Uhlmann's theorem). -/
noncomputable def squaredFidelity {ι : Type} (ρ ω : Matrix ι ι ℂ) : ℝ≥0∞ :=
  ⨆ (ψ : ι × ℕ → ℂ) (φ : ι × ℕ → ℂ) (_ : IsPurification ψ ρ) (_ : IsPurification φ ω),
    ENNReal.ofReal (‖∑' p, star (ψ p) * φ p‖ ^ 2)

/-- `F_ρ^*(n, k)`: the supremal squared fidelity to `ρ^{⊗n}` of the outputs of the protocols with
finitely many rounds in both directions that start with the state `Φ_k`. -/
noncomputable def dilutionFidelity (ρ : Matrix (α × β) (α × β) ℂ) (n k : ℕ) : ℝ≥0∞ :=
  ⨆ (ω : Matrix ((Fin n → α) × (Fin n → β)) ((Fin n → α) × (Fin n → β)) ℂ)
    (_ : Prepares k ω .twoWay), squaredFidelity (tensorPower ρ n) ω

end Protocols

/-- The order `1 / (1 - t) ∈ [1, ∞]` of the norm that belongs to the slope `t ∈ [0, 1]`. -/
noncomputable def dilutionOrder (t : ℝ) : ℝ≥0∞ := (ENNReal.ofReal (1 - t))⁻¹

end SeparableSpaces

section Codes

open scoped BigOperators Matrix ComplexOrder Topology
open Filter

variable {dA dB dE : ℕ}

/-- A code for `n` uses of the channel `N(X) = Tr_E(V X V*)`: for each message a state of all `n`
inputs, which may be entangled, and one measurement of all `n` outputs together. -/
structure Code (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ) (n : ℕ) where
  messages : ℕ
  messages_pos : 0 < messages
  encoding : Fin messages → Matrix (Fin (dA ^ n)) (Fin (dA ^ n)) ℂ
  encoding_state : ∀ m, IsDensityMatrix (encoding m)
  decoding : Fin messages → Matrix (Fin (dB ^ n)) (Fin (dB ^ n)) ℂ
  decoding_pos : ∀ m, (decoding m).PosSemidef
  decoding_sum : ∑ m, decoding m = 1

namespace Code

variable {V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ} {n : ℕ}

/-- The mean probability of a wrong message, over equiprobable messages. -/
noncomputable def errorProb (C : Code V n) : ℝ :=
  1 - (∑ m, (C.decoding m * cpApply (cpTensorPow V n) (C.encoding m)).trace.re) / C.messages

/-- The energy `Tr(H^{(n)} ρ_m)` of a codeword. -/
noncomputable def energy (H : Matrix (Fin dA) (Fin dA) ℂ) (C : Code V n) (m : Fin C.messages) : ℝ :=
  (additiveHamPow H n * C.encoding m).trace.re

/-- Every codeword has at most the energy `n E`. -/
def MeetsBudget (H : Matrix (Fin dA) (Fin dA) ℂ) (E : ℝ) (C : Code V n) : Prop :=
  ∀ m, C.energy H m ≤ n * E

/-- The mean energy of the codewords is at most `n E`. -/
def MeetsMeanBudget (H : Matrix (Fin dA) (Fin dA) ℂ) (E : ℝ) (C : Code V n) : Prop :=
  (∑ m, C.energy H m) / C.messages ≤ n * E

end Code

/-- `R` (nats per use) is an achievable rate for the codes with the property `P`: there are such
codes for all `n` whose error tends to `0` and whose rates have a lower limit of at least `R`. -/
def IsAchievableRate (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ) (P : ∀ n, Code V n → Prop) (R : ℝ) :
    Prop :=
  ∃ C : ∀ n, Code V n, (∀ n, P n (C n)) ∧ Tendsto (fun n => (C n).errorProb) atTop (𝓝 0) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, R - ε ≤ Real.log (C n).messages / n

/-- The capacity: the supremum of the achievable rates for the codes with the property `P`. -/
noncomputable def codingCapacity (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ)
    (P : ∀ n, Code V n → Prop) : ℝ := sSup { R : ℝ | IsAchievableRate V P R }

/-- `P_s^*(n, R)`: the supremum of the mean success probabilities of the codes for `n` uses of the
channel with at least `⌈e ^ (n R)⌉` messages. -/
noncomputable def bestSuccess (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ) (n : ℕ) (R : ℝ) : ℝ :=
  sSup { p : ℝ | ∃ C : Code V n, ⌈Real.exp (n * R)⌉₊ ≤ C.messages ∧ p = 1 - C.errorProb }

/-- The classical capacity by codes, without a budget. -/
noncomputable def operationalCapacity (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ) : ℝ :=
  codingCapacity V fun _ _ => True

end Codes

section Simulations

open scoped ENNReal Topology
open Filter

/-- The families of Kraus operators `A x ⊗ B x` of the LOCC protocols between Alice and Bob, who
start with the spaces `ℂ^α₀` and `ℂ^β₀` (Berta, Brandão, Christandl and Wehner 2013, Definitions 5,
10 and 11). The number of rounds is any finite one. The source says that its Theorem 12 holds for
one-way protocols too, so the cost is the same. The rounds are those of `Reachable`. -/
inductive LoccProtocol {α₀ β₀ : Type} [DecidableEq α₀] [DecidableEq β₀] :
    {α β X : Type} → (X → Matrix α α₀ ℂ) → (X → Matrix β β₀ ℂ) → Prop
  | start : LoccProtocol (fun _ : Unit => (1 : Matrix α₀ α₀ ℂ)) fun _ : Unit => (1 : Matrix β₀ β₀ ℂ)
  | rename {α β X X' : Type} {A : X → Matrix α α₀ ℂ} {B : X → Matrix β β₀ ℂ} (h : LoccProtocol A B)
      (e : X' ≃ X) : LoccProtocol (fun x => A (e x)) (fun x => B (e x))
  | alice {α β X α' Y : Type} [Fintype α] [DecidableEq α] [Fintype α'] [Fintype X] [Fintype Y]
      {A : X → Matrix α α₀ ℂ} {B : X → Matrix β β₀ ℂ} (h : LoccProtocol A B)
      (K : X → Y → Matrix α' α ℂ) (hK : ∀ x, ∑ y, (K x y)ᴴ * K x y = 1) :
      LoccProtocol (fun z : X × Y => K z.1 z.2 * A z.1) (fun z : X × Y => B z.1)
  | bob {α β X β' Y : Type} [Fintype β] [DecidableEq β] [Fintype β'] [Fintype X] [Fintype Y]
      {A : X → Matrix α α₀ ℂ} {B : X → Matrix β β₀ ℂ} (h : LoccProtocol A B)
      (L : X → Y → Matrix β' β ℂ) (hL : ∀ x, ∑ y, (L x y)ᴴ * L x y = 1) :
      LoccProtocol (fun z : X × Y => A z.1) (fun z : X × Y => L z.1 z.2 * B z.1)

variable {dA dB dE : ℕ}

/-- The channel with the Stinespring operator `W` is `ρ ↦ Λ(ρ ⊗ Φ_k)` for an LOCC protocol `Λ` and
the maximally entangled state `Φ_k` of Schmidt rank `k`. Alice has the input and her half of `Φ_k`,
and no output at the end. Bob has his half of `Φ_k` and the output. The environment of `W` is the
register of the outcomes `x`: the entry `W (b, x) a` is `⟨b| (A x ⊗ B x) |a, Φ_k⟩`. -/
def IsLoccSimulation (k : ℕ) {m : ℕ} (W : Matrix (Fin dB × Fin m) (Fin dA) ℂ) : Prop :=
  ∃ (A : Fin m → Matrix Unit (Fin dA × Fin k) ℂ) (B : Fin m → Matrix (Fin dB) (Fin k) ℂ),
    LoccProtocol A B ∧ ∀ b x a,
      W (b, x) a = ((Real.sqrt k : ℝ) : ℂ)⁻¹ * ∑ i, A x () (a, i) * B x b i

/-- The distance `‖N_V - N_W‖_◇` of two channels in the diamond norm: the supremum of
`‖((N_V - N_W) ⊗ I_r)(X)‖₁` over all `r` and all `X` with `‖X‖₁ ≤ 1`. -/
noncomputable def diamondDistance {dE' : ℕ} (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ)
    (W : Matrix (Fin dB × Fin dE') (Fin dA) ℂ) : ℝ≥0∞ :=
  ⨆ (r : ℕ) (X : Matrix (Fin dA × Fin r) (Fin dA × Fin r) ℂ) (_ : schattenNorm 1 X ≤ 1),
    ENNReal.ofReal (schattenNorm 1 (channelWithRef V X - channelWithRef W X))

/-- The rate `r` (nats per use) is enough to simulate many parallel uses of the channel: there are
LOCC simulations of `N^{⊗n}` with the states `Φ_{k n}` whose errors in the diamond norm tend to `0`,
and the upper limit of `log (k n) / n` is at most `r`. -/
def IsSimulationRate (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ) (r : ℝ) : Prop :=
  ∃ (k m : ℕ → ℕ) (W : ∀ n, Matrix (Fin (dB ^ n) × Fin (m n)) (Fin (dA ^ n)) ℂ),
    (∀ n, 0 < k n ∧ IsLoccSimulation (k n) (W n)) ∧
    Tendsto (fun n => diamondDistance (cpTensorPow V n) (W n)) atTop (𝓝 0) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Real.log (k n) ≤ n * (r + ε)

/-- The parallel simulation cost `E_C^par(N)` in nats: the infimum of the rates that are enough. -/
noncomputable def parallelSimulationCost (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ) : ℝ≥0∞ :=
  ⨅ (r : ℝ) (_ : 0 ≤ r) (_ : IsSimulationRate V r), ENNReal.ofReal r

end Simulations

section CitedInputs

open scoped ENNReal Topology
open Filter

/-- Cited input 1: Vuong's two-row Schatten norm compression inequality `‖T‖_p ≤ ‖C_p(T)‖_p`
for `p = 2r`, `1 ≤ r ≤ ∞` (Vuong 2026, Theorem 1.1, the branch `2 ≤ p ≤ ∞`), for blocks of equal
size. A theorem that uses it has it as a hypothesis. -/
def VuongTwoRowCompression : Prop :=
  ∀ (m n N : ℕ) (T : Matrix (Fin 2 × Fin m) (Fin N × Fin n) ℂ),
    (∀ r : ℝ, 1 ≤ r → schattenNorm (2 * r) T ≤
      schattenNorm (2 * r) (fun (i : Fin 2) (j : Fin N) =>
        (schattenNorm (2 * r) (fun a b => T (i, a) (j, b)) : ℂ))) ∧
    (schattenInftyNorm T ≤ schattenInftyNorm (fun (i : Fin 2) (j : Fin N) =>
      (schattenInftyNorm (fun a b => T (i, a) (j, b)) : ℂ)))

/-- Cited input 2: `χ_α^*(N) + χ_α^*(M) ≤ χ_α^*(N ⊗ M)` for any two channels and `α > 1`
(Beigi 2013, Theorem 12). Only Theorem 1.4 uses it, as a hypothesis. -/
def BeigiSuperadditivity : Prop :=
  ∀ (α : ℝ), 1 < α →
    ∀ {dIn dOut dE dIn' dOut' dE' : ℕ} (V : Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ)
      (W : Matrix (Fin dOut' × Fin dE') (Fin dIn') ℂ), IsCPTP V → IsCPTP W → 0 < dIn → 0 < dIn' →
      sandwichedHolevo α V + sandwichedHolevo α W ≤ sandwichedHolevo α (cpTensorFin V W)

/-- Cited input 3: `χ_α^*(N)` is the divergence radius of the image of `N`, for every channel
and `α > 1` (Mosonyi and Ogawa 2017, Proposition IV.2). Only Theorem 1.4 uses it, as a
hypothesis. -/
def MosonyiOgawaRadius : Prop :=
  ∀ (α : ℝ), 1 < α →
    ∀ {dIn dOut dE : ℕ} (V : Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ),
      IsCPTP V → 0 < dIn → sandwichedHolevo α V = sandwichedRadius α V

/-- Cited input 4: if one of the two marginal entropies of a state `ρ` on separable spaces is
finite, then for each class of protocols the entanglement cost is `lim_n n⁻¹ E_F^c(ρ^{⊗n})`
(Yamasaki, Kuroiwa, Hayden and Lami, arXiv:2401.09554v2, Theorem 7). Theorems 1.1 (3) and 1.7 (2)
use it, as a hypothesis. -/
def DilutionCostTheorem : Prop :=
  ∀ (α β : Type) [Countable α] [Countable β] (ρ : Matrix (α × β) (α × β) ℂ), IsState ρ →
    entropy (traceRight ρ) ≠ ⊤ ∨ entropy (traceLeft ρ) ≠ ⊤ → ∀ c : Communication,
      Tendsto (fun n : ℕ => formationRoof (tensorPower ρ n) / n) atTop (𝓝 (dilutionCost c ρ))

/-- Cited input 5: the strong-converse exponent of a channel `N` for a rate `R ≥ 0` exists and is
`sup_{α > 1} ((α - 1)/α)(R - C_α(N))` with `C_α(N) = lim_n n⁻¹ χ_α^*(N^{⊗n})` (Cheng and Tomamichel,
arXiv:2609.08998, Theorem 5, there in bits). Only Theorem 1.4 uses it, as a hypothesis. -/
def StrongConverseExponentTheorem : Prop :=
  ∀ {dA dB dE : ℕ} (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ), IsCPTP V → 0 < dA → ∀ C : ℝ → ℝ,
    (∀ α : ℝ, 1 < α → Tendsto (fun n : ℕ =>
      ((n + 1 : ℝ)⁻¹) * sandwichedHolevo α (cpTensorPow V (n + 1))) atTop (𝓝 (C α))) →
    ∀ R : ℝ, 0 ≤ R → Tendsto (fun n : ℕ => -Real.log (bestSuccess V n R) / n) atTop
      (𝓝 (sSup { u : ℝ | ∃ α : ℝ, 1 < α ∧ u = ((α - 1) / α) * (R - C α) }))

/-- Cited input 6: the parallel simulation cost of a channel `N` is
`lim_n n⁻¹ max_ψ E_F((N^{⊗n} ⊗ I)(ψ))` (Berta, Brandão, Christandl and Wehner, arXiv:1108.5357v3,
Theorem 12). Only Theorem 1.6 uses it, as a hypothesis. -/
def ParallelCostTheorem : Prop :=
  ∀ {dA dB dE : ℕ} (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ), IsCPTP V → 0 < dA →
    Tendsto (fun n : ℕ => ENNReal.ofReal (((n + 1 : ℝ)⁻¹) * maxChannelEoF (cpTensorPow V (n + 1))))
      atTop (𝓝 (parallelSimulationCost V))

end CitedInputs

section MainTheorems

/-! In all theorems the input spaces of the maps and channels have dimension at least `1`. -/

open scoped ENNReal Topology
open Filter

/-- **Theorem 1.1.** Given Vuong's inequality, for `dim A ≤ 2`:
1. strong superadditivity `E_F(AA':BB') ≥ E_F(A:B) + E_F(A':B')` for every state on `AA' : BB'`;
2. strong additivity `E_F(ρ ⊗ σ) = E_F(ρ) + E_F(σ)` for all states `ρ` and `σ`;
3. given also cited input 4, `E_C(ρ) = E_F(ρ)` and `E_C(ρ ⊗ σ) = E_F(ρ) + E_C(σ)` for all states `ρ`
   and `σ`, where `E_C` is the entanglement cost for each of the three classes `c` of protocols. -/
theorem theorem_1_1 (hVuong : VuongTwoRowCompression) :
    (∀ (dA dB dA' dB' : ℕ) (ρ : Matrix ((Fin dA × Fin dA') × (Fin dB × Fin dB'))
        ((Fin dA × Fin dA') × (Fin dB × Fin dB')) ℂ),
      dA ≤ 2 → IsDensityMatrix ρ →
      entanglementOfFormation (marginalAB ρ) + entanglementOfFormation (marginalA'B' ρ) ≤
        entanglementOfFormation ρ) ∧
    (∀ (dA dB dA' dB' : ℕ) (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
      (σ : Matrix (Fin dA' × Fin dB') (Fin dA' × Fin dB') ℂ),
      dA ≤ 2 → IsDensityMatrix ρ → IsDensityMatrix σ →
      entanglementOfFormation (bipartiteTensor ρ σ) =
        entanglementOfFormation ρ + entanglementOfFormation σ ∧
      (DilutionCostTheorem → ∀ c : Communication,
        dilutionCost c ρ = ENNReal.ofReal (entanglementOfFormation ρ) ∧
        dilutionCost c (bipartiteTensor ρ σ) =
          ENNReal.ofReal (entanglementOfFormation ρ) + dilutionCost c σ)) := by
  sorry

/-- **Theorem 1.2.** For every completely positive map `N`, `ν_r(N)` is also the supremum of
`‖N(ρ)‖_r` over all states `ρ`, `1 ≤ r ≤ ∞`. Given Vuong's inequality, let `V` represent a
completely positive map `N` with output dimension at most `2` or environment dimension at most `2`
(a map of Kraus rank at most `2` has such a `V`), and let `W` represent any completely positive map
`M`. Then `ν_r(N ⊗ M) = ν_r(N) ν_r(M)` for all `1 ≤ r ≤ ∞`, and if `N` and `M` are channels, the
minimum output Rényi entropies of all orders `1 ≤ r ≤ ∞` are additive. Input dimensions are at least
`1`. -/
theorem theorem_1_2 :
    (∀ (dIn dOut dE : ℕ) (V : Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ), 0 < dIn →
      (∀ r : ℝ, 1 ≤ r →
        IsLUB { u : ℝ | ∃ ρ, IsDensityMatrix ρ ∧ u = schattenNorm r (cpApply V ρ) } (nuR r V)) ∧
      IsLUB { u : ℝ | ∃ ρ, IsDensityMatrix ρ ∧ u = schattenInftyNorm (cpApply V ρ) } (nuInfty V)) ∧
    (VuongTwoRowCompression →
      ∀ (dIn dOut dE dIn' dOut' dE' : ℕ) (V : Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ)
        (W : Matrix (Fin dOut' × Fin dE') (Fin dIn') ℂ),
        (dOut ≤ 2 ∨ dE ≤ 2) → 0 < dIn → 0 < dIn' →
        (∀ r : ℝ, 1 ≤ r → nuR r (cpTensor V W) = nuR r V * nuR r W) ∧
        nuInfty (cpTensor V W) = nuInfty V * nuInfty W ∧
        (IsCPTP V → IsCPTP W →
          (∀ r : ℝ, 1 < r →
            minOutputRenyi r (cpTensor V W) = minOutputRenyi r V + minOutputRenyi r W) ∧
          minOutputEntropy (cpTensor V W) = minOutputEntropy V + minOutputEntropy W ∧
          minOutputRenyiInfty (cpTensor V W) = minOutputRenyiInfty V + minOutputRenyiInfty W)) := by
  sorry

/-- **Lemma 6.1 and Theorem 1.3 (1).** For a channel `N` with Stinespring isometry `V` the convex
closure `Ŝ_N(ρ)` of the output entropy is `E_F(V ρ V*)`, and the complementary channel has the same
one. Given Vuong's inequality, for channels `N`, `M` and output or environment dimension of `N` at
most `2`: `Ŝ_{N⊗M}(ρ) ≥ Ŝ_N(ρ_A) + Ŝ_M(ρ_{A'})` and `χ(N ⊗ M, ρ) ≤ χ(N, ρ_A) + χ(M, ρ_{A'})` for
every input state, with equality in the second one for product states. -/
theorem theorem_1_3_superadditivity :
    (∀ (dA dB dE : ℕ) (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ) (ρ : Matrix (Fin dA) (Fin dA) ℂ),
      IsCPTP V → IsDensityMatrix ρ →
      outputEntropyRoof V ρ = entanglementOfFormation (V * ρ * Vᴴ) ∧
      outputEntropyRoof (complementary V) ρ = entanglementOfFormation (V * ρ * Vᴴ)) ∧
    (VuongTwoRowCompression →
      ∀ (dA dB dE dA' dB' dE' : ℕ) (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ)
        (W : Matrix (Fin dB' × Fin dE') (Fin dA') ℂ),
        IsCPTP V → IsCPTP W → (dB ≤ 2 ∨ dE ≤ 2) →
        (∀ ρ : Matrix (Fin dA × Fin dA') (Fin dA × Fin dA') ℂ, IsDensityMatrix ρ →
          outputEntropyRoof V (ptraceR ρ) + outputEntropyRoof W (ptraceL ρ) ≤
            outputEntropyRoof (cpTensor V W) ρ ∧
          holevoAt (cpTensor V W) ρ ≤ holevoAt V (ptraceR ρ) + holevoAt W (ptraceL ρ)) ∧
        (∀ (ρ : Matrix (Fin dA) (Fin dA) ℂ) (σ : Matrix (Fin dA') (Fin dA') ℂ),
          IsDensityMatrix ρ → IsDensityMatrix σ →
          holevoAt (cpTensor V W) (Matrix.kronecker ρ σ) = holevoAt V ρ + holevoAt W σ)) := by
  sorry

/-- **Theorem 1.3 (2) and the coding theorem.** For every channel `M` the capacity `C(M)` by codes
is the least upper bound of the achievable rates, and it is `lim_n n⁻¹ χ(M^{⊗n})`. Given Vuong's
inequality and output or environment dimension of `N` at most `2`: `χ(N ⊗ M) = χ(N) + χ(M)`,
`C(N) = χ(N)` and `C(N ⊗ M) = χ(N) + C(M)`. -/
theorem theorem_1_3_capacity :
    (∀ (dA dB dE : ℕ) (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ), IsCPTP V → 0 < dA →
      IsLUB { R : ℝ | IsAchievableRate V (fun _ _ => True) R } (operationalCapacity V) ∧
      Tendsto (fun n : ℕ => ((n + 1 : ℝ)⁻¹) * holevoCap (cpTensorPow V (n + 1))) atTop
        (𝓝 (operationalCapacity V))) ∧
    (VuongTwoRowCompression →
      ∀ (dA dB dE dA' dB' dE' : ℕ) (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ)
        (W : Matrix (Fin dB' × Fin dE') (Fin dA') ℂ),
        IsCPTP V → IsCPTP W → (dB ≤ 2 ∨ dE ≤ 2) → 0 < dA → 0 < dA' →
        holevoCap (cpTensor V W) = holevoCap V + holevoCap W ∧
        operationalCapacity V = holevoCap V ∧
        operationalCapacity (cpTensorFin V W) = holevoCap V + operationalCapacity W) := by
  sorry

/-- **Theorem 1.3 (3).** Given Vuong's inequality and output or environment dimension of `N` at most
`2`, for Hermitian `H, H'` and budgets `E ≥ λ_min(H)`, `E' ≥ λ_min(H')`: the energy-constrained
Holevo quantity of `N ⊗ M` is the best split of the budget, and `χ(N; H, E)` is the capacity
`C(N; H, E)`, the least upper bound of the rates of codes in which every codeword has at most the
energy `n E`, and the same for codes in which the mean over the messages has at most this energy. -/
theorem theorem_1_3_energy_constrained (hVuong : VuongTwoRowCompression) :
    ∀ (dA dB dE dA' dB' dE' : ℕ) (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ)
      (W : Matrix (Fin dB' × Fin dE') (Fin dA') ℂ)
      (H : Matrix (Fin dA) (Fin dA) ℂ) (H' : Matrix (Fin dA') (Fin dA') ℂ) (E E' : ℝ),
      IsCPTP V → IsCPTP W → (dB ≤ 2 ∨ dE ≤ 2) → 0 < dA → 0 < dA' →
      H.IsHermitian → H'.IsHermitian → minEig H ≤ E → minEig H' ≤ E' →
      holevoCapConstrained (cpTensor V W) (additiveHam H H') (E + E') =
        sSup { u : ℝ | ∃ E1 E2 : ℝ,
          minEig H ≤ E1 ∧ minEig H' ≤ E2 ∧ E1 + E2 ≤ E + E' ∧
          u = holevoCapConstrained V H E1 + holevoCapConstrained W H' E2 } ∧
      IsLUB { R : ℝ | IsAchievableRate V (fun _ C => C.MeetsBudget H E) R }
        (holevoCapConstrained V H E) ∧
      IsLUB { R : ℝ | IsAchievableRate V (fun _ C => C.MeetsMeanBudget H E) R }
        (holevoCapConstrained V H E) := by
  sorry

/-- **Theorem 1.4.** Given Vuong's inequality and cited inputs 2 and 3, for channels `N`, `M` and
output or environment dimension of `N` at most `2`: `χ_α^*(N ⊗ M) = χ_α^*(N) + χ_α^*(M)` for
`α > 1`. Given all of this and cited input 5, for every rate `R ≥ 0` the best success probability of
codes for `N` with at least `⌈e ^ (n R)⌉` messages decays with the exponent
`sup_{α > 1} ((α - 1)/α)(R - χ_α^*(N))`. -/
theorem theorem_1_4 (hVuong : VuongTwoRowCompression) (hBeigi : BeigiSuperadditivity)
    (hRadius : MosonyiOgawaRadius) :
    ∀ (dA dB dE dA' dB' dE' : ℕ) (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ)
      (W : Matrix (Fin dB' × Fin dE') (Fin dA') ℂ),
      IsCPTP V → IsCPTP W → (dB ≤ 2 ∨ dE ≤ 2) → 0 < dA → 0 < dA' →
      (∀ α : ℝ, 1 < α →
        sandwichedHolevo α (cpTensorFin V W) = sandwichedHolevo α V + sandwichedHolevo α W) ∧
      (StrongConverseExponentTheorem → ∀ R : ℝ, 0 ≤ R →
        Tendsto (fun n : ℕ => -Real.log (bestSuccess V n R) / n) atTop
          (𝓝 (sSup { u : ℝ | ∃ α : ℝ, 1 < α ∧
            u = ((α - 1) / α) * (R - sandwichedHolevo α V) }))) := by
  sorry

/-- **Theorem 1.5 (1) and (2).** For every state `ω` the suprema `L_r(ω)`, `1 ≤ r ≤ ∞`, and
`F_sep(ω)` are maxima, and `L_∞(ω) = F_sep(ω)`. Given Vuong's inequality, for all states `ρ` with
`dim A ≤ 2` and all states `σ`: `L_r(ρ ⊗ σ) = L_r(ρ) L_r(σ)` for `1 ≤ r ≤ ∞`, the maximal separable
fidelity is multiplicative, the logarithmic geometric measure is additive, and
`E_G(ρ ⊗ σ) = E_G(ρ) + E_G(σ) - E_G(ρ) E_G(σ)`. -/
theorem theorem_1_5_multiplicativity :
    (∀ (dA dB : ℕ) (ω : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ), IsDensityMatrix ω →
      (∀ r : ℝ, 1 ≤ r → IsGreatest { v : ℝ | ∃ k t ψ, IsPureDecomp ω k t ψ ∧
        v = ∑ j, t j * schattenNorm r (ptraceR (pureProj (ψ j))) } (concaveRoofL r ω)) ∧
      IsGreatest { v : ℝ | ∃ k t ψ, IsPureDecomp ω k t ψ ∧
        v = ∑ j, t j * schattenInftyNorm (ptraceR (pureProj (ψ j))) } (concaveRoofLInfty ω) ∧
      IsGreatest { u : ℝ | ∃ τ, IsSeparable τ ∧ u = uhlmannSqFidelity ω τ } (sepFidelity ω) ∧
      concaveRoofLInfty ω = sepFidelity ω) ∧
    (VuongTwoRowCompression →
      ∀ (dA dB dA' dB' : ℕ) (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
        (σ : Matrix (Fin dA' × Fin dB') (Fin dA' × Fin dB') ℂ),
        dA ≤ 2 → IsDensityMatrix ρ → IsDensityMatrix σ →
        (∀ r : ℝ, 1 ≤ r →
          concaveRoofL r (bipartiteTensor ρ σ) = concaveRoofL r ρ * concaveRoofL r σ) ∧
        concaveRoofLInfty (bipartiteTensor ρ σ) = concaveRoofLInfty ρ * concaveRoofLInfty σ ∧
        sepFidelity (bipartiteTensor ρ σ) = sepFidelity ρ * sepFidelity σ ∧
        logGeomEntanglement (bipartiteTensor ρ σ) = logGeomEntanglement ρ + logGeomEntanglement σ ∧
        geomEntanglement (bipartiteTensor ρ σ) =
          geomEntanglement ρ + geomEntanglement σ - geomEntanglement ρ * geomEntanglement σ) := by
  sorry

/-- **Theorem 1.5 (3).** For a state `ρ` with `dim A ≤ 2` the function `-log L_{1/(1-t)}(ρ)` is `0`
at `t = 0`, and its right derivative there is `E_F(ρ)`. Given Vuong's inequality, for every rate
`R ≥ 0` the best squared fidelity to `ρ^{⊗n}` of LOCC protocols that start with a maximally
entangled state of Schmidt rank `⌊e ^ (n R)⌋` decays with the exponent
`e = sup_{0 ≤ t ≤ 1} (-log L_{1/(1-t)}(ρ) - t R)`, which is positive if and only if `R < E_F(ρ)`. -/
theorem theorem_1_5_dilution :
    ∀ (dA dB : ℕ) (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ),
      dA ≤ 2 → IsDensityMatrix ρ →
      roofExponent ρ 0 = 0 ∧
      Tendsto (fun t : ℝ => roofExponent ρ t / t) (𝓝[>] 0) (𝓝 (entanglementOfFormation ρ)) ∧
      (VuongTwoRowCompression → ∀ R : ℝ, 0 ≤ R → ∃ e : ℝ,
        Tendsto (fun n : ℕ => -Real.log (dilutionFidelity ρ n ⌊Real.exp (n * R)⌋₊).toReal / n) atTop
          (𝓝 e) ∧
        e = sSup { u : ℝ | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ u = roofExponent ρ t - t * R } ∧
        (0 < e ↔ R < entanglementOfFormation ρ)) := by
  sorry

/-- **Theorem 1.6.** For every channel `N` the supremum of `E_F((N ⊗ I)(ψ))` over the unit vectors
`ψ` is a maximum. Given Vuong's inequality and cited input 6, for a channel `N` with input or output
dimension at most `2`: the parallel simulation cost by LOCC protocols is `max_ψ E_F((N ⊗ I)(ψ))`,
and it is additive on `N ⊗ M` for every channel `M`. -/
theorem theorem_1_6 :
    (∀ (dA dB dE : ℕ) (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ), IsCPTP V → 0 < dA →
      IsGreatest { u : ℝ | ∃ ψ : Fin dA × Fin dA → ℂ, isUnitVec ψ ∧
        u = entanglementOfFormation (channelWithRef V (pureProj ψ)) } (maxChannelEoF V)) ∧
    (VuongTwoRowCompression → ParallelCostTheorem →
      ∀ (dA dB dE dA' dB' dE' : ℕ) (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ)
        (W : Matrix (Fin dB' × Fin dE') (Fin dA') ℂ),
        IsCPTP V → IsCPTP W → (dA ≤ 2 ∨ dB ≤ 2) → 0 < dA → 0 < dA' →
        parallelSimulationCost V = ENNReal.ofReal (maxChannelEoF V) ∧
        parallelSimulationCost (cpTensorFin V W) =
          parallelSimulationCost V + parallelSimulationCost W) := by
  sorry

/-- **Theorem 1.7 (1).** Given Vuong's inequality, for a system `A` of dimension at most `2` and
arbitrary separable spaces `A'`, `B`, `B'`: the measure convex roof `E_F^c` with values in `[0, ∞]`
is strongly superadditive, and additive on products. -/
theorem theorem_1_7_superadditivity (hVuong : VuongTwoRowCompression) {α α' β β' : Type}
    [Fintype α] [Countable α'] [Countable β] [Countable β'] (hα : Fintype.card α ≤ 2) :
    (∀ ω : Matrix ((α × α') × (β × β')) ((α × α') × (β × β')) ℂ, IsState ω →
      formationRoof (marginalFirst ω) + formationRoof (marginalSecond ω) ≤ formationRoof ω) ∧
    (∀ (ρ : Matrix (α × β) (α × β) ℂ) (σ : Matrix (α' × β') (α' × β') ℂ), IsState ρ → IsState σ →
      formationRoof (bipartiteTensor ρ σ) = formationRoof ρ + formationRoof σ) := by
  sorry

/-- **Theorem 1.7 (2).** Given Vuong's inequality and cited input 4, for `dim A ≤ 2` and separable
spaces: the entanglement costs by LOCC and by one-way LOCC in both directions are all `E_F^c(ρ)`. If
one of the two marginal entropies of `σ` is finite, then `E_C(ρ ⊗ σ) = E_F^c(ρ) + E_C(σ)`. -/
theorem theorem_1_7_cost (hVuong : VuongTwoRowCompression) (hCost : DilutionCostTheorem)
    {α α' β β' : Type} [Fintype α] [Countable α'] [Countable β] [Countable β']
    (hα : Fintype.card α ≤ 2) {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsState ρ) (c : Communication) :
    dilutionCost c ρ = formationRoof ρ ∧
    ∀ σ : Matrix (α' × β') (α' × β') ℂ, IsState σ →
      entropy (traceRight σ) ≠ ⊤ ∨ entropy (traceLeft σ) ≠ ⊤ →
      dilutionCost c (bipartiteTensor ρ σ) = formationRoof ρ + dilutionCost c σ := by
  sorry

/-- **Theorem 1.7 (3).** For `dim A ≤ 2`, separable spaces and `1 ≤ r ≤ ∞`: the norm roof `L_r` is
continuous on the states, already for convergence of all matrix entries, so also in trace norm.
Given Vuong's inequality, `L_r(ρ ⊗ σ) = L_r(ρ) L_r(σ)` for all states `ρ` and `σ`, and for every
rate `R ≥ 0` the exponent of dilution as in Theorem 1.5 (3) is
`e = sup_{0 ≤ t ≤ 1} (-log L_{1/(1-t)}(ρ) - t R)`. It is positive if and only if `R < E_F^c(ρ)`. -/
theorem theorem_1_7_norm_roof {α α' β β' : Type}
    [Fintype α] [Countable α'] [Countable β] [Countable β'] (hα : Fintype.card α ≤ 2)
    {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsState ρ) :
    (∀ r : ℝ≥0∞, 1 ≤ r → ∀ ρn : ℕ → Matrix (α × β) (α × β) ℂ, (∀ n, IsState (ρn n)) →
      (∀ p q, Tendsto (fun n => ρn n p q) atTop (𝓝 (ρ p q))) →
      Tendsto (fun n => normRoof r (ρn n)) atTop (𝓝 (normRoof r ρ))) ∧
    (VuongTwoRowCompression →
      (∀ r : ℝ≥0∞, 1 ≤ r → ∀ σ : Matrix (α' × β') (α' × β') ℂ, IsState σ →
        normRoof r (bipartiteTensor ρ σ) = normRoof r ρ * normRoof r σ) ∧
      ∀ R : ℝ, 0 ≤ R → ∃ e : ℝ,
        Tendsto (fun n : ℕ => -Real.log (dilutionFidelity ρ n ⌊Real.exp (n * R)⌋₊).toReal / n) atTop
          (𝓝 e) ∧
        e = sSup { u : ℝ | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
          u = -Real.log (normRoof (dilutionOrder t) ρ).toReal - t * R } ∧
        (0 < e ↔ ENNReal.ofReal R < formationRoof ρ)) := by
  sorry

/-- **Theorem 1.8.** The Werner-Holevo channel `W_3` has Stinespring isometry `wernerHolevoV` and
Kraus rank `3`, that is, no Stinespring operator with an environment of dimension less than `3`. The
normalized projection `ρ_as` onto the antisymmetric subspace is a state.
`ν_r(W_3) = L_r(ρ_as) = 2^{1/r - 1}` for all `1 ≤ r ≤ ∞`, and `ν_r(W_3 ⊗ W_3) > ν_r(W_3)²` and
`L_r(ρ_as ⊗ ρ_as) > L_r(ρ_as)²` for all `5 ≤ r ≤ ∞`. -/
theorem theorem_1_8 :
    IsCPTP wernerHolevoV ∧
    (∀ X : Matrix (Fin 3) (Fin 3) ℂ, cpApply wernerHolevoV X = wernerHolevoChannel X) ∧
    (∀ (dE : ℕ) (V : Matrix (Fin 3 × Fin dE) (Fin 3) ℂ),
      (∀ X, cpApply V X = wernerHolevoChannel X) → 3 ≤ dE) ∧
    IsDensityMatrix antisymmetricState ∧
    (∀ r : ℝ, 1 ≤ r →
      nuR r wernerHolevoV = (2 : ℝ) ^ (1 / r - 1) ∧
      concaveRoofL r antisymmetricState = (2 : ℝ) ^ (1 / r - 1)) ∧
    nuInfty wernerHolevoV = 1 / 2 ∧
    concaveRoofLInfty antisymmetricState = 1 / 2 ∧
    (∀ r : ℝ, 5 ≤ r →
      (nuR r wernerHolevoV) ^ 2 < nuR r (cpTensor wernerHolevoV wernerHolevoV) ∧
      (concaveRoofL r antisymmetricState) ^ 2 <
        concaveRoofL r (bipartiteTensor antisymmetricState antisymmetricState)) ∧
    (nuInfty wernerHolevoV) ^ 2 < nuInfty (cpTensor wernerHolevoV wernerHolevoV) ∧
    (concaveRoofLInfty antisymmetricState) ^ 2 <
      concaveRoofLInfty (bipartiteTensor antisymmetricState antisymmetricState) := by
  sorry

end MainTheorems

end QubitAdditivity
