/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib

/-!
# One Local Qubit Forces Universal Additivity and Single-Letter Classical Capacities

The definitions and the twelve compared theorems of the formalization of the paper
https://doi.org/10.5281/zenodo.25243259, with the numbers of version 3. The proofs are open here and
complete in the library `QubitAdditivity`, which has the same definitions.

**The question.** For quantum states and channels, entanglement costs and classical capacities are
limits over many copies, because the one-copy quantities are not additive in general. When do these
limits reduce to one copy?

**The answer of the paper.** They do as soon as one local system is a qubit, whatever the partner
is. For states this is a condition on one party, for channels one on the output or on the
environment, and for the simulation cost one on the input or the output. In dimension three it fails
for the norms of order at least 5 (Theorem 1.8).

**Representation.** States are positive semidefinite matrices of trace 1. A completely positive map
is given by a Stinespring operator `V`, as `X ↦ Tr_E(V X V*)`, and it is a channel if `V* V = 1`.
All logarithms are natural.

**What is a hypothesis.** `VuongTwoRowCompression` (a preprint of 2026) for all results on qubits,
and for Theorem 1.4 also `BeigiSuperadditivity` and `MosonyiOgawaRadius`. Proposition 3.4,
Theorem 1.8 and the existence of the limits for `E_F`, `χ` and the simulation cost need none.

**What is a definition.** The quantities with an operational meaning are defined here by their
regularized formulas. That these formulas give the optimal rates and exponents of protocols and
codes is the content of cited theorems, and for the energy-constrained capacity it is shown in
Appendix D.1 of the paper. None of this is formalized. Theorem 1.7 (infinite dimension) is not
formalized either.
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
(Eq. (1.16), (A.14)). -/
noncomputable def maxChannelEoF {dA dB dE : ℕ}
    (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ) : ℝ :=
  sSup { u : ℝ | ∃ ψ : Fin dA × Fin dA → ℂ, isUnitVec ψ ∧
    u = entanglementOfFormation (channelWithRef V (pureProj ψ)) }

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

/-- Three-dimensional alternating symbol `ε_{ijk}` with `ε_{012} = 1` (Appendix C.1). -/
def eps3 (i j k : Fin 3) : ℂ :=
  if (i.val = 0 ∧ j.val = 1 ∧ k.val = 2) ∨
     (i.val = 1 ∧ j.val = 2 ∧ k.val = 0) ∨
     (i.val = 2 ∧ j.val = 0 ∧ k.val = 1) then 1
  else if (i.val = 0 ∧ j.val = 2 ∧ k.val = 1) ∨
          (i.val = 2 ∧ j.val = 1 ∧ k.val = 0) ∨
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

section RegularizedQuantities

open Filter Topology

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

/-- Classical-quantum operator `∑_x p_x |x⟩⟨x| ⊗ τ_x`. -/
def cqOperator {k d : ℕ} (p : Fin k → ℝ) (τ : Fin k → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin k × Fin d) (Fin k × Fin d) ℂ :=
  fun a b => if a.1 = b.1 then (p a.1 : ℂ) * τ a.1 a.2 b.2 else 0

/-- Sandwiched Rényi-`α` information of an ensemble `{p_x, τ_x}`,
`inf_σ D̃_α(∑_x p_x |x⟩⟨x| ⊗ τ_x ‖ (∑_x p_x |x⟩⟨x|) ⊗ σ)` over full-rank states `σ`. -/
noncomputable def ensembleRenyiInformation (α : ℝ) {k d : ℕ} (p : Fin k → ℝ)
    (τ : Fin k → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  sInf { u : ℝ | ∃ σ : Matrix (Fin d) (Fin d) ℂ, IsDensityMatrix σ ∧ σ.PosDef ∧
    u = sandwichedRenyiDivFullRank α (cqOperator p τ) (cqOperator p fun _ => σ) }

/-- Sandwiched Rényi-`α` Holevo quantity `χ_α^*(N)` for `α > 1`: the supremum of the ensemble
information over all finite ensembles `{p_x, ρ_x}` of input states with `p_x > 0` (Eq. (6.13)). -/
noncomputable def sandwichedHolevo (α : ℝ) {dIn dOut dE : ℕ}
    (V : Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ) : ℝ :=
  sSup { u : ℝ | ∃ (k : ℕ) (p : Fin k → ℝ) (ρ : Fin k → Matrix (Fin dIn) (Fin dIn) ℂ),
    (∀ x, 0 < p x) ∧ ∑ x, p x = 1 ∧ (∀ x, IsDensityMatrix (ρ x)) ∧
    u = ensembleRenyiInformation α p fun x => cpApply V (ρ x) }

/-- Sandwiched Rényi-`α` divergence radius of a channel, `inf_σ sup_ρ D̃_α(N(ρ) ‖ σ)` over
full-rank states `σ` and input states `ρ` (Eqs. (6.15), (6.16)). -/
noncomputable def sandwichedRadius (α : ℝ) {dIn dOut dE : ℕ}
    (V : Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ) : ℝ :=
  sInf { u : ℝ | ∃ σ : Matrix (Fin dOut) (Fin dOut) ℂ,
    IsDensityMatrix σ ∧ σ.PosDef ∧
    u = sSup { v : ℝ | ∃ ρ : Matrix (Fin dIn) (Fin dIn) ℂ,
      IsDensityMatrix ρ ∧ v = sandwichedRenyiDivFullRank α (cpApply V ρ) σ } }

/-- Regularized Rényi-`α` capacity `C_α(N) = lim_n n⁻¹ χ_α^*(N^{⊗n})`. -/
noncomputable def sandwichedCapacity (α : ℝ) {dIn dOut dE : ℕ}
    (V : Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ) : ℝ :=
  limUnder atTop fun n : ℕ => ((n + 1 : ℝ)⁻¹) * sandwichedHolevo α (cpTensorPow V (n + 1))

/-- Regularized formula `sup_{α > 1} ((α - 1)/α) (R - C_α(N))` for the strong-converse exponent at
rate `R` (Cheng and Tomamichel 2026, Theorem 5). The exponent itself is defined by codes, which are
not formalized. -/
noncomputable def strongConverseExponentFormula (R : ℝ) {dIn dOut dE : ℕ}
    (V : Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ) : ℝ :=
  sSup { u : ℝ | ∃ α : ℝ, 1 < α ∧ u = ((α - 1) / α) * (R - sandwichedCapacity α V) }

/-- The exponent `-log L_{1/(1-t)}(ρ)` for `0 ≤ t ≤ 1`, with `1/(1-t) = ∞` at `t = 1`. -/
noncomputable def roofExponent {dA dB : ℕ}
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) (t : ℝ) : ℝ :=
  if t = 1 then - Real.log (concaveRoofLInfty ρ) else - Real.log (concaveRoofL (1 / (1 - t)) ρ)

/-- Regularized exponent `a(t) = lim_n -n⁻¹ log L_{1/(1-t)}(ρ^{⊗n})`. -/
noncomputable def regularizedRoofExponent {dA dB : ℕ}
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) (t : ℝ) : ℝ :=
  limUnder atTop fun n : ℕ => ((n + 1 : ℝ)⁻¹) * roofExponent (bipartiteTensorPow ρ (n + 1)) t

/-- Regularized formula `sup_{0 ≤ t ≤ 1} (a(t) - t R)` for the strong-converse exponent of
entanglement dilution at rate `R` (Gao and Adesso 2026, Eq. (3)). The exponent itself is defined by
protocols, which are not formalized. -/
noncomputable def dilutionExponentFormula {dA dB : ℕ}
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) (R : ℝ) : ℝ :=
  sSup { u : ℝ | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ u = regularizedRoofExponent ρ t - t * R }

/-- Regularized formula `lim_n n⁻¹ max_ψ E_F((N^{⊗n} ⊗ I)(ψ))` for the parallel simulation cost of
a channel (Berta, Brandão, Christandl and Wehner 2013, Theorem 12). The cost itself is defined by
protocols, which are not formalized. -/
noncomputable def parallelCostFormula {dIn dOut dE : ℕ}
    (V : Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ) : ℝ :=
  limUnder atTop fun n : ℕ => ((n + 1 : ℝ)⁻¹) * maxChannelEoF (cpTensorPow V (n + 1))

end RegularizedQuantities

section PublishedInputs

/-- Published input 1: Vuong's two-row Schatten norm compression inequality `‖T‖_p ≤ ‖C_p(T)‖_p`
for `p = 2r`, `1 ≤ r ≤ ∞` (Vuong 2026, Theorem 1.1, the branch `2 ≤ p ≤ ∞`), for blocks of equal
size. A theorem that uses it has it as a hypothesis. -/
def VuongTwoRowCompression : Prop :=
  ∀ (m n N : ℕ) (T : Matrix (Fin 2 × Fin m) (Fin N × Fin n) ℂ),
    (∀ r : ℝ, 1 ≤ r →
      schattenNorm (2 * r) T ≤
        schattenNorm (2 * r) (fun (i : Fin 2) (j : Fin N) =>
          (schattenNorm (2 * r) (fun a b => T (i, a) (j, b)) : ℂ))) ∧
    (schattenInftyNorm T ≤
      schattenInftyNorm (fun (i : Fin 2) (j : Fin N) =>
        (schattenInftyNorm (fun a b => T (i, a) (j, b)) : ℂ)))

/-- Published input 2: `χ_α^*(N) + χ_α^*(M) ≤ χ_α^*(N ⊗ M)` for any two channels and `α > 1`
(Beigi 2013, Theorem 12). Only Theorem 1.4 uses it, as a hypothesis. -/
def BeigiSuperadditivity : Prop :=
  ∀ (α : ℝ), 1 < α →
    ∀ {dIn dOut dE dIn' dOut' dE' : ℕ}
      (V : Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ)
      (W : Matrix (Fin dOut' × Fin dE') (Fin dIn') ℂ),
      IsCPTP V → IsCPTP W → 0 < dIn → 0 < dIn' →
      sandwichedHolevo α V + sandwichedHolevo α W ≤ sandwichedHolevo α (cpTensorFin V W)

/-- Published input 3: `χ_α^*(N)` is the divergence radius of the image of `N`, for every channel
and `α > 1` (Mosonyi and Ogawa 2017, Proposition IV.2). Only Theorem 1.4 uses it, as a
hypothesis. -/
def MosonyiOgawaRadius : Prop :=
  ∀ (α : ℝ), 1 < α →
    ∀ {dIn dOut dE : ℕ} (V : Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ),
      IsCPTP V → 0 < dIn → sandwichedHolevo α V = sandwichedRadius α V

end PublishedInputs

/-- **Lemmas 3.1 to 3.3 and Proposition 3.4.** For coefficient matrices `U_0, U_1` of a vector
`|0⟩ ⊗ |u_0⟩ + |1⟩ ⊗ |u_1⟩` let `P_i = U_i U_i*`, let `G` be the matrix (3.4), and let `ρ_{AB}` be
the reduced operator (3.2).
1. `‖U_0* U_1‖_1 = ‖√P_0 √P_1‖_1`, `G ≥ 0` and `Tr G = Tr P_0 + Tr P_1`.
2. There is an orthonormal basis `b_j` such that the matrix `X_{ij} = √⟨b_j, P_i b_j⟩` satisfies
   `X X* = G`.
3. There are a unitary on `C` and phases `φ_k` such that the vectors `z_k` satisfy
   `∑_k |z_k⟩⟨z_k| = ρ_{AB}` and `∑_k D_k Tr_B(|z_k⟩⟨z_k|) D_k* = G`.
4. `E_F(ρ_{AB}) ≤ S(G)` if `Tr G = 1`, and `‖G‖_r ≤ ∑_k ‖Tr_B |z_k⟩⟨z_k|‖_r` for `1 ≤ r ≤ ∞`, where
   the two reduced operators of `z_k` have the same norm. -/
theorem proposition_3_4 :
    ∀ (dB dC : ℕ) (U0 U1 : Matrix (Fin dB) (Fin dC) ℂ),
      let P0 := U0 * U0ᴴ
      let P1 := U1 * U1ᴴ
      let G := gramMatrixG U0 U1
      let ρAB := reducedRhoAB U0 U1
      -- Lemma 3.1
      schattenNorm 1 (U0ᴴ * U1) =
        schattenNorm 1 (psdPower (1 / 2) P0 * psdPower (1 / 2) P1) ∧
      G.PosSemidef ∧
      G.trace = P0.trace + P1.trace ∧
      -- Lemma 3.2
      (∃ UB : Matrix (Fin dB) (Fin dB) ℂ,
        UBᴴ * UB = 1 ∧
        let X : Matrix (Fin 2) (Fin dB) ℂ := fun i j =>
          let b : Fin dB → ℂ := fun m => UB m j
          let Pi := if i.val = 0 then P0 else P1
          (Real.sqrt (star b ⬝ᵥ (Pi *ᵥ b)).re : ℂ)
        X * Xᴴ = G) ∧
      -- Lemma 3.3 and Proposition 3.4
      (∃ (UC : Matrix (Fin dC) (Fin dC) ℂ) (φ : Fin dC → ℝ),
        UCᴴ * UC = 1 ∧
        let z : Fin dC → Fin 2 × Fin dB → ℂ := fun k p =>
          let v : Fin dC → ℂ := fun m => UC m k
          if p.1.val = 0 then (U0 *ᵥ v) p.2 else (U1 *ᵥ v) p.2
        let D : Fin dC → Matrix (Fin 2) (Fin 2) ℂ := fun k =>
          !![1, 0; 0, Complex.exp (Complex.I * (φ k : ℂ))]
        (∑ k : Fin dC, pureProj (z k) = ρAB) ∧
        (∑ k : Fin dC, D k * ptraceR (pureProj (z k)) * (D k)ᴴ = G) ∧
        (G.trace = 1 → entanglementOfFormation ρAB ≤ vnEntropy G) ∧
        (∀ r : ℝ, 1 ≤ r →
          schattenNorm r G ≤ ∑ k : Fin dC, schattenNorm r (ptraceR (pureProj (z k))) ∧
          ∀ k : Fin dC,
            schattenNorm r (ptraceR (pureProj (z k))) =
              schattenNorm r (ptraceL (pureProj (z k)))) ∧
        (schattenInftyNorm G ≤ ∑ k : Fin dC, schattenInftyNorm (ptraceR (pureProj (z k))) ∧
          ∀ k : Fin dC,
            schattenInftyNorm (ptraceR (pureProj (z k))) =
              schattenInftyNorm (ptraceL (pureProj (z k))))) := by
  sorry

/-- **Proposition 4.1.** Given Vuong's inequality: `E_F(A:B)_ψ + E_F(A':B')_ψ ≤ S(ψ_{AA'})` for
every pure state `ψ` on `AA' : BB'` with `dim A ≤ 2`. -/
theorem proposition_4_1 (hVuong : VuongTwoRowCompression) :
    ∀ (dA dB dA' dB' : ℕ) (ψ : (Fin dA × Fin dA') × (Fin dB × Fin dB') → ℂ),
      dA ≤ 2 → isUnitVec ψ →
      entanglementOfFormation (marginalAB (pureProj ψ)) +
        entanglementOfFormation (marginalA'B' (pureProj ψ)) ≤ vnEntropy (ptraceR (pureProj ψ)) := by
  sorry

/-- **Theorem 1.1.** Given Vuong's inequality, for `dim A ≤ 2`:
1. strong superadditivity `E_F(AA':BB') ≥ E_F(A:B) + E_F(A':B')` for every state;
2. strong additivity `E_F(ρ ⊗ σ) = E_F(ρ) + E_F(σ)` for every state `σ`;
3. `E_C(ρ) = E_F(ρ)` and `E_C(ρ ⊗ σ) = E_F(ρ) + E_C(σ)`, where `E_C(ω)` is the limit of
   `n⁻¹ E_F(ω^{⊗n})`, and this limit exists for every state `ω`. -/
theorem theorem_1_1 (hVuong : VuongTwoRowCompression) :
    (∀ (dA dB dA' dB' : ℕ)
      (ρ : Matrix ((Fin dA × Fin dA') × (Fin dB × Fin dB'))
        ((Fin dA × Fin dA') × (Fin dB × Fin dB')) ℂ),
      dA ≤ 2 → IsDensityMatrix ρ →
      entanglementOfFormation (marginalAB ρ) + entanglementOfFormation (marginalA'B' ρ) ≤
        entanglementOfFormation ρ) ∧
    (∀ (dA dB dA' dB' : ℕ) (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
      (σ : Matrix (Fin dA' × Fin dB') (Fin dA' × Fin dB') ℂ),
      dA ≤ 2 → IsDensityMatrix ρ → IsDensityMatrix σ →
      entanglementOfFormation (bipartiteTensor ρ σ) =
        entanglementOfFormation ρ + entanglementOfFormation σ) ∧
    (∀ (dA dB : ℕ) (ω : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ), IsDensityMatrix ω →
      Filter.Tendsto
        (fun n : ℕ => ((n + 1 : ℝ)⁻¹) * entanglementOfFormation (bipartiteTensorPow ω (n + 1)))
        Filter.atTop (nhds (entanglementCost ω))) ∧
    (∀ (dA dB dA' dB' : ℕ) (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
      (σ : Matrix (Fin dA' × Fin dB') (Fin dA' × Fin dB') ℂ),
      dA ≤ 2 → IsDensityMatrix ρ → IsDensityMatrix σ →
      entanglementCost ρ = entanglementOfFormation ρ ∧
      entanglementCost (bipartiteTensorFin ρ σ) =
        entanglementOfFormation ρ + entanglementCost σ) := by
  sorry

/-- **Theorem 1.2.** Given Vuong's inequality, let `V` represent a completely positive map `N` with
output dimension at most `2` or with environment dimension at most `2` (a map of Kraus rank at most
`2` has such a `V`), and let `W` represent any completely positive map `M`. Then `ν_r(N ⊗ M) =
ν_r(N) ν_r(M)` for all `1 ≤ r ≤ ∞`, and for channels all minimum output Rényi entropies of order `1
≤ r ≤ ∞` are additive. -/
theorem theorem_1_2 (hVuong : VuongTwoRowCompression) :
    ∀ (dIn dOut dE dIn' dOut' dE' : ℕ)
      (V : Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ)
      (W : Matrix (Fin dOut' × Fin dE') (Fin dIn') ℂ),
      (dOut ≤ 2 ∨ dE ≤ 2) → 0 < dIn → 0 < dIn' →
      (∀ r : ℝ, 1 ≤ r → nuR r (cpTensor V W) = nuR r V * nuR r W) ∧
      nuInfty (cpTensor V W) = nuInfty V * nuInfty W ∧
      (IsCPTP V → IsCPTP W →
        (∀ r : ℝ, 1 < r →
          minOutputRenyi r (cpTensor V W) = minOutputRenyi r V + minOutputRenyi r W) ∧
        minOutputEntropy (cpTensor V W) = minOutputEntropy V + minOutputEntropy W ∧
        minOutputRenyiInfty (cpTensor V W) =
          minOutputRenyiInfty V + minOutputRenyiInfty W) := by
  sorry

/-- **Lemma 6.1 and Theorem 1.3 (1).** For a channel `N` with Stinespring isometry `V` the convex
closure `Ŝ_N(ρ)` of the output entropy is `E_F(V ρ V*)`, and the complementary channel has the same
one. Given Vuong's inequality and output or environment dimension at most `2`:
`Ŝ_{N⊗M}(ρ) ≥ Ŝ_N(ρ_A) + Ŝ_M(ρ_{A'})` and `χ(N ⊗ M, ρ) ≤ χ(N, ρ_A) + χ(M, ρ_{A'})` for every input
state, with equality in the second one for product states. -/
theorem theorem_1_3_superadditivity :
    (∀ (dA dB dE : ℕ) (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ) (ρ : Matrix (Fin dA) (Fin dA) ℂ),
      IsCPTP V → IsDensityMatrix ρ →
      outputEntropyRoof V ρ = entanglementOfFormation (V * ρ * Vᴴ) ∧
      outputEntropyRoof (complementary V) ρ = entanglementOfFormation (V * ρ * Vᴴ)) ∧
    (VuongTwoRowCompression →
      ∀ (dA dB dE dA' dB' dE' : ℕ)
        (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ)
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

/-- **Theorem 1.3 (2).** The limit `C(M) = lim_n n⁻¹ χ(M^{⊗n})` exists for every channel `M`. Given
Vuong's inequality and output or environment dimension of `N` at most `2`:
`χ(N ⊗ M) = χ(N) + χ(M)`, `C(N) = χ(N)` and `C(N ⊗ M) = χ(N) + C(M)`. -/
theorem theorem_1_3_holevo_additivity_and_regularized_capacity :
    (∀ (dA dB dE : ℕ) (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ), IsCPTP V → 0 < dA →
      Filter.Tendsto (fun n : ℕ => ((n + 1 : ℝ)⁻¹) * holevoCap (cpTensorPow V (n + 1)))
        Filter.atTop (nhds (classicalCapacity V))) ∧
    (VuongTwoRowCompression →
      ∀ (dA dB dE dA' dB' dE' : ℕ)
        (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ)
        (W : Matrix (Fin dB' × Fin dE') (Fin dA') ℂ),
        IsCPTP V → IsCPTP W → (dB ≤ 2 ∨ dE ≤ 2) → 0 < dA → 0 < dA' →
        holevoCap (cpTensor V W) = holevoCap V + holevoCap W ∧
        classicalCapacity V = holevoCap V ∧
        classicalCapacity (cpTensorFin V W) = holevoCap V + classicalCapacity W) := by
  sorry

/-- **Theorem 1.3 (3), the formula.** Given Vuong's inequality and output or environment dimension
of `N` at most `2`, for Hermitian `H, H'` and `E ≥ λ_min(H)`, `E' ≥ λ_min(H')`: the
energy-constrained Holevo quantity of `N ⊗ M` is the best split of the budget, and `n⁻¹ χ(N^{⊗n};
H^{(n)}, n E)` tends to `χ(N; H, E)`, it is equal to it for every `n`. That this limit is the
energy-constrained capacity is shown in Appendix D.1 of the paper and is not formalized. -/
theorem theorem_1_3_energy_constrained (hVuong : VuongTwoRowCompression) :
    ∀ (dA dB dE dA' dB' dE' : ℕ)
      (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ)
      (W : Matrix (Fin dB' × Fin dE') (Fin dA') ℂ)
      (H : Matrix (Fin dA) (Fin dA) ℂ) (H' : Matrix (Fin dA') (Fin dA') ℂ) (E E' : ℝ),
      IsCPTP V → IsCPTP W → (dB ≤ 2 ∨ dE ≤ 2) → 0 < dA → 0 < dA' →
      H.IsHermitian → H'.IsHermitian → minEig H ≤ E → minEig H' ≤ E' →
      holevoCapConstrained (cpTensor V W) (additiveHam H H') (E + E') =
        sSup { u : ℝ | ∃ E1 E2 : ℝ,
          minEig H ≤ E1 ∧ minEig H' ≤ E2 ∧ E1 + E2 ≤ E + E' ∧
          u = holevoCapConstrained V H E1 + holevoCapConstrained W H' E2 } ∧
      (∀ n : ℕ, ((n + 1 : ℝ)⁻¹) * holevoCapConstrained (cpTensorPow V (n + 1))
        (additiveHamPow H (n + 1)) ((n + 1 : ℝ) * E) = holevoCapConstrained V H E) ∧
      Filter.Tendsto (fun n : ℕ => ((n + 1 : ℝ)⁻¹) * holevoCapConstrained (cpTensorPow V (n + 1))
        (additiveHamPow H (n + 1)) ((n + 1 : ℝ) * E))
        Filter.atTop (nhds (holevoCapConstrained V H E)) := by
  sorry

/-- **Theorem 1.4.** Given Vuong's inequality, Beigi's superadditivity and the radius formula of
Mosonyi and Ogawa, for output or environment dimension of `N` at most `2` and `α > 1`:
`χ_α^*(N ⊗ M) = χ_α^*(N) + χ_α^*(M)`. The limit `C_α(M)` exists for every channel,
`C_α(N) = χ_α^*(N)` and `C_α(N ⊗ M) = χ_α^*(N) + C_α(M)`. So the formula for the strong-converse
exponent takes the form `sup_{α > 1} ((α - 1)/α)(R - χ_α^*(N))`. This last part puts
`C_α = χ_α^*` into the formula of Cheng and Tomamichel, it is no statement about codes. -/
theorem theorem_1_4 (hVuong : VuongTwoRowCompression) (hBeigi : BeigiSuperadditivity)
    (hRadius : MosonyiOgawaRadius) :
    (∀ (α : ℝ), 1 < α → ∀ (dA dB dE : ℕ) (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ),
      IsCPTP V → 0 < dA →
      Filter.Tendsto (fun n : ℕ => ((n + 1 : ℝ)⁻¹) * sandwichedHolevo α (cpTensorPow V (n + 1)))
        Filter.atTop (nhds (sandwichedCapacity α V))) ∧
    (∀ (dA dB dE dA' dB' dE' : ℕ)
      (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ)
      (W : Matrix (Fin dB' × Fin dE') (Fin dA') ℂ),
      IsCPTP V → IsCPTP W → (dB ≤ 2 ∨ dE ≤ 2) → 0 < dA → 0 < dA' →
      (∀ α : ℝ, 1 < α →
        sandwichedHolevo α (cpTensorFin V W) = sandwichedHolevo α V + sandwichedHolevo α W ∧
        sandwichedCapacity α V = sandwichedHolevo α V ∧
        sandwichedCapacity α (cpTensorFin V W) =
          sandwichedHolevo α V + sandwichedCapacity α W) ∧
      ∀ R : ℝ, 0 ≤ R →
        strongConverseExponentFormula R V =
          sSup { u : ℝ | ∃ α : ℝ, 1 < α ∧ u = ((α - 1) / α) * (R - sandwichedHolevo α V) }) := by
  sorry

/-- **Theorem 1.5 (1) and (2).** `L_∞(ω) = F_sep(ω)` for every state `ω`. Given Vuong's inequality
and `dim A ≤ 2`: `L_r(ρ ⊗ σ) = L_r(ρ) L_r(σ)` for all `1 ≤ r ≤ ∞` and every state `σ`, the maximal
separable fidelity is multiplicative, the logarithmic geometric measure is additive, and `E_G(ρ ⊗ σ)
= E_G(ρ) + E_G(σ) - E_G(ρ) E_G(σ)`. -/
theorem theorem_1_5_multiplicativity :
    (∀ (dA dB : ℕ) (ω : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ), IsDensityMatrix ω →
      concaveRoofLInfty ω = sepFidelity ω) ∧
    (VuongTwoRowCompression →
      ∀ (dA dB dA' dB' : ℕ) (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
        (σ : Matrix (Fin dA' × Fin dB') (Fin dA' × Fin dB') ℂ),
        dA ≤ 2 → IsDensityMatrix ρ → IsDensityMatrix σ →
        (∀ r : ℝ, 1 ≤ r →
          concaveRoofL r (bipartiteTensor ρ σ) = concaveRoofL r ρ * concaveRoofL r σ) ∧
        concaveRoofLInfty (bipartiteTensor ρ σ) = concaveRoofLInfty ρ * concaveRoofLInfty σ ∧
        sepFidelity (bipartiteTensor ρ σ) = sepFidelity ρ * sepFidelity σ ∧
        logGeomEntanglement (bipartiteTensor ρ σ) =
          logGeomEntanglement ρ + logGeomEntanglement σ ∧
        geomEntanglement (bipartiteTensor ρ σ) =
          geomEntanglement ρ + geomEntanglement σ -
            geomEntanglement ρ * geomEntanglement σ) := by
  sorry

/-- **Theorem 1.5 (3), the formula.** Given Vuong's inequality, for a state with `dim A ≤ 2`: the
limit `a(t) = lim_n -n⁻¹ log L_{1/(1-t)}(ρ^{⊗n})` exists and is `-log L_{1/(1-t)}(ρ)` for `0 ≤ t ≤
1`. So the formula of Gao and Adesso for the dilution exponent is `sup_{0 ≤ t ≤ 1} (-log
L_{1/(1-t)}(ρ) - t R)`. The right derivative of `-log L_{1/(1-t)}(ρ)` at `t = 0` is `E_F(ρ)`. The
exponent is positive for `R < E_F(ρ)`, it is `0` for `R ≥ E_F(ρ)`, and at `R = 0` it is the
logarithmic geometric measure. -/
theorem theorem_1_5_dilution (hVuong : VuongTwoRowCompression) :
    ∀ (dA dB : ℕ) (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ),
      dA ≤ 2 → IsDensityMatrix ρ →
      (∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        Filter.Tendsto
          (fun n : ℕ => ((n + 1 : ℝ)⁻¹) * roofExponent (bipartiteTensorPow ρ (n + 1)) t)
          Filter.atTop (nhds (regularizedRoofExponent ρ t)) ∧
        regularizedRoofExponent ρ t = roofExponent ρ t) ∧
      Filter.Tendsto (fun t : ℝ => roofExponent ρ t / t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (entanglementOfFormation ρ)) ∧
      ∀ R : ℝ, 0 ≤ R →
        dilutionExponentFormula ρ R =
          sSup { u : ℝ | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ u = roofExponent ρ t - t * R } ∧
        (R < entanglementOfFormation ρ → 0 < dilutionExponentFormula ρ R) ∧
        (entanglementOfFormation ρ ≤ R → dilutionExponentFormula ρ R = 0) ∧
        dilutionExponentFormula ρ 0 = logGeomEntanglement ρ := by
  sorry

/-- **Theorem 1.6, the formula.** The limit `lim_n n⁻¹ max_ψ E_F((M^{⊗n} ⊗ I)(ψ))` exists for every
channel `M`. Given Vuong's inequality and input or output dimension of `N` at most `2`, it is
`max_ψ E_F((N ⊗ I)(ψ))` for `N`, and it is additive on `N ⊗ M`. -/
theorem theorem_1_6 :
    (∀ (dA dB dE : ℕ) (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ), IsCPTP V → 0 < dA →
      Filter.Tendsto (fun n : ℕ => ((n + 1 : ℝ)⁻¹) * maxChannelEoF (cpTensorPow V (n + 1)))
        Filter.atTop (nhds (parallelCostFormula V))) ∧
    (VuongTwoRowCompression →
      ∀ (dA dB dE dA' dB' dE' : ℕ)
        (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ)
        (W : Matrix (Fin dB' × Fin dE') (Fin dA') ℂ),
        IsCPTP V → IsCPTP W → (dA ≤ 2 ∨ dB ≤ 2) → 0 < dA → 0 < dA' →
        parallelCostFormula V = maxChannelEoF V ∧
        parallelCostFormula (cpTensorFin V W) =
          parallelCostFormula V + parallelCostFormula W) := by
  sorry

/-- **Theorem 1.8.** The Werner-Holevo channel `W_3` has Stinespring isometry `wernerHolevoV`, and
the antisymmetric state `ρ_as` is a state. With `ν_r(W_3) = L_r(ρ_as) = 2^{1/r - 1}`, for all `5 ≤ r
≤ ∞`: `ν_r(W_3 ⊗ W_3) > ν_r(W_3)²` and `L_r(ρ_as ⊗ ρ_as) > L_r(ρ_as)²`. -/
theorem theorem_1_8 :
    IsCPTP wernerHolevoV ∧
    (∀ X : Matrix (Fin 3) (Fin 3) ℂ, cpApply wernerHolevoV X = wernerHolevoChannel X) ∧
    IsDensityMatrix antisymmetricState ∧
    (∀ r : ℝ, 1 ≤ r →
      nuR r wernerHolevoV = (2 : ℝ) ^ (1 / r - 1) ∧
      concaveRoofL r antisymmetricState = (2 : ℝ) ^ (1 / r - 1)) ∧
    nuInfty wernerHolevoV = 1 / 2 ∧
    concaveRoofLInfty antisymmetricState = 1 / 2 ∧
    (∀ r : ℝ, 5 ≤ r →
      (nuR r wernerHolevoV) ^ 2 < nuR r (cpTensorFin wernerHolevoV wernerHolevoV) ∧
      (concaveRoofL r antisymmetricState) ^ 2 <
        concaveRoofL r (bipartiteTensorFin antisymmetricState antisymmetricState)) ∧
    (nuInfty wernerHolevoV) ^ 2 < nuInfty (cpTensorFin wernerHolevoV wernerHolevoV) ∧
    (concaveRoofLInfty antisymmetricState) ^ 2 <
      concaveRoofLInfty (bipartiteTensorFin antisymmetricState antisymmetricState) := by
  sorry

end QubitAdditivity
