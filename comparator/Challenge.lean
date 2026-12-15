/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib
public import QubitAdditivity.Core

/-!
# Frozen Statement Challenge for `QubitAdditivity`

Exact theorem statements for all 10 headline declarations checked by Lake Comparator
(`comparator.json`). Each declaration contains an intentional `sorry` placeholder; the solution
library `QubitAdditivity` supplies zero-`sorry`, standard-axiom proofs with definitionally equal
types.
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder

/-- **1. Unconditional Section 3 Matching Engine (Lemmas 3.1--3.3, Proposition 3.4).**
For any tripartite vector `|Ψ⟩ = |0⟩ ⊗ |u_0⟩ + |1⟩ ⊗ |u_1⟩` with coefficient matrices
`U_0, U_1 : ℂ^{d_C} → ℂ^{d_B}`:
1. `‖U_0* U_1‖_1 = ‖√P_0 √P_1‖_1`, `G ≥ 0`, and `Tr(G) = ‖U_0‖_2² + ‖U_1‖_2²`;
2. (Fuchs--Caves basis) There exists a unitary `U_B : Fin dB × Fin dB → ℂ` (orthonormal basis
   columns) whose nonnegative `2 × d_B` matrix `X_{ij} = √⟨b_j, P_i b_j⟩` satisfies `X X* = G`;
3. (Polar-unitary ensemble) There exists a unitary `U_C : Fin dC × Fin dC → ℂ` and phases
   `φ_k : ℝ` whose unrotated vectors `z_k` satisfy `∑ |z_k⟩⟨z_k| = ρ_{AB}` and
   `∑ D_k (Tr_B |z_k⟩⟨z_k|) D_k* = G`;
4. (Proposition 3.4) If `Tr(G) = 1`, `S(G) ≥ E_F(ρ_{AB})`; and for all `1 ≤ r ≤ ∞`,
   `‖G‖_r ≤ ∑_k ‖Tr_B |z_k⟩⟨z_k|‖_r = ∑_k ‖Tr_A |z_k⟩⟨z_k|‖_r`. -/
theorem sec3_fuchs_caves_and_polar_matching :
    ∀ (dB dC : ℕ) (U0 U1 : Matrix (Fin dB) (Fin dC) ℂ),
      let P0 := U0 * U0ᴴ
      let P1 := U1 * U1ᴴ
      let G := gramMatrixG U0 U1
      let ρAB := reducedRhoAB U0 U1
      -- (1) Lemma 3.1
      schattenNorm 1 (U0ᴴ * U1) =
        schattenNorm 1 (psdPower (1 / 2) P0 * psdPower (1 / 2) P1) ∧
      G.PosSemidef ∧
      G.trace = P0.trace + P1.trace ∧
      -- (2) Lemma 3.2: Fuchs--Caves orthonormal basis
      (∃ UB : Matrix (Fin dB) (Fin dB) ℂ,
        UBᴴ * UB = 1 ∧
        let X : Matrix (Fin 2) (Fin dB) ℂ := fun i j =>
          let b : Fin dB → ℂ := fun m => UB m j
          let Pi := if i.val = 0 then P0 else P1
          (Real.sqrt (star b ⬝ᵥ (Pi *ᵥ b)).re : ℂ)
        X * Xᴴ = G) ∧
      -- (3) Lemma 3.3 + Proposition 3.4(1)--(2)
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

/-- **2. Unconditional Two-Row Entrywise Monotonicity (Lemma 5.1) & Section 4 Derivative Engine
(Eqs. (4.7)--(4.9)).**
1. For any entrywise nonnegative `2 × N` real matrices `0 ≤ A ≤ B` and all `1 ≤ r ≤ ∞`,
   `‖A‖_{2r} ≤ ‖B‖_{2r}`;
2. Uniform Taylor bound `|(x^r - x)/(r - 1) - x log x| ≤ (2/e²)(r - 1)` for `x ∈ [0, 1]`, `r > 1`;
3. For any continuous family `M : ℝ → Matrix (Fin 2) (Fin 2) ℂ` of PSD `2 × 2` matrices with
   `Tr(M(r)) ≤ 1` and `M(r) → G` as `r ↓ 1`,
   `lim_{r ↓ 1} (Tr(M(r)^r) - Tr(M(r)))/(r - 1) = -S(G)`;
4. For any finite-dimensional density matrix `τ`,
   `lim_{r ↓ 1} ((Tr(τ^r))^{1/r} - 1)/(r - 1) = -S(τ)`. -/
theorem sec4_sec5_two_row_monotonicity_and_derivative :
    -- (1) Lemma 5.1
    (∀ (N : ℕ) (A B : Matrix (Fin 2) (Fin N) ℝ),
      (∀ i j, 0 ≤ A i j ∧ A i j ≤ B i j) →
      (∀ r : ℝ, 1 ≤ r →
        schattenNorm (2 * r) (A.map (fun x => (x : ℂ))) ≤
          schattenNorm (2 * r) (B.map (fun x => (x : ℂ)))) ∧
      schattenInftyNorm (A.map (fun x => (x : ℂ))) ≤
        schattenInftyNorm (B.map (fun x => (x : ℂ)))) ∧
    -- (2) Eq. (4.7): uniform Taylor remainder bound
    (∀ (x r : ℝ), 0 ≤ x → x ≤ 1 → 1 < r →
      |(if x = 0 then 0 else (x ^ r - x) / (r - 1)) - xLogx x| ≤
        (2 / (Real.exp 1) ^ 2) * (r - 1)) ∧
    -- (3) Eq. (4.8): eigenvalue-free 2×2 right derivative
    (∀ (M : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (G : Matrix (Fin 2) (Fin 2) ℂ),
      (∀ r : ℝ, 1 ≤ r → (M r).PosSemidef ∧ (M r).trace.re ≤ 1) →
      G.PosSemidef →
      (∀ i j : Fin 2, Filter.Tendsto (fun r => M r i j) (nhdsWithin 1 (Set.Ioi 1)) (nhds (G i j))) →
      Filter.Tendsto
        (fun r : ℝ =>
          ((∑ a : Fin 2, (max 0 (hermEigenvalues (M r) a)) ^ r) - (M r).trace.re) / (r - 1))
        (nhdsWithin 1 (Set.Ioi 1)) (nhds (- vnEntropy G))) ∧
    -- (4) Eq. (4.9): single-branch Rényi right derivative
    (∀ (d : ℕ) (τ : Matrix (Fin d) (Fin d) ℂ),
      IsDensityMatrix τ →
      Filter.Tendsto
        (fun r : ℝ =>
          ((∑ a : Fin d, (max 0 (hermEigenvalues τ a)) ^ r) ^ (1 / r) - 1) / (r - 1))
        (nhdsWithin 1 (Set.Ioi 1)) (nhds (- vnEntropy τ))) := by
  sorry

/-- **3. Unconditional Concave-Roof Duality (Lemma 7.1), Separable Fidelity `F_sep = L_∞`
(Eq. (7.7)), and Binary-Simplex Dilution Threshold (Eqs. (7.11), (8.11)).** -/
theorem sec7_concave_roof_duality_and_fidelity :
    -- (1) Lemma 7.1 (finite r ≥ 1)
    (∀ (dA dB : ℕ) (r : ℝ) (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ),
      1 ≤ r → IsDensityMatrix ρ →
      concaveRoofL r ρ =
        sInf { u : ℝ | ∃ H : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ,
          H.IsHermitian ∧
          (∀ z : Fin dA × Fin dB → ℂ,
            schattenNorm r (ptraceR (pureProj z)) ≤ (star z ⬝ᵥ (H *ᵥ z)).re) ∧
          u = (H * ρ).trace.re } ∧
      (∀ H : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ,
        H.IsHermitian →
        (∀ z : Fin dA × Fin dB → ℂ,
          schattenNorm r (ptraceR (pureProj z)) ≤ (star z ⬝ᵥ (H *ᵥ z)).re) →
        H.PosDef ∧ nuR r (dualFilterStinespring H) ≤ 1) ∧
      (∀ H : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ,
        H.PosDef → nuR r (dualFilterStinespring H) ≤ 1 →
        ∀ z : Fin dA × Fin dB → ℂ,
          schattenNorm r (ptraceR (pureProj z)) ≤ (star z ⬝ᵥ (H *ᵥ z)).re)) ∧
    -- (2) Lemma 7.1 (r = ∞)
    (∀ (dA dB : ℕ) (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ),
      IsDensityMatrix ρ →
      concaveRoofLInfty ρ =
        sInf { u : ℝ | ∃ H : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ,
          H.IsHermitian ∧
          (∀ z : Fin dA × Fin dB → ℂ,
            schattenInftyNorm (ptraceR (pureProj z)) ≤ (star z ⬝ᵥ (H *ᵥ z)).re) ∧
          u = (H * ρ).trace.re } ∧
      (∀ H : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ,
        H.IsHermitian →
        (∀ z : Fin dA × Fin dB → ℂ,
          schattenInftyNorm (ptraceR (pureProj z)) ≤ (star z ⬝ᵥ (H *ᵥ z)).re) →
        H.PosDef ∧ nuInfty (dualFilterStinespring H) ≤ 1) ∧
      (∀ H : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ,
        H.PosDef → nuInfty (dualFilterStinespring H) ≤ 1 →
        ∀ z : Fin dA × Fin dB → ℂ,
          schattenInftyNorm (ptraceR (pureProj z)) ≤ (star z ⬝ᵥ (H *ᵥ z)).re)) ∧
    -- (3) Eq. (7.7): F_sep(ρ) = L_∞(ρ) for every finite-dimensional bipartite state
    (∀ (dA dB : ℕ) (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ),
      IsDensityMatrix ρ → sepFidelity ρ = concaveRoofLInfty ρ) ∧
    -- (4) Eqs. (7.11), (8.11): binary-simplex right derivative and sharp threshold at E_F(ρ)
    (∀ (dA dB : ℕ) (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ),
      dA ≤ 2 → IsDensityMatrix ρ →
      (∀ t : ℝ, 0 < t → t < 1 →
        - Real.log (concaveRoofL (1 / (1 - t)) ρ) ≤ t * entanglementOfFormation ρ) ∧
      (- Real.log (concaveRoofLInfty ρ) ≤ entanglementOfFormation ρ) ∧
      Filter.Tendsto
        (fun t : ℝ => (- Real.log (concaveRoofL (1 / (1 - t)) ρ)) / t)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (entanglementOfFormation ρ))) := by
  sorry

/-- **4. Unconditional Theorem 1.8 (Sharpness of Dimension 2 via 3×3 Werner--Holevo Channel `W_3`
and Antisymmetric State `ρ_as`, Section 9).** -/
theorem thm8_werner_holevo_sharpness :
    IsCPTP wernerHolevoV ∧
    (∀ X : Matrix (Fin 3) (Fin 3) ℂ, cpApply wernerHolevoV X = wernerHolevoChannel X) ∧
    IsDensityMatrix antisymmetricState ∧
    (∀ r : ℝ, 1 ≤ r →
      nuR r wernerHolevoV = (2 : ℝ) ^ (1 / r - 1) ∧
      concaveRoofL r antisymmetricState = (2 : ℝ) ^ (1 / r - 1)) ∧
    nuInfty wernerHolevoV = 1 / 2 ∧
    concaveRoofLInfty antisymmetricState = 1 / 2 ∧
    (∀ r : ℝ, 5 ≤ r →
      (1 / 3 : ℝ) ≤ nuR r (cpTensorFin wernerHolevoV wernerHolevoV) ∧
      (nuR r wernerHolevoV) ^ 2 < nuR r (cpTensorFin wernerHolevoV wernerHolevoV) ∧
      (1 / 3 : ℝ) ≤ concaveRoofL r (bipartiteTensorFin antisymmetricState antisymmetricState) ∧
      (concaveRoofL r antisymmetricState) ^ 2 <
        concaveRoofL r (bipartiteTensorFin antisymmetricState antisymmetricState)) ∧
    ((1 / 3 : ℝ) ≤ nuInfty (cpTensorFin wernerHolevoV wernerHolevoV) ∧
      (nuInfty wernerHolevoV) ^ 2 < nuInfty (cpTensorFin wernerHolevoV wernerHolevoV) ∧
      (1 / 3 : ℝ) ≤ concaveRoofLInfty (bipartiteTensorFin antisymmetricState antisymmetricState) ∧
      (concaveRoofLInfty antisymmetricState) ^ 2 <
        concaveRoofLInfty (bipartiteTensorFin antisymmetricState antisymmetricState)) := by
  sorry

/-- **5. Theorem 1.1 (Strong Superadditivity of Entanglement of Formation and Exact Entanglement
Cost, Section 4).**
Parts (1)--(2) and Proposition 4.1 depend solely on `VuongTwoRowCompression`; part (3) combines
part (2) with `[HHT01, Theorem 1]` (`EntanglementCostRegularization`). -/
theorem thm1_strong_superadditivity_and_cost :
    VuongTwoRowCompression →
      -- Proposition 4.1 (pure-state strong superadditivity)
      (∀ (dA dB dA' dB' : ℕ) (ψ : (Fin dA × Fin dA') × (Fin dB × Fin dB') → ℂ),
        dA ≤ 2 → isUnitVec ψ →
        entanglementOfFormation (marginalAB (pureProj ψ)) +
          entanglementOfFormation (marginalA'B' (pureProj ψ)) ≤
            vnEntropy (ptraceR (pureProj ψ))) ∧
      -- Theorem 1.1(1) (mixed-state strong superadditivity)
      (∀ (dA dB dA' dB' : ℕ)
        (ρ : Matrix ((Fin dA × Fin dA') × (Fin dB × Fin dB'))
                    ((Fin dA × Fin dA') × (Fin dB × Fin dB')) ℂ),
        dA ≤ 2 → IsDensityMatrix ρ →
        entanglementOfFormation (marginalAB ρ) + entanglementOfFormation (marginalA'B' ρ) ≤
          entanglementOfFormation ρ) ∧
      -- Theorem 1.1(2) (strong additivity)
      (∀ (dA dB dA' dB' : ℕ)
        (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
        (σ : Matrix (Fin dA' × Fin dB') (Fin dA' × Fin dB') ℂ),
        dA ≤ 2 → IsDensityMatrix ρ → IsDensityMatrix σ →
        entanglementOfFormation (bipartiteTensor ρ σ) =
          entanglementOfFormation ρ + entanglementOfFormation σ) ∧
      -- Theorem 1.1(3) (exact entanglement cost via [HHT01])
      (∀ (ec : EntanglementCostRegularization) (dA dB dA' dB' : ℕ)
        (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
        (σ : Matrix (Fin dA' × Fin dB') (Fin dA' × Fin dB') ℂ),
        dA ≤ 2 → IsDensityMatrix ρ → IsDensityMatrix σ →
        ec.EC ρ = entanglementOfFormation ρ ∧
        ec.EC (bipartiteTensorFin ρ σ) = entanglementOfFormation ρ + ec.EC σ) := by
  sorry

/-- **6. Theorem 1.2 (All-Order Multiplicativity of Maximum Output Schatten Norms and Strong
Additivity of Minimum Output Rényi Entropies, Section 5).**
Depends solely on `VuongTwoRowCompression` (Vuong 2026, Theorem 1.1). -/
theorem thm2_all_order_schatten_multiplicativity :
    VuongTwoRowCompression →
      ∀ (dIn dOut dE dIn' dOut' dE' : ℕ)
        (V : Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ)
        (W : Matrix (Fin dOut' × Fin dE') (Fin dIn') ℂ),
        (dOut ≤ 2 ∨ dE ≤ 2) →
        -- (1) Eq. (1.4): arbitrary (possibly non-TP) CP maps, all 1 ≤ r ≤ ∞
        (∀ r : ℝ, 1 ≤ r →
          nuR r (cpTensor V W) = nuR r V * nuR r W ∧
          nuR r (cpTensorFin V W) = nuR r V * nuR r W) ∧
        (nuInfty (cpTensor V W) = nuInfty V * nuInfty W ∧
          nuInfty (cpTensorFin V W) = nuInfty V * nuInfty W) ∧
        -- (2) Eq. (1.5): CPTP channels, all minimum output Rényi entropies 1 ≤ r ≤ ∞
        (IsCPTP V → IsCPTP W → 0 < dIn → 0 < dIn' →
          (∀ r : ℝ, 1 < r →
            minOutputRenyi r (cpTensor V W) = minOutputRenyi r V + minOutputRenyi r W) ∧
          minOutputEntropy (cpTensor V W) = minOutputEntropy V + minOutputEntropy W ∧
          minOutputRenyiInfty (cpTensor V W) =
            minOutputRenyiInfty V + minOutputRenyiInfty W) := by
  sorry

/-- **7. Theorem 1.3 (Pointwise Output-Entropy Superadditivity, Strong Holevo Additivity, and
Unconstrained / Energy-Constrained Classical Capacity, Section 6.1).**
Lemma 6.1 and Holevo additivity/budget-splitting depend solely on `VuongTwoRowCompression`;
operational capacities combine them with `[Hol98]` (`HolevoCodingInterface`). -/
theorem thm3_holevo_and_classical_capacity :
    VuongTwoRowCompression →
      -- Lemma 6.1 + Theorem 1.3(1): Stinespring identification and pointwise superadditivity
      (∀ (dA dB dE : ℕ) (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ)
        (ρ : Matrix (Fin dA) (Fin dA) ℂ),
        IsCPTP V → IsDensityMatrix ρ →
        outputEntropyRoof V ρ = entanglementOfFormation (V * ρ * Vᴴ)) ∧
      (∀ (dA dB dE dA' dB' dE' : ℕ)
        (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ)
        (W : Matrix (Fin dB' × Fin dE') (Fin dA') ℂ),
        IsCPTP V → IsCPTP W → (dB ≤ 2 ∨ dE ≤ 2) → 0 < dA → 0 < dA' →
        -- Eq. (1.6) and fixed-barycenter Holevo subadditivity
        (∀ ρ : Matrix (Fin dA × Fin dA') (Fin dA × Fin dA') ℂ,
          IsDensityMatrix ρ →
          outputEntropyRoof V (ptraceR ρ) + outputEntropyRoof W (ptraceL ρ) ≤
            outputEntropyRoof (cpTensor V W) ρ ∧
          holevoAt (cpTensor V W) ρ ≤ holevoAt V (ptraceR ρ) + holevoAt W (ptraceL ρ)) ∧
        -- Unconstrained Holevo strong additivity
        holevoCap (cpTensor V W) = holevoCap V + holevoCap W ∧
        holevoCap (cpTensorFin V W) = holevoCap V + holevoCap W ∧
        -- Eq. (1.8): Energy-constrained Holevo budget splitting
        (∀ (H : Matrix (Fin dA) (Fin dA) ℂ) (H' : Matrix (Fin dA') (Fin dA') ℂ)
          (E E' : ℝ),
          H.IsHermitian → H'.IsHermitian → minEig H ≤ E → minEig H' ≤ E' →
          holevoCapConstrained (cpTensor V W) (additiveHam H H') (E + E') =
            sSup { u : ℝ | ∃ E1 E2 : ℝ,
              minEig H ≤ E1 ∧ minEig H' ≤ E2 ∧ E1 + E2 ≤ E + E' ∧
              u = holevoCapConstrained V H E1 + holevoCapConstrained W H' E2 }) ∧
        -- Operational unconstrained & energy-constrained capacities via [Hol98]
        (∀ (hc : HolevoCodingInterface),
          hc.C V = holevoCap V ∧
          hc.C (cpTensorFin V W) = holevoCap V + hc.C W ∧
          (∀ (H : Matrix (Fin dA) (Fin dA) ℂ) (E : ℝ),
            H.IsHermitian → minEig H ≤ E →
            hc.CE V H E = holevoCapConstrained V H E))) := by
  sorry

/-- **8. Theorem 1.4 (Sandwiched Rényi-`α` Holevo Additivity and Exact Single-Letter Classical
Strong-Converse Exponent, Section 6.2).** -/
theorem thm4_sandwiched_renyi_and_strong_converse :
    VuongTwoRowCompression →
      ∀ (sr : SandwichedRenyiInterface) (α : ℝ), 1 < α →
      ∀ (dA dB dE dA' dB' dE' : ℕ)
        (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ)
        (W : Matrix (Fin dB' × Fin dE') (Fin dA') ℂ),
        IsCPTP V → IsCPTP W → (dB ≤ 2 ∨ dE ≤ 2) → 0 < dA → 0 < dA' →
        -- Eq. (1.10): strong additivity of χ_α^*
        sr.chiStar α (cpTensorFin V W) = sr.chiStar α V + sr.chiStar α W ∧
        sr.CAlpha α V = sr.chiStar α V ∧
        sr.CAlpha α (cpTensorFin V W) = sr.chiStar α V + sr.CAlpha α W ∧
        -- Eq. (1.11): exact single-letter classical strong-converse exponent & vanishing below χ(N)
        (∀ R : ℝ, 0 ≤ R →
          sr.Esc R V =
            sSup { u : ℝ | ∃ β : ℝ, 1 < β ∧ u = ((β - 1) / β) * (R - sr.chiStar β V) } ∧
          (R ≤ holevoCap V → sr.Esc R V = 0)) := by
  sorry

/-- **9. Theorems 1.5 and 1.6 (Concave-Roof Multiplicativity, Logarithmic Geometric Measure,
LOCC Dilution Strong-Converse Exponent, Parallel LOCC Channel Simulation Cost, and Remark 7.2
Qutrit Boundary, Section 7).** -/
theorem thm5_thm6_concave_roof_and_sim_cost :
    (VuongTwoRowCompression →
      -- Theorem 1.5(1)--(2): complete multiplicativity of L_r, F_sep, E_G^{log}, E_G
      (∀ (dA dB dA' dB' : ℕ)
        (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
        (σ : Matrix (Fin dA' × Fin dB') (Fin dA' × Fin dB') ℂ),
        dA ≤ 2 → IsDensityMatrix ρ → IsDensityMatrix σ →
        (∀ r : ℝ, 1 ≤ r →
          concaveRoofL r (bipartiteTensor ρ σ) = concaveRoofL r ρ * concaveRoofL r σ ∧
          concaveRoofL r (bipartiteTensorFin ρ σ) = concaveRoofL r ρ * concaveRoofL r σ) ∧
        concaveRoofLInfty (bipartiteTensor ρ σ) = concaveRoofLInfty ρ * concaveRoofLInfty σ ∧
        concaveRoofLInfty (bipartiteTensorFin ρ σ) = concaveRoofLInfty ρ * concaveRoofLInfty σ ∧
        sepFidelity (bipartiteTensor ρ σ) = sepFidelity ρ * sepFidelity σ ∧
        logGeomEntanglement (bipartiteTensor ρ σ) =
          logGeomEntanglement ρ + logGeomEntanglement σ ∧
        geomEntanglement (bipartiteTensor ρ σ) =
          geomEntanglement ρ + geomEntanglement σ - geomEntanglement ρ * geomEntanglement σ) ∧
      -- Theorem 1.5(3): exact single-letter LOCC dilution strong-converse exponent via [GA26]
      (∀ (dil : DilutionExponentInterface) (dA dB : ℕ)
        (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) (R : ℝ),
        dA ≤ 2 → IsDensityMatrix ρ → 0 ≤ R →
        dil.Edil ρ R =
          sSup { u : ℝ | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
            u = (if t = 0 then 0
                 else if t = 1 then - Real.log (concaveRoofLInfty ρ)
                 else - Real.log (concaveRoofL (1 / (1 - t)) ρ)) - t * R } ∧
        (R < entanglementOfFormation ρ → 0 < dil.Edil ρ R) ∧
        (entanglementOfFormation ρ ≤ R → dil.Edil ρ R = 0) ∧
        dil.Edil ρ 0 = logGeomEntanglement ρ) ∧
      -- Theorem 1.6: exact parallel LOCC channel simulation cost & strong additivity via [BBCW15]
      (∀ (ps : ParallelSimCostInterface) (dA dB dE dC dD dE' : ℕ)
        (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ)
        (W : Matrix (Fin dD × Fin dE') (Fin dC) ℂ),
        IsCPTP V → IsCPTP W → (dA ≤ 2 ∨ dB ≤ 2) → 0 < dA → 0 < dC →
        ps.ECpar V = maxChannelEoF V ∧
        ps.ECpar (cpTensorFin V W) = ps.ECpar V + ps.ECpar W)) ∧
    -- Remark 7.2 (unconditional): qutrit Kraus-rank-2 channel whose Choi state has rank 2
    -- while both marginals are maximally mixed (rank 3)
    (IsCPTP remark72QutritV ∧
      let φ3 : Fin 3 × Fin 3 → ℂ := fun p =>
        if p.1 = p.2 then ((Real.sqrt 3 : ℝ)⁻¹ : ℂ) else 0
      let choi := channelWithRef remark72QutritV (pureProj φ3)
      choi.rank = 2 ∧
      ptraceR choi = ((3 : ℂ)⁻¹) • (1 : Matrix (Fin 3) (Fin 3) ℂ) ∧
      ptraceL choi = ((3 : ℂ)⁻¹) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) := by
  sorry

/-- **10. Theorem 1.7 (Separable Infinite-Dimensional Hilbert Space Extension, Section 8).**
Deduces strong superadditivity of `E_F^c` in `[0, +∞]`, equality `E_C = E_{C,→} = E_{C,←} = E_F^c`
from `[YKHL24, Thm. 7]` regularization, product cost `E_C(ρ ⊗ σ) = E_F^c(ρ) + E_C(σ)` for
misaligned finite-entropy marginals via one-sided truncation on `B`, multiplicativity of `L_r`
from two-sided truncations and trace-norm continuity without entropy assumptions, and the
single-letter dilution strong-converse exponent (Eq. (8.10)) and threshold from
`SeparableHilbertSystem` (paired with an abstract consistency witness). -/
theorem thm7_separable_hilbert_extension :
    (∀ (S : SeparableHilbertSystem),
      -- Theorem 1.7(1): strong superadditivity in [0, +∞] and product equality
      (∀ ω, S.EFcQubit (S.margAB ω) + S.EFcPartner (S.margA'B' ω) ≤ S.EFcJoint ω) ∧
      (∀ ρ σ, S.EFcJoint (S.prodJoint ρ σ) = S.EFcQubit ρ + S.EFcPartner σ) ∧
      -- Theorem 1.7(2): E_C = E_{C,→} = E_{C,←} = E_F^c and product cost under one finite marginal
      (∀ ρ, S.ECQubit ρ = S.EFcQubit ρ ∧
            S.ECtoQubit ρ = S.EFcQubit ρ ∧
            S.ECfromQubit ρ = S.EFcQubit ρ) ∧
      (∀ ρ σ, S.hasFiniteMarginalEntropy σ →
        S.ECProd ρ σ = S.EFcQubit ρ + S.ECPartner σ) ∧
      -- Theorem 1.7(3): L_r multiplicativity, single-letter dilution exponent (8.10), and threshold
      (∀ t ρ σ, 0 ≤ t → t ≤ 1 → S.LrProd t ρ σ = S.LrQubit t ρ * S.LrPartner t σ) ∧
      (∀ ρ R, 0 ≤ R →
        S.EdilInf ρ R =
          sSup { u : ℝ | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ u = - Real.log (S.LrQubit t ρ) - t * R } ∧
        (R < (S.EFcQubit ρ).toReal → 0 < S.EdilInf ρ R) ∧
        ((S.EFcQubit ρ).toReal ≤ R → S.EdilInf ρ R = 0))) ∧
    Nonempty SeparableHilbertSystem := by
  sorry

end QubitAdditivity
