/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import QubitAdditivity.Separable.Threshold
public import QubitAdditivity.Separable.EntanglementCost
public import QubitAdditivity.Regularized

/-!
# Theorems 1.1 (3) and 1.5 (3) with protocols

For finite-dimensional spaces the cost and the exponent of Theorem 1.7 are the ones of Theorems 1.1
and 1.5. So these theorems hold with the operational definitions, by protocols.
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder ENNReal Topology
open Filter

/-! ### The indices of a power -/

/-- `Fin (d ^ n)` as the type of the words of length `n`, as in `bipartiteTensorPow`. -/
def powEquiv (d : ℕ) : (n : ℕ) → Fin (d ^ n) ≃ (Fin n → Fin d)
  | 0 => (finCongr (pow_zero d)).trans
      ⟨fun _ => Fin.elim0, fun _ => 0, fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
  | n + 1 => (finProdFinEquiv (m := d ^ n) (n := d)).symm.trans
      (((powEquiv d n).prodCongr (Equiv.refl (Fin d))).trans
        ⟨fun p => Fin.snoc p.1 p.2, fun f => (Fin.init f, f (Fin.last n)),
          fun p => by simp, fun f => by simp⟩)

lemma powEquiv_succ_castSucc {d n : ℕ} (p : Fin (d ^ (n + 1))) (k : Fin n) :
    powEquiv d (n + 1) p k.castSucc =
      powEquiv d n ((finProdFinEquiv (m := d ^ n) (n := d)).symm p).1 k :=
  Fin.snoc_castSucc (α := fun _ => Fin d) _ _ _

lemma powEquiv_succ_last {d n : ℕ} (p : Fin (d ^ (n + 1))) :
    powEquiv d (n + 1) p (Fin.last n) = ((finProdFinEquiv (m := d ^ n) (n := d)).symm p).2 :=
  Fin.snoc_last (α := fun _ => Fin d) _ _

/-- The powers of `Core` are the powers of Theorem 1.7. -/
lemma bipartiteTensorPow_eq {dA dB : ℕ} (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) (n : ℕ) :
    bipartiteTensorPow ρ n = relabel (powEquiv dA n) (powEquiv dB n) (tensorPower ρ n) := by
  induction n with
  | zero =>
    ext p q
    rw [tensorPower_zero]
    change (1 : ℂ) = 1 * star 1
    rw [star_one, mul_one]
  | succ n ih =>
    ext p q
    simp only [bipartiteTensorPow, bipartiteTensorFin, ih, relabel, Matrix.submatrix_apply,
      Prod.map_fst, Prod.map_snd, tensorPower, Fin.prod_univ_castSucc, powEquiv_succ_castSucc,
      powEquiv_succ_last]

lemma isState_of_isDensityMatrix {ι : Type*} [Fintype ι] {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) : IsState ρ :=
  ⟨hρ.1, by rw [← hρ.2]; exact hasSum_fintype _⟩

lemma formationRoof_tensorPower_eq {dA dB : ℕ} {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    (hρ : IsDensityMatrix ρ) (n : ℕ) : formationRoof (tensorPower ρ n) =
      ENNReal.ofReal (entanglementOfFormation (bipartiteTensorPow ρ n)) := by
  rw [← formationRoof_eq_ofReal (bipartiteTensorPow_isDensityMatrix hρ n), bipartiteTensorPow_eq,
    formationRoof_relabel]

/-! ### The entanglement cost -/

section Cost

variable {dA dB dA' dB' : ℕ}

/-- **The cost by protocols is the regularized entanglement of formation** of `Core`, for every
state and each of the three classes of protocols (from the cited theorem). -/
theorem dilutionCost_eq_entanglementCost (hCost : DilutionCostTheorem)
    {σ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ} (hσ : IsDensityMatrix σ) (c : Communication) :
    dilutionCost c σ = ENNReal.ofReal (entanglementCost σ) := by
  have h1 := (hCost _ _ σ (isState_of_isDensityMatrix hσ) (Or.inl (entropy_ne_top_of_finite _))
    c).comp (tendsto_add_atTop_nat 1)
  have h2 := ENNReal.tendsto_ofReal (entanglementCost_tendsto σ hσ)
  refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
  have h3 : (0 : ℝ) < n + 1 := by positivity
  simp only [Function.comp_apply]
  rw [formationRoof_tensorPower_eq hσ, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_inv_of_pos h3, ENNReal.div_eq_inv_mul]
  congr 2
  rw [show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast]

/-- **Theorem 1.1 (3) with protocols, first part:** `E_C(ρ) = E_F(ρ)` for a state with a qubit. -/
theorem dilutionCost_eq_entanglementOfFormation (hVuong : VuongTwoRowCompression)
    (hCost : DilutionCostTheorem) (hdA : dA ≤ 2)
    {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ} (hρ : IsDensityMatrix ρ) (c : Communication) :
    dilutionCost c ρ = ENNReal.ofReal (entanglementOfFormation ρ) := by
  rw [dilutionCost_eq hVuong hCost (by simpa using hdA) (isState_of_isDensityMatrix hρ),
    formationRoof_eq_ofReal hρ]

/-- **Theorem 1.1 (3) with protocols, second part:** `E_C(ρ ⊗ σ) = E_F(ρ) + E_C(σ)`. -/
theorem dilutionCost_tensor_finite (hVuong : VuongTwoRowCompression) (hCost : DilutionCostTheorem)
    (hdA : dA ≤ 2) {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    {σ : Matrix (Fin dA' × Fin dB') (Fin dA' × Fin dB') ℂ} (hρ : IsDensityMatrix ρ)
    (hσ : IsDensityMatrix σ) (c : Communication) : dilutionCost c (bipartiteTensor ρ σ) =
      ENNReal.ofReal (entanglementOfFormation ρ) + dilutionCost c σ := by
  rw [dilutionCost_tensor hVuong hCost (by simpa using hdA) (isState_of_isDensityMatrix hρ)
    (isState_of_isDensityMatrix hσ) (Or.inl (entropy_ne_top_of_finite _)), formationRoof_eq_ofReal hρ]

end Cost

/-! ### The exponent of dilution -/

section Exponent

variable {dA dB : ℕ} {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}

/-- **Theorem 1.5 (3) with protocols:** the exponent of the best squared fidelity to `ρ^{⊗n}` from a
maximally entangled state of Schmidt rank `⌊e ^ (n R)⌋`. The norm roofs are the ones of `Core`. -/
theorem tendsto_dilutionFidelity_finite (hVuong : VuongTwoRowCompression) (hdA : dA ≤ 2)
    (hρ : IsDensityMatrix ρ) {R : ℝ} (hR : 0 ≤ R) :
    Tendsto (fun n : ℕ => -Real.log (dilutionFidelity ρ n ⌊Real.exp (n * R)⌋₊).toReal / n) atTop
      (𝓝 (⨆ t : Set.Icc (0 : ℝ) 1,
        (-Real.log (finiteNormRoof (dilutionOrder t) ρ) - t * R))) := by
  have h1 := tendsto_dilutionFidelity hVuong (by simpa using hdA) (isState_of_isDensityMatrix hρ) hR
  have h2 : ∀ t : Set.Icc (0 : ℝ) 1, (normRoof (dilutionOrder t) ρ).toReal =
      finiteNormRoof (dilutionOrder t) ρ := fun t => by
    rw [normRoof_eq_ofReal (one_le_dilutionOrder t.2.1) hρ,
      ENNReal.toReal_ofReal (finiteNormRoof_nonneg (one_le_dilutionOrder t.2.1) ρ)]
  simpa only [h2] using h1

/-- The exponent is positive if and only if the rate is below `E_F(ρ)`. -/
theorem dilutionExponent_pos_iff (hdA : dA ≤ 2) (hρ : IsDensityMatrix ρ) (R : ℝ) :
    0 < dilutionExponent ρ R ↔ R < entanglementOfFormation ρ := by
  have hE : (formationRoof ρ).toReal = entanglementOfFormation ρ := by
    rw [formationRoof_eq_ofReal hρ, ENNReal.toReal_ofReal (entanglementOfFormation_nonneg' hρ)]
  have hρ' := isState_of_isDensityMatrix hρ
  have hα : Fintype.card (Fin dA) ≤ 2 := by simpa using hdA
  rw [← hE]
  refine ⟨fun h => ?_, dilutionExponent_pos hα hρ'⟩
  by_contra hR
  exact h.ne' (dilutionExponent_eq_zero hα hρ' (not_lt.mp hR))

end Exponent

end QubitAdditivity
