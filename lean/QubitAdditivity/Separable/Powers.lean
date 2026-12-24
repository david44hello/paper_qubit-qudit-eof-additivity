/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import QubitAdditivity.Separable.NormTensor

/-!
# Relabeling of the local bases, and powers of a state

`E_F^c(ρ^{⊗n}) = n E_F^c(ρ)` and `L_r(ρ^{⊗n}) = L_r(ρ) ^ n`, if one local space of `ρ` is a qubit.
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder ENNReal Topology
open MeasureTheory Filter

section Relabel

variable {α β α' β' : Type*} {r : ℝ≥0∞}

lemma entropy_comp_le {i : α' → α} {j : β' → β} (hi : Function.Injective i)
    (hj : Function.Injective j) {ψ : α × β → ℂ} (hψ : HasSum (fun p => ‖ψ p‖ ^ 2) 1)
    (hψ' : HasSum (fun p => ‖ψ (Prod.map i j p)‖ ^ 2) 1) :
    entropy (traceRight (pureProj fun p => ψ (Prod.map i j p))) ≤
      entropy (traceRight (pureProj ψ)) := by
  classical
  rw [entropy_eq_iSup hψ']
  exact iSup_le fun p => ofReal_pureEnt_comp_le (i := fun a : p.1 => i a) (j := fun b : p.2 => j b)
    (hi.comp Subtype.val_injective) (hj.comp Subtype.val_injective) hψ

lemma stateNorm_comp_le (hr : 1 ≤ r) {i : α' → α} {j : β' → β} (hi : Function.Injective i)
    (hj : Function.Injective j) {ψ : α × β → ℂ} (hψ : HasSum (fun p => ‖ψ p‖ ^ 2) 1)
    (hψ' : HasSum (fun p => ‖ψ (Prod.map i j p)‖ ^ 2) 1) :
    stateNorm r (traceRight (pureProj fun p => ψ (Prod.map i j p))) ≤
      stateNorm r (traceRight (pureProj ψ)) := by
  classical
  rw [stateNorm_eq_iSup hr hψ']
  exact iSup_le fun p => ofReal_pureNorm_comp_le hr (i := fun a : p.1 => i a)
    (j := fun b : p.2 => j b) (hi.comp Subtype.val_injective) (hj.comp Subtype.val_injective) hψ

/-- The matrix of `ρ` after a renaming of the two local bases. -/
def relabel (eA : α' ≃ α) (eB : β' ≃ β) (ρ : Matrix (α × β) (α × β) ℂ) :
    Matrix (α' × β') (α' × β') ℂ := ρ.submatrix (Prod.map eA eB) (Prod.map eA eB)

lemma relabel_symm (eA : α' ≃ α) (eB : β' ≃ β) (ρ : Matrix (α × β) (α × β) ℂ) :
    relabel eA.symm eB.symm (relabel eA eB ρ) = ρ := by
  ext p q
  change ρ (eA (eA.symm p.1), eB (eB.symm p.2)) (eA (eA.symm q.1), eB (eB.symm q.2)) = ρ p q
  simp only [Equiv.apply_symm_apply]

lemma hasSum_relabel (eA : α' ≃ α) (eB : β' ≃ β) {ψ : α × β → ℂ}
    (hψ : HasSum (fun p => ‖ψ p‖ ^ 2) 1) :
    HasSum (fun p => ‖ψ (Prod.map eA eB p)‖ ^ 2) 1 :=
  (eA.prodCongr eB).hasSum_iff.mpr hψ

lemma stateNorm_le_relabel (hr : 1 ≤ r) (eA : α' ≃ α) (eB : β' ≃ β) {ψ : α × β → ℂ}
    (hψ : HasSum (fun p => ‖ψ p‖ ^ 2) 1) : stateNorm r (traceRight (pureProj ψ)) ≤
      stateNorm r (traceRight (pureProj fun p => ψ (Prod.map eA eB p))) := by
  classical
  rw [stateNorm_eq_iSup hr hψ]
  refine iSup_le fun p => ?_
  have h := ofReal_pureNorm_comp_le hr (i := fun a : p.1 => eA.symm a)
    (j := fun b : p.2 => eB.symm b) (eA.symm.injective.comp Subtype.val_injective)
    (eB.symm.injective.comp Subtype.val_injective) (hasSum_relabel eA eB hψ)
  simp only [Prod.map_apply, Equiv.apply_symm_apply] at h
  exact h

lemma IsState.relabel {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsState ρ) (eA : α' ≃ α)
    (eB : β' ≃ β) : IsState (relabel eA eB ρ) :=
  ⟨hρ.1.submatrix _, (eA.prodCongr eB).hasSum_iff.mpr hρ.2⟩

variable [Countable α] [Countable β] [Countable α'] [Countable β']

lemma Represents.relabel {μ : Measure (α × β → ℂ)} {ρ : Matrix (α × β) (α × β) ℂ}
    (h : Represents μ ρ) (eA : α' ≃ α) (eB : β' ≃ β) :
    Represents (μ.map fun ψ p => ψ (Prod.map eA eB p)) (relabel eA eB ρ) := by
  have := h.prob
  have hT : Measurable fun (ψ : α × β → ℂ) (p : α' × β') => ψ (Prod.map eA eB p) := by fun_prop
  refine ⟨(Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance, ?_,
    fun p q => ?_⟩
  · rw [ae_map_iff hT.aemeasurable measurableSet_unit]
    exact h.unit.mono fun ψ hψ => hasSum_relabel eA eB hψ
  · rw [integral_map hT.aemeasurable (by fun_prop)]
    exact h.barycenter _ _

lemma formationRoof_relabel_le (eA : α' ≃ α) (eB : β' ≃ β) (ρ : Matrix (α × β) (α × β) ℂ) :
    formationRoof (relabel eA eB ρ) ≤ formationRoof ρ := by
  refine le_iInf₂ fun μ h => ?_
  have hT : Measurable fun (ψ : α × β → ℂ) (p : α' × β') => ψ (Prod.map eA eB p) := by fun_prop
  refine (formationRoof_le (h.relabel eA eB)).trans ((lintegral_map_le _ hT.aemeasurable).trans ?_)
  exact lintegral_mono_ae (h.unit.mono fun ψ hψ =>
    entropy_comp_le eA.injective eB.injective hψ (hasSum_relabel eA eB hψ))

/-- The measure convex roof does not depend on the names of the local bases. -/
theorem formationRoof_relabel (eA : α' ≃ α) (eB : β' ≃ β) (ρ : Matrix (α × β) (α × β) ℂ) :
    formationRoof (relabel eA eB ρ) = formationRoof ρ := by
  refine le_antisymm (formationRoof_relabel_le eA eB ρ) ?_
  have h := formationRoof_relabel_le eA.symm eB.symm (relabel eA eB ρ)
  rwa [relabel_symm] at h

lemma normRoof_le_relabel (hr : 1 ≤ r) (eA : α' ≃ α) (eB : β' ≃ β)
    (ρ : Matrix (α × β) (α × β) ℂ) : normRoof r ρ ≤ normRoof r (relabel eA eB ρ) := by
  refine iSup₂_le fun μ h => ?_
  have hT : Measurable fun (ψ : α × β → ℂ) (p : α' × β') => ψ (Prod.map eA eB p) := by fun_prop
  have h1 : ∫⁻ φ, stateNorm r (traceRight (pureProj φ))
        ∂(μ.map fun (ψ : α × β → ℂ) (p : α' × β') => ψ (Prod.map eA eB p)) =
      ∫⁻ ψ, stateNorm r (traceRight (pureProj fun p => ψ (Prod.map eA eB p))) ∂μ :=
    lintegral_map' ((h.relabel eA eB).aemeasurable_stateNorm hr) hT.aemeasurable
  refine le_trans ?_ (le_normRoof (h.relabel eA eB))
  rw [h1]
  exact lintegral_mono_ae (h.unit.mono fun ψ hψ => stateNorm_le_relabel hr eA eB hψ)

/-- The norm roof does not depend on the names of the local bases. -/
theorem normRoof_relabel (hr : 1 ≤ r) (eA : α' ≃ α) (eB : β' ≃ β)
    (ρ : Matrix (α × β) (α × β) ℂ) : normRoof r (relabel eA eB ρ) = normRoof r ρ := by
  refine le_antisymm ?_ (normRoof_le_relabel hr eA eB ρ)
  have h := normRoof_le_relabel hr eA.symm eB.symm (relabel eA eB ρ)
  rwa [relabel_symm] at h

lemma IsState.tensor {ρ : Matrix (α × β) (α × β) ℂ} {σ : Matrix (α' × β') (α' × β') ℂ}
    (hρ : IsState ρ) (hσ : IsState σ) : IsState (bipartiteTensor ρ σ) := by
  obtain ⟨μ, hμ⟩ := exists_represents hρ
  obtain ⟨ν, hν⟩ := exists_represents hσ
  exact (hμ.tensor hν).isState

end Relabel

/-! ### Powers -/

section Powers

variable {α β α' β' : Type*} {r : ℝ≥0∞}

lemma tensorPower_zero (ρ : Matrix (α × β) (α × β) ℂ) :
    tensorPower ρ 0 = pureProj fun _ => 1 := by
  ext p q
  simp [tensorPower, pureProj]

lemma tensorPower_succ (ρ : Matrix (α × β) (α × β) ℂ) (n : ℕ) :
    relabel (Fin.consEquiv fun _ : Fin (n + 1) => α) (Fin.consEquiv fun _ : Fin (n + 1) => β)
      (tensorPower ρ (n + 1)) = bipartiteTensor ρ (tensorPower ρ n) := by
  ext p q
  simp [relabel, tensorPower, bipartiteTensor, Fin.prod_univ_succ, Fin.consEquiv]

/-- The power of a product is the product of the powers, after a renaming of the local bases. -/
lemma tensorPower_tensor (ρ : Matrix (α × β) (α × β) ℂ) (σ : Matrix (α' × β') (α' × β') ℂ) (n : ℕ) :
    relabel (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => α) fun _ => α').symm
      (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => β) fun _ => β').symm
      (tensorPower (bipartiteTensor ρ σ) n) =
      bipartiteTensor (tensorPower ρ n) (tensorPower σ n) := by
  ext p q
  simp [relabel, tensorPower, bipartiteTensor, Finset.prod_mul_distrib,
    Equiv.arrowProdEquivProdArrow]

lemma hasSum_unit_zero : HasSum (fun p : (Fin 0 → α) × (Fin 0 → β) => ‖(1 : ℂ)‖ ^ 2) 1 := by
  let _ : Unique ((Fin 0 → α) × (Fin 0 → β)) :=
    ⟨⟨(Fin.elim0, Fin.elim0)⟩, fun _ => Subsingleton.elim _ _⟩
  have h := hasSum_unique fun _ : (Fin 0 → α) × (Fin 0 → β) => ‖(1 : ℂ)‖ ^ 2
  simpa using h

variable [Countable α] [Countable β] [Countable α'] [Countable β']

lemma IsState.tensorPower {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsState ρ) (n : ℕ) :
    IsState (tensorPower ρ n) := by
  induction n with
  | zero =>
    rw [tensorPower_zero]
    exact (represents_dirac hasSum_unit_zero).isState
  | succ n ih =>
    have h := (hρ.tensor ih).relabel (Fin.consEquiv fun _ : Fin (n + 1) => α).symm
      (Fin.consEquiv fun _ : Fin (n + 1) => β).symm
    rwa [← tensorPower_succ, relabel_symm] at h

lemma formationRoof_tensorPower_zero (ρ : Matrix (α × β) (α × β) ℂ) :
    formationRoof (tensorPower ρ 0) = 0 := by
  classical
  refine le_antisymm ?_ zero_le'
  rw [tensorPower_zero]
  refine (formationRoof_le (represents_dirac hasSum_unit_zero)).trans ?_
  rw [lintegral_dirac, entropy_eq_iSup hasSum_unit_zero]
  refine iSup_le fun p => (ENNReal.ofReal_eq_zero.mpr ?_).le
  refine (homEntropy_le_diag (ptraceR_pureProj_posSemidef' _)).trans (le_of_eq ?_)
  rcases isEmpty_or_nonempty p.1 with h | ⟨⟨a⟩⟩
  · simp
  · have : Unique p.1 := ⟨⟨a⟩, fun b => Subsingleton.elim _ _⟩
    simp

/-- **`E_F^c(ρ^{⊗n}) = n E_F^c(ρ)`** for a state with a local qubit. -/
theorem formationRoof_tensorPower [Fintype α] (hVuong : VuongTwoRowCompression)
    (hα : Fintype.card α ≤ 2) {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsState ρ) (n : ℕ) :
    formationRoof (tensorPower ρ n) = n * formationRoof ρ := by
  induction n with
  | zero => rw [formationRoof_tensorPower_zero]; simp
  | succ n ih =>
    rw [← formationRoof_relabel (Fin.consEquiv fun _ : Fin (n + 1) => α)
      (Fin.consEquiv fun _ : Fin (n + 1) => β), tensorPower_succ,
      formationRoof_tensor hVuong hα hρ (hρ.tensorPower n), ih]
    push_cast
    ring

/-- The step of (B.7): `E_F^c(ρ^{⊗n} ⊗ τ) = n E_F^c(ρ) + E_F^c(τ)`. -/
theorem formationRoof_tensorPower_tensor [Fintype α] (hVuong : VuongTwoRowCompression)
    (hα : Fintype.card α ≤ 2) {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsState ρ)
    {τ : Matrix (α' × β') (α' × β') ℂ} (hτ : IsState τ) (n : ℕ) :
    formationRoof (bipartiteTensor (tensorPower ρ n) τ) = n * formationRoof ρ + formationRoof τ := by
  induction n with
  | zero =>
    have h : relabel (Equiv.uniqueProd α' (Fin 0 → α)).symm (Equiv.uniqueProd β' (Fin 0 → β)).symm
        (bipartiteTensor (tensorPower ρ 0) τ) = τ := by
      ext p q
      simp [relabel, bipartiteTensor, tensorPower]
    rw [← formationRoof_relabel (Equiv.uniqueProd α' (Fin 0 → α)).symm
      (Equiv.uniqueProd β' (Fin 0 → β)).symm, h]
    simp
  | succ n ih =>
    let cA := Fin.consEquiv fun _ : Fin (n + 1) => α
    let cB := Fin.consEquiv fun _ : Fin (n + 1) => β
    let eA := (Equiv.prodAssoc α (Fin n → α) α').symm.trans (cA.prodCongr (Equiv.refl α'))
    let eB := (Equiv.prodAssoc β (Fin n → β) β').symm.trans (cB.prodCongr (Equiv.refl β'))
    have h : relabel eA eB (bipartiteTensor (tensorPower ρ (n + 1)) τ) =
        bipartiteTensor ρ (bipartiteTensor (tensorPower ρ n) τ) := by
      ext p q
      have h1 := congrFun (congrFun (tensorPower_succ ρ n) ((p.1.1, p.1.2.1), (p.2.1, p.2.2.1)))
        ((q.1.1, q.1.2.1), (q.2.1, q.2.2.1))
      change tensorPower ρ (n + 1) (cA (p.1.1, p.1.2.1), cB (p.2.1, p.2.2.1))
        (cA (q.1.1, q.1.2.1), cB (q.2.1, q.2.2.1)) * τ (p.1.2.2, p.2.2.2) (q.1.2.2, q.2.2.2) = _
      change tensorPower ρ (n + 1) (cA (p.1.1, p.1.2.1), cB (p.2.1, p.2.2.1))
        (cA (q.1.1, q.1.2.1), cB (q.2.1, q.2.2.1)) = _ at h1
      rw [h1]
      simp only [bipartiteTensor]
      ring
    rw [← formationRoof_relabel eA eB, h,
      formationRoof_tensor hVuong hα hρ ((hρ.tensorPower n).tensor hτ), ih]
    push_cast
    ring

/-- **Equation (B.7):** `E_F^c((ρ ⊗ σ)^{⊗n}) = n E_F^c(ρ) + E_F^c(σ^{⊗n})`. -/
theorem formationRoof_tensorPower_mul [Fintype α] (hVuong : VuongTwoRowCompression)
    (hα : Fintype.card α ≤ 2) {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsState ρ)
    {σ : Matrix (α' × β') (α' × β') ℂ} (hσ : IsState σ) (n : ℕ) :
    formationRoof (tensorPower (bipartiteTensor ρ σ) n) =
      n * formationRoof ρ + formationRoof (tensorPower σ n) := by
  rw [← formationRoof_relabel (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => α) fun _ => α').symm
    (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => β) fun _ => β').symm, tensorPower_tensor,
    formationRoof_tensorPower_tensor hVuong hα hρ (hσ.tensorPower n)]

lemma one_le_normRoof_tensorPower_zero (hr : 1 ≤ r) (ρ : Matrix (α × β) (α × β) ℂ) :
    1 ≤ normRoof r (tensorPower ρ 0) := by
  rw [tensorPower_zero]
  have h := represents_dirac (hasSum_unit_zero (α := α) (β := β))
  refine le_trans ?_ (le_normRoof (r := r) h)
  have h1 : (1 : ℝ≥0∞) ≤ stateNorm r (traceRight (pureProj fun _ : (Fin 0 → α) × (Fin 0 → β) => 1)) := by
    refine le_trans ?_ (ofReal_pureNorm_comp_le hr (i := fun _ : Unit => (Fin.elim0 : Fin 0 → α))
      (j := fun _ : Unit => (Fin.elim0 : Fin 0 → β)) (Function.injective_of_subsingleton _)
      (Function.injective_of_subsingleton _) hasSum_unit_zero)
    rw [ENNReal.one_le_ofReal]
    have h2 : ptraceR (pureProj fun _ : Unit × Unit => (1 : ℂ)) =
        Matrix.diagonal fun _ : Unit => ((1 : ℝ) : ℂ) := by
      ext a b
      simp [ptraceR, pureProj, Matrix.diagonal]
    rw [pureNorm, h2]
    by_cases htop : r = ⊤
    · rw [htop, matNorm_top]
      exact le_schattenInftyNorm_diagonal (d := fun _ : Unit => (1 : ℝ)) (fun _ => zero_le_one) ()
    · simp only [matNorm, if_neg htop]
      rw [schattenNorm_diagonal (d := fun _ : Unit => (1 : ℝ)) (fun _ => zero_le_one)
        (by simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top htop).mpr hr)]
      simp
  rw [lintegral_dirac]
  exact h1

/-- **`L_r(ρ^{⊗n}) = L_r(ρ) ^ n`** for a state with a local qubit. -/
theorem normRoof_tensorPower [Fintype α] (hVuong : VuongTwoRowCompression)
    (hα : Fintype.card α ≤ 2) (hr : 1 ≤ r) {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsState ρ) (n : ℕ) :
    normRoof r (tensorPower ρ n) = normRoof r ρ ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact le_antisymm (normRoof_le_one hr _) (one_le_normRoof_tensorPower_zero hr ρ)
  | succ n ih =>
    rw [← normRoof_relabel hr (Fin.consEquiv fun _ : Fin (n + 1) => α)
      (Fin.consEquiv fun _ : Fin (n + 1) => β), tensorPower_succ,
      normRoof_tensor hVuong hα hr hρ (hρ.tensorPower n), ih, pow_succ']

end Powers

end QubitAdditivity
