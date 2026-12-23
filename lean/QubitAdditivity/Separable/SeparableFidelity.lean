/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import QubitAdditivity.Separable.Exponent

/-!
# The best fidelity with separable states

The supremum of the squared fidelities of `ρ` with separable states is `L_∞(ρ)`. So it is
multiplicative for a state with a local qubit (Appendix B.3).
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder ENNReal
open MeasureTheory

variable {α β α' β' : Type} [Countable α] [Countable β] [Countable α'] [Countable β']

/-- `v` is a product vector `a ⊗ b`. -/
def IsProductVec {σ κ : Type*} (v : σ × κ → ℂ) : Prop :=
  ∃ (a : σ → ℂ) (b : κ → ℂ), ∀ p, v p = a p.1 * b p.2

/-- A separable state: the barycenter of a probability measure on product unit vectors. These are
exactly the limits of convex combinations of product states (Holevo, Shirokov and Werner 2005). -/
def IsSeparableState (ω : Matrix (α × β) (α × β) ℂ) : Prop :=
  ∃ μ, Represents μ ω ∧ ∀ᵐ ψ ∂μ, IsProductVec ψ

/-- The supremal squared fidelity of `ρ` with separable states. -/
noncomputable def separableFidelity (ρ : Matrix (α × β) (α × β) ℂ) : ℝ≥0∞ :=
  ⨆ (ω : Matrix (α × β) (α × β) ℂ) (_ : IsSeparableState ω), squaredFidelity ρ ω

/-! ### Upper bound -/

section Upper

lemma IsProductVec.smul {σ κ : Type*} {v : σ × κ → ℂ} (h : IsProductVec v) (c : ℂ) :
    IsProductVec (c • v) := by
  obtain ⟨a, b, hab⟩ := h
  exact ⟨c • a, b, fun p => by simp [hab p, mul_assoc]⟩

/-- A finite block of a separable state is a finite mean of product vectors. -/
lemma exists_product_ensemble {ω : Matrix (α × β) (α × β) ℂ} (hω : IsSeparableState ω) (s : Finset α)
    (u : Finset β) : ∃ (m : ℕ) (v : Fin m → s × u → ℂ), (∀ l, IsProductVec (v l)) ∧
      ∀ p q, ∑ l, v l p * star (v l q) = ω (p.1, p.2) (q.1, q.2) := by
  classical
  obtain ⟨μ, hμ, hprod⟩ := hω
  have := hμ.prob
  let g : (s × u → ℂ) → ℝ := fun v => if IsProductVec v then 0 else ∑ p, ‖v p‖ ^ 2
  have hg : ∀ (a : ℝ) (v : s × u → ℂ), 0 ≤ a → g ((Real.sqrt a : ℂ) • v) = a * g v := by
    intro a v ha
    by_cases hv : IsProductVec v
    · simp only [g, if_pos hv, if_pos (hv.smul _), mul_zero]
    · rcases ha.eq_or_lt with rfl | ha
      · have h1 : IsProductVec (((Real.sqrt 0 : ℝ) : ℂ) • v) := ⟨0, 0, fun p => by simp⟩
        simp only [g, if_pos h1, zero_mul]
      · have h0 : ((Real.sqrt a : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast (Real.sqrt_pos.mpr ha).ne'
        have h1 : ¬IsProductVec (((Real.sqrt a : ℝ) : ℂ) • v) := fun h => hv (by
          have h2 := h.smul ((Real.sqrt a : ℝ) : ℂ)⁻¹
          rwa [smul_smul, inv_mul_cancel₀ h0, one_smul] at h2)
        simp only [g, if_neg h1, if_neg hv, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow,
          Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg a), Real.sq_sqrt ha.le]
        rw [Finset.mul_sum]
  have hzero : (fun ψ : α × β → ℂ => g fun p => ψ (p.1, p.2)) =ᵐ[μ] fun _ => 0 := by
    filter_upwards [hprod] with ψ hψ
    obtain ⟨a, b, hab⟩ := hψ
    exact if_pos ⟨fun x => a x, fun x => b x, fun p => hab (p.1, p.2)⟩
  obtain ⟨m, v, hv1, hv2⟩ := exists_finite_ensemble (μ := μ)
    (X := fun ψ (q : s × u) => ψ (q.1, q.2)) (fun a b => hμ.integrable (by fun_prop)) (g := g) hg
    ((integrable_zero _ _ _).congr hzero.symm)
  refine ⟨m, v, fun l => ?_, fun p q => by rw [hv1]; exact hμ.barycenter _ _⟩
  rw [integral_congr_ae hzero, integral_zero] at hv2
  have hg0 : ∀ v, 0 ≤ g v := by
    intro v
    by_cases h : IsProductVec v
    · simp [g, h]
    · simp only [g, if_neg h]
      exact Finset.sum_nonneg fun p _ => sq_nonneg _
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun l _ => hg0 (v l)).mp hv2 l (Finset.mem_univ l)
  by_contra h
  simp only [g, if_neg h] at h1
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun p _ => sq_nonneg _).mp h1
  exact h ⟨0, 0, fun p => by simpa using h2 p (Finset.mem_univ p)⟩

omit [Countable α] [Countable β] in
lemma sum_block_diag_le {ω : Matrix (α × β) (α × β) ℂ} (hω : IsState ω) (s : Finset α)
    (u : Finset β) : ∑ p : s × u, (ω (p.1, p.2) (p.1, p.2)).re ≤ 1 := by
  have h1 := sum_le_hasSum (s ×ˢ u)
    (fun p _ => (Complex.le_def.mp (hω.1.diag_nonneg (i := p))).1) (Complex.hasSum_re hω.2)
  rw [Finset.sum_product, ← Finset.sum_coe_sort s] at h1
  rw [Fintype.sum_prod_type]
  refine le_trans (le_of_eq ?_) h1
  exact Finset.sum_congr rfl fun a _ => by rw [← Finset.sum_coe_sort u]

theorem squaredFidelity_le_of_isSeparableState {ρ ω : Matrix (α × β) (α × β) ℂ} (hρ : IsState ρ)
    (hω : IsSeparableState ω) : squaredFidelity ρ ω ≤ normRoof ⊤ ρ := by
  have hω' : IsState ω := hω.choose_spec.1.isState
  have h := squaredFidelity_le_of_blocks hρ hω'.1 (Complex.hasSum_re hω'.2).summable (k := 1)
    (fun s u => by
      obtain ⟨m, v, hprod, hv⟩ := exists_product_ensemble hω s u
      refine ⟨Fin m, v, fun p q => by rw [← hv p q]; exact hasSum_fintype _, fun F => ?_,
        fun l => ?_⟩
      · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F)
          fun l _ _ => Finset.sum_nonneg fun p _ => sq_nonneg _) ?_
        rw [Finset.sum_comm]
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun p _ => ?_)) (sum_block_diag_le hω' s u)
        rw [← hv p p, Complex.re_sum]
        exact Finset.sum_congr rfl fun l _ => by rw [mul_star_re, Complex.ofReal_re]
      · obtain ⟨a, b, hab⟩ := hprod l
        exact ⟨fun _ => a, fun _ => b, fun p => by simpa using hab p⟩) zero_le_one le_rfl
  simpa [dilutionOrder_one] using h

end Upper

/-! ### Lower bound -/

section Lower

omit [Countable α] [Countable β] in
/-- A Schmidt vector with one term is a product unit vector. -/
lemma schmidtVec_one {s : Fin 1 → ℝ} {T : Finset (Fin 1)} {e : Fin 1 → α → ℂ} {f : Fin 1 → β → ℂ}
    (hsT : ∀ i ∉ T, s i = 0) (hs : ∑ i, s i ^ 2 = 1) (he : IsPartialBasis T e)
    (hf : IsPartialBasis T f) : IsProductVec (schmidtVec s e f) ∧
      HasSum (fun p => ‖schmidtVec s e f p‖ ^ 2) 1 := by
  rw [Fin.sum_univ_one] at hs
  have h0 : (0 : Fin 1) ∈ T := by
    by_contra h
    rw [hsT 0 h] at hs
    norm_num at hs
  have h1 : ∀ p, schmidtVec s e f p = (s 0 : ℂ) * (e 0 p.1 * f 0 p.2) := fun p => by
    rw [schmidtVec, Fin.sum_univ_one]
  refine ⟨⟨fun a => (s 0 : ℂ) * e 0 a, f 0, fun p => by rw [h1, mul_assoc]⟩, ?_⟩
  have h2 := he 0 0
  have h3 := hf 0 0
  rw [if_pos ⟨rfl, h0⟩] at h2 h3
  have h4 := hasSum_mul_tsum h2.summable h3
  rw [h2.tsum_eq, mul_one] at h4
  have h5 := Complex.hasSum_re (h4.mul_left ((s 0 ^ 2 : ℝ) : ℂ))
  rw [hs, Complex.ofReal_one, mul_one, Complex.one_re] at h5
  refine h5.congr_fun fun p => ?_
  rw [h1, one_mul, show e 0 p.1 * star (e 0 p.1) * (f 0 p.2 * star (f 0 p.2)) =
    (e 0 p.1 * f 0 p.2) * star (e 0 p.1 * f 0 p.2) by rw [star_mul']; ring, mul_star_re,
    Complex.ofReal_re, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, hs, one_mul]

lemma isSeparableState_mixture {m : ℕ} {q : Fin m → ℝ} (hq0 : ∀ l, 0 ≤ q l) (hq1 : ∑ l, q l = 1)
    {φ : Fin m → α × β → ℂ} (hφ : ∀ l, HasSum (fun p => ‖φ l p‖ ^ 2) 1)
    (hprod : ∀ l, IsProductVec (φ l)) :
    IsSeparableState fun p p' => ∑ l, (q l : ℂ) * (φ l p * star (φ l p')) := by
  refine ⟨_, represents_mixture hq0 hq1 fun l => represents_dirac (hφ l), ?_⟩
  rw [ae_iff, Measure.finsetSum_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [Measure.smul_apply, Measure.dirac_apply, Set.indicator_of_notMem, smul_zero]
  exact fun h => h (hprod l)

theorem normRoof_top_le_separableFidelity {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsState ρ) :
    normRoof ⊤ ρ ≤ separableFidelity ρ := by
  classical
  refine iSup₂_le fun μ hμ => ?_
  rw [lintegral_stateNorm_eq le_top hμ]
  refine iSup_le fun p => ?_
  have := hμ.prob
  obtain ⟨m, v, hv1, hv2⟩ := exists_finite_ensemble (μ := μ)
    (X := fun ψ (q : p.1 × p.2) => ψ (q.1, q.2)) (fun a b => hμ.integrable (by fun_prop))
    (g := pureNorm ⊤) (fun a v ha => pureNorm_sqrt_smul le_top a v ha)
    (hμ.integrable (continuous_blockNorm le_top p.1 p.2))
  have hv : ∀ a b, ∑ l, v l a * star (v l b) = ρ (a.1, a.2) (b.1, b.2) :=
    fun a b => by rw [hv1]; exact hμ.barycenter _ _
  choose T hT htop _ using fun l => exists_dyadic_sets (ptraceR_pureProj_posSemidef' (v l))
  have h1 : ∫ ψ, blockNorm ⊤ p.1 p.2 ψ ∂μ ≤
      ∑ l, ∑ x ∈ T l 0, hermEigenvalues (ptraceR (pureProj (v l))) x :=
    le_trans (le_of_eq hv2.symm) (Finset.sum_le_sum fun l _ => htop l)
  refine (ENNReal.ofReal_le_ofReal h1).trans ?_
  rcases (Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) => Finset.sum_nonneg fun x
    (_ : x ∈ T l 0) => hermEigenvalues_nonneg (ptraceR_pureProj_posSemidef' (v l)) x).eq_or_lt
    with hZ | hZ
  · rw [← hZ, ENNReal.ofReal_zero]
    exact zero_le
  obtain ⟨q, s, T', e, f, hq0, hq1, hsT, hs1, he, hf, hle⟩ :=
    exists_mixture_le_squaredFidelity (k := 1) hρ Subtype.val_injective Subtype.val_injective v hv
      (fun l => T l 0) (fun l => by simpa using hT l 0) hZ
  have h2 := fun l => schmidtVec_one (hsT l) (hs1 l) (he l) (hf l)
  exact hle.trans (le_iSup₂ (f := fun ω (_ : IsSeparableState ω) => squaredFidelity ρ ω) _
    (isSeparableState_mixture hq0 hq1 (fun l => (h2 l).2) fun l => (h2 l).1))

end Lower

/-- **The best squared fidelity with separable states is `L_∞(ρ)`.** -/
theorem separableFidelity_eq {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsState ρ) :
    separableFidelity ρ = normRoof ⊤ ρ :=
  le_antisymm (iSup₂_le fun _ hω => squaredFidelity_le_of_isSeparableState hρ hω)
    (normRoof_top_le_separableFidelity hρ)

/-- **The best squared fidelity with separable states is multiplicative** for a state `ρ` with a local
qubit and every state `σ`. -/
theorem separableFidelity_tensor [Fintype α] (hVuong : VuongTwoRowCompression)
    (hα : Fintype.card α ≤ 2) {ρ : Matrix (α × β) (α × β) ℂ} {σ : Matrix (α' × β') (α' × β') ℂ}
    (hρ : IsState ρ) (hσ : IsState σ) :
    separableFidelity (bipartiteTensor ρ σ) = separableFidelity ρ * separableFidelity σ := by
  rw [separableFidelity_eq hρ, separableFidelity_eq hσ, separableFidelity_eq (hρ.tensor hσ),
    normRoof_tensor hVuong hα le_top hρ hσ]

lemma separableFidelity_toReal_pos {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsState ρ) :
    0 < (separableFidelity ρ).toReal := by
  rw [separableFidelity_eq hρ, ← dilutionOrder_one]
  exact roofValue_pos hρ zero_le_one le_rfl

/-- **The negative logarithm of the best squared fidelity with separable states is additive** for a
state `ρ` with a local qubit and every state `σ`. -/
theorem neg_log_separableFidelity_tensor [Fintype α] (hVuong : VuongTwoRowCompression)
    (hα : Fintype.card α ≤ 2) {ρ : Matrix (α × β) (α × β) ℂ} {σ : Matrix (α' × β') (α' × β') ℂ}
    (hρ : IsState ρ) (hσ : IsState σ) :
    -Real.log (separableFidelity (bipartiteTensor ρ σ)).toReal =
      -Real.log (separableFidelity ρ).toReal + -Real.log (separableFidelity σ).toReal := by
  rw [separableFidelity_tensor hVuong hα hρ hσ, ENNReal.toReal_mul,
    Real.log_mul (separableFidelity_toReal_pos hρ).ne' (separableFidelity_toReal_pos hσ).ne', neg_add]

/-- For finite-dimensional spaces it is the maximum `sepFidelity` of `Core`, over finite mixtures of
product states and with the fidelity `‖√ρ √ω‖₁²`. -/
theorem separableFidelity_eq_ofReal {dA dB : ℕ} {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    (hρ : IsDensityMatrix ρ) : separableFidelity ρ = ENNReal.ofReal (sepFidelity ρ) := by
  have hρ' : IsState ρ := ⟨hρ.1, by rw [← hρ.2]; exact hasSum_fintype _⟩
  rw [separableFidelity_eq hρ', normRoof_eq_ofReal le_top hρ,
    sec7_concave_roof_duality_and_fidelity.2.2.1 dA dB ρ hρ, finiteNormRoof, if_pos rfl]

/-- Without entanglement the protocols of dilution reach the fidelity of the separable states. -/
theorem dilutionFidelity_one {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsState ρ) (n : ℕ) :
    dilutionFidelity ρ n 1 = separableFidelity (tensorPower ρ n) := by
  rw [separableFidelity_eq (hρ.tensorPower n)]
  refine le_antisymm ?_ (normRoof_top_le hρ n)
  simpa [dilutionOrder_one] using dilutionFidelity_le hρ n 1 zero_le_one le_rfl

end QubitAdditivity
