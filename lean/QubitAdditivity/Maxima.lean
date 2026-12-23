/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import QubitAdditivity.MaxChannelFormation
public import QubitAdditivity.WernerHolevoSharpness
public import QubitAdditivity.Separable.NormTensor

/-!
# The maxima are attained

The paper writes `max` for the roofs `L_r`, for the separable fidelity `F_sep` and for the one-copy
formula `max_ψ E_F((N ⊗ I)(ψ))`. The definitions in `Core` are suprema. Here each supremum is shown to
be a maximum, and the infimum `E_F` to be a minimum. The file has also two short facts that stand in
the numbered theorems: `ν_r` is the supremum over all input states (Theorem 1.2), and the
Werner-Holevo channel has no Stinespring operator with an environment of dimension `2` (Theorem 1.8).
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder ENNReal Topology
open Filter

/-! ### Pure-state decompositions -/

section Decompositions

variable {ι : Type*} [Fintype ι]

lemma isCompact_setOf_isUnitVec : IsCompact {ψ : ι → ℂ | isUnitVec ψ} := by
  have hclosed : IsClosed {ψ : ι → ℂ | isUnitVec ψ} :=
    isClosed_eq (continuous_finsetSum _ fun p _ => (continuous_apply p).norm.pow 2) continuous_const
  refine Metric.isCompact_of_isClosed_isBounded hclosed ?_
  rw [Metric.isBounded_iff_subset_closedBall (0 : ι → ℂ)]
  refine ⟨1, fun ψ hψ => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro p
  have hsq : ‖ψ p‖ ^ 2 ≤ 1 := by
    rw [← show ∑ q, ‖ψ q‖ ^ 2 = 1 from hψ]
    exact Finset.single_le_sum (f := fun q => ‖ψ q‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ p)
  nlinarith [norm_nonneg (ψ p)]

/-- The point `(|ψ⟩⟨ψ|, g(ψ))`. -/
def graphPoint (g : (ι → ℂ) → ℝ) (ψ : ι → ℂ) : (ι × ι → ℂ) × ℝ :=
  (fun p => pureProj ψ p.1 p.2, g ψ)

/-- A point of the convex hull of the graph of `g` is a pure-state decomposition with its mean. -/
lemma exists_pureDecomp_of_mem_convexHull {g : (ι → ℂ) → ℝ} {x : (ι × ι → ℂ) × ℝ}
    (hx : x ∈ convexHull ℝ (graphPoint g '' {ψ | isUnitVec ψ})) :
    ∃ (k : ℕ) (t : Fin k → ℝ) (ψ : Fin k → ι → ℂ),
      IsPureDecomp (fun i j => x.1 (i, j)) k t ψ ∧ ∑ j, t j * g (ψ j) = x.2 := by
  rw [mem_convexHull_iff_exists_fintype] at hx
  obtain ⟨κ, _, w, z, hw0, hw1, hz, hsum⟩ := hx
  choose ψ hψ hψz using hz
  let e : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
  refine ⟨Fintype.card κ, fun j => w (e j), fun j => ψ (e j),
    ⟨fun j => hw0 _, ?_, fun j => hψ _, ?_⟩, ?_⟩
  · rw [e.sum_comp w, hw1]
  · rw [e.sum_comp fun l => (w l : ℂ) • pureProj (ψ l)]
    ext i j
    have h1 := congrFun (congrArg Prod.fst hsum) (i, j)
    simp only [← hψz, graphPoint, Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply,
      Complex.real_smul] at h1
    simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using h1
  · rw [e.sum_comp fun l => w l * g (ψ l)]
    have h1 := congrArg Prod.snd hsum
    simpa only [← hψz, graphPoint, Prod.snd_sum, Prod.smul_snd, smul_eq_mul] using h1

/-- **A continuous function has a best pure-state decomposition of every state.** -/
theorem exists_max_pureDecomp {g : (ι → ℂ) → ℝ} (hg : Continuous g) {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) :
    ∃ (k : ℕ) (t : Fin k → ℝ) (ψ : Fin k → ι → ℂ), IsPureDecomp ρ k t ψ ∧
      ∀ (k' : ℕ) (t' : Fin k' → ℝ) (ψ' : Fin k' → ι → ℂ), IsPureDecomp ρ k' t' ψ' →
        ∑ j, t' j * g (ψ' j) ≤ ∑ j, t j * g (ψ j) := by
  classical
  have hφ : Continuous (graphPoint g) := by
    refine Continuous.prodMk (continuous_pi fun p => ?_) hg
    simp only [pureProj]
    fun_prop
  have hC : IsCompact (convexHull ℝ (graphPoint g '' {ψ | isUnitVec ψ})) :=
    isCompact_convexHull_finDim (isCompact_setOf_isUnitVec.image hφ)
  have hmem : ∀ (k : ℕ) (t : Fin k → ℝ) (ψ : Fin k → ι → ℂ), IsPureDecomp ρ k t ψ →
      ((fun p : ι × ι => ρ p.1 p.2), ∑ j, t j * g (ψ j)) ∈
        convexHull ℝ (graphPoint g '' {ψ | isUnitVec ψ}) := by
    rintro k t ψ ⟨h0, h1, hu, hsum⟩
    have h := (convex_convexHull ℝ (graphPoint g '' {ψ | isUnitVec ψ})).sum_mem
      (t := Finset.univ) (w := t) (z := fun j => graphPoint g (ψ j)) (fun j _ => h0 j) h1
      (fun j _ => subset_convexHull ℝ _ ⟨ψ j, hu j, rfl⟩)
    convert h using 1
    refine Prod.ext (funext fun p => ?_) ?_
    · simp only [← hsum, graphPoint, Matrix.sum_apply, Matrix.smul_apply, Prod.fst_sum,
        Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    · simp only [graphPoint, Prod.snd_sum, Prod.smul_snd, smul_eq_mul]
  obtain ⟨k0, t0, ψ0, h0⟩ := exists_pureDecomp_of_isDensityMatrix hρ
  have hF : IsCompact (convexHull ℝ (graphPoint g '' {ψ | isUnitVec ψ}) ∩
      {x | x.1 = fun p : ι × ι => ρ p.1 p.2}) :=
    hC.inter_right (isClosed_eq continuous_fst continuous_const)
  obtain ⟨x, ⟨hxC, hx1⟩, hmax⟩ :=
    hF.exists_isMaxOn ⟨_, hmem _ _ _ h0, rfl⟩ continuous_snd.continuousOn
  obtain ⟨k, t, ψ, hdec, hval⟩ := exists_pureDecomp_of_mem_convexHull hxC
  have hx2 : (fun i j => x.1 (i, j)) = ρ := by
    rw [show x.1 = fun p : ι × ι => ρ p.1 p.2 from hx1]
  rw [hx2] at hdec
  refine ⟨k, t, ψ, hdec, fun k' t' ψ' h' => ?_⟩
  rw [hval]
  exact hmax ⟨hmem _ _ _ h', rfl⟩

end Decompositions

/-! ### The roofs -/

section Roofs

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  {ρ : Matrix (α × β) (α × β) ℂ}

theorem isGreatest_finiteNormRoof {r : ℝ≥0∞} (hr : 1 ≤ r) (hρ : IsDensityMatrix ρ) :
    IsGreatest (ensembleNorms r ρ) (finiteNormRoof r ρ) := by
  obtain ⟨k, t, ψ, hdec, hmax⟩ := exists_max_pureDecomp (continuous_pureNorm (α := α) (β := β) hr) hρ
  have h : IsGreatest (ensembleNorms r ρ) (∑ j, t j * pureNorm r (ψ j)) :=
    ⟨⟨k, t, ψ, hdec, rfl⟩, by rintro x ⟨k', t', ψ', h', rfl⟩; exact hmax k' t' ψ' h'⟩
  rwa [finiteNormRoof_eq, h.csSup_eq]

/-- **`L_r(ρ)` is a maximum**, `1 ≤ r < ∞`. -/
theorem isGreatest_concaveRoofL {r : ℝ} (hr : 1 ≤ r) (hρ : IsDensityMatrix ρ) :
    IsGreatest { v : ℝ | ∃ (k : ℕ) (t : Fin k → ℝ) (ψ : Fin k → α × β → ℂ), IsPureDecomp ρ k t ψ ∧
      v = ∑ j, t j * schattenNorm r (ptraceR (pureProj (ψ j))) } (concaveRoofL r ρ) := by
  have h0 : (0 : ℝ) ≤ r := by linarith
  have h := isGreatest_finiteNormRoof (r := ENNReal.ofReal r) (by simpa using hr) hρ
  simpa only [ensembleNorms, pureNorm, matNorm_ofReal h0, finiteNormRoof, if_neg ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal h0] using h

/-- **`L_∞(ρ)` is a maximum.** -/
theorem isGreatest_concaveRoofLInfty (hρ : IsDensityMatrix ρ) :
    IsGreatest { v : ℝ | ∃ (k : ℕ) (t : Fin k → ℝ) (ψ : Fin k → α × β → ℂ), IsPureDecomp ρ k t ψ ∧
      v = ∑ j, t j * schattenInftyNorm (ptraceR (pureProj (ψ j))) } (concaveRoofLInfty ρ) := by
  have h := isGreatest_finiteNormRoof (r := ⊤) le_top hρ
  simpa only [ensembleNorms, pureNorm, matNorm_top, finiteNormRoof, if_pos] using h

/-- **`E_F(ρ)` is a minimum.** -/
theorem isLeast_entanglementOfFormation (hρ : IsDensityMatrix ρ) :
    IsLeast { v : ℝ | ∃ (k : ℕ) (t : Fin k → ℝ) (ψ : Fin k → α × β → ℂ), IsPureDecomp ρ k t ψ ∧
      v = ∑ j, t j * vnEntropy (ptraceR (pureProj (ψ j))) } (entanglementOfFormation ρ) := by
  obtain ⟨k, t, ψ, hdec, hmax⟩ :=
    exists_max_pureDecomp (continuous_pureEnt (α := α) (β := β)).neg hρ
  have hval : ∀ (k' : ℕ) (t' : Fin k' → ℝ) (ψ' : Fin k' → α × β → ℂ), IsPureDecomp ρ k' t' ψ' →
      ∑ j, t' j * -pureEnt (ψ' j) = -∑ j, t' j * vnEntropy (ptraceR (pureProj (ψ' j))) := by
    intro k' t' ψ' h'
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [pureEnt_of_unit (h'.2.2.1 j), mul_neg]
  have h : IsLeast { v : ℝ | ∃ (k : ℕ) (t : Fin k → ℝ) (ψ : Fin k → α × β → ℂ),
      IsPureDecomp ρ k t ψ ∧ v = ∑ j, t j * vnEntropy (ptraceR (pureProj (ψ j))) }
      (∑ j, t j * vnEntropy (ptraceR (pureProj (ψ j)))) := by
    refine ⟨⟨k, t, ψ, hdec, rfl⟩, ?_⟩
    rintro x ⟨k', t', ψ', h', rfl⟩
    have h1 := hmax k' t' ψ' h'
    simp only [Pi.neg_apply] at h1
    rw [hval _ _ _ h', hval _ _ _ hdec] at h1
    linarith
  rwa [entanglementOfFormation, h.csInf_eq]

/-- **`F_sep(ρ)` is a maximum.** -/
theorem isGreatest_sepFidelity {dA dB : ℕ} {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    (hρ : IsDensityMatrix ρ) :
    IsGreatest { u : ℝ | ∃ τ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ,
      IsSeparable τ ∧ u = uhlmannSqFidelity ρ τ } (sepFidelity ρ) := by
  obtain ⟨k, t, ψ, hdec, hval⟩ := (isGreatest_concaveRoofLInfty hρ).1
  obtain ⟨τ, hτ, hle⟩ := exists_isSeparable_le_fidelity ρ hρ hdec
  have hEq : sepFidelity ρ = concaveRoofLInfty ρ :=
    sec7_concave_roof_duality_and_fidelity.2.2.1 dA dB ρ hρ
  have hub : sepFidelity ρ ∈ upperBounds { u : ℝ | ∃ τ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ,
      IsSeparable τ ∧ u = uhlmannSqFidelity ρ τ } := by
    rintro u ⟨τ', hτ', rfl⟩
    exact hEq ▸ sepFidelity_le_concaveRoofLInfty ρ τ' hρ hτ'
  refine ⟨⟨τ, hτ, le_antisymm ?_ (hub ⟨τ, hτ, rfl⟩)⟩, hub⟩
  rw [hEq, hval]
  exact hle

end Roofs

/-! ### The entanglement of formation is upper semicontinuous -/

section Semicontinuity

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  {ρ : Matrix (α × β) (α × β) ℂ}

/-- The largest entropy of a reduced state, up to a constant factor. -/
noncomputable def entropyBound (α : Type*) [Fintype α] : ℝ := (Fintype.card α : ℝ) * (Real.exp 1)⁻¹

lemma pureEnt_le_entropyBound (v : α × β → ℂ) :
    pureEnt v ≤ entropyBound α * ∑ p, ‖v p‖ ^ 2 := by
  set c := ∑ p, ‖v p‖ ^ 2 with hc
  have hc0 : 0 ≤ c := Finset.sum_nonneg fun _ _ => by positivity
  rcases hc0.eq_or_lt with h0 | hpos
  · have hv : v = ((0 : ℝ) : ℂ) • v := by
      funext p
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun p _ => by positivity).mp h0.symm p
        (Finset.mem_univ p)
      have h2 : v p = 0 := by simpa using h1
      simp [h2]
    rw [hv, pureEnt_smul, ← h0]
    simp
  · have hs : 0 < Real.sqrt c := Real.sqrt_pos.mpr hpos
    have hunit : isUnitVec (((Real.sqrt c)⁻¹ : ℂ) • v) := by
      unfold isUnitVec
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hs.le, mul_pow, ← Finset.mul_sum]
      rw [inv_pow, Real.sq_sqrt hc0, ← hc, inv_mul_cancel₀ hpos.ne']
    have hv : v = ((Real.sqrt c : ℝ) : ℂ) • (((Real.sqrt c)⁻¹ : ℂ) • v) := by
      rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast hs.ne'), one_smul]
    rw [hv, pureEnt_sqrt_smul c _ hc0, pureEnt_of_unit hunit, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (vnEntropy_le_card_div_exp (ptraceR_pureProj_posSemidef' _)) hc0

/-- An ensemble of `ρ` with any finite index type bounds `E_F(ρ)`. -/
lemma eof_le_sum_pureEnt_fintype (hρ : IsDensityMatrix ρ) {κ : Type*} [Fintype κ]
    (v : κ → α × β → ℂ) (hv : ∑ l, pureProj (v l) = ρ) :
    entanglementOfFormation ρ ≤ ∑ l, pureEnt (v l) := by
  let e : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
  have h := eof_le_sum_pureEnt hρ one_pos (fun j => v (e j)) fun i j => by
    rw [e.sum_comp fun l => v l i * star (v l j), Complex.ofReal_one, one_mul, ← hv, Matrix.sum_apply]
    rfl
  rwa [one_mul, e.sum_comp fun l => pureEnt (v l)] at h

/-- The columns of the root of a positive matrix are an ensemble for it. -/
lemma sum_pureProj_root {D : Matrix (α × β) (α × β) ℂ} (hD : D.PosSemidef) :
    ∑ l, pureProj (fun p => psdPower (1 / 2) D p l) = D := by
  have h1 : psdPower (1 / 2) D * (psdPower (1 / 2) D)ᴴ = D := by
    rw [(psdPower_isHermitian _ _).eq, psdPower_mul_psdPower]
    norm_num
    exact psdPower_one hD
  conv_rhs => rw [← h1]
  ext p q
  simp only [Matrix.sum_apply, Matrix.mul_apply, pureProj, Matrix.conjTranspose_apply]

/-- An ensemble of a part of `ρ` gives a bound for `E_F(ρ)`: the rest costs at most its trace times
a constant. -/
lemma eof_le_of_part (hρ : IsDensityMatrix ρ) {m : ℕ} (w : Fin m → α × β → ℂ)
    (h : (ρ - ∑ l, pureProj (w l)).PosSemidef) :
    entanglementOfFormation ρ ≤
      ∑ l, pureEnt (w l) + entropyBound α * (1 - ∑ l, ∑ p, ‖w l p‖ ^ 2) := by
  set D := ρ - ∑ l, pureProj (w l) with hDdef
  let z : Fin m ⊕ (α × β) → α × β → ℂ := Sum.elim w fun l p => psdPower (1 / 2) D p l
  have hz : ∑ l, pureProj (z l) = ρ := by
    rw [Fintype.sum_sum_type]
    simp only [z, Sum.elim_inl, Sum.elim_inr]
    rw [sum_pureProj_root h, hDdef, add_sub_cancel]
  refine (eof_le_sum_pureEnt_fintype hρ z hz).trans ?_
  rw [Fintype.sum_sum_type]
  simp only [z, Sum.elim_inl, Sum.elim_inr]
  have htr : ∀ u : α × β → ℂ, (pureProj u).trace.re = ∑ p, ‖u p‖ ^ 2 := fun u => by
    simp only [Matrix.trace, Matrix.diag, pureProj, mul_star_re, Complex.re_sum, Complex.ofReal_re]
  have hsum : ∑ l, ∑ p, ‖psdPower (1 / 2) D p l‖ ^ 2 = 1 - ∑ l, ∑ p, ‖w l p‖ ^ 2 := by
    have h1 := congrArg (fun M => (Matrix.trace M).re) (sum_pureProj_root h)
    simp only [Matrix.trace_sum, Complex.re_sum, htr] at h1
    rw [h1, hDdef, Matrix.trace_sub, hρ.2, Matrix.trace_sum, Complex.sub_re, Complex.one_re,
      Complex.re_sum]
    simp only [htr]
  gcongr
  rw [← hsum, Finset.mul_sum]
  exact Finset.sum_le_sum fun l _ => pureEnt_le_entropyBound _

/-- **`E_F` is upper semicontinuous on the states of a finite-dimensional space.** -/
theorem eventually_eof_lt {κ : Type*} {l : Filter κ} {R : κ → Matrix (α × β) (α × β) ℂ}
    (hR : ∀ᶠ k in l, IsDensityMatrix (R k)) (hρ : IsDensityMatrix ρ)
    (hlim : ∀ p q, Tendsto (fun k => R k p q) l (𝓝 (ρ p q))) {y : ℝ}
    (hy : entanglementOfFormation ρ < y) : ∀ᶠ k in l, entanglementOfFormation (R k) < y := by
  obtain ⟨m, t, ψ, hdec, hval⟩ := (isLeast_entanglementOfFormation hρ).1
  let v : Fin m → α × β → ℂ := fun j => ((Real.sqrt (t j) : ℝ) : ℂ) • ψ j
  have hv : ∑ j, pureProj (v j) = ρ := by
    rw [← hdec.2.2.2]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pureProj_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (hdec.1 j)]
  have hvE : ∑ j, pureEnt (v j) = entanglementOfFormation ρ := by
    rw [hval]
    exact Finset.sum_congr rfl fun j _ => by
      rw [pureEnt_sqrt_smul _ _ (hdec.1 j), pureEnt_of_unit (hdec.2.2.1 j)]
  have hv1 : ∑ j, ∑ p, ‖v j p‖ ^ 2 = 1 := by
    rw [← hdec.2.1]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [v, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, ← Finset.mul_sum]
    rw [Real.sq_sqrt (hdec.1 j), show ∑ p, ‖ψ j p‖ ^ 2 = 1 from hdec.2.2.1 j, mul_one]
  obtain ⟨_, hT, hGu⟩ := inverse_ensemble v hv
  set T := psdPower (-1) ρ
  let u : Fin m → α × β → ℂ := fun j => T *ᵥ v j
  have hTpos : T.PosSemidef := hT ▸ posSemidef_sum _ _ fun j _ => pureProj_posSemidef _
  let c : κ → ℝ := fun k => blockConst ρ (R k)
  let w : κ → Fin m → α × β → ℂ := fun k j => ((Real.sqrt (c k)⁻¹ : ℝ) : ℂ) • (R k *ᵥ u j)
  let B : κ → ℝ := fun k =>
    ∑ j, pureEnt (w k j) + entropyBound α * (1 - ∑ j, ∑ p, ‖w k j p‖ ^ 2)
  have hle : ∀ᶠ k in l, entanglementOfFormation (R k) ≤ B k := by
    filter_upwards [hR] with k hk
    refine eof_le_of_part hk (w k) ?_
    have hck : 0 < c k := blockConst_pos _ _
    have h1 := posSemidef_sub_lift hk.1 (id : α × β → α × β) hTpos hck
      (by simpa only [Matrix.submatrix_id_id] using posSemidef_blockConst hρ.1 hk.1.isHermitian)
    have h2 : (((c k)⁻¹ : ℝ) : ℂ) • liftedPart (R k) id T = ∑ j, pureProj (w k j) := by
      rw [← hT, ← sum_pureProj_lift hk.1.isHermitian, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pureProj_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (inv_nonneg.mpr hck.le)]
      rfl
    rwa [h2] at h1
  have hwlim : ∀ j, Tendsto (fun k => w k j) l (𝓝 (v j)) := by
    intro j
    have hc1 : Tendsto (fun k => ((Real.sqrt (c k)⁻¹ : ℝ) : ℂ)) l (𝓝 1) := by
      have h1 := ((Real.continuous_sqrt.tendsto _).comp
        ((tendsto_blockConst hlim).inv₀ one_ne_zero))
      rw [inv_one, Real.sqrt_one] at h1
      exact_mod_cast (Complex.continuous_ofReal.tendsto _).comp h1
    have h2 : Tendsto (fun k => R k *ᵥ u j) l (𝓝 (ρ *ᵥ u j)) := by
      refine tendsto_pi_nhds.mpr fun p => ?_
      exact tendsto_finsetSum _ fun q _ => (hlim p q).mul_const _
    have h3 := hc1.smul h2
    rwa [one_smul, show ρ *ᵥ u j = v j from hGu j] at h3
  have hB : Tendsto B l (𝓝 (entanglementOfFormation ρ)) := by
    have h1 : Tendsto B l (𝓝 (∑ j, pureEnt (v j) +
        entropyBound α * (1 - ∑ j, ∑ p, ‖v j p‖ ^ 2))) := by
      refine (tendsto_finsetSum _ fun j _ => (continuous_pureEnt.tendsto _).comp (hwlim j)).add
        ((tendsto_const_nhds.sub (tendsto_finsetSum _ fun j _ => tendsto_finsetSum _
          fun p _ => ?_)).const_mul _)
      exact ((tendsto_pi_nhds.mp (hwlim j) p).norm).pow 2
    rwa [hvE, hv1, sub_self, mul_zero, add_zero] at h1
  filter_upwards [hle, hB.eventually_lt_const hy] with k h1 h2
  exact h1.trans_lt h2

end Semicontinuity

/-! ### The one-copy formula of Theorem 1.6 -/

/-- **`max_ψ E_F((N ⊗ I)(ψ))` is a maximum.** -/
theorem isGreatest_maxChannelEoF {dA dB dE : ℕ} {V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ}
    (hV : IsCPTP V) (hdA : 0 < dA) :
    IsGreatest { u : ℝ | ∃ ψ : Fin dA × Fin dA → ℂ, isUnitVec ψ ∧
      u = entanglementOfFormation (channelWithRef V (pureProj ψ)) } (maxChannelEoF V) := by
  have husc : UpperSemicontinuousOn
      (fun ψ : Fin dA × Fin dA → ℂ => entanglementOfFormation (channelWithRef V (pureProj ψ)))
      {ψ | isUnitVec ψ} := by
    intro ψ hψ y hy
    refine eventually_eof_lt (eventually_nhdsWithin_of_forall fun φ hφ =>
      cr_channelWithRef_isDensityMatrix hV hφ) (cr_channelWithRef_isDensityMatrix hV hψ)
      (fun p q => ?_) hy
    have hc : Continuous fun φ : Fin dA × Fin dA → ℂ => channelWithRef V (pureProj φ) p q := by
      simp only [channelWithRef, pureProj]
      fun_prop
    exact (hc.tendsto ψ).mono_left nhdsWithin_le_nhds
  obtain ⟨_, ψ0, hψ0, _⟩ := cr_maxChannelEoF_nonempty hdA V
  obtain ⟨ψ, hψ, hmax⟩ := husc.exists_isMaxOn ⟨ψ0, hψ0⟩ isCompact_setOf_isUnitVec
  have h : IsGreatest { u : ℝ | ∃ ψ : Fin dA × Fin dA → ℂ, isUnitVec ψ ∧
      u = entanglementOfFormation (channelWithRef V (pureProj ψ)) }
      (entanglementOfFormation (channelWithRef V (pureProj ψ))) :=
    ⟨⟨ψ, hψ, rfl⟩, by rintro u ⟨φ, hφ, rfl⟩; exact hmax hφ⟩
  rwa [maxChannelEoF, h.csSup_eq]

/-! ### The norm `ν_r` over all input states (Theorem 1.2) -/

section OutputNorm

variable {dIn dOut dE : ℕ} (V : Matrix (Fin dOut × Fin dE) (Fin dIn) ℂ)

lemma exists_isUnitVec (h : 0 < dIn) : ∃ ψ : Fin dIn → ℂ, isUnitVec ψ :=
  ⟨Pi.single ⟨0, h⟩ 1, by
    unfold isUnitVec
    rw [Finset.sum_eq_single ⟨0, h⟩]
    · simp
    · intro b _ hb; simp [hb]
    · intro h'; exact absurd (Finset.mem_univ _) h'⟩

/-- `ν_r(N)` is the supremum of `‖N(ρ)‖_r` over all states `ρ`, `1 ≤ r < ∞`. -/
theorem isLUB_nuR (hdIn : 0 < dIn) {r : ℝ} (hr : 1 ≤ r) :
    IsLUB { u : ℝ | ∃ ρ : Matrix (Fin dIn) (Fin dIn) ℂ, IsDensityMatrix ρ ∧
      u = schattenNorm r (cpApply V ρ) } (nuR r V) := by
  constructor
  · rintro u ⟨ρ, hρ, rfl⟩
    obtain ⟨k, t, ψ, h0, h1, hu, hsum⟩ := exists_pureDecomp_of_isDensityMatrix hρ
    rw [← hsum, cpApply_sum_smul]
    refine (schattenNorm_sum_le_psd _ (fun j =>
      posSemidef_smul_real (cpApply_posSemidef V (pureProj_posSemidef (ψ j))) (h0 j)) hr).trans ?_
    calc ∑ j, schattenNorm r ((t j : ℂ) • cpApply V (pureProj (ψ j)))
        ≤ ∑ j, t j * nuR r V := Finset.sum_le_sum fun j _ => by
          rw [schattenNorm_smul_nonneg_psd (cpApply_posSemidef V (pureProj_posSemidef (ψ j)))
            (h0 j) hr]
          exact mul_le_mul_of_nonneg_left (le_csSup (nuR_bddAbove r hr V) ⟨ψ j, hu j, rfl⟩) (h0 j)
      _ = nuR r V := by rw [← Finset.sum_mul, h1, one_mul]
  · intro b hb
    obtain ⟨ψ0, hψ0⟩ := exists_isUnitVec hdIn
    refine csSup_le ⟨_, ψ0, hψ0, rfl⟩ ?_
    rintro u ⟨ψ, hψ, rfl⟩
    exact hb ⟨_, pureProj_isDensityMatrix hψ, rfl⟩

/-- `ν_∞(N)` is the supremum of `‖N(ρ)‖_∞` over all states `ρ`. -/
theorem isLUB_nuInfty (hdIn : 0 < dIn) :
    IsLUB { u : ℝ | ∃ ρ : Matrix (Fin dIn) (Fin dIn) ℂ, IsDensityMatrix ρ ∧
      u = schattenInftyNorm (cpApply V ρ) } (nuInfty V) := by
  constructor
  · rintro u ⟨ρ, hρ, rfl⟩
    obtain ⟨k, t, ψ, h0, h1, hu, hsum⟩ := exists_pureDecomp_of_isDensityMatrix hρ
    rw [← hsum, cpApply_sum_smul]
    refine (schattenInftyNorm_sum_le_psd _ fun j =>
      posSemidef_smul_real (cpApply_posSemidef V (pureProj_posSemidef (ψ j))) (h0 j)).trans ?_
    calc ∑ j, schattenInftyNorm ((t j : ℂ) • cpApply V (pureProj (ψ j)))
        ≤ ∑ j, t j * nuInfty V := Finset.sum_le_sum fun j _ => by
          have h2 := matNorm_smul (cpApply_posSemidef V (pureProj_posSemidef (ψ j))) (h0 j)
            (r := ⊤) le_top
          rw [matNorm_top, matNorm_top] at h2
          rw [h2]
          exact mul_le_mul_of_nonneg_left (le_csSup (nuInfty_bddAbove V) ⟨ψ j, hu j, rfl⟩) (h0 j)
      _ = nuInfty V := by rw [← Finset.sum_mul, h1, one_mul]
  · intro b hb
    obtain ⟨ψ0, hψ0⟩ := exists_isUnitVec hdIn
    refine csSup_le ⟨_, ψ0, hψ0, rfl⟩ ?_
    rintro u ⟨ψ, hψ, rfl⟩
    exact hb ⟨_, pureProj_isDensityMatrix hψ, rfl⟩

end OutputNorm

/-! ### The Kraus rank of the Werner-Holevo channel (Theorem 1.8) -/

/-- **The Werner-Holevo channel has Kraus rank `3`:** the environment of each of its Stinespring
operators has at least the dimension `3`. -/
theorem three_le_of_eq_wernerHolevoChannel {dE : ℕ} (V : Matrix (Fin 3 × Fin dE) (Fin 3) ℂ)
    (h : ∀ X, cpApply V X = wernerHolevoChannel X) : 3 ≤ dE := by
  let out : Fin 3 → Fin 3 := ![0, 0, 1]
  let inp : Fin 3 → Fin 3 := ![1, 2, 2]
  let M : Matrix (Fin 3) (Fin dE) ℂ := fun s e => V (out s, e) (inp s)
  have hM : M * Mᴴ = ((2 : ℂ)⁻¹) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    ext s s'
    have h1 : (M * Mᴴ) s s' =
        cpApply V (Matrix.single (inp s) (inp s') (1 : ℂ)) (out s) (out s') := by
      change ∑ e, V (out s, e) (inp s) * star (V (out s', e) (inp s')) =
        ∑ e, (V * Matrix.single (inp s) (inp s') (1 : ℂ) * Vᴴ) (out s, e) (out s', e)
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine ((Finset.sum_eq_single (inp s') (fun b _ hb => ?_)
        fun h' => absurd (Finset.mem_univ _) h').trans ?_).symm
      · refine mul_eq_zero_of_left (Finset.sum_eq_zero fun a _ => ?_) _
        rw [Matrix.single_apply, if_neg fun h' => hb h'.2.symm, mul_zero]
      · congr 1
        refine (Finset.sum_eq_single (inp s) (fun b _ hb => ?_)
          fun h' => absurd (Finset.mem_univ _) h').trans ?_
        · rw [Matrix.single_apply, if_neg fun h' => hb h'.1.symm, mul_zero]
        · rw [Matrix.single_apply, if_pos ⟨rfl, rfl⟩, mul_one]
    rw [h1, h]
    fin_cases s <;> fin_cases s' <;>
      simp [wernerHolevoChannel, out, inp, Matrix.trace, Matrix.single_apply, Fin.sum_univ_three]
  have hunit : IsUnit (M * Mᴴ) := by
    rw [hM]
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (by simp)
  have h1 : (M * Mᴴ).rank = 3 := by rw [Matrix.rank_of_isUnit _ hunit, Fintype.card_fin]
  have h2 := (Matrix.rank_mul_le_left M Mᴴ).trans (Matrix.rank_le_width M)
  omega

end QubitAdditivity
