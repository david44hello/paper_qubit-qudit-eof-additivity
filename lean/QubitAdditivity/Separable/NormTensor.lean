/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import QubitAdditivity.ConcaveRoofAndSimCost
public import QubitAdditivity.Separable.NormRoof

/-!
# Theorem 1.7 (3), products: `L_r(ρ ⊗ σ) = L_r(ρ) L_r(σ)`

One of the four local spaces is a qubit, the other three are separable. The finite theorem is
applied to the blocks.
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder ENNReal Topology
open MeasureTheory Filter

/-! ### The finite norm roof -/

section Finite

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] {r : ℝ≥0∞}

/-- The norm roof of `Core` for `r ∈ [1, ∞]`: `concaveRoofL` for `r < ∞` and `concaveRoofLInfty` for
`r = ∞`. -/
noncomputable def finiteNormRoof (r : ℝ≥0∞) (ρ : Matrix (α × β) (α × β) ℂ) : ℝ :=
  if r = ⊤ then concaveRoofLInfty ρ else concaveRoofL r.toReal ρ

/-- The mean norms of the finite ensembles of `ρ`. -/
def ensembleNorms (r : ℝ≥0∞) (ρ : Matrix (α × β) (α × β) ℂ) : Set ℝ :=
  {x | ∃ (k : ℕ) (t : Fin k → ℝ) (ψ : Fin k → α × β → ℂ),
    IsPureDecomp ρ k t ψ ∧ x = ∑ j, t j * pureNorm r (ψ j)}

lemma finiteNormRoof_eq (r : ℝ≥0∞) (ρ : Matrix (α × β) (α × β) ℂ) :
    finiteNormRoof r ρ = sSup (ensembleNorms r ρ) := by
  by_cases htop : r = ⊤
  · subst htop
    simp only [finiteNormRoof, if_pos, ensembleNorms, pureNorm, matNorm_top, concaveRoofLInfty]
  · simp only [finiteNormRoof, if_neg htop, ensembleNorms, pureNorm, matNorm, concaveRoofL]

lemma pureNorm_le_one (hr : 1 ≤ r) {ψ : α × β → ℂ} (hψ : isUnitVec ψ) : pureNorm r ψ ≤ 1 :=
  (pureNorm_le_normSq hr ψ).trans_eq hψ

lemma bddAbove_ensembleNorms (hr : 1 ≤ r) (ρ : Matrix (α × β) (α × β) ℂ) :
    BddAbove (ensembleNorms r ρ) := by
  refine ⟨1, ?_⟩
  rintro x ⟨k, t, ψ, ⟨ht, hsum, hψ, _⟩, rfl⟩
  calc ∑ j, t j * pureNorm r (ψ j) ≤ ∑ j, t j * 1 :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (pureNorm_le_one hr (hψ j)) (ht j)
    _ = 1 := by simp [hsum]

lemma nonempty_ensembleNorms (r : ℝ≥0∞) {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsDensityMatrix ρ) :
    (ensembleNorms r ρ).Nonempty := by
  obtain ⟨k, t, ψ, hdec⟩ := exists_pureDecomp_of_isDensityMatrix hρ
  exact ⟨_, k, t, ψ, hdec, rfl⟩

lemma finiteNormRoof_nonneg (hr : 1 ≤ r) (ρ : Matrix (α × β) (α × β) ℂ) :
    0 ≤ finiteNormRoof r ρ := by
  rw [finiteNormRoof_eq]
  refine Real.sSup_nonneg ?_
  rintro x ⟨k, t, ψ, hdec, rfl⟩
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hdec.1 j) (pureNorm_nonneg hr _)

/-- An ensemble of vectors of any length for `t ρ` has at most the mean norm `t L_r(ρ)`. -/
lemma sum_pureNorm_le_finiteNormRoof (hr : 1 ≤ r) {ρ : Matrix (α × β) (α × β) ℂ}
    (hρ : IsDensityMatrix ρ) {t : ℝ} (ht : 0 < t) {k : ℕ} (v : Fin k → α × β → ℂ)
    (hv : ∀ i j, ∑ l, v l i * star (v l j) = (t : ℂ) * ρ i j) :
    ∑ l, pureNorm r (v l) ≤ t * finiteNormRoof r ρ := by
  obtain ⟨n, ψ, hn, hψ, _, hdec⟩ := exists_pureDecomp_of_sum hρ ht v hv
  rw [finiteNormRoof_eq]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (le_csSup (bddAbove_ensembleNorms hr ρ) ⟨k, _, ψ, hdec, rfl⟩) ht.le)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  conv_lhs => rw [hψ l, pureNorm_sqrt_smul hr _ _ (hn l)]
  field_simp

/-- Theorem 1.5 (1) for all orders `r ∈ [1, ∞]`. -/
lemma finiteNormRoof_tensor (hVuong : VuongTwoRowCompression) (hr : 1 ≤ r) {dA dB dA' dB' : ℕ}
    (hdA : dA ≤ 2) {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    {σ : Matrix (Fin dA' × Fin dB') (Fin dA' × Fin dB') ℂ} (hρ : IsDensityMatrix ρ)
    (hσ : IsDensityMatrix σ) :
    finiteNormRoof r (bipartiteTensor ρ σ) = finiteNormRoof r ρ * finiteNormRoof r σ := by
  have h := (thm5_thm6_concave_roof_and_sim_cost hVuong).1 dA dB dA' dB' ρ σ hdA hρ hσ
  by_cases htop : r = ⊤
  · simp only [finiteNormRoof, if_pos htop]
    exact h.2.1
  · simp only [finiteNormRoof, if_neg htop]
    exact (h.1 r.toReal
      (by simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top htop).mpr hr)).1

end Finite

/-! ### Blocks of a state -/

section Block

variable {α β : Type*} [Countable α] [Countable β] {r : ℝ≥0∞} {σ κ : Type*} [Fintype σ] [Fintype κ]
  [DecidableEq σ] [DecidableEq κ]

/-- **From a finite block to the roof.** If `t ρ₀` is a block of `ρ`, then `t L_r(ρ₀) ≤ L_r(ρ)`. -/
theorem ofReal_mul_finiteNormRoof_le (hr : 1 ≤ r) {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsState ρ)
    {i : σ → α} {j : κ → β} (hi : Function.Injective i) (hj : Function.Injective j)
    {ρ₀ : Matrix (σ × κ) (σ × κ) ℂ} (hρ₀ : IsDensityMatrix ρ₀) {t : ℝ} (ht : 0 < t)
    (hblock : ∀ p q, ρ (i p.1, j p.2) (i q.1, j q.2) = (t : ℂ) * ρ₀ p q) :
    ENNReal.ofReal (t * finiteNormRoof r ρ₀) ≤ normRoof r ρ := by
  by_cases htop : normRoof r ρ = ⊤
  · rw [htop]; exact le_top
  rw [ENNReal.ofReal_le_iff_le_toReal htop, finiteNormRoof_eq, mul_comm, ← le_div_iff₀ ht]
  refine csSup_le (nonempty_ensembleNorms r hρ₀) ?_
  rintro x ⟨k, c, ψ, ⟨hc, _, _, hdec⟩, rfl⟩
  rw [le_div_iff₀ ht, ← ENNReal.ofReal_le_iff_le_toReal htop]
  have htc : ∀ l, 0 ≤ t * c l := fun l => mul_nonneg ht.le (hc l)
  have h := ofReal_sum_pureNorm_le hr hρ hi hj
    (fun l => ((Real.sqrt (t * c l) : ℝ) : ℂ) • ψ l) fun p q => by
      rw [hblock, ← hdec, Matrix.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      have h3 : ((Real.sqrt (t * c l) : ℝ) : ℂ) * ((Real.sqrt (t * c l) : ℝ) : ℂ) =
          (t : ℂ) * (c l : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (htc l), Complex.ofReal_mul]
      simp only [Pi.smul_apply, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal,
        Matrix.smul_apply, pureProj]
      linear_combination (ψ l p * (starRingEnd ℂ) (ψ l q)) * h3
  refine le_trans (le_of_eq ?_) h
  congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [pureNorm_sqrt_smul hr _ _ (htc l)]
  ring

omit [Countable α] [Countable β] in
/-- A positive finite matrix is zero or a positive multiple of a state. -/
lemma eq_zero_or_smul_state {A : Matrix (σ × κ) (σ × κ) ℂ} (hA : A.PosSemidef) :
    (∑ p, (A p p).re = 0) ∨ ∃ (t : ℝ) (ρ₀ : Matrix (σ × κ) (σ × κ) ℂ), 0 < t ∧
      IsDensityMatrix ρ₀ ∧ ∀ p q, A p q = (t : ℂ) * ρ₀ p q := by
  have htr : A.trace.re = ∑ p, (A p p).re := by rw [Matrix.trace, Complex.re_sum]; rfl
  have hnn : 0 ≤ ∑ p, (A p p).re := Finset.sum_nonneg fun p _ =>
    (Complex.le_def.mp (hA.diag_nonneg (i := p))).1
  rcases hnn.eq_or_lt with h | h
  · exact Or.inl h.symm
  · refine Or.inr ⟨_, ((((∑ p, (A p p).re)⁻¹ : ℝ)) : ℂ) • A, h,
      ⟨posSemidef_smul_real hA (inv_nonneg.mpr h.le), ?_⟩, fun p q => ?_⟩
    · rw [Matrix.trace_smul, trace_eq_ofReal hA, htr, smul_eq_mul, ← Complex.ofReal_mul,
        inv_mul_cancel₀ h.ne', Complex.ofReal_one]
    · rw [Matrix.smul_apply, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul,
        mul_inv_cancel₀ h.ne', Complex.ofReal_one, one_mul]

end Block

/-- A finite set as the range of an injective function on some `Fin d`. -/
lemma exists_fin_cover {γ : Type*} (s : Finset γ) :
    ∃ (d : ℕ) (i : Fin d → γ), Function.Injective i ∧ ∀ x ∈ s, ∃ a, i a = x :=
  ⟨s.card, fun a => s.equivFin.symm a,
    Subtype.val_injective.comp s.equivFin.symm.injective,
    fun x hx => ⟨s.equivFin ⟨x, hx⟩, by simp⟩⟩

section Tensor

variable {α β α' β' : Type*} [Countable α] [Countable β] [Countable α'] [Countable β'] {r : ℝ≥0∞}

lemma Represents.aemeasurable_stateNorm (hr : 1 ≤ r) {μ : Measure (α × β → ℂ)}
    {ρ : Matrix (α × β) (α × β) ℂ} (h : Represents μ ρ) :
    AEMeasurable (fun ψ => stateNorm r (traceRight (pureProj ψ))) μ := by
  classical
  refine ⟨fun ψ => ⨆ p : Finset α × Finset β, ENNReal.ofReal (blockNorm r p.1 p.2 ψ),
    Measurable.iSup fun p => (continuous_blockNorm hr p.1 p.2).measurable.ennreal_ofReal, ?_⟩
  exact h.unit.mono fun ψ hψ => stateNorm_eq_iSup hr hψ

omit [Countable α] [Countable β] [Countable α'] [Countable β'] in
/-- The norm of a product vector is at least the product of the norms. -/
lemma stateNorm_mul_le (hr : 1 ≤ r) {ψ : α × β → ℂ} {φ : α' × β' → ℂ}
    (hψ : HasSum (fun p => ‖ψ p‖ ^ 2) 1) (hφ : HasSum (fun p => ‖φ p‖ ^ 2) 1) :
    stateNorm r (traceRight (pureProj ψ)) * stateNorm r (traceRight (pureProj φ)) ≤
      stateNorm r (traceRight (pureProj (tensorVec ψ φ))) := by
  classical
  rw [stateNorm_eq_iSup hr hψ, stateNorm_eq_iSup hr hφ, ENNReal.iSup_mul]
  refine iSup_le fun p => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun q => ?_
  rw [← ENNReal.ofReal_mul (blockNorm_nonneg hr _ _ _), blockNorm, blockNorm, ← pureNorm_tensor hr]
  have h := ofReal_pureNorm_comp_le (ψ := tensorVec ψ φ) hr
    (i := fun a : p.1 × q.1 => ((a.1 : α), (a.2 : α')))
    (j := fun b : p.2 × q.2 => ((b.1 : β), (b.2 : β')))
    (fun a b hab => Prod.ext (Subtype.ext (congrArg Prod.fst hab))
      (Subtype.ext (congrArg Prod.snd hab)))
    (fun a b hab => Prod.ext (Subtype.ext (congrArg Prod.fst hab))
      (Subtype.ext (congrArg Prod.snd hab))) (hasSum_tensorVec hψ hφ)
  exact h

/-- The norm roof is supermultiplicative, for all separable spaces. -/
theorem normRoof_mul_le (hr : 1 ≤ r) (ρ : Matrix (α × β) (α × β) ℂ)
    (σ : Matrix (α' × β') (α' × β') ℂ) :
    normRoof r ρ * normRoof r σ ≤ normRoof r (bipartiteTensor ρ σ) := by
  conv_lhs => rw [normRoof, normRoof]
  rw [ENNReal.iSup_mul]
  refine iSup_le fun μ => ?_
  rw [ENNReal.iSup_mul]
  refine iSup_le fun hμ => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun ν => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hν => ?_
  have := hμ.prob
  have := hν.prob
  have hT := hμ.tensor hν
  calc (∫⁻ ψ, stateNorm r (traceRight (pureProj ψ)) ∂μ) *
        ∫⁻ φ, stateNorm r (traceRight (pureProj φ)) ∂ν
      = ∫⁻ z, stateNorm r (traceRight (pureProj z.1)) * stateNorm r (traceRight (pureProj z.2))
          ∂(μ.prod ν) := (lintegral_prod_mul (hμ.aemeasurable_stateNorm hr)
            (hν.aemeasurable_stateNorm hr)).symm
    _ ≤ ∫⁻ z, stateNorm r (traceRight (pureProj (tensorVec z.1 z.2))) ∂(μ.prod ν) := by
        refine lintegral_mono_ae ?_
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae hμ.unit,
          Measure.quasiMeasurePreserving_snd.ae hν.unit] with z h1 h2
        exact stateNorm_mul_le hr h1 h2
    _ = ∫⁻ v, stateNorm r (traceRight (pureProj v)) ∂((μ.prod ν).map fun z => tensorVec z.1 z.2) :=
        (lintegral_map' (hT.aemeasurable_stateNorm hr) measurable_tensorVec.aemeasurable).symm
    _ ≤ normRoof r (bipartiteTensor ρ σ) := le_normRoof hT

omit [Countable α] [Countable β] [Countable α'] [Countable β'] in
/-- Every block of a product lies in a product of blocks with the index sets `Fin d`. -/
lemma blockNorm_le_fin [DecidableEq α] [DecidableEq β] [DecidableEq α'] [DecidableEq β']
    (hr : 1 ≤ r) (s : Finset (α × α')) (t : Finset (β × β')) :
    ∃ (dA dB dA' dB' : ℕ) (i : Fin dA → α) (j : Fin dB → β) (i' : Fin dA' → α')
      (j' : Fin dB' → β'), Function.Injective i ∧ Function.Injective j ∧ Function.Injective i' ∧
      Function.Injective j' ∧ ∀ ψ : (α × α') × (β × β') → ℂ, blockNorm r s t ψ ≤
        pureNorm r fun p : (Fin dA × Fin dA') × (Fin dB × Fin dB') =>
          ψ ((i p.1.1, i' p.1.2), (j p.2.1, j' p.2.2)) := by
  obtain ⟨dA, i, hi, hi'⟩ := exists_fin_cover (s.image Prod.fst)
  obtain ⟨dA', i', hi2, hi2'⟩ := exists_fin_cover (s.image Prod.snd)
  obtain ⟨dB, j, hj, hj'⟩ := exists_fin_cover (t.image Prod.fst)
  obtain ⟨dB', j', hj2, hj2'⟩ := exists_fin_cover (t.image Prod.snd)
  refine ⟨dA, dB, dA', dB', i, j, i', j', hi, hj, hi2, hj2, fun ψ => ?_⟩
  choose f hf using fun x : s => hi' x.1.1 (Finset.mem_image_of_mem _ x.2)
  choose f' hf' using fun x : s => hi2' x.1.2 (Finset.mem_image_of_mem _ x.2)
  choose g hg using fun x : t => hj' x.1.1 (Finset.mem_image_of_mem _ x.2)
  choose g' hg' using fun x : t => hj2' x.1.2 (Finset.mem_image_of_mem _ x.2)
  have h := pureNorm_comp_le hr (fun p : (Fin dA × Fin dA') × (Fin dB × Fin dB') =>
      ψ ((i p.1.1, i' p.1.2), (j p.2.1, j' p.2.2)))
    (f := fun x : s => (f x, f' x)) (g := fun x : t => (g x, g' x))
    (fun x y hxy => by
      simp only [Prod.mk.injEq] at hxy
      exact Subtype.ext (Prod.ext (by rw [← hf x, hxy.1, hf y]) (by rw [← hf' x, hxy.2, hf' y])))
    (fun x y hxy => by
      simp only [Prod.mk.injEq] at hxy
      exact Subtype.ext (Prod.ext (by rw [← hg x, hxy.1, hg y]) (by rw [← hg' x, hxy.2, hg' y])))
  simp only [hf, hf', hg, hg', Prod.mk.eta] at h
  exact h

/-- The finite part: ensembles of a block of a product state. -/
lemma ofReal_sum_pureNorm_tensor_le (hVuong : VuongTwoRowCompression) (hr : 1 ≤ r)
    {ρ : Matrix (α × β) (α × β) ℂ} {σ : Matrix (α' × β') (α' × β') ℂ} (hρ : IsState ρ)
    (hσ : IsState σ) {dA dB dA' dB' : ℕ} (hdA : dA ≤ 2) {i : Fin dA → α} {j : Fin dB → β}
    {i' : Fin dA' → α'} {j' : Fin dB' → β'} (hi : Function.Injective i)
    (hj : Function.Injective j) (hi' : Function.Injective i') (hj' : Function.Injective j')
    {k : ℕ} (v : Fin k → (Fin dA × Fin dA') × (Fin dB × Fin dB') → ℂ)
    (hv : ∀ p q, ∑ l, v l p * star (v l q) = bipartiteTensor ρ σ
      ((i p.1.1, i' p.1.2), (j p.2.1, j' p.2.2)) ((i q.1.1, i' q.1.2), (j q.2.1, j' q.2.2))) :
    ENNReal.ofReal (∑ l, pureNorm r (v l)) ≤ normRoof r ρ * normRoof r σ := by
  let gA : Fin dA × Fin dB → α × β := fun p => (i p.1, j p.2)
  let gB : Fin dA' × Fin dB' → α' × β' := fun p => (i' p.1, j' p.2)
  let A := ρ.submatrix gA gA
  let B := σ.submatrix gB gB
  have hA : A.PosSemidef := hρ.1.submatrix _
  have hB : B.PosSemidef := hσ.1.submatrix _
  have hzero : (∑ p, (A p p).re) * (∑ p, (B p p).re) = 0 →
      ENNReal.ofReal (∑ l, pureNorm r (v l)) ≤ normRoof r ρ * normRoof r σ := by
    intro h0
    refine le_trans (le_of_eq (ENNReal.ofReal_eq_zero.mpr ?_)) zero_le'
    refine (Finset.sum_le_sum fun l _ => pureNorm_le_normSq hr (v l)).trans (le_of_eq ?_)
    rw [Finset.sum_comm]
    have h1 : ∀ p : (Fin dA × Fin dA') × (Fin dB × Fin dB'), ∑ l, ‖v l p‖ ^ 2 =
        (A (p.1.1, p.2.1) (p.1.1, p.2.1)).re * (B (p.1.2, p.2.2) (p.1.2, p.2.2)).re := by
      intro p
      have h2 := congrArg Complex.re (hv p p)
      simp only [mul_star_re, Complex.re_sum, Complex.ofReal_re] at h2
      rw [h2]
      have h3 : ((A (p.1.1, p.2.1) (p.1.1, p.2.1))).im = 0 :=
        (Complex.le_def.mp (hA.diag_nonneg (i := (p.1.1, p.2.1)))).2.symm
      change (A (p.1.1, p.2.1) (p.1.1, p.2.1) * B (p.1.2, p.2.2) (p.1.2, p.2.2)).re = _
      rw [Complex.mul_re, h3, zero_mul, sub_zero]
    simp only [h1]
    rw [← h0, Finset.sum_mul_sum, ← Fintype.sum_prod_type',
      ← (Equiv.prodProdProdComm (Fin dA) (Fin dB) (Fin dA') (Fin dB')).sum_comp]
    rfl
  rcases eq_zero_or_smul_state hA with h | ⟨t, ρ₀, ht, hρ₀, hAt⟩
  · exact hzero (by rw [h, zero_mul])
  rcases eq_zero_or_smul_state hB with h | ⟨u, σ₀, hu, hσ₀, hBu⟩
  · exact hzero (by rw [h, mul_zero])
  have h1 := sum_pureNorm_le_finiteNormRoof hr (bipartiteTensor_isDensityMatrix hρ₀ hσ₀)
    (mul_pos ht hu) v fun p q => by
      rw [hv]
      change A (p.1.1, p.2.1) (q.1.1, q.2.1) * B (p.1.2, p.2.2) (q.1.2, q.2.2) = _
      rw [hAt, hBu, Complex.ofReal_mul]
      simp only [bipartiteTensor]
      ring
  rw [finiteNormRoof_tensor hVuong hr hdA hρ₀ hσ₀] at h1
  calc ENNReal.ofReal (∑ l, pureNorm r (v l))
      ≤ ENNReal.ofReal ((t * finiteNormRoof r ρ₀) * (u * finiteNormRoof r σ₀)) :=
        ENNReal.ofReal_le_ofReal (h1.trans_eq (by ring))
    _ = ENNReal.ofReal (t * finiteNormRoof r ρ₀) * ENNReal.ofReal (u * finiteNormRoof r σ₀) :=
        ENNReal.ofReal_mul (mul_nonneg ht.le (finiteNormRoof_nonneg hr ρ₀))
    _ ≤ normRoof r ρ * normRoof r σ :=
        mul_le_mul' (ofReal_mul_finiteNormRoof_le hr hρ hi hj hρ₀ ht hAt)
          (ofReal_mul_finiteNormRoof_le hr hσ hi' hj' hσ₀ hu hBu)

omit [Countable α] in
/-- **Theorem 1.7 (3), products.** Given Vuong's inequality, for `dim A ≤ 2` and `1 ≤ r ≤ ∞`:
`L_r(ρ ⊗ σ) = L_r(ρ) L_r(σ)`. -/
theorem normRoof_tensor [Fintype α] (hVuong : VuongTwoRowCompression) (hα : Fintype.card α ≤ 2)
    (hr : 1 ≤ r) {ρ : Matrix (α × β) (α × β) ℂ} {σ : Matrix (α' × β') (α' × β') ℂ}
    (hρ : IsState ρ) (hσ : IsState σ) :
    normRoof r (bipartiteTensor ρ σ) = normRoof r ρ * normRoof r σ := by
  classical
  refine le_antisymm (iSup₂_le fun μ hμ => ?_) (normRoof_mul_le hr ρ σ)
  have := hμ.prob
  rw [lintegral_stateNorm_eq hr hμ]
  refine iSup_le fun p => ?_
  obtain ⟨dA, dB, dA', dB', i, j, i', j', hi, hj, hi', hj', hle⟩ := blockNorm_le_fin hr p.1 p.2
  have hdA : dA ≤ 2 := by
    have h := Fintype.card_le_of_injective i hi
    rw [Fintype.card_fin] at h
    exact h.trans hα
  let X : ((α × α') × (β × β') → ℂ) → (Fin dA × Fin dA') × (Fin dB × Fin dB') → ℂ :=
    fun ψ q => ψ ((i q.1.1, i' q.1.2), (j q.2.1, j' q.2.2))
  have hXc : Continuous X := by fun_prop
  have hXi : Integrable (fun ψ => pureNorm r (X ψ)) μ :=
    hμ.integrable ((continuous_pureNorm hr).comp hXc)
  obtain ⟨k, v, hv1, hv2⟩ := exists_finite_ensemble (μ := μ) (X := X)
    (fun a b => hμ.integrable (by fun_prop)) (g := pureNorm r)
    (fun a v ha => pureNorm_sqrt_smul hr a v ha) hXi
  refine (ENNReal.ofReal_le_ofReal (integral_mono (hμ.integrable (continuous_blockNorm hr _ _)) hXi
    hle)).trans ?_
  rw [← hv2]
  exact ofReal_sum_pureNorm_tensor_le hVuong hr hρ hσ hdA hi hj hi' hj' v fun a b => by
    rw [hv1]; exact hμ.barycenter _ _

end Tensor

/-! ### Finite dimensions, and the range of the values -/

/-- **For finite-dimensional spaces the norm roof is the one of `Core`.** -/
theorem normRoof_eq_ofReal {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {r : ℝ≥0∞} (hr : 1 ≤ r) {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsDensityMatrix ρ) :
    normRoof r ρ = ENNReal.ofReal (finiteNormRoof r ρ) := by
  have hρ' : IsState ρ := ⟨hρ.1, by rw [← hρ.2]; exact hasSum_fintype _⟩
  refine le_antisymm (iSup₂_le fun μ hμ => ?_) ?_
  · have := hμ.prob
    rw [lintegral_stateNorm_eq hr hμ]
    refine iSup_le fun p => ENNReal.ofReal_le_ofReal ?_
    have hi := hμ.integrable (continuous_pureNorm (α := α) (β := β) hr)
    obtain ⟨k, v, hv1, hv2⟩ := exists_finite_ensemble (μ := μ) (X := fun ψ => ψ)
      (fun a b => hμ.integrable (by fun_prop)) (g := pureNorm r)
      (fun a v ha => pureNorm_sqrt_smul hr a v ha) hi
    have h1 := sum_pureNorm_le_finiteNormRoof hr hρ one_pos v fun a b => by
      rw [hv1, hμ.barycenter]; simp
    rw [one_mul, hv2] at h1
    exact (integral_mono (hμ.integrable (continuous_blockNorm hr _ _)) hi fun ψ =>
      pureNorm_comp_le hr ψ Subtype.val_injective Subtype.val_injective).trans h1
  · have h1 := ofReal_mul_finiteNormRoof_le hr hρ' (i := (id : α → α)) (j := (id : β → β))
      Function.injective_id Function.injective_id hρ one_pos fun p q => by simp
    rwa [one_mul] at h1

/-- The norm roof is at most one. -/
theorem normRoof_le_one {α β : Type*} [Countable α] [Countable β] {r : ℝ≥0∞} (hr : 1 ≤ r)
    (ρ : Matrix (α × β) (α × β) ℂ) : normRoof r ρ ≤ 1 := by
  classical
  refine iSup₂_le fun μ hμ => ?_
  have := hμ.prob
  calc ∫⁻ ψ, stateNorm r (traceRight (pureProj ψ)) ∂μ ≤ ∫⁻ _, 1 ∂μ := by
        refine lintegral_mono_ae (hμ.unit.mono fun ψ hψ => ?_)
        rw [stateNorm_eq_iSup hr hψ]
        refine iSup_le fun p => ?_
        rw [ENNReal.ofReal_le_one]
        exact (pureNorm_le_normSq hr _).trans (sum_block_le hψ p.1 p.2)
    _ = 1 := by simp

end QubitAdditivity
