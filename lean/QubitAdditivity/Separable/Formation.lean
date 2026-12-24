/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import QubitAdditivity.Separable.Roof

/-!
# Theorem 1.7 (1): one local qubit forces superadditivity on separable Hilbert spaces

The blocks of a state on finite sets of basis vectors, normalized, satisfy the finite theorem. Their
marginals tend to the marginals of the state, and the measure convex roof is lower semicontinuous.
For product states the product of two measures gives the other inequality.
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder ENNReal Topology
open MeasureTheory Filter

/-! ### States with a representing measure -/

section Basic

variable {ι : Type*} [Countable ι]

lemma mul_star_re (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma Represents.diag_eq {μ : Measure (ι → ℂ)} {ρ : Matrix ι ι ℂ} (h : Represents μ ρ) (i : ι) :
    ρ i i = ((∫ ψ, ‖ψ i‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  rw [← h.barycenter i i, ← integral_complex_ofReal]
  exact integral_congr_ae (Eventually.of_forall fun ψ => mul_star_re _)

lemma Represents.hasSum_diag {μ : Measure (ι → ℂ)} {ρ : Matrix ι ι ℂ} (h : Represents μ ρ) :
    HasSum (fun i => ρ i i) 1 := by
  have := h.prob
  have hnn : ∀ i, 0 ≤ ∫ ψ, ‖ψ i‖ ^ 2 ∂μ := fun i => integral_nonneg fun ψ => by positivity
  have h1 : ∑' i, ENNReal.ofReal (∫ ψ, ‖ψ i‖ ^ 2 ∂μ) = 1 := by
    have h2 : ∀ i, ENNReal.ofReal (∫ ψ, ‖ψ i‖ ^ 2 ∂μ) =
        ∫⁻ ψ, ENNReal.ofReal (‖ψ i‖ ^ 2) ∂μ := fun i =>
      ofReal_integral_eq_lintegral_ofReal (h.integrable (by fun_prop))
        (Eventually.of_forall fun ψ => by positivity)
    simp only [h2]
    rw [← lintegral_tsum fun i => (by fun_prop :
      Measurable fun ψ : ι → ℂ => ENNReal.ofReal (‖ψ i‖ ^ 2)).aemeasurable]
    have h3 : ∫⁻ ψ, ∑' i, ENNReal.ofReal (‖ψ i‖ ^ 2) ∂μ = ∫⁻ _, 1 ∂μ :=
      lintegral_congr_ae (h.unit.mono fun ψ hψ => by
        change ∑' i, ENNReal.ofReal (‖ψ i‖ ^ 2) = 1
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) hψ.summable, hψ.tsum_eq,
          ENNReal.ofReal_one])
    rw [h3, lintegral_const, measure_univ, mul_one]
  have hs : Summable fun i => ∫ ψ, ‖ψ i‖ ^ 2 ∂μ := by
    have h2 := ENNReal.summable_toReal (h1.trans_ne ENNReal.one_ne_top)
    simpa [ENNReal.toReal_ofReal (hnn _)] using h2
  have h4 : ∑' i, ∫ ψ, ‖ψ i‖ ^ 2 ∂μ = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hs] at h1
    have h5 := congrArg ENNReal.toReal h1
    rwa [ENNReal.toReal_ofReal (tsum_nonneg hnn), ENNReal.toReal_one] at h5
  have h6 := Complex.hasSum_ofReal.mpr (h4 ▸ hs.hasSum)
  rw [Complex.ofReal_one] at h6
  exact h6.congr_fun fun i => h.diag_eq i

lemma Represents.norm_entry_le {μ : Measure (ι → ℂ)} {ρ : Matrix ι ι ℂ} (h : Represents μ ρ)
    (i j : ι) : ‖ρ i j‖ ≤ (ρ i i).re + (ρ j j).re := by
  rw [h.diag_eq i, h.diag_eq j, Complex.ofReal_re, Complex.ofReal_re, ← h.barycenter i j,
    ← integral_add (h.integrable (by fun_prop)) (h.integrable (by fun_prop))]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono (h.integrable (by fun_prop)) (h.integrable (by fun_prop)) fun ψ => ?_)
  change ‖ψ i * star (ψ j)‖ ≤ ‖ψ i‖ ^ 2 + ‖ψ j‖ ^ 2
  rw [norm_mul, norm_star]
  nlinarith [sq_nonneg (‖ψ i‖ - ‖ψ j‖), sq_nonneg ‖ψ i‖, sq_nonneg ‖ψ j‖]

lemma Represents.posSemidef {μ : Measure (ι → ℂ)} {ρ : Matrix ι ι ℂ} (h : Represents μ ρ) :
    ρ.PosSemidef := by
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    rw [Matrix.conjTranspose_apply, ← h.barycenter i j, ← h.barycenter j i, Complex.star_def,
      ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun ψ => ?_)
    simp [mul_comm]
  · have h1 : (x.sum fun i xi => x.sum fun j xj => star xi * ρ i j * xj) =
        ∫ ψ, ((‖∑ i ∈ x.support, star (x i) * ψ i‖ ^ 2 : ℝ) : ℂ) ∂μ := by
      have h2 : ∀ ψ : ι → ℂ, ((‖∑ i ∈ x.support, star (x i) * ψ i‖ ^ 2 : ℝ) : ℂ) =
          ∑ i ∈ x.support, ∑ j ∈ x.support, star (x i) * (ψ i * star (ψ j)) * x j := by
        intro ψ
        rw [← mul_star_re, star_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [star_mul', star_star]; ring
      simp only [h2, Finsupp.sum]
      rw [integral_finsetSum _ fun i _ => h.integrable (by fun_prop)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j _ => h.integrable (by fun_prop)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_mul_const, integral_const_mul, h.barycenter]
    rw [h1, integral_complex_ofReal]
    exact Complex.zero_le_real.mpr (integral_nonneg fun ψ => by positivity)

lemma Represents.isState {μ : Measure (ι → ℂ)} {ρ : Matrix ι ι ℂ} (h : Represents μ ρ) :
    IsState ρ := ⟨h.posSemidef, h.hasSum_diag⟩

end Basic

/-! ### The finite theorem for any finite index types -/

lemma entanglementOfFormation_nonneg' {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsDensityMatrix ρ) :
    0 ≤ entanglementOfFormation ρ := by
  refine le_csInf (entanglementOfFormation_nonempty hρ) ?_
  rintro v ⟨k, t, ψ, ⟨ht, _, hψ, _⟩, rfl⟩
  exact Finset.sum_nonneg fun l _ => mul_nonneg (ht l) (vnEntropy_nonneg_of_isDensityMatrix
    (ptraceR_isDensityMatrix (pureProj_isDensityMatrix (hψ l))))

/-- Strong superadditivity (Theorem 1.1 (1)) for finite index types. -/
theorem eof_superadditive_fintype (hVuong : VuongTwoRowCompression) {α α' β β' : Type*}
    [Fintype α] [Fintype α'] [Fintype β] [Fintype β'] [DecidableEq α] [DecidableEq α']
    [DecidableEq β] [DecidableEq β'] (hα : Fintype.card α ≤ 2)
    {ρ : Matrix ((α × α') × (β × β')) ((α × α') × (β × β')) ℂ} (hρ : IsDensityMatrix ρ) :
    entanglementOfFormation (marginalAB ρ) + entanglementOfFormation (marginalA'B' ρ) ≤
      entanglementOfFormation ρ := by
  let e1 := Fintype.equivFin α
  let e2 := Fintype.equivFin α'
  let e3 := Fintype.equivFin β
  let e4 := Fintype.equivFin β'
  let E := (e1.prodCongr e2).prodCongr (e3.prodCongr e4)
  have h := thm1_1_mixed_strong_superadditivity hVuong _ _ _ _ (Matrix.reindex E E ρ) hα
    (reindex_isDensityMatrix E hρ)
  have hAB : marginalAB (Matrix.reindex E E ρ) =
      Matrix.reindex (e1.prodCongr e3) (e1.prodCongr e3) (marginalAB ρ) := by
    ext p q
    simp only [marginalAB, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [← e2.symm.sum_comp]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← e4.symm.sum_comp]
    rfl
  have hAB' : marginalA'B' (Matrix.reindex E E ρ) =
      Matrix.reindex (e2.prodCongr e4) (e2.prodCongr e4) (marginalA'B' ρ) := by
    ext p q
    simp only [marginalA'B', Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [← e1.symm.sum_comp]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← e3.symm.sum_comp]
    rfl
  rw [hAB, hAB', entanglementOfFormation_reindex, entanglementOfFormation_reindex,
    entanglementOfFormation_reindex (e1.prodCongr e2) (e3.prodCongr e4)] at h
  exact h

/-! ### One block -/

section Superadditive

variable {α α' β β' : Type*} [Fintype α] [Countable α'] [Countable β] [Countable β']

/-- The trace of the block of `ω` on `A × F'` and `K × K'`. -/
noncomputable def blockTrace (ω : Matrix ((α × α') × (β × β')) ((α × α') × (β × β')) ℂ)
    (F' : Finset α') (K : Finset β) (K' : Finset β') : ℝ :=
  ∑ p : (α × F') × (K × K'), (ω ((p.1.1, p.1.2), (p.2.1, p.2.2))
    ((p.1.1, p.1.2), (p.2.1, p.2.2))).re

/-- **One finite block.** Its normalized marginals are barycenters of measures whose mean entropies
together are at most that of `μ`, divided by the trace of the block. -/
theorem exists_block_measures (hVuong : VuongTwoRowCompression) (hα : Fintype.card α ≤ 2)
    {ω : Matrix ((α × α') × (β × β')) ((α × α') × (β × β')) ℂ}
    {μ : Measure ((α × α') × (β × β') → ℂ)} (h : Represents μ ω) {I : ℝ} (hI0 : 0 ≤ I)
    (hI : ∫⁻ ψ, entropy (traceRight (pureProj ψ)) ∂μ ≤ ENNReal.ofReal I)
    (F' : Finset α') (K : Finset β) (K' : Finset β') (ht : 0 < blockTrace ω F' K K')
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (μ₁ : Measure (α × β → ℂ)) (ρ₁ : Matrix (α × β) (α × β) ℂ)
      (μ₂ : Measure (α' × β' → ℂ)) (ρ₂ : Matrix (α' × β') (α' × β') ℂ),
      Represents μ₁ ρ₁ ∧ Represents μ₂ ρ₂ ∧
      (∀ p q : α × β, p.2 ∈ K → q.2 ∈ K → ρ₁ p q = ((blockTrace ω F' K K')⁻¹ : ℝ) *
        ∑ e ∈ F' ×ˢ K', ω ((p.1, e.1), (p.2, e.2)) ((q.1, e.1), (q.2, e.2))) ∧
      (∀ p q : α' × β', p ∈ F' ×ˢ K' → q ∈ F' ×ˢ K' → ρ₂ p q = ((blockTrace ω F' K K')⁻¹ : ℝ) *
        ∑ e ∈ (Finset.univ : Finset α) ×ˢ K, ω ((e.1, p.1), (e.2, p.2)) ((e.1, q.1), (e.2, q.2))) ∧
      ∫⁻ ψ, entropy (traceRight (pureProj ψ)) ∂μ₁ + ∫⁻ ψ, entropy (traceRight (pureProj ψ)) ∂μ₂ ≤
        ENNReal.ofReal ((blockTrace ω F' K K')⁻¹ * I + 2 * ε) := by
  classical
  set t := blockTrace ω F' K K'
  let i : α × F' → α × α' := Prod.map id Subtype.val
  let j : K × K' → β × β' := Prod.map Subtype.val Subtype.val
  have hi : Function.Injective i := Function.injective_id.prodMap Subtype.val_injective
  have hj : Function.Injective j := Subtype.val_injective.prodMap Subtype.val_injective
  let ω₀ : Matrix ((α × F') × (K × K')) ((α × F') × (K × K')) ℂ :=
    ω.submatrix (Prod.map i j) (Prod.map i j)
  have hω₀ : ω₀.PosSemidef := h.posSemidef.submatrix _
  have htr : ω₀.trace.re = t := by
    rw [Matrix.trace, Complex.re_sum]; rfl
  let ρ₀ : Matrix ((α × F') × (K × K')) ((α × F') × (K × K')) ℂ := ((t⁻¹ : ℝ) : ℂ) • ω₀
  have hρ₀ : IsDensityMatrix ρ₀ := by
    refine ⟨posSemidef_smul_real hω₀ (inv_nonneg.mpr ht.le), ?_⟩
    rw [Matrix.trace_smul, trace_eq_ofReal hω₀, htr, smul_eq_mul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ ht.ne', Complex.ofReal_one]
  have hE : t * entanglementOfFormation ρ₀ ≤ I := by
    have h1 := (mul_eof_le_lintegral hi hj h hρ₀ ht fun p q => by
      change ω₀ p q = (t : ℂ) * (((t⁻¹ : ℝ) : ℂ) * ω₀ p q)
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ht.ne', Complex.ofReal_one,
        one_mul]).trans hI
    exact (ENNReal.ofReal_le_ofReal_iff hI0).mp h1
  have hsup := eof_superadditive_fintype hVuong hα hρ₀
  have hm1 := marginalAB_isDensityMatrix hρ₀
  have hm2 := marginalA'B'_isDensityMatrix hρ₀
  obtain ⟨μ₁, ρ₁, hμ₁, hρ₁, hS₁⟩ := exists_represents_extend (i := (id : α → α))
    (j := (Subtype.val : K → β)) Function.injective_id Subtype.val_injective hm1 hε
  obtain ⟨μ₂, ρ₂, hμ₂, hρ₂, hS₂⟩ := exists_represents_extend (i := (Subtype.val : F' → α'))
    (j := (Subtype.val : K' → β')) Subtype.val_injective Subtype.val_injective hm2 hε
  refine ⟨μ₁, ρ₁, μ₂, ρ₂, hμ₁, hμ₂, ?_, ?_, ?_⟩
  · intro p q hp hq
    have h1 := hρ₁ (p.1, ⟨p.2, hp⟩) (q.1, ⟨q.2, hq⟩)
    refine Eq.trans h1 ?_
    rw [Finset.sum_product, Finset.mul_sum, marginalAB, ← Finset.sum_coe_sort F']
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_coe_sort K']
    rfl
  · intro p q hp hq
    rw [Finset.mem_product] at hp hq
    have h1 := hρ₂ (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩) (⟨q.1, hq.1⟩, ⟨q.2, hq.2⟩)
    refine Eq.trans h1 ?_
    rw [Finset.sum_product, Finset.mul_sum, marginalA'B']
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_coe_sort K]
    rfl
  · have hn1 := entanglementOfFormation_nonneg' hm1
    have hn2 := entanglementOfFormation_nonneg' hm2
    refine (add_le_add hS₁ hS₂).trans ?_
    rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : entanglementOfFormation ρ₀ ≤ t⁻¹ * I := by
      rw [inv_mul_eq_div, le_div_iff₀ ht, mul_comm]; exact hE
    linarith

/-! ### The limit -/

lemma ennreal_liminf_add_le (u v : ℕ → ℝ≥0∞) :
    liminf u atTop + liminf v atTop ≤ liminf (fun n => u n + v n) atTop := by
  simp only [liminf_eq_iSup_iInf_of_nat]
  rw [ENNReal.iSup_add_iSup_of_monotone]
  · exact iSup_mono fun n => le_iInf₂ fun k hk => add_le_add (iInf₂_le k hk) (iInf₂_le k hk)
  · intro m n hmn
    exact le_iInf₂ fun k hk => iInf₂_le k (hmn.trans hk)
  · intro m n hmn
    exact le_iInf₂ fun k hk => iInf₂_le k (hmn.trans hk)

lemma tendsto_product {γ δ : Type*} {G : ℕ → Finset γ} {H : ℕ → Finset δ}
    (hG : Tendsto G atTop atTop) (hH : Tendsto H atTop atTop) :
    Tendsto (fun n => G n ×ˢ H n) atTop atTop := by
  refine tendsto_finsetProd_atTop.comp (g := fun p : Finset γ × Finset δ => p.1 ×ˢ p.2)
    (f := fun n => (G n, H n)) ?_
  rw [← prod_atTop_atTop_eq]
  exact hG.prodMk hH

lemma eventually_mem {γ : Type*} {G : ℕ → Finset γ} (hG : Tendsto G atTop atTop) (x : γ) :
    ∀ᶠ n in atTop, x ∈ G n := by
  filter_upwards [hG.eventually (eventually_ge_atTop {x})] with n hn
  exact hn (Finset.mem_singleton_self x)

/-- **Theorem 1.7 (1), superadditivity.** Given Vuong's inequality, for `dim A ≤ 2` and separable
`B`, `A'`, `B'`: `E_F^c(AA' : BB')_ω ≥ E_F^c(A : B)_ω + E_F^c(A' : B')_ω` in `[0, ∞]`. -/
theorem formationRoof_superadditive (hVuong : VuongTwoRowCompression) (hα : Fintype.card α ≤ 2)
    (ω : Matrix ((α × α') × (β × β')) ((α × α') × (β × β')) ℂ) :
    formationRoof (marginalFirst ω) + formationRoof (marginalSecond ω) ≤ formationRoof ω := by
  classical
  refine le_iInf₂ fun μ h => ?_
  by_cases htop : ∫⁻ ψ, entropy (traceRight (pureProj ψ)) ∂μ = ⊤
  · rw [htop]; exact le_top
  set I := (∫⁻ ψ, entropy (traceRight (pureProj ψ)) ∂μ).toReal
  have hI : ∫⁻ ψ, entropy (traceRight (pureProj ψ)) ∂μ = ENNReal.ofReal I :=
    (ENNReal.ofReal_toReal htop).symm
  have hI0 : 0 ≤ I := ENNReal.toReal_nonneg
  obtain ⟨F', hF'⟩ := exists_seq_tendsto (atTop : Filter (Finset α'))
  obtain ⟨K, hK⟩ := exists_seq_tendsto (atTop : Filter (Finset β))
  obtain ⟨K', hK'⟩ := exists_seq_tendsto (atTop : Filter (Finset β'))
  have huniv : Tendsto (fun _ : ℕ => (Finset.univ : Finset α)) atTop atTop :=
    tendsto_atTop.mpr fun b => Eventually.of_forall fun _ => Finset.subset_univ b
  -- the traces of the blocks tend to one
  have hdiag := h.hasSum_diag
  have ht1 : Tendsto (fun n => blockTrace ω (F' n) (K n) (K' n)) atTop (𝓝 1) := by
    have h1 := (Complex.hasSum_re hdiag).comp (tendsto_product (tendsto_product huniv hF') (tendsto_product hK hK'))
    refine h1.congr fun n => ?_
    simp only [Function.comp_apply]
    rw [Finset.sum_product, Finset.sum_product, blockTrace, Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_coe_sort (F' n)]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.sum_product, Fintype.sum_prod_type, ← Finset.sum_coe_sort (K n)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_coe_sort (K' n)]
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht1.eventually (lt_mem_nhds (zero_lt_one' ℝ)))
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε : ∀ n, 0 < ε n := fun n => by positivity
  choose μ₁ ρ₁ μ₂ ρ₂ hμ₁ hμ₂ hρ₁ hρ₂ hS using fun n : ℕ =>
    exists_block_measures hVuong hα h hI0 hI.le (F' (n + N)) (K (n + N)) (K' (n + N))
      (hN _ (Nat.le_add_left N n)) (hε n)
  have hshift := tendsto_add_atTop_nat N
  have htinv : Tendsto (fun n => (blockTrace ω (F' (n + N)) (K (n + N)) (K' (n + N)))⁻¹) atTop
      (𝓝 1) := by
    simpa using (ht1.comp hshift).inv₀ one_ne_zero
  have htinvC : Tendsto (fun n => (((blockTrace ω (F' (n + N)) (K (n + N)) (K' (n + N)))⁻¹ : ℝ) : ℂ))
      atTop (𝓝 1) := by
    have h1 := (Complex.continuous_ofReal.tendsto 1).comp htinv
    rwa [Complex.ofReal_one] at h1
  -- the marginals of the blocks tend to the marginals
  have hsum1 : ∀ p q : α × β, Summable fun e : α' × β' =>
      ω ((p.1, e.1), (p.2, e.2)) ((q.1, e.1), (q.2, e.2)) := by
    intro p q
    have hd := (Complex.hasSum_re hdiag).summable
    have hinj : ∀ r : α × β, Function.Injective fun e : α' × β' => ((r.1, e.1), (r.2, e.2)) := by
      intro r x y hxy
      simp only [Prod.mk.injEq] at hxy
      exact Prod.ext hxy.1.2 hxy.2.2
    exact Summable.of_norm_bounded ((hd.comp_injective (hinj p)).add (hd.comp_injective (hinj q)))
      fun e => h.norm_entry_le _ _
  have hsum2 : ∀ p q : α' × β', Summable fun e : α × β =>
      ω ((e.1, p.1), (e.2, p.2)) ((e.1, q.1), (e.2, q.2)) := by
    intro p q
    have hd := (Complex.hasSum_re hdiag).summable
    have hinj : ∀ r : α' × β', Function.Injective fun e : α × β => ((e.1, r.1), (e.2, r.2)) := by
      intro r x y hxy
      simp only [Prod.mk.injEq] at hxy
      exact Prod.ext hxy.1.1 hxy.2.1
    exact Summable.of_norm_bounded ((hd.comp_injective (hinj p)).add (hd.comp_injective (hinj q)))
      fun e => h.norm_entry_le _ _
  have hlim1 : ∀ p q, Tendsto (fun n => ρ₁ n p q) atTop (𝓝 (marginalFirst ω p q)) := by
    intro p q
    have h1 := htinvC.mul ((hsum1 p q).hasSum.comp ((tendsto_product hF' hK').comp hshift))
    rw [one_mul] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_mem (hK.comp hshift) p.2, eventually_mem (hK.comp hshift) q.2] with n hp hq
    exact (hρ₁ n p q hp hq).symm
  have hlim2 : ∀ p q, Tendsto (fun n => ρ₂ n p q) atTop (𝓝 (marginalSecond ω p q)) := by
    intro p q
    have h1 := htinvC.mul ((hsum2 p q).hasSum.comp ((tendsto_product huniv hK).comp hshift))
    rw [one_mul] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_mem ((tendsto_product hF' hK').comp hshift) p,
      eventually_mem ((tendsto_product hF' hK').comp hshift) q] with n hp hq
    exact (hρ₂ n p q hp hq).symm
  -- the marginals have trace one
  have htr1 : HasSum (fun p => marginalFirst ω p p) 1 := by
    have e : (α × β) × (α' × β') ≃ (α × α') × (β × β') := Equiv.prodProdProdComm α β α' β'
    have h1 := (Equiv.prodProdProdComm α β α' β').hasSum_iff.mpr hdiag
    exact h1.prod_fiberwise fun p => (hsum1 p p).hasSum
  have htr2 : HasSum (fun p => marginalSecond ω p p) 1 := by
    have h1 := ((Equiv.prodComm (α' × β') (α × β)).trans
      (Equiv.prodProdProdComm α β α' β')).hasSum_iff.mpr hdiag
    exact h1.prod_fiberwise fun p => (hsum2 p p).hasSum
  refine (add_le_add (formationRoof_le_liminf htr1 hlim1 hμ₁)
    (formationRoof_le_liminf htr2 hlim2 hμ₂)).trans ((ennreal_liminf_add_le _ _).trans ?_)
  have hbound : Tendsto (fun n => ENNReal.ofReal
      ((blockTrace ω (F' (n + N)) (K (n + N)) (K' (n + N)))⁻¹ * I + 2 * ε n)) atTop
      (𝓝 (ENNReal.ofReal I)) := by
    refine ENNReal.tendsto_ofReal ?_
    have h1 := (htinv.mul_const I).add
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2)
    simpa [ε] using h1
  rw [hI, ← hbound.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall hS)

end Superadditive

/-! ### Products -/

section Product

variable {α β α' β' : Type*}

/-- The product vector `ψ ⊗ φ` on the cut `AA' : BB'`. -/
def tensorVec (ψ : α × β → ℂ) (φ : α' × β' → ℂ) : (α × α') × (β × β') → ℂ :=
  fun p => ψ (p.1.1, p.2.1) * φ (p.1.2, p.2.2)

lemma hasSum_tensorVec {ψ : α × β → ℂ} {φ : α' × β' → ℂ} (hψ : HasSum (fun p => ‖ψ p‖ ^ 2) 1)
    (hφ : HasSum (fun p => ‖φ p‖ ^ 2) 1) : HasSum (fun p => ‖tensorVec ψ φ p‖ ^ 2) 1 := by
  rw [← (Equiv.prodProdProdComm α β α' β').hasSum_iff]
  have h := hψ.mul hφ (hψ.summable.mul_of_nonneg hφ.summable (fun _ => by positivity)
    fun _ => by positivity)
  rw [one_mul] at h
  refine h.congr_fun fun p => ?_
  simp [tensorVec, mul_pow]

lemma sum_block_le {v : α × β → ℂ} (hv : HasSum (fun p => ‖v p‖ ^ 2) 1) (a : Finset α)
    (b : Finset β) : ∑ q : a × b, ‖v (q.1, q.2)‖ ^ 2 ≤ 1 := by
  have h2 := sum_le_hasSum (a ×ˢ b) (fun p _ => by positivity) hv
  rw [Finset.sum_product, ← Finset.sum_coe_sort a] at h2
  rw [Fintype.sum_prod_type]
  refine le_trans (le_of_eq ?_) h2
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_coe_sort b]

/-- The entropy of a product vector is at most the sum of the entropies. -/
lemma entropy_tensorVec_le {ψ : α × β → ℂ} {φ : α' × β' → ℂ}
    (hψ : HasSum (fun p => ‖ψ p‖ ^ 2) 1) (hφ : HasSum (fun p => ‖φ p‖ ^ 2) 1) :
    entropy (traceRight (pureProj (tensorVec ψ φ))) ≤
      entropy (traceRight (pureProj ψ)) + entropy (traceRight (pureProj φ)) := by
  classical
  rw [entropy_eq_iSup (hasSum_tensorVec hψ hφ), entropy_eq_iSup hψ, entropy_eq_iSup hφ]
  refine iSup_le fun ⟨s, t⟩ => ?_
  let s1 := s.image Prod.fst
  let s2 := s.image Prod.snd
  let t1 := t.image Prod.fst
  let t2 := t.image Prod.snd
  let f : s → s1 × s2 := fun a => (⟨a.1.1, Finset.mem_image_of_mem _ a.2⟩,
    ⟨a.1.2, Finset.mem_image_of_mem _ a.2⟩)
  let g : t → t1 × t2 := fun a => (⟨a.1.1, Finset.mem_image_of_mem _ a.2⟩,
    ⟨a.1.2, Finset.mem_image_of_mem _ a.2⟩)
  have hf : Function.Injective f := fun a b hab => by
    simp only [f, Prod.mk.injEq, Subtype.mk.injEq] at hab
    exact Subtype.ext (Prod.ext hab.1 hab.2)
  have hg : Function.Injective g := fun a b hab => by
    simp only [g, Prod.mk.injEq, Subtype.mk.injEq] at hab
    exact Subtype.ext (Prod.ext hab.1 hab.2)
  have h1 := pureEnt_comp_le (fun p : (s1 × s2) × (t1 × t2) =>
    (fun q : s1 × t1 => ψ (q.1, q.2)) (p.1.1, p.2.1) *
      (fun q : s2 × t2 => φ (q.1, q.2)) (p.1.2, p.2.2)) hf hg
  rw [pureEnt_tensor (fun q : s1 × t1 => ψ (q.1, q.2)) fun q : s2 × t2 => φ (q.1, q.2)] at h1
  have h3 : blockEnt s t (tensorVec ψ φ) ≤ blockEnt s1 t1 ψ + blockEnt s2 t2 φ :=
    h1.trans (add_le_add (mul_le_of_le_one_left (pureEnt_nonneg _) (sum_block_le hφ s2 t2))
      (mul_le_of_le_one_left (pureEnt_nonneg _) (sum_block_le hψ s1 t1)))
  refine (ENNReal.ofReal_le_ofReal h3).trans ?_
  rw [ENNReal.ofReal_add (blockEnt_nonneg _ _ _) (blockEnt_nonneg _ _ _)]
  exact add_le_add
    (le_iSup (fun p : Finset α × Finset β => ENNReal.ofReal (blockEnt p.1 p.2 ψ)) (s1, t1))
    (le_iSup (fun p : Finset α' × Finset β' => ENNReal.ofReal (blockEnt p.1 p.2 φ)) (s2, t2))

variable [Countable α] [Countable β] [Countable α'] [Countable β']

lemma Represents.aemeasurable_entropy {μ : Measure (α × β → ℂ)} {ρ : Matrix (α × β) (α × β) ℂ}
    (h : Represents μ ρ) : AEMeasurable (fun ψ => entropy (traceRight (pureProj ψ))) μ := by
  classical
  refine ⟨fun ψ => ⨆ p : Finset α × Finset β, ENNReal.ofReal (blockEnt p.1 p.2 ψ),
    Measurable.iSup fun p => (continuous_blockEnt p.1 p.2).measurable.ennreal_ofReal, ?_⟩
  exact h.unit.mono fun ψ hψ => entropy_eq_iSup hψ

omit [Countable β] in
/-- The unit vectors are a Borel set. -/
lemma measurableSet_unit : MeasurableSet {ψ : α → ℂ | HasSum (fun i => ‖ψ i‖ ^ 2) 1} := by
  have h : {ψ : α → ℂ | HasSum (fun i => ‖ψ i‖ ^ 2) 1} =
      {ψ : α → ℂ | ∑' i, ENNReal.ofReal (‖ψ i‖ ^ 2) = 1} := by
    ext ψ
    have hnn : ∀ i, 0 ≤ ‖ψ i‖ ^ 2 := fun i => by positivity
    constructor
    · intro (hψ : HasSum (fun i => ‖ψ i‖ ^ 2) 1)
      change ∑' i, ENNReal.ofReal (‖ψ i‖ ^ 2) = 1
      rw [← ENNReal.ofReal_tsum_of_nonneg hnn hψ.summable, hψ.tsum_eq, ENNReal.ofReal_one]
    · intro (hψ : ∑' i, ENNReal.ofReal (‖ψ i‖ ^ 2) = 1)
      have hs : Summable fun i => ‖ψ i‖ ^ 2 := by
        have h1 := ENNReal.summable_toReal (hψ.trans_ne ENNReal.one_ne_top)
        simpa [ENNReal.toReal_ofReal (hnn _)] using h1
      rw [← ENNReal.ofReal_tsum_of_nonneg hnn hs] at hψ
      have h2 := congrArg ENNReal.toReal hψ
      rw [ENNReal.toReal_ofReal (tsum_nonneg hnn), ENNReal.toReal_one] at h2
      exact h2 ▸ hs.hasSum
  rw [h]
  exact measurableSet_eq_fun (Measurable.ennreal_tsum fun i => by fun_prop) measurable_const

lemma measurable_tensorVec :
    Measurable fun z : (α × β → ℂ) × (α' × β' → ℂ) => tensorVec z.1 z.2 := by
  rw [measurable_pi_iff]
  intro p
  unfold tensorVec
  fun_prop

/-- The product of two measures represents the product state. -/
theorem Represents.tensor {μ : Measure (α × β → ℂ)} {ρ : Matrix (α × β) (α × β) ℂ}
    {ν : Measure (α' × β' → ℂ)} {σ : Matrix (α' × β') (α' × β') ℂ} (hμ : Represents μ ρ)
    (hν : Represents ν σ) :
    Represents ((μ.prod ν).map fun z => tensorVec z.1 z.2) (bipartiteTensor ρ σ) := by
  have := hμ.prob
  have := hν.prob
  refine ⟨(Measure.isProbabilityMeasure_map_iff measurable_tensorVec.aemeasurable).mpr inferInstance, ?_, ?_⟩
  · rw [ae_map_iff measurable_tensorVec.aemeasurable measurableSet_unit]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hμ.unit,
      Measure.quasiMeasurePreserving_snd.ae hν.unit] with z h1 h2
    exact hasSum_tensorVec h1 h2
  · intro p q
    rw [integral_map measurable_tensorVec.aemeasurable (by fun_prop)]
    have h1 : ∀ z : (α × β → ℂ) × (α' × β' → ℂ), tensorVec z.1 z.2 p * star (tensorVec z.1 z.2 q) =
        (z.1 (p.1.1, p.2.1) * star (z.1 (q.1.1, q.2.1))) *
          (z.2 (p.1.2, p.2.2) * star (z.2 (q.1.2, q.2.2))) := by
      intro z
      simp only [tensorVec, star_mul']
      ring
    simp only [h1]
    rw [integral_prod_mul (fun ψ : α × β → ℂ => ψ (p.1.1, p.2.1) * star (ψ (q.1.1, q.2.1)))
      fun φ : α' × β' → ℂ => φ (p.1.2, p.2.2) * star (φ (q.1.2, q.2.2)), hμ.barycenter,
      hν.barycenter]
    rfl

/-- Subadditivity of the measure convex roof, for all separable spaces. -/
theorem formationRoof_tensor_le (ρ : Matrix (α × β) (α × β) ℂ) (σ : Matrix (α' × β') (α' × β') ℂ) :
    formationRoof (bipartiteTensor ρ σ) ≤ formationRoof ρ + formationRoof σ := by
  have key : ∀ (μ : Measure (α × β → ℂ)) (ν : Measure (α' × β' → ℂ)), Represents μ ρ →
      Represents ν σ → formationRoof (bipartiteTensor ρ σ) ≤
        ∫⁻ ψ, entropy (traceRight (pureProj ψ)) ∂μ + ∫⁻ φ, entropy (traceRight (pureProj φ)) ∂ν := by
    intro μ ν hμ hν
    have := hμ.prob
    have := hν.prob
    have hm1 := hμ.aemeasurable_entropy
    have hm2 := hν.aemeasurable_entropy
    calc formationRoof (bipartiteTensor ρ σ)
        ≤ ∫⁻ v, entropy (traceRight (pureProj v)) ∂((μ.prod ν).map fun z => tensorVec z.1 z.2) :=
          formationRoof_le (hμ.tensor hν)
      _ ≤ ∫⁻ z, entropy (traceRight (pureProj (tensorVec z.1 z.2))) ∂(μ.prod ν) :=
          lintegral_map_le _ measurable_tensorVec.aemeasurable
      _ ≤ ∫⁻ z, (entropy (traceRight (pureProj z.1)) + entropy (traceRight (pureProj z.2)))
            ∂(μ.prod ν) := by
          refine lintegral_mono_ae ?_
          filter_upwards [Measure.quasiMeasurePreserving_fst.ae hμ.unit,
            Measure.quasiMeasurePreserving_snd.ae hν.unit] with z h1 h2
          exact entropy_tensorVec_le h1 h2
      _ = ∫⁻ z, entropy (traceRight (pureProj z.1)) ∂(μ.prod ν) +
            ∫⁻ z, entropy (traceRight (pureProj z.2)) ∂(μ.prod ν) :=
          lintegral_add_left' (hm1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst) _
      _ = _ := by
          have e1 := lintegral_prod_mul (μ := μ) (ν := ν) hm1
            (aemeasurable_const (b := (1 : ℝ≥0∞)))
          have e2 := lintegral_prod_mul (μ := μ) (ν := ν)
            (aemeasurable_const (b := (1 : ℝ≥0∞))) hm2
          simp only [mul_one, one_mul, lintegral_const, measure_univ] at e1 e2
          rw [e1, e2]
  conv_rhs => rw [formationRoof, formationRoof]
  rw [ENNReal.iInf_add]
  refine le_iInf fun μ => ?_
  rw [ENNReal.iInf_add]
  refine le_iInf fun hμ => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun ν => ?_
  rw [ENNReal.add_iInf]
  exact le_iInf fun hν => key μ ν hμ hν

omit [Countable α] [Countable β] [Countable α'] [Countable β'] in
lemma marginalFirst_tensor (ρ : Matrix (α × β) (α × β) ℂ) {σ : Matrix (α' × β') (α' × β') ℂ}
    (hσ : HasSum (fun p => σ p p) 1) : marginalFirst (bipartiteTensor ρ σ) = ρ := by
  ext p q
  have h := hσ.mul_left (ρ p q)
  rw [mul_one] at h
  exact h.tsum_eq

omit [Countable α] [Countable β] [Countable α'] [Countable β'] in
lemma marginalSecond_tensor {ρ : Matrix (α × β) (α × β) ℂ} (hρ : HasSum (fun p => ρ p p) 1)
    (σ : Matrix (α' × β') (α' × β') ℂ) : marginalSecond (bipartiteTensor ρ σ) = σ := by
  ext p q
  have h := hρ.mul_right (σ p q)
  rw [one_mul] at h
  exact h.tsum_eq

omit [Countable α] in
/-- **Theorem 1.7 (1), products.** Given Vuong's inequality, for `dim A ≤ 2`:
`E_F^c(ρ ⊗ σ) = E_F^c(ρ) + E_F^c(σ)` in `[0, ∞]`. -/
theorem formationRoof_tensor [Fintype α] (hVuong : VuongTwoRowCompression)
    (hα : Fintype.card α ≤ 2) {ρ : Matrix (α × β) (α × β) ℂ} {σ : Matrix (α' × β') (α' × β') ℂ}
    (hρ : IsState ρ) (hσ : IsState σ) :
    formationRoof (bipartiteTensor ρ σ) = formationRoof ρ + formationRoof σ := by
  refine le_antisymm (formationRoof_tensor_le ρ σ) ?_
  have h := formationRoof_superadditive hVuong hα (bipartiteTensor ρ σ)
  rwa [marginalFirst_tensor ρ hσ.2, marginalSecond_tensor hρ.2 σ] at h

end Product

/-! ### Finite dimensions -/

/-- **For finite-dimensional spaces the measure convex roof is the entanglement of formation** of
`Core`, the infimum over finite ensembles. -/
theorem formationRoof_eq_ofReal {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsDensityMatrix ρ) :
    formationRoof ρ = ENNReal.ofReal (entanglementOfFormation ρ) := by
  refine le_antisymm ?_ (le_iInf₂ fun μ h => ?_)
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨μ, ρ', hμ, hρ', hS⟩ := exists_represents_extend (i := (id : α → α))
      (j := (id : β → β)) Function.injective_id Function.injective_id hρ (ε := ε) hε
    have h1 : ρ' = ρ := by ext p q; exact hρ' p q
    rw [h1] at hμ
    refine (formationRoof_le hμ).trans (hS.trans (le_of_eq ?_))
    rw [ENNReal.ofReal_add (entanglementOfFormation_nonneg' hρ) ε.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  · have h1 := mul_eof_le_lintegral (i := (id : α → α)) (j := (id : β → β))
      Function.injective_id Function.injective_id h hρ one_pos fun p q => by simp
    rwa [one_mul] at h1

end QubitAdditivity
