/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import QubitAdditivity.Separable.Cost

/-!
# The Schmidt rank in a protocol, and overlaps with vectors of small rank

All vectors that a protocol reaches from `Φ_k` have a Schmidt rank at most `k`. The squared overlap
of a vector `ψ` with a unit vector of Schmidt rank at most `k` is at most `k ^ t ‖ψ_A‖_{1 / (1 - t)}`.
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder ENNReal Topology InnerProductSpace
open Filter

/-! ### The rank in a protocol -/

section Rank

variable {α β α' β' X Y α₀ β₀ : Type} {k : ℕ}

/-- `v` is a sum of `k` product vectors of `ℓ²(α) ⊗ ℓ²(β)`. -/
def HasRank (k : ℕ) (v : α × β → ℂ) : Prop :=
  ∃ (a : Fin k → α → ℂ) (b : Fin k → β → ℂ), (∀ i, Summable fun x => ‖a i x‖ ^ 2) ∧
    (∀ i, Summable fun y => ‖b i y‖ ^ 2) ∧ ∀ p, v p = ∑ i, a i p.1 * b i p.2

lemma hasRank_maxEntangled (k : ℕ) : HasRank k (maxEntangled k) := by
  refine ⟨fun i x => if x = i then ((Real.sqrt k : ℝ) : ℂ)⁻¹ else 0,
    fun i y => if y = i then 1 else 0, fun i => (hasSum_fintype _).summable,
    fun i => (hasSum_fintype _).summable, fun p => ?_⟩
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, maxEntangled]

lemma summable_instrument {K : Y → Matrix α' α ℂ} (hK : IsInstrument K) (y : Y) {w : α → ℂ}
    (hw : Summable fun a => ‖w a‖ ^ 2) : Summable fun a' => ‖∑' a, K y a' a * w a‖ ^ 2 := by
  have h1 := tsum_apply_le hK w
  have h2 : ∑' a, ENNReal.ofReal (‖w a‖ ^ 2) ≠ ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun a => by positivity) hw]
    exact ENNReal.ofReal_ne_top
  have h3 := ENNReal.summable_toReal (ne_top_of_le_ne_top h2 h1)
  simp only [ENNReal.toReal_ofReal (sq_nonneg _)] at h3
  exact h3.comp_injective (i := fun a' => (y, a')) fun a b h => (Prod.ext_iff.mp h).2

lemma HasRank.actFirst {v : α × β → ℂ} (h : HasRank k v) {K : Y → Matrix α' α ℂ}
    (hK : IsInstrument K) (y : Y) : HasRank k (actFirst (K y) v) := by
  obtain ⟨a, b, ha, hb, hv⟩ := h
  refine ⟨fun i a' => ∑' x, K y a' x * a i x, b, fun i => summable_instrument hK y (ha i), hb,
    fun p => ?_⟩
  simp only [QubitAdditivity.actFirst, hv, Finset.mul_sum]
  have hs : ∀ i ∈ Finset.univ, Summable fun x => K y p.1 x * (a i x * b i p.2) := fun i _ => by
    simpa only [mul_assoc] using (summable_apply hK (y, p.1) (ha i)).mul_right (b i p.2)
  rw [Summable.tsum_finsetSum hs]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← tsum_mul_right]
  exact tsum_congr fun x => (mul_assoc _ _ _).symm

lemma HasRank.actSecond {v : α × β → ℂ} (h : HasRank k v) {L : Y → Matrix β' β ℂ}
    (hL : IsInstrument L) (y : Y) : HasRank k (actSecond (L y) v) := by
  obtain ⟨a, b, ha, hb, hv⟩ := h
  refine ⟨a, fun i b' => ∑' x, L y b' x * b i x, ha, fun i => summable_instrument hL y (hb i),
    fun p => ?_⟩
  simp only [QubitAdditivity.actSecond, hv, Finset.mul_sum]
  have hs : ∀ i ∈ Finset.univ, Summable fun x => L y p.2 x * (a i p.1 * b i x) := fun i _ => by
    refine ((summable_apply hL (y, p.2) (hb i)).mul_left (a i p.1)).congr fun x => ?_
    ring
  rw [Summable.tsum_finsetSum hs]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← tsum_mul_left]
  exact tsum_congr fun x => by ring

/-- Local operations and classical communication do not increase the Schmidt rank. -/
lemma Reachable.hasRank {ψ : α₀ × β₀ → ℂ} {v : X → α × β → ℂ} (h : Reachable ψ v)
    (hψ : HasRank k ψ) : ∀ x, HasRank k (v x) := by
  induction h with
  | start => exact fun _ => hψ
  | rename h e ih => exact fun x => ih (e x)
  | alice h K hK ih => exact fun z => (ih z.1).actFirst (hK z.1) z.2
  | bob h L hL ih => exact fun z => (ih z.1).actSecond (hL z.1) z.2

end Rank

/-! ### Hoelder's inequality for eigenvalues -/

section Hoelder

variable {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ]

lemma one_le_dilutionOrder {t : ℝ} (ht : 0 ≤ t) : 1 ≤ dilutionOrder t := by
  rw [dilutionOrder, ENNReal.one_le_inv, ENNReal.ofReal_le_one]
  linarith

lemma dilutionOrder_one : dilutionOrder 1 = ⊤ := by simp [dilutionOrder]

lemma dilutionOrder_ne_top {t : ℝ} (ht : t < 1) : dilutionOrder t ≠ ⊤ := by
  rw [dilutionOrder, ENNReal.inv_ne_top]
  exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'

lemma dilutionOrder_toReal {t : ℝ} (ht : t ≤ 1) : (dilutionOrder t).toReal = (1 - t)⁻¹ := by
  rw [dilutionOrder, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by linarith)]

/-- A sum of eigenvalues with weights `q ≤ 1` of total weight at most `k`. -/
lemma sum_weighted_eigenvalues_le {A : Matrix σ σ ℂ} (hA : A.PosSemidef) {q : σ → ℝ}
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) {k : ℕ} (hk : ∑ i, q i ≤ k) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) :
    ∑ i, hermEigenvalues A i * q i ≤ (k : ℝ) ^ t * matNorm (dilutionOrder t) A := by
  have hlam := hermEigenvalues_nonneg hA
  rcases ht1.eq_or_lt with h | h
  · subst h
    rw [dilutionOrder_one, matNorm_top, Real.rpow_one]
    calc ∑ i, hermEigenvalues A i * q i ≤ ∑ i, schattenInftyNorm A * q i :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_right (le_schattenInftyNorm hA i) (hq0 i)
      _ = schattenInftyNorm A * ∑ i, q i := (Finset.mul_sum _ _ _).symm
      _ ≤ schattenInftyNorm A * k := mul_le_mul_of_nonneg_left hk (schattenInftyNorm_nonneg' hA)
      _ = k * schattenInftyNorm A := mul_comm _ _
  have hr : 1 ≤ (dilutionOrder t).toReal := by
    rw [dilutionOrder_toReal h.le]
    exact (one_le_inv₀ (by linarith)).mpr (by linarith)
  simp only [matNorm, if_neg (dilutionOrder_ne_top h)]
  rw [schattenNorm_eq_of_posSemidef hA hr, dilutionOrder_toReal h.le]
  rcases ht0.eq_or_lt with h0 | h0
  · subst h0
    simp only [sub_zero, inv_one, Real.rpow_one, div_one, Real.rpow_zero, one_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (hlam i) (hq1 i)
  · have hpq : (1 - t)⁻¹.HolderConjugate t⁻¹ := by
      rw [Real.holderConjugate_iff]
      refine ⟨(one_lt_inv₀ (by linarith)).mpr (by linarith), ?_⟩
      rw [inv_inv, inv_inv]; ring
    have h1 := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq (fun i _ => hlam i)
      fun i _ => hq0 i
    refine h1.trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Finset.sum_nonneg fun i _ =>
      Real.rpow_nonneg (hlam i) _) _)
    rw [one_div, inv_inv]
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hq0 i) _) ?_ ht0
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) hk
    exact Real.rpow_le_self_of_le_one (hq0 i) (hq1 i) ((one_le_inv₀ h0).mpr ht1)

lemma exists_orthonormal_span {k : ℕ} (a : Fin k → EuclideanSpace ℂ σ) :
    ∃ (d : ℕ) (e : Fin d → EuclideanSpace ℂ σ), d ≤ k ∧ Orthonormal ℂ e ∧
      ∀ (i : Fin k) (x : EuclideanSpace ℂ σ), ⟪x, a i⟫_ℂ = ∑ l, ⟪x, e l⟫_ℂ * ⟪e l, a i⟫_ℂ := by
  let V := Submodule.span ℂ (Set.range a)
  let b := stdOrthonormalBasis ℂ V
  refine ⟨Module.finrank ℂ V, fun l => (b l : EuclideanSpace ℂ σ), ?_, ?_, fun i x => ?_⟩
  · have h := finrank_range_le_card (R := ℂ) a
    rwa [Fintype.card_fin] at h
  · exact b.orthonormal.comp_linearIsometry V.subtypeₗᵢ
  · let w : V := ⟨a i, Submodule.subset_span ⟨i, rfl⟩⟩
    have h1 : a i = ∑ l, ⟪(b l : EuclideanSpace ℂ σ), a i⟫_ℂ • (b l : EuclideanSpace ℂ σ) := by
      have h2 := congrArg (Subtype.val : V → EuclideanSpace ℂ σ) (b.sum_repr w).symm
      rw [Submodule.coe_sum] at h2
      refine h2.trans (Finset.sum_congr rfl fun l _ => ?_)
      rw [Submodule.coe_smul, b.repr_apply_apply]
      rfl
    conv_lhs => rw [h1, inner_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [inner_smul_right, mul_comm]

lemma column_inner (x y : EuclideanSpace ℂ σ) : ⟪x, y⟫_ℂ = ∑ i, star (x i) * y i := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [RCLike.inner_apply, mul_comm]; rfl

/-- The mean of `ψ_A` over an orthonormal family with at most `k` members. -/
lemma sum_quadForm_le (ψ : σ × κ → ℂ) {k d : ℕ} (hd : d ≤ k) {e : Fin d → EuclideanSpace ℂ σ}
    (he : Orthonormal ℂ e) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∑ l, ∑ b, ‖⟪(WithLp.toLp 2 fun a => ψ (a, b) : EuclideanSpace ℂ σ), e l⟫_ℂ‖ ^ 2 ≤
      (k : ℝ) ^ t * pureNorm (dilutionOrder t) ψ := by
  classical
  set A := ptraceR (pureProj ψ)
  have hA : A.PosSemidef := ptraceR_pureProj_posSemidef' ψ
  let u := hA.isHermitian.eigenvectorBasis
  have hquad : ∀ x : EuclideanSpace ℂ σ,
      ∑ b, ‖⟪(WithLp.toLp 2 fun a => ψ (a, b) : EuclideanSpace ℂ σ), x⟫_ℂ‖ ^ 2 =
        ∑ i, hermEigenvalues A i * ‖⟪u i, x⟫_ℂ‖ ^ 2 := by
    intro x
    have h1 := herm_quadForm_eq_sum_eigenvalues hA.isHermitian fun a => x a
    have h2 : ∀ i, ((hA.isHermitian.eigenvectorUnitary : Matrix σ σ ℂ)ᴴ *ᵥ fun a => x a) i =
        ⟪u i, x⟫_ℂ := by
      intro i
      rw [column_inner, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.conjTranspose_apply, Matrix.IsHermitian.eigenvectorUnitary_apply]
    simp only [h2] at h1
    rw [← h1]
    have h3 : star (fun a => x a) ⬝ᵥ (A *ᵥ fun a => x a) = ((∑ b,
        ‖⟪(WithLp.toLp 2 fun a => ψ (a, b) : EuclideanSpace ℂ σ), x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      have h4 : ∀ b, ((‖⟪(WithLp.toLp 2 fun a => ψ (a, b) : EuclideanSpace ℂ σ), x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) =
          ∑ a, ∑ c, star (x a) * (ψ (a, b) * star (ψ (c, b))) * x c := by
        intro b
        rw [← mul_star_re, column_inner, mul_comm, star_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
        rw [star_mul', star_star]
        ring
      simp only [h4, dotProduct, Matrix.mulVec, Pi.star_apply, A, ptraceR, pureProj,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      conv_rhs => rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => by ring
    rw [h3, Complex.ofReal_re]
  simp only [hquad]
  rw [Finset.sum_comm]
  have h5 : ∀ i, ∑ l, hermEigenvalues A i * ‖⟪u i, e l⟫_ℂ‖ ^ 2 =
      hermEigenvalues A i * ∑ l, ‖⟪u i, e l⟫_ℂ‖ ^ 2 := fun i => (Finset.mul_sum _ _ _).symm
  simp only [h5]
  refine sum_weighted_eigenvalues_le hA (fun i => Finset.sum_nonneg fun l _ => sq_nonneg _)
    (fun i => ?_) ?_ ht0 ht1
  · have h6 := he.sum_inner_products_le (u i) (s := Finset.univ)
    rw [u.orthonormal.1 i, one_pow] at h6
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun l _ => ?_)) h6
    rw [norm_inner_symm]
  · rw [Finset.sum_comm]
    have h7 : ∀ l, ∑ i, ‖⟪u i, e l⟫_ℂ‖ ^ 2 = 1 := fun l => by
      rw [u.sum_sq_norm_inner_right, he.1 l, one_pow]
    simp only [h7, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact_mod_cast hd

/-- **Overlap with a vector of small Schmidt rank.** -/
theorem overlap_sq_le (ψ φ : σ × κ → ℂ) {k : ℕ} (a : Fin k → σ → ℂ) (b : Fin k → κ → ℂ)
    (hφ : ∀ p, φ p = ∑ i, a i p.1 * b i p.2) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖∑ p, star (ψ p) * φ p‖ ^ 2 ≤
      (k : ℝ) ^ t * pureNorm (dilutionOrder t) ψ * ∑ p, ‖φ p‖ ^ 2 := by
  classical
  obtain ⟨d, e, hd, he, hspan⟩ := exists_orthonormal_span
    fun i => (WithLp.toLp 2 (a i) : EuclideanSpace ℂ σ)
  let Ψ : κ → EuclideanSpace ℂ σ := fun y => WithLp.toLp 2 fun x => ψ (x, y)
  let Φ : κ → EuclideanSpace ℂ σ := fun y => WithLp.toLp 2 fun x => φ (x, y)
  have hΦ : ∀ y, Φ y = ∑ i, b i y • (WithLp.toLp 2 (a i) : EuclideanSpace ℂ σ) := by
    intro y
    ext x
    simp only [Φ, hφ, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hexp : ∀ y, ⟪Ψ y, Φ y⟫_ℂ = ∑ l, ⟪Ψ y, e l⟫_ℂ * ⟪e l, Φ y⟫_ℂ := by
    intro y
    have hs : ∀ x : EuclideanSpace ℂ σ, ⟪x, Φ y⟫_ℂ =
        ∑ i, b i y * ⟪x, (WithLp.toLp 2 (a i) : EuclideanSpace ℂ σ)⟫_ℂ := by
      intro x
      rw [hΦ, inner_sum]
      exact Finset.sum_congr rfl fun i _ => inner_smul_right _ _ _
    calc ⟪Ψ y, Φ y⟫_ℂ = ∑ i, b i y * ∑ l, ⟪Ψ y, e l⟫_ℂ *
          ⟪e l, (WithLp.toLp 2 (a i) : EuclideanSpace ℂ σ)⟫_ℂ := by
          rw [hs]
          exact Finset.sum_congr rfl fun i _ => by rw [hspan i (Ψ y)]
      _ = ∑ l, ⟪Ψ y, e l⟫_ℂ * ∑ i, b i y *
          ⟪e l, (WithLp.toLp 2 (a i) : EuclideanSpace ℂ σ)⟫_ℂ := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring
      _ = _ := Finset.sum_congr rfl fun l _ => by rw [hs]
  have h1 : ∑ p, star (ψ p) * φ p = ∑ y, ∑ l, ⟪Ψ y, e l⟫_ℂ * ⟪e l, Φ y⟫_ℂ := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← hexp, column_inner]
  have h2 : ‖∑ p, star (ψ p) * φ p‖ ≤ ∑ q : κ × Fin d, ‖⟪Ψ q.1, e q.2⟫_ℂ‖ * ‖⟪e q.2, Φ q.1⟫_ℂ‖ := by
    rw [h1, ← Fintype.sum_prod_type']
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun q _ => norm_mul _ _
  have h3 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun q : κ × Fin d => ‖⟪Ψ q.1, e q.2⟫_ℂ‖) fun q => ‖⟪e q.2, Φ q.1⟫_ℂ‖
  have h4 : ∑ q : κ × Fin d, ‖⟪Ψ q.1, e q.2⟫_ℂ‖ ^ 2 ≤
      (k : ℝ) ^ t * pureNorm (dilutionOrder t) ψ := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    exact sum_quadForm_le ψ hd he ht0 ht1
  have h5 : ∑ q : κ × Fin d, ‖⟪e q.2, Φ q.1⟫_ℂ‖ ^ 2 ≤ ∑ p, ‖φ p‖ ^ 2 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm (γ := σ)]
    refine Finset.sum_le_sum fun y _ => ?_
    refine (he.sum_inner_products_le (Φ y) (s := Finset.univ)).trans (le_of_eq ?_)
    rw [EuclideanSpace.norm_sq_eq]
  refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans (h3.trans ?_)
  exact mul_le_mul h4 h5 (Finset.sum_nonneg fun q _ => sq_nonneg _)
    ((Finset.sum_nonneg fun q _ => sq_nonneg _).trans h4)

end Hoelder

end QubitAdditivity
