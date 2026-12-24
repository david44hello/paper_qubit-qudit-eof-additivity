/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import QubitAdditivity.Separable.Rank

/-!
# The fidelity with states of small Schmidt number

If `ω` is a mean state of vectors of Schmidt rank at most `k` with mass at most one, then
`F(ρ, ω) ≤ k ^ t L_{1 / (1 - t)}(ρ)` for `0 ≤ t ≤ 1`.
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder ENNReal Topology
open Filter

/-! ### Ensembles below a block -/

section Below

variable {α β : Type*} [Countable α] [Countable β] {r : ℝ≥0∞} {σ κ : Type*} [Fintype σ] [Fintype κ]
  [DecidableEq σ] [DecidableEq κ]

lemma exists_sum_pureProj {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Matrix ι ι ℂ}
    (hR : R.PosSemidef) : ∃ z : ι → ι → ℂ, ∑ l, pureProj (z l) = R := by
  refine ⟨fun l a => psdPower (1 / 2) R a l, ?_⟩
  ext a c
  have h1 := congrFun (congrFun (psdPower_half_mul_self hR) a) c
  rw [Matrix.mul_apply] at h1
  rw [Matrix.sum_apply, ← h1]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [pureProj, (psdPower_isHermitian (1 / 2) R).apply]

/-- Finitely many vectors `w_l` with `∑ |w_l⟩⟨w_l|` below a block of `ρ` give a lower bound of the
norm roof. -/
theorem ofReal_sum_pureNorm_le_of_le (hr : 1 ≤ r) {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsState ρ)
    {i : σ → α} {j : κ → β} (hi : Function.Injective i) (hj : Function.Injective j) {M : Type*}
    [Fintype M] (w : M → σ × κ → ℂ)
    (h : (ρ.submatrix (Prod.map i j) (Prod.map i j) - ∑ l, pureProj (w l)).PosSemidef) :
    ENNReal.ofReal (∑ l, pureNorm r (w l)) ≤ normRoof r ρ := by
  obtain ⟨z, hz⟩ := exists_sum_pureProj h
  let e : M ⊕ (σ × κ) ≃ Fin (Fintype.card (M ⊕ (σ × κ))) := Fintype.equivFin _
  have h1 := ofReal_sum_pureNorm_le hr hρ hi hj (fun l => Sum.elim w z (e.symm l)) fun p q => by
    rw [e.symm.sum_comp fun l => Sum.elim w z l p * star (Sum.elim w z l q), Fintype.sum_sum_type]
    have h2 := congrFun (congrFun hz p) q
    rw [Matrix.sub_apply, Matrix.sum_apply, Matrix.sum_apply] at h2
    simp only [Sum.elim_inl, Sum.elim_inr]
    simp only [pureProj, Matrix.submatrix_apply] at h2
    rw [h2, add_sub_cancel]
    rfl
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) h1
  rw [e.symm.sum_comp fun l => pureNorm r (Sum.elim w z l), Fintype.sum_sum_type]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun l _ => pureNorm_nonneg hr _)

end Below

/-! ### Transfer of a purification to an ensemble, on a finite block -/

section Transfer

variable {τ : Type} [Fintype τ] [DecidableEq τ] {X : Type} {A C G : Matrix τ τ ℂ}
  {ψ φ : τ × ℕ → ℂ} {v : X → τ → ℂ}

/-- The columns of `C` vanish on the kernel of `G`. -/
lemma cross_mul_support (hG : G.PosSemidef)
    (hφ : ∀ p q, HasSum (fun n => φ (p, n) * star (φ (q, n))) (G p q))
    (hC : ∀ p q, HasSum (fun n => ψ (p, n) * star (φ (q, n))) (C p q)) :
    C * psdPower 0 G = C := by
  set P := psdPower 0 G
  have hP : P.IsHermitian := psdPower_isHermitian 0 G
  set Q := 1 - P
  have hQ : Q.IsHermitian := Matrix.isHermitian_one.sub hP
  have hQG : Q * G * Q = 0 := by
    rw [show Q * G = 0 by rw [Matrix.sub_mul, Matrix.one_mul, psdPower_zero_mul hG, sub_self],
      Matrix.zero_mul]
  have hzero : ∀ q n, ∑ a, Q q a * φ (a, n) = 0 := by
    intro q
    have h1 : HasSum (fun n => (∑ a, Q q a * φ (a, n)) * star (∑ c, Q q c * φ (c, n))) 0 := by
      have h2 : HasSum (fun n => ∑ a, ∑ c, (Q q a * star (Q q c)) * (φ (a, n) * star (φ (c, n))))
          (∑ a, ∑ c, (Q q a * star (Q q c)) * G a c) :=
        hasSum_sum fun a _ => hasSum_sum fun c _ => (hφ a c).mul_left _
      have h3 : ∑ a, ∑ c, (Q q a * star (Q q c)) * G a c = 0 := by
        have h4 := congrFun (congrFun hQG q) q
        rw [Matrix.mul_apply] at h4
        simp only [Matrix.mul_apply, Finset.sum_mul] at h4
        rw [Finset.sum_comm] at h4
        refine Eq.trans ?_ h4
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
        rw [hQ.apply]
        ring
      rw [h3] at h2
      refine h2.congr_fun fun n => ?_
      rw [star_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
      rw [star_mul']; ring
    have h5 := Complex.hasSum_re h1
    simp only [mul_star_re, Complex.ofReal_re, Complex.zero_re] at h5
    have h6 := (hasSum_zero_iff_of_nonneg fun n => sq_nonneg _).mp h5
    intro n
    simpa using congrFun h6 n
  have hCQ : C * Q = 0 := by
    ext p q
    have h1 : HasSum (fun n => ∑ a, (ψ (p, n) * star (φ (a, n))) * Q a q) (∑ a, C p a * Q a q) :=
      hasSum_sum fun a _ => (hC p a).mul_right _
    have h2 : (fun n => ∑ a, (ψ (p, n) * star (φ (a, n))) * Q a q) = fun _ => 0 := by
      funext n
      have h3 := congrArg star (hzero q n)
      rw [star_sum, star_zero] at h3
      calc ∑ a, (ψ (p, n) * star (φ (a, n))) * Q a q =
            ψ (p, n) * ∑ a, star (Q q a * φ (a, n)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [star_mul', hQ.apply]; ring
        _ = 0 := by rw [h3, mul_zero]
    rw [h2] at h1
    rw [Matrix.mul_apply]
    exact h1.unique hasSum_zero
  have h7 : C * Q = C - C * P := by rw [Matrix.mul_sub, Matrix.mul_one]
  rw [h7, sub_eq_zero] at hCQ
  exact hCQ.symm

/-- The Schur complement of the Gram matrix of the rows of `ψ` and `φ`. -/
lemma posSemidef_schur (hG : G.PosSemidef)
    (hψ : ∀ p q, HasSum (fun n => ψ (p, n) * star (ψ (q, n))) (A p q))
    (hφ : ∀ p q, HasSum (fun n => φ (p, n) * star (φ (q, n))) (G p q))
    (hC : ∀ p q, HasSum (fun n => ψ (p, n) * star (φ (q, n))) (C p q)) :
    (A - C * psdPower (-1) G * Cᴴ).PosSemidef := by
  let B : Matrix (τ ⊕ τ) (τ ⊕ τ) ℂ := Matrix.fromBlocks A C Cᴴ G
  have hB : B.PosSemidef := by
    refine posSemidef_of_hasSum (K := ℕ)
      (c := fun x : (τ ⊕ τ) × ℕ => Sum.elim (fun p => ψ (p, x.2)) (fun p => φ (p, x.2)) x.1) ?_
    rintro (p | p) (q | q)
    · exact hψ p q
    · exact hC p q
    · have h1 := (hC q p).star
      refine h1.congr_fun fun n => ?_
      simp only [Sum.elim_inl, Sum.elim_inr, star_mul', star_star]
      ring
    · exact hφ p q
  have hT := psdPower_posSemidef (-1) G
  have h1 := posSemidef_sub_lift hB Sum.inr hT one_pos (by
    have h2 : B.submatrix Sum.inr Sum.inr = G := rfl
    rw [h2, psdPower_neg_one_mul_mul hG, Complex.ofReal_one, one_smul, sub_self]
    exact Matrix.PosSemidef.zero)
  refine (congrArg Matrix.PosSemidef ?_).mp (h1.submatrix (Sum.inl : τ → τ ⊕ τ))
  ext p q
  simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, inv_one,
    Complex.ofReal_one, one_smul, liftedPart, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  rfl

lemma posSemidef_tail (hv : ∀ p q, HasSum (fun x => v x p * star (v x q)) (G p q)) (F : Finset X) :
    (G - ∑ x ∈ F, pureProj (v x)).PosSemidef := by
  classical
  refine posSemidef_of_tendsto (l := (atTop : Filter (Finset X)))
    (A := fun F' => ∑ x ∈ F', pureProj (v x) - ∑ x ∈ F, pureProj (v x)) (fun p q => ?_) fun S => ?_
  · simp only [Matrix.sub_apply, Matrix.sum_apply]
    exact (hv p q).sub_const _
  · filter_upwards [eventually_ge_atTop F] with F' hF'
    rw [← Finset.sum_sdiff hF', add_sub_cancel_right]
    exact (Matrix.posSemidef_sum _ fun x _ => pureProj_posSemidef (v x)).submatrix _

/-- The transferred vectors `C G⁺ v_x` form an ensemble below `A`. -/
lemma posSemidef_transfer (hG : G.PosSemidef)
    (hψ : ∀ p q, HasSum (fun n => ψ (p, n) * star (ψ (q, n))) (A p q))
    (hφ : ∀ p q, HasSum (fun n => φ (p, n) * star (φ (q, n))) (G p q))
    (hC : ∀ p q, HasSum (fun n => ψ (p, n) * star (φ (q, n))) (C p q))
    (hv : ∀ p q, HasSum (fun x => v x p * star (v x q)) (G p q)) (F : Finset X) :
    (A - ∑ x ∈ F, pureProj ((C * psdPower (-1) G) *ᵥ v x)).PosSemidef := by
  have h1 := posSemidef_schur hG hψ hφ hC
  have h2 := (posSemidef_tail hv F).mul_mul_conjTranspose_same (C * psdPower (-1) G)
  have h3 : (C * psdPower (-1) G) * G * (C * psdPower (-1) G)ᴴ = C * psdPower (-1) G * Cᴴ := by
    rw [Matrix.conjTranspose_mul, (psdPower_isHermitian (-1) G).eq]
    have h4 := psdPower_neg_one_mul_mul hG
    calc C * psdPower (-1) G * G * (psdPower (-1) G * Cᴴ) =
          C * (psdPower (-1) G * G * psdPower (-1) G) * Cᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h4]
  refine (congrArg Matrix.PosSemidef ?_).mp (h1.add h2)
  rw [Matrix.mul_sub, Matrix.sub_mul, h3, Matrix.mul_sum, Matrix.sum_mul, sub_add_sub_cancel]
  simp only [pureProj_mulVec]

lemma hasSum_trace (hG : G.PosSemidef)
    (hφ : ∀ p q, HasSum (fun n => φ (p, n) * star (φ (q, n))) (G p q))
    (hC : ∀ p q, HasSum (fun n => ψ (p, n) * star (φ (q, n))) (C p q))
    (hv : ∀ p q, HasSum (fun x => v x p * star (v x q)) (G p q)) :
    HasSum (fun x => ∑ p, star (v x p) * ((C * psdPower (-1) G) *ᵥ v x) p) C.trace := by
  set D := C * psdPower (-1) G
  have h1 : D * G = C := by
    have h2 : psdPower (-1) G * G = psdPower 0 G := by
      conv_lhs => rw [show psdPower (-1) G * G = psdPower (-1) G * psdPower 1 G by
        rw [psdPower_one hG]]
      rw [psdPower_mul_psdPower]
      norm_num
    rw [Matrix.mul_assoc, h2, cross_mul_support hG hφ hC]
  have h3 : C.trace = ∑ p, ∑ a, D p a * G a p := by
    conv_lhs => rw [← h1]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [h3]
  have h4 : HasSum (fun x => ∑ p, ∑ a, D p a * (v x a * star (v x p)))
      (∑ p, ∑ a, D p a * G a p) :=
    hasSum_sum fun p _ => hasSum_sum fun a _ => (hv a p).mul_left _
  refine h4.congr_fun fun x => Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

end Transfer

/-! ### The bound of the fidelity -/

section Bound

variable {α β X : Type} [Countable α] [Countable β]

lemma summable_mul_star {ι : Type} {f g : ι → ℂ} (hf : Summable fun n => ‖f n‖ ^ 2)
    (hg : Summable fun n => ‖g n‖ ^ 2) : Summable fun n => f n * star (g n) := by
  refine Summable.of_norm_bounded (hf.add hg) fun n => ?_
  rw [norm_mul, norm_star]
  nlinarith [sq_nonneg (‖f n‖ - ‖g n‖), sq_nonneg ‖f n‖, sq_nonneg ‖g n‖]

/-- The bound for the transferred vectors on a finite block. -/
lemma sq_trace_le {σ κ : Type} [Fintype σ] [Fintype κ] [DecidableEq σ] [DecidableEq κ]
    {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsState ρ) {i : σ → α} {j : κ → β}
    (hi : Function.Injective i) (hj : Function.Injective j) {C G : Matrix (σ × κ) (σ × κ) ℂ}
    {ψ φ : (σ × κ) × ℕ → ℂ} {v : X → σ × κ → ℂ} (hG : G.PosSemidef)
    (hψ : ∀ p q, HasSum (fun n => ψ (p, n) * star (ψ (q, n)))
      (ρ.submatrix (Prod.map i j) (Prod.map i j) p q))
    (hφ : ∀ p q, HasSum (fun n => φ (p, n) * star (φ (q, n))) (G p q))
    (hC : ∀ p q, HasSum (fun n => ψ (p, n) * star (φ (q, n))) (C p q))
    (hv : ∀ p q, HasSum (fun x => v x p * star (v x q)) (G p q))
    (hmass : ∀ F : Finset X, ∑ x ∈ F, ∑ p, ‖v x p‖ ^ 2 ≤ 1) {k : ℕ}
    (hk : ∀ x, ∃ (a : Fin k → σ → ℂ) (b : Fin k → κ → ℂ), ∀ p, v x p = ∑ i, a i p.1 * b i p.2)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖C.trace‖ ^ 2 ≤ (k : ℝ) ^ t * (normRoof (dilutionOrder t) ρ).toReal := by
  have hr := one_le_dilutionOrder ht0
  have hLtop : normRoof (dilutionOrder t) ρ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (normRoof_le_one hr ρ)
  have hkt : 0 ≤ (k : ℝ) ^ t := Real.rpow_nonneg (Nat.cast_nonneg k) t
  refine le_of_tendsto (((hasSum_trace hG hφ hC hv).norm).pow 2) (Eventually.of_forall fun F => ?_)
  let w : X → σ × κ → ℂ := fun x => (C * psdPower (-1) G) *ᵥ v x
  let m : X → ℝ := fun x => ∑ p, ‖v x p‖ ^ 2
  have hm : ∀ x, 0 ≤ m x := fun x => Finset.sum_nonneg fun p _ => sq_nonneg _
  have hN : ∀ x, 0 ≤ (k : ℝ) ^ t * pureNorm (dilutionOrder t) (w x) := fun x =>
    mul_nonneg hkt (pureNorm_nonneg hr _)
  have hterm : ∀ x, ‖∑ p, star (v x p) * w x p‖ ≤
      Real.sqrt ((k : ℝ) ^ t * pureNorm (dilutionOrder t) (w x)) * Real.sqrt (m x) := by
    intro x
    obtain ⟨a, b, hab⟩ := hk x
    have h1 := overlap_sq_le (w x) (v x) a b hab ht0 ht1
    have h2 : ‖∑ p, star (v x p) * w x p‖ = ‖∑ p, star (w x p) * v x p‖ := by
      rw [← norm_star, star_sum]
      congr 1
      exact Finset.sum_congr rfl fun p _ => by rw [star_mul', star_star, mul_comm]
    rw [h2, ← Real.sqrt_mul (hN x)]
    exact Real.le_sqrt_of_sq_le h1
  have hnorm : ∑ x ∈ F, pureNorm (dilutionOrder t) (w x) ≤
      (normRoof (dilutionOrder t) ρ).toReal := by
    have h1 := ofReal_sum_pureNorm_le_of_le hr hρ hi hj (fun x : F => w x) (by
      rw [Finset.sum_coe_sort F fun x => pureProj (w x)]
      exact posSemidef_transfer hG hψ hφ hC hv F)
    rw [ENNReal.ofReal_le_iff_le_toReal hLtop, Finset.sum_coe_sort F fun x =>
      pureNorm (dilutionOrder t) (w x)] at h1
    exact h1
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq F
    (fun x => Real.sqrt ((k : ℝ) ^ t * pureNorm (dilutionOrder t) (w x))) fun x => Real.sqrt (m x)
  simp only [Real.sq_sqrt (hN _), Real.sq_sqrt (hm _)] at hcs
  calc ‖∑ x ∈ F, ∑ p, star (v x p) * w x p‖ ^ 2
      ≤ (∑ x ∈ F, Real.sqrt ((k : ℝ) ^ t * pureNorm (dilutionOrder t) (w x)) *
          Real.sqrt (m x)) ^ 2 := by
        refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans ?_) 2
        exact Finset.sum_le_sum fun x _ => hterm x
    _ ≤ (∑ x ∈ F, (k : ℝ) ^ t * pureNorm (dilutionOrder t) (w x)) * ∑ x ∈ F, m x := hcs
    _ ≤ ((k : ℝ) ^ t * (normRoof (dilutionOrder t) ρ).toReal) * 1 := by
        rw [← Finset.mul_sum]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hnorm hkt) (hmass F)
          (Finset.sum_nonneg fun x _ => hm x) (mul_nonneg hkt ENNReal.toReal_nonneg)
    _ = _ := mul_one _

lemma sum_block_mass_le {σ : Type} [Fintype σ] {v : X → α × β → ℂ} (hv : mass v ≤ 1)
    {g : σ → α × β} (hg : Function.Injective g) (F : Finset X) :
    ∑ x ∈ F, ∑ p, ‖v x (g p)‖ ^ 2 ≤ 1 := by
  rw [← ENNReal.ofReal_le_one, ENNReal.ofReal_sum_of_nonneg fun x _ =>
    Finset.sum_nonneg fun p _ => sq_nonneg _]
  refine le_trans (le_trans (Finset.sum_le_sum fun x _ => ?_)
    (ENNReal.sum_le_tsum (f := fun x => ∑' p, ENNReal.ofReal (‖v x p‖ ^ 2)) F)) hv
  have h1 : ∑' p, ENNReal.ofReal (‖v x (g p)‖ ^ 2) = ∑ p, ENNReal.ofReal (‖v x (g p)‖ ^ 2) :=
    tsum_fintype _
  rw [ENNReal.ofReal_sum_of_nonneg fun p _ => sq_nonneg _, ← h1]
  exact ENNReal.tsum_comp_le_tsum_of_injective hg fun p => ENNReal.ofReal (‖v x p‖ ^ 2)

lemma norm_block_sum_eq (ψ φ : (α × β) × ℕ → ℂ) (s : Finset α) (u : Finset β)
    {C : Matrix (s × u) (s × u) ℂ} (hC : ∀ p, C p p = ∑' n, ψ ((p.1, p.2), n) *
      star (φ ((p.1, p.2), n))) :
    ‖∑ p ∈ s ×ˢ u, ∑' n, star (ψ (p, n)) * φ (p, n)‖ = ‖C.trace‖ := by
  rw [← norm_star C.trace, Matrix.trace, star_sum]
  congr 1
  rw [Finset.sum_product, Fintype.sum_prod_type, ← Finset.sum_coe_sort s]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_coe_sort u]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.diag_apply, hC, tsum_star]
  exact tsum_congr fun n => by rw [star_mul', star_star]

/-- The bound on a finite block. The block of `ω` is the mean of vectors of Schmidt rank at most `k`. -/
lemma block_overlap_le {ρ ω : Matrix (α × β) (α × β) ℂ} (hρ : IsState ρ) (hω : ω.PosSemidef) {k : ℕ}
    {ψ φ : (α × β) × ℕ → ℂ} (hψ : IsPurification ψ ρ) (hφ : IsPurification φ ω)
    (hψs : Summable fun p => ‖ψ p‖ ^ 2) (hφs : Summable fun p => ‖φ p‖ ^ 2) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (s : Finset α) (u : Finset β) {X : Type} {v : X → s × u → ℂ}
    (hv : ∀ p q, HasSum (fun x => v x p * star (v x q)) (ω (p.1, p.2) (q.1, q.2)))
    (hmass : ∀ F : Finset X, ∑ x ∈ F, ∑ p, ‖v x p‖ ^ 2 ≤ 1)
    (hk : ∀ x, ∃ (a : Fin k → s → ℂ) (b : Fin k → u → ℂ), ∀ p, v x p = ∑ i, a i p.1 * b i p.2) :
    ‖∑ p ∈ s ×ˢ u, ∑' n, star (ψ (p, n)) * φ (p, n)‖ ^ 2 ≤
      (k : ℝ) ^ t * (normRoof (dilutionOrder t) ρ).toReal := by
  classical
  let g : s × u → α × β := Prod.map Subtype.val Subtype.val
  have hrow : ∀ {f : (α × β) × ℕ → ℂ}, (Summable fun p => ‖f p‖ ^ 2) → ∀ p,
      Summable fun n => ‖f (p, n)‖ ^ 2 := fun hf p =>
    hf.comp_injective (i := fun n => (p, n)) fun a b h => (Prod.ext_iff.mp h).2
  let C : Matrix (s × u) (s × u) ℂ := fun p q => ∑' n, ψ (g p, n) * star (φ (g q, n))
  rw [norm_block_sum_eq ψ φ s u (C := C) fun p => rfl]
  exact sq_trace_le hρ (i := (Subtype.val : s → α)) (j := (Subtype.val : u → β))
    Subtype.val_injective Subtype.val_injective (C := C) (G := ω.submatrix g g)
    (ψ := fun x => ψ (g x.1, x.2)) (φ := fun x => φ (g x.1, x.2)) (v := v)
    (hω.submatrix g) (fun p q => hψ (g p) (g q)) (fun p q => hφ (g p) (g q))
    (fun p q => (summable_mul_star (hrow hψs (g p)) (hrow hφs (g q))).hasSum) hv hmass hk ht0 ht1

/-- **The fidelity with a matrix whose finite blocks are means of vectors of Schmidt rank at most
`k`.** -/
theorem squaredFidelity_le_of_blocks {ρ ω : Matrix (α × β) (α × β) ℂ} (hρ : IsState ρ)
    (hω : ω.PosSemidef) (htr : Summable fun p => (ω p p).re) {k : ℕ}
    (h : ∀ (s : Finset α) (u : Finset β), ∃ (X : Type) (v : X → s × u → ℂ),
      (∀ p q, HasSum (fun x => v x p * star (v x q)) (ω (p.1, p.2) (q.1, q.2))) ∧
      (∀ F : Finset X, ∑ x ∈ F, ∑ p, ‖v x p‖ ^ 2 ≤ 1) ∧
      ∀ x, ∃ (a : Fin k → s → ℂ) (b : Fin k → u → ℂ), ∀ p, v x p = ∑ i, a i p.1 * b i p.2)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    squaredFidelity ρ ω ≤ ENNReal.ofReal ((k : ℝ) ^ t) * normRoof (dilutionOrder t) ρ := by
  have hLtop : normRoof (dilutionOrder t) ρ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (normRoof_le_one (one_le_dilutionOrder ht0) ρ)
  refine iSup_le fun ψ => iSup_le fun φ => iSup_le fun hψ => iSup_le fun hφ => ?_
  rw [← ENNReal.ofReal_toReal hLtop, ← ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg k) t)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hψs : Summable fun p => ‖ψ p‖ ^ 2 :=
    (hasSum_normSq_of_rows (fun p => hψ p p) (Complex.hasSum_re hρ.2)).summable
  have hφs : Summable fun p => ‖φ p‖ ^ 2 :=
    (hasSum_normSq_of_rows (fun p => hφ p p) htr.hasSum).summable
  have hs : Summable fun p : (α × β) × ℕ => star (ψ p) * φ p := by
    refine (summable_mul_star hφs hψs).congr fun p => mul_comm _ _
  obtain ⟨s, hs1⟩ := exists_seq_tendsto (atTop : Filter (Finset α))
  obtain ⟨u, hu1⟩ := exists_seq_tendsto (atTop : Filter (Finset β))
  have h2 : HasSum (fun p => ∑' n, star (ψ (p, n)) * φ (p, n)) (∑' p, star (ψ p) * φ p) := by
    rw [hs.tsum_prod]
    exact hs.prod.hasSum
  have h3 := h2.comp (tendsto_product hs1 hu1)
  refine le_of_tendsto ((h3.norm).pow 2) (Eventually.of_forall fun n => ?_)
  obtain ⟨X, v, hv, hmass, hk⟩ := h (s n) (u n)
  exact block_overlap_le hρ hω hψ hφ hψs hφs ht0 ht1 (s n) (u n) hv hmass hk

/-- **The fidelity with a mean state of vectors of Schmidt rank at most `k`.** -/
theorem squaredFidelity_le {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsState ρ) {v : X → α × β → ℂ}
    (hv : mass v ≤ 1) {k : ℕ} (hk : ∀ x, HasRank k (v x)) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    squaredFidelity ρ (meanState v) ≤
      ENNReal.ofReal ((k : ℝ) ^ t) * normRoof (dilutionOrder t) ρ := by
  have hvtop := mass_ne_top hv
  have hnn : ∀ p, 0 ≤ (meanState v p p).re := fun p =>
    (Complex.le_def.mp ((meanState_posSemidef hvtop).diag_nonneg (i := p))).1
  refine squaredFidelity_le_of_blocks hρ (meanState_posSemidef hvtop)
    (summable_of_sum_le hnn (sum_meanState_le hvtop)) (fun s u => ?_) ht0 ht1
  let g : s × u → α × β := Prod.map Subtype.val Subtype.val
  have hg : Function.Injective g := Subtype.val_injective.prodMap Subtype.val_injective
  refine ⟨X, fun x p => v x (g p), fun p q => (summable_entry hvtop (g p) (g q)).hasSum,
    sum_block_mass_le hv hg, fun x => ?_⟩
  obtain ⟨a, b, -, -, hab⟩ := hk x
  exact ⟨fun i y => a i y, fun i y => b i y, fun p => hab (g p)⟩

/-- **The converse bound of the dilution fidelity:** `F_ρ^*(n, k) ≤ k ^ t L_{1 / (1 - t)}(ρ^{⊗n})`. -/
theorem dilutionFidelity_le {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsState ρ) (n k : ℕ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : dilutionFidelity ρ n k ≤
      ENNReal.ofReal ((k : ℝ) ^ t) * normRoof (dilutionOrder t) (tensorPower ρ n) := by
  refine iSup_le fun ω => iSup_le fun hω => ?_
  obtain ⟨X, v, hv, rfl⟩ := hω
  exact squaredFidelity_le (hρ.tensorPower n) (hv.mass_le.trans (sum_maxEntangled_le k))
    (hv.hasRank (hasRank_maxEntangled k)) ht0 ht1

end Bound

end QubitAdditivity
