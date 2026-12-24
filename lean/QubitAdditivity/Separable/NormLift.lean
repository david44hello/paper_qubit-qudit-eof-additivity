/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import QubitAdditivity.Separable.Lifting
public import QubitAdditivity.Separable.Norms

/-!
# Lifting a finite ensemble along a convergent sequence of states

If `ρ_n → ρ` entrywise and `∑ |v_l⟩⟨v_l|` is a finite block of `ρ`, then
`∑ ‖v_l‖_r ≤ liminf L_r(ρ_n)`, where `‖v‖_r` is the norm of order `r` of the reduced matrix of `v`.
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder ENNReal Topology
open MeasureTheory Filter

section Finite

variable {φ : Type*} [Fintype φ] [DecidableEq φ]

/-- A Hermitian matrix is at most the sum of the norms of its entries. -/
lemma posSemidef_entrySum_sub {M : Matrix φ φ ℂ} (hM : M.IsHermitian) :
    (((∑ i, ∑ j, ‖M i j‖ : ℝ) : ℂ) • (1 : Matrix φ φ ℂ) - M).PosSemidef := by
  set s := ∑ i, ∑ j, ‖M i j‖
  have hH : (((s : ℝ) : ℂ) • (1 : Matrix φ φ ℂ) - M).IsHermitian := by
    refine Matrix.IsHermitian.sub ?_ hM
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    congr 1
    exact Complex.conj_ofReal s
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hH, fun x => ?_⟩
  set N := ∑ k, ‖x k‖ ^ 2
  have hN : ∀ i, ‖x i‖ ^ 2 ≤ N := fun i =>
    Finset.single_le_sum (f := fun k => ‖x k‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)
  have h1 : (star x ⬝ᵥ (M *ᵥ x)).re ≤ s * N := by
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_mul, norm_mul, Pi.star_apply, norm_star]
    calc ‖x i‖ * ‖(M *ᵥ x) i‖ ≤ ‖x i‖ * ∑ j, ‖M i j * x j‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
      _ = ∑ j, ‖x i‖ * ‖M i j * x j‖ := Finset.mul_sum _ _ _
      _ ≤ ∑ j, ‖M i j‖ * N := by
          refine Finset.sum_le_sum fun j _ => ?_
          have h2 : ‖x i‖ * ‖x j‖ ≤ N := by nlinarith [sq_nonneg (‖x i‖ - ‖x j‖), hN i, hN j]
          calc ‖x i‖ * ‖M i j * x j‖ = ‖M i j‖ * (‖x i‖ * ‖x j‖) := by rw [norm_mul]; ring
            _ ≤ ‖M i j‖ * N := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
  have h3 : star x ⬝ᵥ x = ((N : ℝ) : ℂ) := by
    simp only [N, dotProduct, Pi.star_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]
    exact mul_star_re (x i)
  have h4 : (star x ⬝ᵥ ((((s : ℝ) : ℂ) • (1 : Matrix φ φ ℂ) - M) *ᵥ x)).re =
      s * N - (star x ⬝ᵥ (M *ᵥ x)).re := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
      h3, smul_eq_mul, ← Complex.ofReal_mul, Complex.sub_re, Complex.ofReal_re]
  refine Complex.le_def.mpr ⟨?_, ?_⟩
  · rw [h4, Complex.zero_re]; linarith
  · have h5 := hH.im_star_dotProduct_mulVec_self x
    rw [Complex.zero_im]
    exact h5.symm

omit [DecidableEq φ] in
lemma pureProj_mulVec {φ' : Type*} (M : Matrix φ' φ ℂ) (v : φ → ℂ) :
    pureProj (M *ᵥ v) = M * pureProj v * Mᴴ := by

  rw [show pureProj (M *ᵥ v) = Matrix.vecMulVec (M *ᵥ v) (star (M *ᵥ v)) from rfl,
    show pureProj v = Matrix.vecMulVec v (star v) from rfl, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul, Matrix.star_mulVec]

omit [DecidableEq φ] in
lemma eq_zero_of_sum_pureProj {k : ℕ} {z : Fin k → φ → ℂ} (h : ∑ l, pureProj (z l) = 0)
    (l : Fin k) : z l = 0 := by
  funext i
  have h1 := congrArg Complex.re (congrFun (congrFun h i) i)
  simp only [Matrix.sum_apply, Complex.re_sum, pureProj, mul_star_re, Complex.ofReal_re,
    Matrix.zero_apply, Complex.zero_re] at h1
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun l _ => by positivity).mp h1 l (Finset.mem_univ l)
  simpa using h2

lemma psdPower_neg_one_mul_mul {G : Matrix φ φ ℂ} (hG : G.PosSemidef) :
    psdPower (-1) G * G * psdPower (-1) G = psdPower (-1) G := by
  conv_lhs => rw [show psdPower (-1) G * G = psdPower (-1) G * psdPower 1 G by rw [psdPower_one hG]]
  rw [psdPower_mul_psdPower, psdPower_mul_psdPower]
  norm_num

/-- The ensemble `u_l = G⁺ v_l` has the matrix `G⁺`, and `G u_l = v_l`. -/
lemma inverse_ensemble {k : ℕ} (v : Fin k → φ → ℂ) {G : Matrix φ φ ℂ}
    (hv : ∑ l, pureProj (v l) = G) :
    G.PosSemidef ∧ ∑ l, pureProj (psdPower (-1) G *ᵥ v l) = psdPower (-1) G ∧
      ∀ l, G *ᵥ (psdPower (-1) G *ᵥ v l) = v l := by
  have hG : G.PosSemidef := hv ▸ posSemidef_sum _ _ fun l _ => pureProj_posSemidef (v l)
  have hsum : ∀ M : Matrix φ φ ℂ, ∑ l, pureProj (M *ᵥ v l) = M * G * Mᴴ := by
    intro M
    simp only [pureProj_mulVec, ← Matrix.sum_mul, ← Matrix.mul_sum, hv]
  refine ⟨hG, ?_, fun l => ?_⟩
  · rw [hsum, (psdPower_isHermitian _ _).eq, psdPower_neg_one_mul_mul hG]
  · have hz : ∑ l, pureProj ((1 - psdPower 0 G) *ᵥ v l) = 0 := by
      rw [hsum, Matrix.sub_mul, Matrix.one_mul, psdPower_zero_mul hG, sub_self, Matrix.zero_mul]
    have h1 := eq_zero_of_sum_pureProj hz l
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h1
    have h2 : G * psdPower (-1) G = psdPower 0 G := by
      conv_lhs => rw [show G * psdPower (-1) G = psdPower 1 G * psdPower (-1) G by
        rw [psdPower_one hG]]
      rw [psdPower_mul_psdPower]
      norm_num
    rw [Matrix.mulVec_mulVec, h2]
    exact h1.symm

/-- The constant of the comparison of a block `G'` with the block `G`. -/
noncomputable def blockConst (G G' : Matrix φ φ ℂ) : ℝ :=
  1 + ∑ i, ∑ j, ‖(psdPower (-1 / 2) G * (G' - G) * psdPower (-1 / 2) G) i j‖

lemma blockConst_pos (G G' : Matrix φ φ ℂ) : 0 < blockConst G G' :=
  add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)

lemma tendsto_blockConst {κ : Type*} {l : Filter κ} {G : Matrix φ φ ℂ} {G' : κ → Matrix φ φ ℂ}
    (h : ∀ i j, Tendsto (fun n => G' n i j) l (𝓝 (G i j))) :
    Tendsto (fun n => blockConst G (G' n)) l (𝓝 1) := by
  have hc : Continuous fun M : Matrix φ φ ℂ => blockConst G M := by
    unfold blockConst
    refine continuous_const.add (continuous_finset_sum _ fun i _ => continuous_finset_sum _
      fun j _ => ?_)
    exact (((continuous_const.matrix_mul (continuous_id.sub continuous_const)).matrix_mul
      continuous_const).matrix_elem i j).norm
  have h1 : Tendsto G' l (𝓝 G) := tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => h i j
  have h2 := (hc.tendsto G).comp h1
  rwa [show blockConst G G = 1 by simp [blockConst]] at h2

lemma posSemidef_blockConst {G G' : Matrix φ φ ℂ} (hG : G.PosSemidef) (hG' : G'.IsHermitian) :
    (((blockConst G G' : ℝ) : ℂ) • psdPower (-1) G -
      psdPower (-1) G * G' * psdPower (-1) G).PosSemidef := by
  set H := psdPower (-1 / 2) G
  have hH : H.IsHermitian := psdPower_isHermitian _ _
  have hHH : H * H = psdPower (-1) G := by
    simp only [H]
    rw [psdPower_mul_psdPower]
    norm_num
  have hM : (H * (G' - G) * H).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hH.eq,
      (hG'.sub hG.isHermitian).eq, Matrix.mul_assoc]
  have h1 := (posSemidef_entrySum_sub hM).conjTranspose_mul_mul_same H
  have h2 := psdPower_neg_one_mul_mul hG
  rw [← hHH] at h2 ⊢
  rw [hH.eq] at h1
  refine (congrArg Matrix.PosSemidef ?_).mp h1
  have h3 : blockConst G G' = 1 + ∑ i, ∑ j, ‖(H * (G' - G) * H) i j‖ := rfl
  rw [h3, Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul]
  generalize ((∑ i, ∑ j, ‖(H * (G' - G) * H) i j‖ : ℝ) : ℂ) = c
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.mul_assoc]
  simp only [Matrix.mul_assoc] at h2
  rw [h2]
  abel

end Finite

/-! ### From a block to the roof -/

section Lift

variable {α β : Type*} {r : ℝ≥0∞} {σ κ : Type*} [Fintype σ] [Fintype κ] [DecidableEq σ]
  [DecidableEq κ]

lemma ofReal_pureNorm_comp_le (hr : 1 ≤ r) {i : σ → α} {j : κ → β} (hi : Function.Injective i)
    (hj : Function.Injective j) {ψ : α × β → ℂ} (hψ : HasSum (fun p => ‖ψ p‖ ^ 2) 1) :
    ENNReal.ofReal (pureNorm r fun p : σ × κ => ψ (i p.1, j p.2)) ≤
      stateNorm r (traceRight (pureProj ψ)) := by
  classical
  rw [stateNorm_eq_iSup hr hψ]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (le_iSup (fun p : Finset α × Finset β =>
    ENNReal.ofReal (blockNorm r p.1 p.2 ψ)) (Finset.univ.image i, Finset.univ.image j))
  let f : σ → Finset.univ.image i := fun a => ⟨i a, Finset.mem_image_of_mem i (Finset.mem_univ a)⟩
  let g : κ → Finset.univ.image j := fun a => ⟨j a, Finset.mem_image_of_mem j (Finset.mem_univ a)⟩
  exact pureNorm_comp_le hr (fun p : Finset.univ.image i × Finset.univ.image j => ψ (p.1, p.2))
    (f := f) (g := g) (fun a b h => hi (congrArg Subtype.val h))
    (fun a b h => hj (congrArg Subtype.val h))

lemma le_normRoof {μ : Measure (α × β → ℂ)} {ρ : Matrix (α × β) (α × β) ℂ}
    (h : Represents μ ρ) : ∫⁻ ψ, stateNorm r (traceRight (pureProj ψ)) ∂μ ≤ normRoof r ρ :=
  le_iSup₂ (f := fun (μ : Measure (α × β → ℂ)) (_ : Represents μ ρ) =>
    ∫⁻ ψ, stateNorm r (traceRight (pureProj ψ)) ∂μ) μ h

omit [DecidableEq σ] [DecidableEq κ] in
/-- The lifted part of a sum of rank-one matrices is a sum of rank-one matrices. -/
lemma sum_pureProj_lift {X φ : Type*} [Fintype φ] {ρ : Matrix X X ℂ} (hρ : ρ.IsHermitian)
    (g : φ → X) {k : ℕ} (u : Fin k → φ → ℂ) :
    ∑ l, pureProj (fun x => ∑ a, ρ x (g a) * u l a) = liftedPart ρ g (∑ l, pureProj (u l)) := by
  ext x y
  simp only [liftedPart, Matrix.sum_apply, pureProj, star_sum, star_mul', Finset.sum_mul_sum,
    Finset.mul_sum, Finset.sum_mul]
  refine Eq.trans ?_ Finset.sum_comm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
  rw [hρ.apply (g b) y]
  ring

variable [Countable α] [Countable β]

/-- **An ensemble below the pseudo-inverse of a block gives a lower bound of the roof.** -/
theorem sum_pureNorm_lift_le (hr : 1 ≤ r) {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsState ρ)
    {i : σ → α} {j : κ → β} (hi : Function.Injective i) (hj : Function.Injective j) {k : ℕ}
    (u : Fin k → σ × κ → ℂ) {T : Matrix (σ × κ) (σ × κ) ℂ} (hT : T.PosSemidef)
    (hu : ∑ l, pureProj (u l) = T) {c : ℝ} (hc : 0 < c)
    (h : ((c : ℂ) • T - T * ρ.submatrix (Prod.map i j) (Prod.map i j) * T).PosSemidef) :
    ∑ l, ENNReal.ofReal
      (c⁻¹ * pureNorm r (ρ.submatrix (Prod.map i j) (Prod.map i j) *ᵥ u l)) ≤ normRoof r ρ := by
  have hci : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
  let W : Fin k → α × β → ℂ := fun l x => ∑ a, ρ x (Prod.map i j a) * u l a
  have h1 : ∑ l, pureProj (((Real.sqrt c⁻¹ : ℝ) : ℂ) • W l) =
      ((c⁻¹ : ℝ) : ℂ) • liftedPart ρ (Prod.map i j) T := by
    rw [← hu, ← sum_pureProj_lift hρ.1.isHermitian (Prod.map i j) u, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [pureProj_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt hci]
  have h2 := posSemidef_sub_lift hρ.1 (Prod.map i j) hT hc h
  rw [← h1] at h2
  obtain ⟨μ, hμ, hΦ⟩ := exists_represents_containing hρ _ h2
  have h3 := hΦ (fun ψ => ENNReal.ofReal (pureNorm r fun p : σ × κ => ψ (i p.1, j p.2)))
    fun a v ha => by
      rw [← ENNReal.ofReal_mul ha, ← pureNorm_sqrt_smul hr a _ ha]
      rfl
  have h4 : ∀ l, pureNorm r (fun p : σ × κ => (((Real.sqrt c⁻¹ : ℝ) : ℂ) • W l) (i p.1, j p.2)) =
      c⁻¹ * pureNorm r (ρ.submatrix (Prod.map i j) (Prod.map i j) *ᵥ u l) := fun l =>
    pureNorm_sqrt_smul hr c⁻¹ (ρ.submatrix (Prod.map i j) (Prod.map i j) *ᵥ u l) hci
  simp only [h4] at h3
  exact h3.trans ((lintegral_mono_ae (hμ.unit.mono fun ψ hψ =>
    ofReal_pureNorm_comp_le hr hi hj hψ)).trans (le_normRoof hμ))

/-- **Lifting along a sequence of states.** -/
theorem ofReal_sum_pureNorm_le_liminf (hr : 1 ≤ r) {ρn : ℕ → Matrix (α × β) (α × β) ℂ}
    {ρ : Matrix (α × β) (α × β) ℂ} (hρn : ∀ n, IsState (ρn n))
    (hlim : ∀ p q, Tendsto (fun n => ρn n p q) atTop (𝓝 (ρ p q)))
    {i : σ → α} {j : κ → β} (hi : Function.Injective i) (hj : Function.Injective j) {k : ℕ}
    (v : Fin k → σ × κ → ℂ)
    (hv : ∀ p q, ∑ l, v l p * star (v l q) = ρ (i p.1, j p.2) (i q.1, j q.2)) :
    ENNReal.ofReal (∑ l, pureNorm r (v l)) ≤ liminf (fun n => normRoof r (ρn n)) atTop := by
  let G := ρ.submatrix (Prod.map i j) (Prod.map i j)
  let Gn := fun n => (ρn n).submatrix (Prod.map i j) (Prod.map i j)
  have hvG : ∑ l, pureProj (v l) = G := by
    ext p q
    rw [Matrix.sum_apply]
    exact hv p q
  obtain ⟨hG, hu, hGu⟩ := inverse_ensemble v hvG
  have hGn : ∀ p q, Tendsto (fun n => Gn n p q) atTop (𝓝 (G p q)) := fun p q => hlim _ _
  have hle : ∀ n, ∑ l, ENNReal.ofReal ((blockConst G (Gn n))⁻¹ *
      pureNorm r (Gn n *ᵥ (psdPower (-1) G *ᵥ v l))) ≤ normRoof r (ρn n) := fun n =>
    sum_pureNorm_lift_le hr (hρn n) hi hj _ (psdPower_posSemidef _ _) hu (blockConst_pos G (Gn n))
      (posSemidef_blockConst hG ((hρn n).1.isHermitian.submatrix _))
  have hvec : ∀ l, Tendsto (fun n => Gn n *ᵥ (psdPower (-1) G *ᵥ v l)) atTop (𝓝 (v l)) := by
    intro l
    refine tendsto_pi_nhds.mpr fun p => ?_
    have h1 : Tendsto (fun n => ∑ q, Gn n p q * (psdPower (-1) G *ᵥ v l) q) atTop
        (𝓝 (∑ q, G p q * (psdPower (-1) G *ᵥ v l) q)) :=
      tendsto_finset_sum _ fun q _ => (hGn p q).mul_const _
    have h2 : ∑ q, G p q * (psdPower (-1) G *ᵥ v l) q = v l p := congrFun (hGu l) p
    rwa [h2] at h1
  have hc : Tendsto (fun n => (blockConst G (Gn n))⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_blockConst hGn).inv₀ one_ne_zero
  have ht : Tendsto (fun n => ∑ l, ENNReal.ofReal ((blockConst G (Gn n))⁻¹ *
      pureNorm r (Gn n *ᵥ (psdPower (-1) G *ᵥ v l)))) atTop
      (𝓝 (∑ l, ENNReal.ofReal (1 * pureNorm r (v l)))) :=
    tendsto_finset_sum _ fun l _ => ENNReal.tendsto_ofReal
      (hc.mul (((continuous_pureNorm hr).tendsto _).comp (hvec l)))
  rw [ENNReal.ofReal_sum_of_nonneg fun l _ => pureNorm_nonneg hr _]
  simp only [one_mul] at ht
  rw [← ht.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall hle)

/-- The same for one state. -/
theorem ofReal_sum_pureNorm_le (hr : 1 ≤ r) {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsState ρ)
    {i : σ → α} {j : κ → β} (hi : Function.Injective i) (hj : Function.Injective j) {k : ℕ}
    (v : Fin k → σ × κ → ℂ)
    (hv : ∀ p q, ∑ l, v l p * star (v l q) = ρ (i p.1, j p.2) (i q.1, j q.2)) :
    ENNReal.ofReal (∑ l, pureNorm r (v l)) ≤ normRoof r ρ := by
  have h := ofReal_sum_pureNorm_le_liminf (ρn := fun _ => ρ) hr (fun _ => hρ)
    (fun p q => tendsto_const_nhds) hi hj v hv
  rwa [liminf_const] at h

end Lift

end QubitAdditivity
