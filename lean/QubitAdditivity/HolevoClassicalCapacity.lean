/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib
public import QubitAdditivity.Core
public import QubitAdditivity.TwoRowAnalysis
public import QubitAdditivity.Matching
public import QubitAdditivity.EntanglementOfFormation
public import QubitAdditivity.SchattenMultiplicativity

/-!
# Pointwise Output-Entropy Superadditivity, Strong Holevo Additivity, and Classical Capacities (Section 6.1)

Proves:
- Subadditivity of von Neumann entropy `S(σ) ≤ S(Tr_B σ) + S(Tr_A σ)` via Klein's inequality;
- Concavity and boundedness of fixed-barycenter Holevo information `χ(V, ρ)`;
- Lemma 6.1 & Theorem 1.3(1): Stinespring identification `Shat_V(ρ) = E_F(V ρ V*)`, pointwise
  superadditivity of `Shat`, and fixed-barycenter Holevo subadditivity;
- Theorem 1.3(2): unconstrained Holevo strong additivity `χ(V ⊗ W) = χ(V) + χ(W)` and single-letter
  operational classical capacity `C(V) = χ(V)`, `C(V ⊗ W) = χ(V) + C(W)` via `HolevoCodingInterface`;
- Theorem 1.3(3): energy-constrained Holevo budget splitting (Eq. (1.8)) and single-letter
  operational constrained classical capacity `C(V; H, E) = χ(V; H, E)` (Eq. (1.9)).
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder
open Filter

section EntropySubadditivityAndHolevoHelpers

/-- Elementary bound `-x log x ≤ 1 / e` for all `x ≥ 0`. -/
private lemma neg_xLogx_le_inv_exp (x : ℝ) (hx : 0 ≤ x) :
    - xLogx x ≤ (Real.exp 1)⁻¹ := by
  by_cases hx0 : x = 0
  · simp [hx0, xLogx, le_of_lt (inv_pos.mpr (Real.exp_pos 1))]
  · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    simp only [xLogx, not_le.mpr hxpos, ↓reduceIte]
    have hlog := Real.log_le_sub_one_of_pos (div_pos (one_pos) (mul_pos (Real.exp_pos 1) hxpos))
    rw [Real.log_div one_ne_zero (ne_of_gt (mul_pos (Real.exp_pos 1) hxpos)),
        Real.log_one, zero_sub, Real.log_mul (ne_of_gt (Real.exp_pos 1)) (ne_of_gt hxpos),
        Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hxpos)
    have hsimp : x * (1 / (Real.exp 1 * x) - 1) = (Real.exp 1)⁻¹ - x := by
      have hne : x ≠ 0 := ne_of_gt hxpos
      have hene : Real.exp 1 ≠ 0 := ne_of_gt (Real.exp_pos 1)
      field_simp [hne, hene]
    linarith

lemma vnEntropy_le_card_div_exp {α : Type*} [Fintype α] [DecidableEq α]
    {ρ : Matrix α α ℂ} (hρ : ρ.PosSemidef) :
    vnEntropy ρ ≤ (Fintype.card α : ℝ) * (Real.exp 1)⁻¹ := by
  unfold vnEntropy
  rw [← Finset.sum_neg_distrib]
  calc ∑ i : α, - xLogx (hermEigenvalues ρ i)
      ≤ ∑ _ : α, (Real.exp 1)⁻¹ :=
        Finset.sum_le_sum fun i _ => neg_xLogx_le_inv_exp _ (hermEigenvalues_nonneg hρ i)
    _ = (Fintype.card α : ℝ) * (Real.exp 1)⁻¹ := by simp [Finset.sum_const]

/-- **Subadditivity of von Neumann entropy** `S(σ_{AB}) ≤ S(σ_A) + S(σ_B)` for any finite-dimensional
bipartite density matrix `σ` (via Klein's inequality against `σ_A ⊗ σ_B`). -/
theorem vnEntropy_subadd {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {σ : Matrix (α × β) (α × β) ℂ} (hσ : IsDensityMatrix σ) :
    vnEntropy σ ≤ vnEntropy (ptraceR σ) + vnEntropy (ptraceL σ) := by
  set ρA := ptraceR σ
  set ρB := ptraceL σ
  have hA : IsDensityMatrix ρA := ptraceR_isDensityMatrix hσ
  have hB : IsDensityMatrix ρB := ptraceL_isDensityMatrix hσ
  let Uσ : Matrix (α × β) (α × β) ℂ := (hσ.1.isHermitian.eigenvectorUnitary : Matrix (α × β) (α × β) ℂ)
  let UA : Matrix α α ℂ := (hA.1.isHermitian.eigenvectorUnitary : Matrix α α ℂ)
  let UB : Matrix β β ℂ := (hB.1.isHermitian.eigenvectorUnitary : Matrix β β ℂ)
  let W : Matrix (α × β) (α × β) ℂ := Matrix.kronecker UA UB
  have hUσ : Uσᴴ * Uσ = 1 := eigUnitary_star_mul_self hσ.1.isHermitian
  have hUA : UAᴴ * UA = 1 := eigUnitary_star_mul_self hA.1.isHermitian
  have hUB : UBᴴ * UB = 1 := eigUnitary_star_mul_self hB.1.isHermitian
  have hUA_mul : UA * UAᴴ = 1 := unitary_mul_conjTranspose_eq_one hUA
  have hUB_mul : UB * UBᴴ = 1 := unitary_mul_conjTranspose_eq_one hUB
  have hW : Wᴴ * W = 1 := (kronecker_spectral_factor hA.1.isHermitian hB.1.isHermitian).1
  let lam : α × β → ℝ := hermEigenvalues σ
  let a : α → ℝ := hermEigenvalues ρA
  let b : β → ℝ := hermEigenvalues ρB
  let μ : α × β → ℝ := fun j => a j.1 * b j.2
  have hlam_nn : ∀ i, 0 ≤ lam i := fun i => hermEigenvalues_nonneg hσ.1 i
  have ha_nn : ∀ j1, 0 ≤ a j1 := fun j1 => hermEigenvalues_nonneg hA.1 j1
  have hb_nn : ∀ j2, 0 ≤ b j2 := fun j2 => hermEigenvalues_nonneg hB.1 j2
  have hμ_nn : ∀ j, 0 ≤ μ j := fun j => mul_nonneg (ha_nn j.1) (hb_nn j.2)
  have hlam_sum : ∑ i : α × β, lam i = 1 := by
    rw [← trace_re_eq_sum_hermEigenvalues hσ.1.isHermitian, hσ.2]; simp
  have ha_sum : ∑ j1 : α, a j1 = 1 := by
    rw [← trace_re_eq_sum_hermEigenvalues hA.1.isHermitian, hA.2]; simp
  have hb_sum : ∑ j2 : β, b j2 = 1 := by
    rw [← trace_re_eq_sum_hermEigenvalues hB.1.isHermitian, hB.2]; simp
  have hμ_sum : ∑ j : α × β, μ j = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [μ, ← Finset.mul_sum, hb_sum, mul_one]
    exact ha_sum
  let P : (α × β) → (α × β) → ℝ := fun i j => ‖(Uσᴴ * W) i j‖ ^ 2
  have hP_nn : ∀ i j, 0 ≤ P i j := fun i j => sq_nonneg _
  have hP_row : ∀ i, ∑ j : α × β, P i j = 1 := unitary_transition_row_sum hUσ hW
  have hP_col : ∀ j, ∑ i : α × β, P i j = 1 := unitary_transition_col_sum hUσ hW
  let q : α × β → ℝ := fun j => (star (fun m => W m j) ⬝ᵥ (σ *ᵥ fun m => W m j)).re
  have hq_nn : ∀ j, 0 ≤ q j := fun j => by
    simpa [q, RCLike.re_to_complex] using hσ.1.re_dotProduct_nonneg _
  have hq_exp : ∀ j : α × β, q j = ∑ i : α × β, lam i * P i j := by
    intro j
    have h := herm_quadForm_eq_sum_eigenvalues hσ.1.isHermitian (fun m => W m j)
    refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
    simp [lam, P, Uσ, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hmargA : ∀ j1 : α, ∑ j2 : β, q (j1, j2) = a j1 := by
    intro j1
    have h1 : (∑ j2 : β, star (fun m => W m (j1, j2)) ⬝ᵥ (σ *ᵥ fun m => W m (j1, j2))) =
        star (fun x => UA x j1) ⬝ᵥ (ρA *ᵥ fun x => UA x j1) := by
      have hL : ∀ j2 : β,
          star (fun m => W m (j1, j2)) ⬝ᵥ (σ *ᵥ fun m => W m (j1, j2)) =
          ∑ p1 : α × β, ∑ p2 : α × β,
            (UB p2.2 j2 * star (UB p1.2 j2)) *
              (star (UA p1.1 j1) * σ p1 p2 * UA p2.1 j1) := by
        intro j2
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, W, Matrix.kronecker,
          Matrix.kroneckerMap_apply, star_mul', Finset.mul_sum]
        refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => by ring
      simp_rw [hL]
      calc ∑ j2 : β, ∑ p1 : α × β, ∑ p2 : α × β,
              (UB p2.2 j2 * star (UB p1.2 j2)) * (star (UA p1.1 j1) * σ p1 p2 * UA p2.1 j1)
          = ∑ p1 : α × β, ∑ p2 : α × β,
              (∑ j2 : β, UB p2.2 j2 * star (UB p1.2 j2)) *
                (star (UA p1.1 j1) * σ p1 p2 * UA p2.1 j1) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p1 _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p2 _ => (Finset.sum_mul _ _ _).symm
        _ = ∑ x1 : α, ∑ y1 : β, ∑ x2 : α,
              star (UA x1 j1) * σ (x1, y1) (x2, y1) * UA x2 j1 := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun y1 _ => ?_
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun x2 _ => ?_
            rw [Finset.sum_eq_single y1]
            · have h1 : ∑ j2 : β, UB y1 j2 * star (UB y1 j2) = 1 := by
                have h := congrFun (congrFun hUB_mul y1) y1
                simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
              rw [h1, one_mul]
            · intro y2 _ hy2
              have h0 : ∑ j2 : β, UB y2 j2 * star (UB y1 j2) = 0 := by
                have h := congrFun (congrFun hUB_mul y2) y1
                simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hy2] using h
              rw [h0, zero_mul]
            · intro h; exact absurd (Finset.mem_univ _) h
        _ = star (fun x => UA x j1) ⬝ᵥ (ρA *ᵥ fun x => UA x j1) := by
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply, ρA, ptraceR, Finset.mul_sum,
              Finset.sum_mul]
            refine Finset.sum_congr rfl fun x1 _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x2 _ => Finset.sum_congr rfl fun y1 _ => by ring
    have hre := congrArg Complex.re h1
    rw [Complex.re_sum] at hre
    exact hre.trans (herm_quadForm_eigenvector hA.1.isHermitian j1)
  have hmargB : ∀ j2 : β, ∑ j1 : α, q (j1, j2) = b j2 := by
    intro j2
    have h1 : (∑ j1 : α, star (fun m => W m (j1, j2)) ⬝ᵥ (σ *ᵥ fun m => W m (j1, j2))) =
        star (fun y => UB y j2) ⬝ᵥ (ρB *ᵥ fun y => UB y j2) := by
      have hL : ∀ j1 : α,
          star (fun m => W m (j1, j2)) ⬝ᵥ (σ *ᵥ fun m => W m (j1, j2)) =
          ∑ p1 : α × β, ∑ p2 : α × β,
            (UA p2.1 j1 * star (UA p1.1 j1)) *
              (star (UB p1.2 j2) * σ p1 p2 * UB p2.2 j2) := by
        intro j1
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, W, Matrix.kronecker,
          Matrix.kroneckerMap_apply, star_mul', Finset.mul_sum]
        refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => by ring
      simp_rw [hL]
      calc ∑ j1 : α, ∑ p1 : α × β, ∑ p2 : α × β,
              (UA p2.1 j1 * star (UA p1.1 j1)) * (star (UB p1.2 j2) * σ p1 p2 * UB p2.2 j2)
          = ∑ p1 : α × β, ∑ p2 : α × β,
              (∑ j1 : α, UA p2.1 j1 * star (UA p1.1 j1)) *
                (star (UB p1.2 j2) * σ p1 p2 * UB p2.2 j2) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p1 _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p2 _ => (Finset.sum_mul _ _ _).symm
        _ = ∑ x1 : α, ∑ y1 : β, ∑ y2 : β,
              star (UB y1 j2) * σ (x1, y1) (x1, y2) * UB y2 j2 := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun y1 _ => ?_
            rw [Fintype.sum_prod_type]
            rw [Finset.sum_eq_single x1]
            · refine Finset.sum_congr rfl fun y2 _ => ?_
              have h1 : ∑ j1 : α, UA x1 j1 * star (UA x1 j1) = 1 := by
                have h := congrFun (congrFun hUA_mul x1) x1
                simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
              rw [h1, one_mul]
            · intro x2 _ hx2
              refine Finset.sum_eq_zero fun y2 _ => ?_
              have h0 : ∑ j1 : α, UA x2 j1 * star (UA x1 j1) = 0 := by
                have h := congrFun (congrFun hUA_mul x2) x1
                simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hx2] using h
              rw [h0, zero_mul]
            · intro h; exact absurd (Finset.mem_univ _) h
        _ = star (fun y => UB y j2) ⬝ᵥ (ρB *ᵥ fun y => UB y j2) := by
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply, ρB, ptraceL, Finset.mul_sum,
              Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y1 _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y2 _ => Finset.sum_congr rfl fun x1 _ => by ring
    have hre := congrArg Complex.re h1
    rw [Complex.re_sum] at hre
    exact hre.trans (herm_quadForm_eigenvector hB.1.isHermitian j2)
  have hsupp : ∀ j : α × β, μ j = 0 → q j = 0 := by
    intro ⟨j1, j2⟩ hμ0
    rcases mul_eq_zero.mp hμ0 with ha0 | hb0
    · have h := hmargA j1
      rw [ha0] at h
      exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hq_nn (j1, k)).mp h j2 (Finset.mem_univ j2)
    · have h := hmargB j2
      rw [hb0] at h
      exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hq_nn (k, j2)).mp h j1 (Finset.mem_univ j1)
  have hsupp_i : ∀ j : α × β, μ j = 0 → ∀ i : α × β, lam i * P i j = 0 := by
    intro j hμ0 i
    have hq0 := hsupp j hμ0
    rw [hq_exp j] at hq0
    exact (Finset.sum_eq_zero_iff_of_nonneg fun l _ => mul_nonneg (hlam_nn l) (hP_nn l j)).mp
      hq0 i (Finset.mem_univ i)
  have hpt : ∀ i j : α × β,
      lam i * P i j * (if μ j = 0 then 0 else Real.log (μ j)) - P i j * xLogx (lam i) ≤
        P i j * (μ j - lam i) := by
    intro i j
    by_cases hlam0 : lam i = 0
    · simp only [hlam0, zero_mul, xLogx, le_refl, ↓reduceIte, mul_zero, sub_self, sub_zero]
      exact mul_nonneg (hP_nn i j) (hμ_nn j)
    · have hlampos : 0 < lam i := lt_of_le_of_ne (hlam_nn i) (Ne.symm hlam0)
      by_cases hP0 : P i j = 0
      · simp [hP0]
      · have hPpos : 0 < P i j := lt_of_le_of_ne (hP_nn i j) (Ne.symm hP0)
        have hμne : μ j ≠ 0 := by
          intro h0
          exact (mul_ne_zero (ne_of_gt hlampos) (ne_of_gt hPpos)) (hsupp_i j h0 i)
        have hμpos : 0 < μ j := lt_of_le_of_ne (hμ_nn j) (Ne.symm hμne)
        simp only [hμne, ↓reduceIte, xLogx, not_le.mpr hlampos]
        have hlog : Real.log (μ j / lam i) ≤ μ j / lam i - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hμpos hlampos)
        rw [Real.log_div (ne_of_gt hμpos) (ne_of_gt hlampos)] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hlampos)
        have h1 : lam i * (Real.log (μ j) - Real.log (lam i)) ≤ μ j - lam i := by
          have heq : lam i * (μ j / lam i - 1) = μ j - lam i := by field_simp
          linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hPpos)
        linarith
  have hsum_ij := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hpt i j
  simp only [Finset.sum_sub_distrib] at hsum_ij
  have hL1 : ∑ i : α × β, ∑ j : α × β, lam i * P i j * (if μ j = 0 then 0 else Real.log (μ j)) =
      ∑ j : α × β, q j * (if μ j = 0 then 0 else Real.log (μ j)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => by rw [hq_exp j, Finset.sum_mul]
  have hL2 : ∑ i : α × β, ∑ j : α × β, P i j * xLogx (lam i) = ∑ i : α × β, xLogx (lam i) :=
    Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, hP_row i, one_mul]
  have hR : ∑ i : α × β, ∑ j : α × β, P i j * (μ j - lam i) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    have hR1 : ∑ i : α × β, ∑ j : α × β, P i j * μ j = 1 := by
      rw [Finset.sum_comm]
      calc ∑ j : α × β, ∑ i : α × β, P i j * μ j = ∑ j : α × β, (∑ i : α × β, P i j) * μ j :=
            Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
        _ = ∑ j : α × β, μ j := by simp [hP_col]
        _ = 1 := hμ_sum
    have hR2 : ∑ i : α × β, ∑ j : α × β, P i j * lam i = 1 := by
      calc ∑ i : α × β, ∑ j : α × β, P i j * lam i = ∑ i : α × β, (∑ j : α × β, P i j) * lam i :=
            Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
        _ = ∑ i : α × β, lam i := by simp [hP_row]
        _ = 1 := hlam_sum
    rw [hR1, hR2, sub_self]
  have hLHS_split : ∑ j : α × β, q j * (if μ j = 0 then 0 else Real.log (μ j)) =
      (∑ j1 : α, xLogx (a j1)) + (∑ j2 : β, xLogx (b j2)) := by
    have hterm : ∀ j : α × β,
        q j * (if μ j = 0 then 0 else Real.log (μ j)) =
          q j * (if a j.1 = 0 then 0 else Real.log (a j.1)) +
          q j * (if b j.2 = 0 then 0 else Real.log (b j.2)) := by
      intro ⟨j1, j2⟩
      by_cases hμ0 : μ (j1, j2) = 0
      · rw [hsupp (j1, j2) hμ0]; simp
      · have ha_ne : a j1 ≠ 0 := left_ne_zero_of_mul hμ0
        have hb_ne : b j2 ≠ 0 := right_ne_zero_of_mul hμ0
        simp only [hμ0, ha_ne, hb_ne, ↓reduceIte, μ, Real.log_mul ha_ne hb_ne]
        ring
    simp_rw [hterm, Finset.sum_add_distrib, Fintype.sum_prod_type]
    congr 1
    · refine Finset.sum_congr rfl fun j1 _ => ?_
      rw [← Finset.sum_mul, hmargA j1]
      by_cases ha0 : a j1 = 0
      · simp [ha0, xLogx]
      · have hap : 0 < a j1 := lt_of_le_of_ne (ha_nn j1) (Ne.symm ha0)
        simp [ha0, xLogx, not_le.mpr hap]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j2 _ => ?_
      rw [← Finset.sum_mul, hmargB j2]
      by_cases hb0 : b j2 = 0
      · simp [hb0, xLogx]
      · have hbp : 0 < b j2 := lt_of_le_of_ne (hb_nn j2) (Ne.symm hb0)
        simp [hb0, xLogx, not_le.mpr hbp]
  rw [hL1, hL2, hR, hLHS_split] at hsum_ij
  unfold vnEntropy
  dsimp only [lam, a, b] at hsum_ij
  linarith

lemma outputEntropyRoof_nonneg {dA dB dE : ℕ}
    {V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ} (hV : IsCPTP V)
    {ρ : Matrix (Fin dA) (Fin dA) ℂ} (hρ : IsDensityMatrix ρ) :
    0 ≤ outputEntropyRoof V ρ := by
  have hne : { v : ℝ | ∃ (k : ℕ) (t : Fin k → ℝ) (ψ : Fin k → Fin dA → ℂ),
      IsPureDecomp ρ k t ψ ∧ v = ∑ j, t j * vnEntropy (cpApply V (pureProj (ψ j))) }.Nonempty := by
    obtain ⟨k, t, ψ, hdec⟩ := exists_pureDecomp_of_isDensityMatrix hρ
    exact ⟨_, k, t, ψ, hdec, rfl⟩
  refine le_csInf hne ?_
  rintro v ⟨k, t, ψ, ⟨ht_nn, _, hψ_unit, _⟩, rfl⟩
  exact Finset.sum_nonneg fun j _ => mul_nonneg (ht_nn j)
    (vnEntropy_nonneg_of_isDensityMatrix (cpApply_isDensityMatrix hV (pureProj_isDensityMatrix (hψ_unit j))))

lemma holevoAt_le_bound {dA dB dE : ℕ}
    {V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ} (hV : IsCPTP V)
    {ρ : Matrix (Fin dA) (Fin dA) ℂ} (hρ : IsDensityMatrix ρ) :
    holevoAt V ρ ≤ (dB : ℝ) * (Real.exp 1)⁻¹ := by
  unfold holevoAt
  have h1 := vnEntropy_le_card_div_exp (cpApply_posSemidef V hρ.1)
  simp only [Fintype.card_fin] at h1
  have h2 := outputEntropyRoof_nonneg hV hρ
  linarith

lemma holevoCap_bddAbove {dA dB dE : ℕ}
    {V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ} (hV : IsCPTP V) :
    BddAbove { u : ℝ | ∃ ρ : Matrix (Fin dA) (Fin dA) ℂ, IsDensityMatrix ρ ∧ u = holevoAt V ρ } := by
  refine ⟨(dB : ℝ) * (Real.exp 1)⁻¹, ?_⟩
  rintro u ⟨ρ, hρ, rfl⟩
  exact holevoAt_le_bound hV hρ

lemma holevoCapConstrained_bddAbove {dA dB dE : ℕ}
    {V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ} (hV : IsCPTP V)
    (H : Matrix (Fin dA) (Fin dA) ℂ) (E : ℝ) :
    BddAbove { u : ℝ | ∃ ρ : Matrix (Fin dA) (Fin dA) ℂ,
      IsDensityMatrix ρ ∧ (H * ρ).trace.re ≤ E ∧ u = holevoAt V ρ } := by
  refine ⟨(dB : ℝ) * (Real.exp 1)⁻¹, ?_⟩
  rintro u ⟨ρ, hρ, _, rfl⟩
  exact holevoAt_le_bound hV hρ

lemma holevoAt_concave_two {dA dB dE : ℕ}
    {V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ} (hV : IsCPTP V)
    {ρ1 ρ2 : Matrix (Fin dA) (Fin dA) ℂ} (hρ1 : IsDensityMatrix ρ1) (hρ2 : IsDensityMatrix ρ2)
    {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    w * holevoAt V ρ1 + (1 - w) * holevoAt V ρ2 ≤
      holevoAt V ((w : ℂ) • ρ1 + ((1 - w : ℝ) : ℂ) • ρ2) := by
  let wt : Fin 2 → ℝ := ![w, 1 - w]
  let ρs : Fin 2 → Matrix (Fin dA) (Fin dA) ℂ := ![ρ1, ρ2]
  have hwt_nn : ∀ i : Fin 2, 0 ≤ wt i := by
    intro i; fin_cases i <;> simp [wt] <;> linarith
  have hwt_sum : ∑ i : Fin 2, wt i = 1 := by simp [wt, Fin.sum_univ_two]
  have hρs_dm : ∀ i : Fin 2, IsDensityMatrix (ρs i) := by
    intro i; fin_cases i <;> simpa [ρs]
  have hcomb : ∑ i : Fin 2, (wt i : ℂ) • ρs i = (w : ℂ) • ρ1 + ((1 - w : ℝ) : ℂ) • ρ2 := by
    simp only [Fin.sum_univ_two, wt, ρs, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hcomb_dm : IsDensityMatrix ((w : ℂ) • ρ1 + ((1 - w : ℝ) : ℂ) • ρ2) := by
    refine ⟨?_, ?_⟩
    · exact (hρ1.1.smul (Complex.le_def.mpr ⟨by simpa using hw0, by simp⟩)).add
        (hρ2.1.smul (Complex.le_def.mpr ⟨by simpa using sub_nonneg.mpr hw1, by simp⟩))
    · rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hρ1.2, hρ2.2]
      simp only [smul_eq_mul, mul_one, ← Complex.ofReal_add]
      norm_num
  have hconc := vnEntropy_concave wt (fun i => cpApply V (ρs i)) hwt_nn hwt_sum
    (fun i => cpApply_posSemidef V (hρs_dm i).1)
    (fun i => by rw [(cpApply_isDensityMatrix hV (hρs_dm i)).2]; simp)
  rw [← cpApply_sum_smul, hcomb, Fin.sum_univ_two] at hconc
  simp only [wt, ρs, Matrix.cons_val_zero, Matrix.cons_val_one] at hconc
  have hconv := entanglementOfFormation_convex wt (fun i => V * ρs i * Vᴴ) hwt_nn hwt_sum
    (fun i => ⟨posSemidef_conj_matrix (hρs_dm i).1 V,
      by rw [Matrix.trace_mul_cycle, hV, Matrix.one_mul, (hρs_dm i).2]⟩)
  have hVsum : ∑ i : Fin 2, (wt i : ℂ) • (V * ρs i * Vᴴ) =
      V * ((w : ℂ) • ρ1 + ((1 - w : ℝ) : ℂ) • ρ2) * Vᴴ := by
    rw [← hcomb, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by simp [Matrix.mul_smul, Matrix.smul_mul]
  rw [hVsum, Fin.sum_univ_two] at hconv
  simp only [wt, ρs, Matrix.cons_val_zero, Matrix.cons_val_one] at hconv
  rw [← outputEntropyRoof_eq_eof_stinespring V _ hV hcomb_dm,
      ← outputEntropyRoof_eq_eof_stinespring V _ hV hρ1,
      ← outputEntropyRoof_eq_eof_stinespring V _ hV hρ2] at hconv
  unfold holevoAt
  linarith

end EntropySubadditivityAndHolevoHelpers

section Theorem13Proof

private lemma marginalAB_stinespring_cpTensor {dA dB dE dA' dB' dE' : ℕ}
    (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ)
    {W : Matrix (Fin dB' × Fin dE') (Fin dA') ℂ} (hW : IsCPTP W)
    (ρ : Matrix (Fin dA × Fin dA') (Fin dA × Fin dA') ℂ) :
    marginalAB (cpTensor V W * ρ * (cpTensor V W)ᴴ) = V * ptraceR ρ * Vᴴ := by
  ext ⟨b1, e1⟩ ⟨b2, e2⟩
  have hW_id : ∀ a1' a2' : Fin dA',
      ∑ q : Fin dB' × Fin dE', star (W q a2') * W q a1' =
        if a2' = a1' then 1 else 0 := by
    intro a1' a2'
    have h := congrFun (congrFun hW a2') a1'
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  have hL : marginalAB (cpTensor V W * ρ * (cpTensor V W)ᴴ) (b1, e1) (b2, e2) =
      ∑ q : Fin dB' × Fin dE', ∑ p1 : Fin dA × Fin dA', ∑ p2 : Fin dA × Fin dA',
        (star (W q p2.2) * W q p1.2) *
          (V (b1, e1) p1.1 * ρ p1 p2 * star (V (b2, e2) p2.1)) := by
    simp only [marginalAB]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun e' _ => ?_
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply, cpTensor, star_mul', Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => by ring
  rw [hL]
  calc ∑ q : Fin dB' × Fin dE', ∑ p1 : Fin dA × Fin dA', ∑ p2 : Fin dA × Fin dA',
          (star (W q p2.2) * W q p1.2) *
            (V (b1, e1) p1.1 * ρ p1 p2 * star (V (b2, e2) p2.1))
      = ∑ p1 : Fin dA × Fin dA', ∑ p2 : Fin dA × Fin dA',
          (∑ q : Fin dB' × Fin dE', star (W q p2.2) * W q p1.2) *
            (V (b1, e1) p1.1 * ρ p1 p2 * star (V (b2, e2) p2.1)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p1 _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p2 _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ a1 : Fin dA, ∑ a1' : Fin dA', ∑ a2 : Fin dA,
          V (b1, e1) a1 * ρ (a1, a1') (a2, a1') * star (V (b2, e2) a2) := by
        simp_rw [hW_id]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a1' _ => ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a2 _ => ?_
        rw [Finset.sum_eq_single a1']
        · simp
        · intro a2' _ ha2'; simp [ha2']
        · intro h; exact absurd (Finset.mem_univ _) h
    _ = (V * ptraceR ρ * Vᴴ) (b1, e1) (b2, e2) := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ptraceR]
        conv_lhs =>
          arg 2; ext a1; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a2 _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a1 _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]

private lemma marginalA'B'_stinespring_cpTensor {dA dB dE dA' dB' dE' : ℕ}
    {V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ} (hV : IsCPTP V)
    (W : Matrix (Fin dB' × Fin dE') (Fin dA') ℂ)
    (ρ : Matrix (Fin dA × Fin dA') (Fin dA × Fin dA') ℂ) :
    marginalA'B' (cpTensor V W * ρ * (cpTensor V W)ᴴ) = W * ptraceL ρ * Wᴴ := by
  ext ⟨b1', e1'⟩ ⟨b2', e2'⟩
  have hV_id : ∀ a1 a2 : Fin dA,
      ∑ q : Fin dB × Fin dE, star (V q a2) * V q a1 =
        if a2 = a1 then 1 else 0 := by
    intro a1 a2
    have h := congrFun (congrFun hV a2) a1
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  have hL : marginalA'B' (cpTensor V W * ρ * (cpTensor V W)ᴴ) (b1', e1') (b2', e2') =
      ∑ q : Fin dB × Fin dE, ∑ p1 : Fin dA × Fin dA', ∑ p2 : Fin dA × Fin dA',
        (star (V q p2.1) * V q p1.1) *
          (W (b1', e1') p1.2 * ρ p1 p2 * star (W (b2', e2') p2.2)) := by
    simp only [marginalA'B']
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun e _ => ?_
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply, cpTensor, star_mul', Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => by ring
  rw [hL]
  calc ∑ q : Fin dB × Fin dE, ∑ p1 : Fin dA × Fin dA', ∑ p2 : Fin dA × Fin dA',
          (star (V q p2.1) * V q p1.1) *
            (W (b1', e1') p1.2 * ρ p1 p2 * star (W (b2', e2') p2.2))
      = ∑ p1 : Fin dA × Fin dA', ∑ p2 : Fin dA × Fin dA',
          (∑ q : Fin dB × Fin dE, star (V q p2.1) * V q p1.1) *
            (W (b1', e1') p1.2 * ρ p1 p2 * star (W (b2', e2') p2.2)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p1 _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p2 _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ a1 : Fin dA, ∑ a1' : Fin dA', ∑ a2' : Fin dA',
          W (b1', e1') a1' * ρ (a1, a1') (a1, a2') * star (W (b2', e2') a2') := by
        simp_rw [hV_id]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a1' _ => ?_
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single a1]
        · simp
        · intro a2 _ ha2; simp [ha2]
        · intro h; exact absurd (Finset.mem_univ _) h
    _ = (W * ptraceL ρ * Wᴴ) (b1', e1') (b2', e2') := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ptraceL]
        rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext a1'; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a2' _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a1' _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]

private lemma ptraceR_cpApply_cpTensor {dA dB dE dA' dB' dE' : ℕ}
    (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ)
    {W : Matrix (Fin dB' × Fin dE') (Fin dA') ℂ} (hW : IsCPTP W)
    (ρ : Matrix (Fin dA × Fin dA') (Fin dA × Fin dA') ℂ) :
    ptraceR (cpApply (cpTensor V W) ρ) = cpApply V (ptraceR ρ) := by
  have hm := marginalAB_stinespring_cpTensor V hW ρ
  have h1 : ptraceR (marginalAB (cpTensor V W * ρ * (cpTensor V W)ᴴ)) =
      ptraceR (cpApply (cpTensor V W) ρ) := by
    ext x y
    simp only [ptraceR, marginalAB, cpApply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  rw [← h1, hm]
  rfl

private lemma ptraceL_cpApply_cpTensor {dA dB dE dA' dB' dE' : ℕ}
    {V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ} (hV : IsCPTP V)
    (W : Matrix (Fin dB' × Fin dE') (Fin dA') ℂ)
    (ρ : Matrix (Fin dA × Fin dA') (Fin dA × Fin dA') ℂ) :
    ptraceL (cpApply (cpTensor V W) ρ) = cpApply W (ptraceL ρ) := by
  have hm := marginalA'B'_stinespring_cpTensor hV W ρ
  have h1 : ptraceR (marginalA'B' (cpTensor V W * ρ * (cpTensor V W)ᴴ)) =
      ptraceL (cpApply (cpTensor V W) ρ) := by
    ext x y
    simp only [ptraceR, ptraceL, marginalA'B', cpApply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
  rw [← h1, hm]
  rfl

private lemma stinespring_cpTensor_kronecker {dA dB dE dA' dB' dE' : ℕ}
    (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ)
    (W : Matrix (Fin dB' × Fin dE') (Fin dA') ℂ)
    (ρ1 : Matrix (Fin dA) (Fin dA) ℂ) (ρ2 : Matrix (Fin dA') (Fin dA') ℂ) :
    cpTensor V W * Matrix.kronecker ρ1 ρ2 * (cpTensor V W)ᴴ =
      bipartiteTensor (V * ρ1 * Vᴴ) (W * ρ2 * Wᴴ) := by
  ext ⟨⟨b1, b1'⟩, ⟨e1, e1'⟩⟩ ⟨⟨b2, b2'⟩, ⟨e2, e2'⟩⟩
  rw [Matrix.mul_apply, bipartiteTensor, Matrix.mul_apply, Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply, cpTensor, Matrix.kronecker,
    Matrix.kroneckerMap_apply, star_mul', Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a2 _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a2' _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a1 _ => ?_
  rw [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a1' _ => by ring

private lemma cpApply_cpTensor_kronecker {dA dB dE dA' dB' dE' : ℕ}
    (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ)
    (W : Matrix (Fin dB' × Fin dE') (Fin dA') ℂ)
    (ρ1 : Matrix (Fin dA) (Fin dA) ℂ) (ρ2 : Matrix (Fin dA') (Fin dA') ℂ) :
    cpApply (cpTensor V W) (Matrix.kronecker ρ1 ρ2) =
      Matrix.kronecker (cpApply V ρ1) (cpApply W ρ2) := by
  unfold cpApply
  rw [stinespring_cpTensor_kronecker]
  ext ⟨b1, b1'⟩ ⟨b2, b2'⟩
  simp only [ptraceR, bipartiteTensor, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => (Finset.mul_sum _ _ _).symm

private lemma outputEntropyRoof_cpTensor_eq_eof {dA dB dE dA' dB' dE' : ℕ}
    {V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ}
    {W : Matrix (Fin dB' × Fin dE') (Fin dA') ℂ}
    (hV : IsCPTP V) (hW : IsCPTP W)
    (ρ : Matrix (Fin dA × Fin dA') (Fin dA × Fin dA') ℂ) (hρ : IsDensityMatrix ρ) :
    outputEntropyRoof (cpTensor V W) ρ =
      entanglementOfFormation (cpTensor V W * ρ * (cpTensor V W)ᴴ) := by
  let eIn : Fin dA × Fin dA' ≃ Fin (dA * dA') := finProdFinEquiv
  let eOut : Fin dB × Fin dB' ≃ Fin (dB * dB') := finProdFinEquiv
  let eEnv : Fin dE × Fin dE' ≃ Fin (dE * dE') := finProdFinEquiv
  let ρ' := Matrix.reindex eIn eIn ρ
  have h1 := outputEntropyRoof_eq_eof_stinespring (cpTensorFin V W) ρ'
    (cpTensorFin_isCPTP hV hW) (reindex_isDensityMatrix eIn hρ)
  have hL : outputEntropyRoof (cpTensorFin V W) ρ' = outputEntropyRoof (cpTensor V W) ρ := by
    unfold outputEntropyRoof; congr 1; ext v
    constructor
    · rintro ⟨k, t, ψ, ⟨ht_nn, ht_sum, hψ_unit, hsum⟩, rfl⟩
      let φ : Fin k → Fin dA × Fin dA' → ℂ := fun j p => ψ j (eIn p)
      refine ⟨k, t, φ, ⟨ht_nn, ht_sum,
        fun j => (eIn.sum_comp (fun x => ‖ψ j x‖ ^ 2)).trans (hψ_unit j), ?_⟩, ?_⟩
      · ext p q
        have h := congrFun (congrFun hsum (eIn p)) (eIn q)
        simpa [ρ', φ, Matrix.sum_apply, Matrix.smul_apply, pureProj, Matrix.reindex_apply,
          Matrix.submatrix_apply] using h
      · refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        have hcp : cpApply (cpTensorFin V W) (pureProj (ψ j)) =
            Matrix.reindex eOut eOut (cpApply (cpTensor V W) (pureProj (φ j))) := by
          rw [cpApply_pureProj, cpApply_pureProj]
          ext b1 b2
          simp only [ptraceR, pureProj, Matrix.reindex_apply, Matrix.submatrix_apply]
          have hvec : ∀ (b : Fin (dB * dB')) (e : Fin (dE * dE')),
              (cpTensorFin V W *ᵥ ψ j) (b, e) =
                (cpTensor V W *ᵥ φ j) (eOut.symm b, eEnv.symm e) := by
            intro b e
            simp only [Matrix.mulVec, dotProduct, cpTensorFin, cpTensor, φ, eIn, eOut, eEnv]
            rw [← finProdFinEquiv.sum_comp]
            refine Finset.sum_congr rfl fun a _ => by simp
          simp_rw [hvec]
          exact eEnv.symm.sum_comp fun e =>
            (cpTensor V W *ᵥ φ j) (eOut.symm b1, e) *
              star ((cpTensor V W *ᵥ φ j) (eOut.symm b2, e))
        rw [hcp, vnEntropy_reindex eOut
          (cpApply_posSemidef (cpTensor V W) (pureProj_posSemidef (φ j))).isHermitian]
    · rintro ⟨k, t, φ, ⟨ht_nn, ht_sum, hφ_unit, hsum⟩, rfl⟩
      let ψ : Fin k → Fin (dA * dA') → ℂ := fun j x => φ j (eIn.symm x)
      refine ⟨k, t, ψ, ⟨ht_nn, ht_sum,
        fun j => (eIn.symm.sum_comp (fun p => ‖φ j p‖ ^ 2)).trans (hφ_unit j), ?_⟩, ?_⟩
      · ext x y
        have h := congrFun (congrFun hsum (eIn.symm x)) (eIn.symm y)
        simpa [ρ', ψ, Matrix.sum_apply, Matrix.smul_apply, pureProj, Matrix.reindex_apply,
          Matrix.submatrix_apply] using h
      · refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        have hcp : cpApply (cpTensorFin V W) (pureProj (ψ j)) =
            Matrix.reindex eOut eOut (cpApply (cpTensor V W) (pureProj (φ j))) := by
          rw [cpApply_pureProj, cpApply_pureProj]
          ext b1 b2
          simp only [ptraceR, pureProj, Matrix.reindex_apply, Matrix.submatrix_apply]
          have hvec : ∀ (b : Fin (dB * dB')) (e : Fin (dE * dE')),
              (cpTensorFin V W *ᵥ ψ j) (b, e) =
                (cpTensor V W *ᵥ φ j) (eOut.symm b, eEnv.symm e) := by
            intro b e
            simp only [Matrix.mulVec, dotProduct, cpTensorFin, cpTensor, ψ, eIn, eOut, eEnv]
            exact finProdFinEquiv.symm.sum_comp fun a =>
              V ((finProdFinEquiv.symm b).1, (finProdFinEquiv.symm e).1) a.1 *
                W ((finProdFinEquiv.symm b).2, (finProdFinEquiv.symm e).2) a.2 * φ j a
          simp_rw [hvec]
          exact eEnv.symm.sum_comp fun e =>
            (cpTensor V W *ᵥ φ j) (eOut.symm b1, e) *
              star ((cpTensor V W *ᵥ φ j) (eOut.symm b2, e))
        rw [hcp, vnEntropy_reindex eOut
          (cpApply_posSemidef (cpTensor V W) (pureProj_posSemidef (φ j))).isHermitian]
  have hR : cpTensorFin V W * ρ' * (cpTensorFin V W)ᴴ =
      Matrix.reindex (eOut.prodCongr eEnv) (eOut.prodCongr eEnv)
        (cpTensor V W * ρ * (cpTensor V W)ᴴ) := by
    ext ⟨b1, e1⟩ ⟨b2, e2⟩
    rw [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply, cpTensorFin, ρ', Matrix.reindex_apply,
      Matrix.submatrix_apply, cpTensor, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
      Prod.map_apply, eIn, eOut, eEnv]
    have hinner : ∀ x : Fin (dA * dA'),
        (∑ x1 : Fin (dA * dA'),
          V ((finProdFinEquiv.symm b1).1, (finProdFinEquiv.symm e1).1) (finProdFinEquiv.symm x1).1 *
            W ((finProdFinEquiv.symm b1).2, (finProdFinEquiv.symm e1).2) (finProdFinEquiv.symm x1).2 *
            ρ (finProdFinEquiv.symm x1) (finProdFinEquiv.symm x)) =
        ∑ a1 : Fin dA × Fin dA',
          V ((finProdFinEquiv.symm b1).1, (finProdFinEquiv.symm e1).1) a1.1 *
            W ((finProdFinEquiv.symm b1).2, (finProdFinEquiv.symm e1).2) a1.2 *
            ρ a1 (finProdFinEquiv.symm x) :=
      fun x => finProdFinEquiv.symm.sum_comp fun a1 =>
        V ((finProdFinEquiv.symm b1).1, (finProdFinEquiv.symm e1).1) a1.1 *
          W ((finProdFinEquiv.symm b1).2, (finProdFinEquiv.symm e1).2) a1.2 *
          ρ a1 (finProdFinEquiv.symm x)
    simp_rw [hinner]
    exact finProdFinEquiv.symm.sum_comp fun a2 =>
      (∑ a1 : Fin dA × Fin dA',
        V ((finProdFinEquiv.symm b1).1, (finProdFinEquiv.symm e1).1) a1.1 *
          W ((finProdFinEquiv.symm b1).2, (finProdFinEquiv.symm e1).2) a1.2 * ρ a1 a2) *
      star (V ((finProdFinEquiv.symm b2).1, (finProdFinEquiv.symm e2).1) a2.1 *
        W ((finProdFinEquiv.symm b2).2, (finProdFinEquiv.symm e2).2) a2.2)
  rw [hL, hR, entanglementOfFormation_reindex eOut eEnv] at h1
  exact h1

private lemma holevoAt_subadd (hVuong : VuongTwoRowCompression)
    {dA dB dE dA' dB' dE' : ℕ}
    {V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ}
    {W : Matrix (Fin dB' × Fin dE') (Fin dA') ℂ}
    (hV : IsCPTP V) (hW : IsCPTP W) (hdim : dB ≤ 2 ∨ dE ≤ 2)
    (ρ : Matrix (Fin dA × Fin dA') (Fin dA × Fin dA') ℂ) (hρ : IsDensityMatrix ρ) :
    outputEntropyRoof V (ptraceR ρ) + outputEntropyRoof W (ptraceL ρ) ≤
      outputEntropyRoof (cpTensor V W) ρ ∧
    holevoAt (cpTensor V W) ρ ≤ holevoAt V (ptraceR ρ) + holevoAt W (ptraceL ρ) := by
  let Ω := cpTensor V W * ρ * (cpTensor V W)ᴴ
  have hΩ_dm : IsDensityMatrix Ω :=
    ⟨posSemidef_conj_matrix hρ.1 (cpTensor V W),
     by rw [Matrix.trace_mul_cycle, cpTensor_isCPTP hV hW, Matrix.one_mul, hρ.2]⟩
  have hEOF_sup : entanglementOfFormation (marginalAB Ω) +
      entanglementOfFormation (marginalA'B' Ω) ≤ entanglementOfFormation Ω := by
    rcases hdim with hdB | hdE
    · exact thm1_1_mixed_strong_superadditivity hVuong dB dE dB' dE' Ω hdB hΩ_dm
    · let Ωs := swapBipartite Ω
      have hΩs_dm : IsDensityMatrix Ωs := by
        have heq : Ωs = Matrix.reindex (Equiv.prodComm _ _) (Equiv.prodComm _ _) Ω := by
          ext p q; rfl
        rw [heq]; exact reindex_isDensityMatrix _ hΩ_dm
      have h1 := thm1_1_mixed_strong_superadditivity hVuong dE dB dE' dB' Ωs hdE hΩs_dm
      have hm1 : marginalAB Ωs = swapBipartite (marginalAB Ω) := by
        ext p q; simp only [marginalAB, swapBipartite, Ωs]; exact Finset.sum_comm
      have hm2 : marginalA'B' Ωs = swapBipartite (marginalA'B' Ω) := by
        ext p q; simp only [marginalA'B', swapBipartite, Ωs]; exact Finset.sum_comm
      rw [hm1, hm2, entanglementOfFormation_swap, entanglementOfFormation_swap,
          entanglementOfFormation_swap] at h1
      exact h1
  have hroof_eq : outputEntropyRoof (cpTensor V W) ρ = entanglementOfFormation Ω :=
    outputEntropyRoof_cpTensor_eq_eof hV hW ρ hρ
  have hsup : outputEntropyRoof V (ptraceR ρ) + outputEntropyRoof W (ptraceL ρ) ≤
      outputEntropyRoof (cpTensor V W) ρ := by
    rw [hroof_eq, outputEntropyRoof_eq_eof_stinespring V _ hV (ptraceR_isDensityMatrix hρ),
        outputEntropyRoof_eq_eof_stinespring W _ hW (ptraceL_isDensityMatrix hρ),
        ← marginalAB_stinespring_cpTensor V hW ρ, ← marginalA'B'_stinespring_cpTensor hV W ρ]
    exact hEOF_sup
  refine ⟨hsup, ?_⟩
  have hvn := vnEntropy_subadd (cpApply_isDensityMatrix (cpTensor_isCPTP hV hW) hρ)
  rw [ptraceR_cpApply_cpTensor V hW ρ, ptraceL_cpApply_cpTensor hV W ρ] at hvn
  unfold holevoAt
  linarith

private lemma holevoAt_kronecker {dA dB dE dA' dB' dE' : ℕ}
    {V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ}
    {W : Matrix (Fin dB' × Fin dE') (Fin dA') ℂ}
    (hV : IsCPTP V) (hW : IsCPTP W)
    {ρ1 : Matrix (Fin dA) (Fin dA) ℂ} {ρ2 : Matrix (Fin dA') (Fin dA') ℂ}
    (hρ1 : IsDensityMatrix ρ1) (hρ2 : IsDensityMatrix ρ2) :
    holevoAt V ρ1 + holevoAt W ρ2 ≤ holevoAt (cpTensor V W) (Matrix.kronecker ρ1 ρ2) := by
  have hS : vnEntropy (cpApply (cpTensor V W) (Matrix.kronecker ρ1 ρ2)) =
      vnEntropy (cpApply V ρ1) + vnEntropy (cpApply W ρ2) := by
    rw [cpApply_cpTensor_kronecker]
    exact vnEntropy_kronecker (cpApply_isDensityMatrix hV hρ1) (cpApply_isDensityMatrix hW hρ2)
  have hρ12 : IsDensityMatrix (Matrix.kronecker ρ1 ρ2) :=
    ⟨kronecker_posSemidef hρ1.1 hρ2.1, by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.kronecker, Matrix.kroneckerMap_apply,
        Fintype.sum_prod_type]
      have h1 : ∑ a : Fin dA, ∑ a' : Fin dA', ρ1 a a * ρ2 a' a' = ρ1.trace * ρ2.trace := by
        rw [Matrix.trace, Matrix.trace, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
      rw [h1, hρ1.2, hρ2.2, mul_one]⟩
  have hroof : outputEntropyRoof (cpTensor V W) (Matrix.kronecker ρ1 ρ2) ≤
      outputEntropyRoof V ρ1 + outputEntropyRoof W ρ2 := by
    have hsub := entanglementOfFormation_subadd
      (ρ := V * ρ1 * Vᴴ) (σ := W * ρ2 * Wᴴ)
      ⟨posSemidef_conj_matrix hρ1.1 V, by rw [Matrix.trace_mul_cycle, hV, Matrix.one_mul, hρ1.2]⟩
      ⟨posSemidef_conj_matrix hρ2.1 W, by rw [Matrix.trace_mul_cycle, hW, Matrix.one_mul, hρ2.2]⟩
    rw [← stinespring_cpTensor_kronecker,
        ← outputEntropyRoof_eq_eof_stinespring V _ hV hρ1,
        ← outputEntropyRoof_eq_eof_stinespring W _ hW hρ2,
        ← outputEntropyRoof_cpTensor_eq_eof hV hW _ hρ12] at hsub
    exact hsub
  unfold holevoAt
  linarith

private lemma holevoAt_reindex {α β γ α' β' γ' : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype α'] [Fintype β'] [Fintype γ']
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    [DecidableEq α'] [DecidableEq β'] [DecidableEq γ']
    (eIn : α ≃ α') (eOut : β ≃ β') (eEnv : γ ≃ γ')
    (V : Matrix (β × γ) α ℂ) (ρ : Matrix α α ℂ) (hρ : ρ.PosSemidef) :
    holevoAt (Matrix.reindex (eOut.prodCongr eEnv) eIn V) (Matrix.reindex eIn eIn ρ) =
      holevoAt V ρ := by
  let V' := Matrix.reindex (eOut.prodCongr eEnv) eIn V
  have hcp_eq : ∀ X : Matrix α α ℂ,
      cpApply V' (Matrix.reindex eIn eIn X) = Matrix.reindex eOut eOut (cpApply V X) := by
    intro X
    ext b1' b2'
    simp only [cpApply, ptraceR, V', Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
      Prod.map_apply]
    have hinner : ∀ (e' : γ') (a2' : α'),
        ∑ a1' : α', V (eOut.symm b1', eEnv.symm e') (eIn.symm a1') * X (eIn.symm a1') (eIn.symm a2') =
        ∑ a1 : α, V (eOut.symm b1', eEnv.symm e') a1 * X a1 (eIn.symm a2') :=
      fun e' a2' => eIn.symm.sum_comp fun a1 => V (eOut.symm b1', eEnv.symm e') a1 * X a1 (eIn.symm a2')
    simp_rw [hinner]
    have hmid : ∀ e' : γ',
        ∑ a2' : α', (∑ a1 : α, V (eOut.symm b1', eEnv.symm e') a1 * X a1 (eIn.symm a2')) *
          star (V (eOut.symm b2', eEnv.symm e') (eIn.symm a2')) =
        ∑ a2 : α, (∑ a1 : α, V (eOut.symm b1', eEnv.symm e') a1 * X a1 a2) *
          star (V (eOut.symm b2', eEnv.symm e') a2) :=
      fun e' => eIn.symm.sum_comp fun a2 =>
        (∑ a1 : α, V (eOut.symm b1', eEnv.symm e') a1 * X a1 a2) *
          star (V (eOut.symm b2', eEnv.symm e') a2)
    simp_rw [hmid]
    exact eEnv.symm.sum_comp fun e =>
      ∑ a2 : α, (∑ a1 : α, V (eOut.symm b1', e) a1 * X a1 a2) * star (V (eOut.symm b2', e) a2)
  have hvn : vnEntropy (cpApply V' (Matrix.reindex eIn eIn ρ)) = vnEntropy (cpApply V ρ) := by
    rw [hcp_eq ρ]
    exact vnEntropy_reindex eOut (cpApply_posSemidef V hρ).isHermitian
  have hroof : outputEntropyRoof V' (Matrix.reindex eIn eIn ρ) = outputEntropyRoof V ρ := by
    unfold outputEntropyRoof; congr 1; ext v
    constructor
    · rintro ⟨k, t, ψ, ⟨ht_nn, ht_sum, hψ_unit, hsum⟩, rfl⟩
      let φ : Fin k → α → ℂ := fun j a => ψ j (eIn a)
      refine ⟨k, t, φ, ⟨ht_nn, ht_sum,
        fun j => (eIn.sum_comp (fun x => ‖ψ j x‖ ^ 2)).trans (hψ_unit j), ?_⟩, ?_⟩
      · ext a1 a2
        have h := congrFun (congrFun hsum (eIn a1)) (eIn a2)
        simpa [φ, Matrix.sum_apply, Matrix.smul_apply, pureProj, Matrix.reindex_apply,
          Matrix.submatrix_apply] using h
      · refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        have hp : pureProj (ψ j) = Matrix.reindex eIn eIn (pureProj (φ j)) := by
          ext x y; simp [pureProj, φ, Matrix.reindex_apply, Matrix.submatrix_apply]
        rw [hp, hcp_eq, vnEntropy_reindex eOut
          (cpApply_posSemidef V (pureProj_posSemidef (φ j))).isHermitian]
    · rintro ⟨k, t, φ, ⟨ht_nn, ht_sum, hφ_unit, hsum⟩, rfl⟩
      let ψ : Fin k → α' → ℂ := fun j a' => φ j (eIn.symm a')
      refine ⟨k, t, ψ, ⟨ht_nn, ht_sum,
        fun j => (eIn.symm.sum_comp (fun x => ‖φ j x‖ ^ 2)).trans (hφ_unit j), ?_⟩, ?_⟩
      · ext a1' a2'
        have h := congrFun (congrFun hsum (eIn.symm a1')) (eIn.symm a2')
        simpa [ψ, Matrix.sum_apply, Matrix.smul_apply, pureProj, Matrix.reindex_apply,
          Matrix.submatrix_apply] using h
      · refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        have hp : pureProj (ψ j) = Matrix.reindex eIn eIn (pureProj (φ j)) := by
          ext x y; simp [pureProj, ψ, Matrix.reindex_apply, Matrix.submatrix_apply]
        rw [hp, hcp_eq, vnEntropy_reindex eOut
          (cpApply_posSemidef V (pureProj_posSemidef (φ j))).isHermitian]
  unfold holevoAt
  rw [hvn, hroof]

private lemma holevoCap_reindex {α β γ α' β' γ' : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype α'] [Fintype β'] [Fintype γ']
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    [DecidableEq α'] [DecidableEq β'] [DecidableEq γ']
    (eIn : α ≃ α') (eOut : β ≃ β') (eEnv : γ ≃ γ')
    (V : Matrix (β × γ) α ℂ) :
    holevoCap (Matrix.reindex (eOut.prodCongr eEnv) eIn V) = holevoCap V := by
  unfold holevoCap; congr 1; ext u
  constructor
  · rintro ⟨ρ', hρ', rfl⟩
    let ρ := Matrix.reindex eIn.symm eIn.symm ρ'
    have hρ : IsDensityMatrix ρ := reindex_isDensityMatrix eIn.symm hρ'
    have hback : Matrix.reindex eIn eIn ρ = ρ' := by
      ext i j; simp [ρ, Matrix.reindex_apply, Matrix.submatrix_apply]
    refine ⟨ρ, hρ, ?_⟩
    rw [← hback, holevoAt_reindex eIn eOut eEnv V ρ hρ.1]
  · rintro ⟨ρ, hρ, rfl⟩
    refine ⟨Matrix.reindex eIn eIn ρ, reindex_isDensityMatrix eIn hρ, ?_⟩
    exact (holevoAt_reindex eIn eOut eEnv V ρ hρ.1).symm

private lemma holevoCap_cpTensorFin_eq {dA dB dE dA' dB' dE' : ℕ}
    (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ)
    (W : Matrix (Fin dB' × Fin dE') (Fin dA') ℂ) :
    holevoCap (cpTensorFin V W) = holevoCap (cpTensor V W) := by
  have heq : cpTensorFin V W =
      Matrix.reindex (finProdFinEquiv.prodCongr finProdFinEquiv) finProdFinEquiv (cpTensor V W) := by
    ext ⟨b, e⟩ a
    simp [cpTensorFin, cpTensor, Equiv.prodCongr_symm, Equiv.prodCongr_apply]
  rw [heq]
  exact holevoCap_reindex finProdFinEquiv finProdFinEquiv finProdFinEquiv (cpTensor V W)

private lemma exists_densityMatrix_fin {d : ℕ} (hd : 0 < d) :
    ∃ ρ : Matrix (Fin d) (Fin d) ℂ, IsDensityMatrix ρ := by
  let ψ : Fin d → ℂ := Pi.single ⟨0, hd⟩ 1
  have hψ : isUnitVec ψ := by
    unfold isUnitVec ψ
    rw [Finset.sum_eq_single ⟨0, hd⟩]
    · simp
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact ⟨pureProj ψ, pureProj_isDensityMatrix hψ⟩

private lemma holevoCap_cpTensor_eq (hVuong : VuongTwoRowCompression)
    {dA dB dE dA' dB' dE' : ℕ}
    {V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ}
    {W : Matrix (Fin dB' × Fin dE') (Fin dA') ℂ}
    (hV : IsCPTP V) (hW : IsCPTP W) (hdim : dB ≤ 2 ∨ dE ≤ 2)
    (hdA : 0 < dA) (hdA' : 0 < dA') :
    holevoCap (cpTensor V W) = holevoCap V + holevoCap W := by
  obtain ⟨ρ10, hρ10⟩ := exists_densityMatrix_fin hdA
  obtain ⟨ρ20, hρ20⟩ := exists_densityMatrix_fin hdA'
  have hneV : { u : ℝ | ∃ ρ : Matrix (Fin dA) (Fin dA) ℂ, IsDensityMatrix ρ ∧ u = holevoAt V ρ }.Nonempty :=
    ⟨_, ρ10, hρ10, rfl⟩
  have hneW : { u : ℝ | ∃ ρ : Matrix (Fin dA') (Fin dA') ℂ, IsDensityMatrix ρ ∧ u = holevoAt W ρ }.Nonempty :=
    ⟨_, ρ20, hρ20, rfl⟩
  have hneVW : { u : ℝ | ∃ ρ : Matrix (Fin dA × Fin dA') (Fin dA × Fin dA') ℂ,
      IsDensityMatrix ρ ∧ u = holevoAt (cpTensor V W) ρ }.Nonempty := by
    refine ⟨_, Matrix.kronecker ρ10 ρ20, ?_, rfl⟩
    refine ⟨kronecker_posSemidef hρ10.1 hρ20.1, ?_⟩
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.kronecker, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type]
    have h1 : ∑ a : Fin dA, ∑ a' : Fin dA', ρ10 a a * ρ20 a' a' = ρ10.trace * ρ20.trace := by
      rw [Matrix.trace, Matrix.trace, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
    rw [h1, hρ10.2, hρ20.2, mul_one]
  have hbddVW : BddAbove { u : ℝ | ∃ ρ : Matrix (Fin dA × Fin dA') (Fin dA × Fin dA') ℂ,
      IsDensityMatrix ρ ∧ u = holevoAt (cpTensor V W) ρ } := by
    refine ⟨((dB * dB' : ℕ) : ℝ) * (Real.exp 1)⁻¹, ?_⟩
    rintro u ⟨ρ, hρ, rfl⟩
    have h := holevoAt_le_bound (cpTensorFin_isCPTP hV hW)
      (reindex_isDensityMatrix finProdFinEquiv hρ)
    have heq : cpTensorFin V W =
        Matrix.reindex (finProdFinEquiv.prodCongr finProdFinEquiv) finProdFinEquiv (cpTensor V W) := by
      ext ⟨b, e⟩ a; simp [cpTensorFin, cpTensor, Equiv.prodCongr_symm, Equiv.prodCongr_apply]
    rw [heq, holevoAt_reindex finProdFinEquiv finProdFinEquiv finProdFinEquiv _ ρ hρ.1] at h
    exact h
  apply le_antisymm
  · refine csSup_le hneVW ?_
    rintro u ⟨ρ, hρ, rfl⟩
    have hsub := (holevoAt_subadd hVuong hV hW hdim ρ hρ).2
    have h1 : holevoAt V (ptraceR ρ) ≤ holevoCap V :=
      le_csSup (holevoCap_bddAbove hV) ⟨ptraceR ρ, ptraceR_isDensityMatrix hρ, rfl⟩
    have h2 : holevoAt W (ptraceL ρ) ≤ holevoCap W :=
      le_csSup (holevoCap_bddAbove hW) ⟨ptraceL ρ, ptraceL_isDensityMatrix hρ, rfl⟩
    linarith
  · by_contra hlt
    push Not at hlt
    set ε := (holevoCap V + holevoCap W - holevoCap (cpTensor V W)) / 4
    have hε : 0 < ε := by dsimp only [ε]; linarith
    obtain ⟨u1, ⟨ρ1, hρ1, rfl⟩, hu1⟩ :=
      exists_lt_of_lt_csSup hneV (sub_lt_self (holevoCap V) hε)
    obtain ⟨u2, ⟨ρ2, hρ2, rfl⟩, hu2⟩ :=
      exists_lt_of_lt_csSup hneW (sub_lt_self (holevoCap W) hε)
    have hdm : IsDensityMatrix (Matrix.kronecker ρ1 ρ2) := by
      refine ⟨kronecker_posSemidef hρ1.1 hρ2.1, ?_⟩
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.kronecker, Matrix.kroneckerMap_apply,
        Fintype.sum_prod_type]
      have h1 : ∑ a : Fin dA, ∑ a' : Fin dA', ρ1 a a * ρ2 a' a' = ρ1.trace * ρ2.trace := by
        rw [Matrix.trace, Matrix.trace, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
      rw [h1, hρ1.2, hρ2.2, mul_one]
    have hle : holevoAt (cpTensor V W) (Matrix.kronecker ρ1 ρ2) ≤ holevoCap (cpTensor V W) :=
      le_csSup hbddVW ⟨Matrix.kronecker ρ1 ρ2, hdm, rfl⟩
    have hge := holevoAt_kronecker hV hW hρ1 hρ2
    dsimp only [ε] at hu1 hu2
    linarith

private def trivialOneV : Matrix (Fin 1 × Fin 1) (Fin 1) ℂ := fun _ _ => 1

private lemma trivialOneV_isCPTP : IsCPTP trivialOneV := by
  ext i j
  rw [Matrix.mul_apply]
  simp_rw [Matrix.conjTranspose_apply, trivialOneV]
  have hij : i = j := Subsingleton.elim i j
  subst hij
  simp

private lemma holevoCap_cpTensorFin_unit_left {dA dB dE : ℕ}
    (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ) :
    holevoCap (cpTensorFin trivialOneV V) = holevoCap V := by
  rw [holevoCap_cpTensorFin_eq]
  have heq : cpTensor trivialOneV V =
      Matrix.reindex
        ((Equiv.uniqueProd (Fin dB) (Fin 1)).symm.prodCongr
          (Equiv.uniqueProd (Fin dE) (Fin 1)).symm)
        (Equiv.uniqueProd (Fin dA) (Fin 1)).symm V := by
    ext ⟨⟨b1, b2⟩, ⟨e1, e2⟩⟩ ⟨a1, a2⟩
    simp [cpTensor, trivialOneV, Equiv.prodCongr_symm, Equiv.prodCongr_apply]
  rw [heq]
  exact holevoCap_reindex _ _ _ V

private lemma holevoCap_cpTensorFin_comm {dA dB dE dA' dB' dE' : ℕ}
    (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ)
    (W : Matrix (Fin dB' × Fin dE') (Fin dA') ℂ) :
    holevoCap (cpTensorFin V W) = holevoCap (cpTensorFin W V) := by
  rw [holevoCap_cpTensorFin_eq, holevoCap_cpTensorFin_eq]
  have heq : cpTensor W V =
      Matrix.reindex ((Equiv.prodComm _ _).prodCongr (Equiv.prodComm _ _))
        (Equiv.prodComm _ _) (cpTensor V W) := by
    ext ⟨⟨b1, b2⟩, ⟨e1, e2⟩⟩ ⟨a1, a2⟩
    simp [cpTensor, mul_comm, Equiv.prodCongr_symm, Equiv.prodCongr_apply]
  rw [heq]
  exact (holevoCap_reindex _ _ _ _).symm

private lemma holevoCap_cpTensorFin_unit_right {dA dB dE : ℕ}
    (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ) :
    holevoCap (cpTensorFin V trivialOneV) = holevoCap V := by
  rw [holevoCap_cpTensorFin_comm]
  exact holevoCap_cpTensorFin_unit_left V

private lemma holevoCap_cpTensorFin_assoc {a1 a2 a3 b1 b2 b3 e1 e2 e3 : ℕ}
    (U : Matrix (Fin b1 × Fin e1) (Fin a1) ℂ)
    (V : Matrix (Fin b2 × Fin e2) (Fin a2) ℂ)
    (W : Matrix (Fin b3 × Fin e3) (Fin a3) ℂ) :
    holevoCap (cpTensorFin (cpTensorFin U V) W) =
      holevoCap (cpTensorFin U (cpTensorFin V W)) := by
  let fIn : Fin (a1 * a2 * a3) ≃ Fin (a1 * (a2 * a3)) :=
    finProdFinEquiv.symm.trans ((finProdFinEquiv.symm.prodCongr (Equiv.refl _)).trans
      ((Equiv.prodAssoc _ _ _).trans (((Equiv.refl _).prodCongr finProdFinEquiv).trans finProdFinEquiv)))
  let fOut : Fin (b1 * b2 * b3) ≃ Fin (b1 * (b2 * b3)) :=
    finProdFinEquiv.symm.trans ((finProdFinEquiv.symm.prodCongr (Equiv.refl _)).trans
      ((Equiv.prodAssoc _ _ _).trans (((Equiv.refl _).prodCongr finProdFinEquiv).trans finProdFinEquiv)))
  let fEnv : Fin (e1 * e2 * e3) ≃ Fin (e1 * (e2 * e3)) :=
    finProdFinEquiv.symm.trans ((finProdFinEquiv.symm.prodCongr (Equiv.refl _)).trans
      ((Equiv.prodAssoc _ _ _).trans (((Equiv.refl _).prodCongr finProdFinEquiv).trans finProdFinEquiv)))
  have heq : cpTensorFin U (cpTensorFin V W) =
      Matrix.reindex (fOut.prodCongr fEnv) fIn (cpTensorFin (cpTensorFin U V) W) := by
    ext ⟨b, e⟩ a
    simp [cpTensorFin, fIn, fOut, fEnv, mul_assoc]
  rw [heq]
  exact (holevoCap_reindex fIn fOut fEnv _).symm

private lemma holevoCap_cpTensorFin_assoc_right {a1 a2 a3 a4 b1 b2 b3 b4 e1 e2 e3 e4 : ℕ}
    (T : Matrix (Fin b1 × Fin e1) (Fin a1) ℂ)
    (U : Matrix (Fin b2 × Fin e2) (Fin a2) ℂ)
    (V : Matrix (Fin b3 × Fin e3) (Fin a3) ℂ)
    (W : Matrix (Fin b4 × Fin e4) (Fin a4) ℂ) :
    holevoCap (cpTensorFin T (cpTensorFin (cpTensorFin U V) W)) =
      holevoCap (cpTensorFin T (cpTensorFin U (cpTensorFin V W))) := by
  let fIn : Fin (a2 * a3 * a4) ≃ Fin (a2 * (a3 * a4)) :=
    finProdFinEquiv.symm.trans ((finProdFinEquiv.symm.prodCongr (Equiv.refl _)).trans
      ((Equiv.prodAssoc _ _ _).trans (((Equiv.refl _).prodCongr finProdFinEquiv).trans finProdFinEquiv)))
  let fOut : Fin (b2 * b3 * b4) ≃ Fin (b2 * (b3 * b4)) :=
    finProdFinEquiv.symm.trans ((finProdFinEquiv.symm.prodCongr (Equiv.refl _)).trans
      ((Equiv.prodAssoc _ _ _).trans (((Equiv.refl _).prodCongr finProdFinEquiv).trans finProdFinEquiv)))
  let fEnv : Fin (e2 * e3 * e4) ≃ Fin (e2 * (e3 * e4)) :=
    finProdFinEquiv.symm.trans ((finProdFinEquiv.symm.prodCongr (Equiv.refl _)).trans
      ((Equiv.prodAssoc _ _ _).trans (((Equiv.refl _).prodCongr finProdFinEquiv).trans finProdFinEquiv)))
  let hIn : Fin (a1 * (a2 * a3 * a4)) ≃ Fin (a1 * (a2 * (a3 * a4))) :=
    finProdFinEquiv.symm.trans (((Equiv.refl _).prodCongr fIn).trans finProdFinEquiv)
  let hOut : Fin (b1 * (b2 * b3 * b4)) ≃ Fin (b1 * (b2 * (b3 * b4))) :=
    finProdFinEquiv.symm.trans (((Equiv.refl _).prodCongr fOut).trans finProdFinEquiv)
  let hEnv : Fin (e1 * (e2 * e3 * e4)) ≃ Fin (e1 * (e2 * (e3 * e4))) :=
    finProdFinEquiv.symm.trans (((Equiv.refl _).prodCongr fEnv).trans finProdFinEquiv)
  have heq : cpTensorFin T (cpTensorFin U (cpTensorFin V W)) =
      Matrix.reindex (hOut.prodCongr hEnv) hIn (cpTensorFin T (cpTensorFin (cpTensorFin U V) W)) := by
    ext ⟨b, e⟩ a
    simp [cpTensorFin, hIn, hOut, hEnv, fIn, fOut, fEnv, mul_assoc]
  rw [heq]
  exact (holevoCap_reindex hIn hOut hEnv _).symm

private lemma holevoCap_cpTensorFin_swap12 {a1 a2 a3 b1 b2 b3 e1 e2 e3 : ℕ}
    (U : Matrix (Fin b1 × Fin e1) (Fin a1) ℂ)
    (V : Matrix (Fin b2 × Fin e2) (Fin a2) ℂ)
    (W : Matrix (Fin b3 × Fin e3) (Fin a3) ℂ) :
    holevoCap (cpTensorFin U (cpTensorFin V W)) =
      holevoCap (cpTensorFin V (cpTensorFin U W)) := by
  let gIn : Fin (a1 * (a2 * a3)) ≃ Fin (a2 * (a1 * a3)) :=
    finProdFinEquiv.symm.trans (((Equiv.refl _).prodCongr finProdFinEquiv.symm).trans
      ((Equiv.prodAssoc _ _ _).symm.trans
        (((Equiv.prodComm _ _).prodCongr (Equiv.refl _)).trans
          ((Equiv.prodAssoc _ _ _).trans
            (((Equiv.refl _).prodCongr finProdFinEquiv).trans finProdFinEquiv)))))
  let gOut : Fin (b1 * (b2 * b3)) ≃ Fin (b2 * (b1 * b3)) :=
    finProdFinEquiv.symm.trans (((Equiv.refl _).prodCongr finProdFinEquiv.symm).trans
      ((Equiv.prodAssoc _ _ _).symm.trans
        (((Equiv.prodComm _ _).prodCongr (Equiv.refl _)).trans
          ((Equiv.prodAssoc _ _ _).trans
            (((Equiv.refl _).prodCongr finProdFinEquiv).trans finProdFinEquiv)))))
  let gEnv : Fin (e1 * (e2 * e3)) ≃ Fin (e2 * (e1 * e3)) :=
    finProdFinEquiv.symm.trans (((Equiv.refl _).prodCongr finProdFinEquiv.symm).trans
      ((Equiv.prodAssoc _ _ _).symm.trans
        (((Equiv.prodComm _ _).prodCongr (Equiv.refl _)).trans
          ((Equiv.prodAssoc _ _ _).trans
            (((Equiv.refl _).prodCongr finProdFinEquiv).trans finProdFinEquiv)))))
  have heq : cpTensorFin V (cpTensorFin U W) =
      Matrix.reindex (gOut.prodCongr gEnv) gIn (cpTensorFin U (cpTensorFin V W)) := by
    ext ⟨b, e⟩ a
    simp only [cpTensorFin, Matrix.reindex_apply, Matrix.submatrix_apply, gIn, gOut, gEnv,
      Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply, Equiv.symm_trans_apply,
      Equiv.symm_symm, Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply, Equiv.prodComm_symm,
      Equiv.prodComm_apply, Equiv.refl_symm, Equiv.refl_apply, Equiv.symm_apply_apply,
      Prod.fst_swap, Prod.snd_swap, Prod.map_fst, Prod.map_snd]
    ring
  rw [heq]
  exact (holevoCap_reindex gIn gOut gEnv _).symm

private lemma holevoCap_pow_peel (hVuong : VuongTwoRowCompression)
    {dA dB dE dA' dB' dE' : ℕ}
    {V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ}
    {W : Matrix (Fin dB' × Fin dE') (Fin dA') ℂ}
    (hV : IsCPTP V) (hW : IsCPTP W) (hdim : dB ≤ 2 ∨ dE ≤ 2)
    (hdA : 0 < dA) (hdA' : 0 < dA') :
    ∀ (n : ℕ) {dA'' dB'' dE'' : ℕ}
      (U : Matrix (Fin dB'' × Fin dE'') (Fin dA'') ℂ),
      IsCPTP U → 0 < dA'' →
      holevoCap (cpTensorFin (cpTensorPow (cpTensorFin V W) n) U) =
        (n : ℝ) * holevoCap V + holevoCap (cpTensorFin (cpTensorPow W n) U)
  | 0, _, _, _, U, _, _ => by
    have hL : holevoCap (cpTensorFin (cpTensorPow (cpTensorFin V W) 0) U) = holevoCap U :=
      holevoCap_cpTensorFin_unit_left U
    have hR : holevoCap (cpTensorFin (cpTensorPow W 0) U) = holevoCap U :=
      holevoCap_cpTensorFin_unit_left U
    rw [hL, hR]; simp
  | n + 1, _, _, _, U, hU, hdA'' => by
    have hVWU := cpTensorFin_isCPTP hV (cpTensorFin_isCPTP hW hU)
    have hstep1 : holevoCap (cpTensorFin (cpTensorPow (cpTensorFin V W) (n + 1)) U) =
        holevoCap (cpTensorFin (cpTensorPow (cpTensorFin V W) n)
          (cpTensorFin V (cpTensorFin W U))) := by
      change holevoCap (cpTensorFin
        (cpTensorFin (cpTensorPow (cpTensorFin V W) n) (cpTensorFin V W)) U) = _
      rw [holevoCap_cpTensorFin_assoc, holevoCap_cpTensorFin_assoc_right]
    rw [hstep1, holevoCap_pow_peel hVuong hV hW hdim hdA hdA' n _ hVWU
      (Nat.mul_pos hdA (Nat.mul_pos hdA' hdA''))]
    have hstep2 : holevoCap (cpTensorFin (cpTensorPow W n) (cpTensorFin V (cpTensorFin W U))) =
        holevoCap V + holevoCap (cpTensorFin (cpTensorPow W (n + 1)) U) := by
      rw [holevoCap_cpTensorFin_swap12, holevoCap_cpTensorFin_eq,
          holevoCap_cpTensor_eq hVuong hV
            (cpTensorFin_isCPTP (cpTensorPow_isCPTP hW n) (cpTensorFin_isCPTP hW hU))
            hdim hdA (Nat.mul_pos (pow_pos hdA' n) (Nat.mul_pos hdA' hdA''))]
      congr 1
      exact (holevoCap_cpTensorFin_assoc (cpTensorPow W n) W U).symm
    rw [hstep2]
    push_cast
    ring

private lemma minEig_attained {dA : ℕ} {H : Matrix (Fin dA) (Fin dA) ℂ}
    (hH : H.IsHermitian) (hdA : 0 < dA) :
    ∃ ρ0 : Matrix (Fin dA) (Fin dA) ℂ, IsDensityMatrix ρ0 ∧ (H * ρ0).trace.re = minEig H := by
  have hne : (Set.range (hermEigenvalues H)).Nonempty :=
    ⟨hermEigenvalues H ⟨0, hdA⟩, ⟨0, hdA⟩, rfl⟩
  have hfin : (Set.range (hermEigenvalues H)).Finite := Set.finite_range _
  have hmem : sInf (Set.range (hermEigenvalues H)) ∈ Set.range (hermEigenvalues H) :=
    hfin.isClosed.csInf_mem hne (hfin.bddBelow)
  obtain ⟨i0, hi0⟩ := hmem
  let U : Matrix (Fin dA) (Fin dA) ℂ := (hH.eigenvectorUnitary : Matrix (Fin dA) (Fin dA) ℂ)
  have hU : Uᴴ * U = 1 := eigUnitary_star_mul_self hH
  let v0 : Fin dA → ℂ := fun m => U m i0
  have hv0_unit : isUnitVec v0 := by
    unfold isUnitVec v0
    have hdiag : (Uᴴ * U) i0 i0 = 1 := by rw [hU]; simp
    rw [Matrix.mul_apply] at hdiag
    have hre := congrArg Complex.re hdiag
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.re_sum, Complex.ofReal_re, Complex.one_re] at hre
    exact hre
  refine ⟨pureProj v0, pureProj_isDensityMatrix hv0_unit, ?_⟩
  have htr : (H * pureProj v0).trace = star v0 ⬝ᵥ (H *ᵥ v0) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureProj, dotProduct,
      Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  rw [htr, herm_quadForm_eigenvector hH i0, hi0]
  rfl

private lemma minEig_le_trace_re {dA : ℕ} {H : Matrix (Fin dA) (Fin dA) ℂ}
    (hH : H.IsHermitian) {ρ : Matrix (Fin dA) (Fin dA) ℂ} (hρ : IsDensityMatrix ρ) :
    minEig H ≤ (H * ρ).trace.re := by
  let U : Matrix (Fin dA) (Fin dA) ℂ := (hH.eigenvectorUnitary : Matrix (Fin dA) (Fin dA) ℂ)
  have hU : Uᴴ * U = 1 := eigUnitary_star_mul_self hH
  have hspec := spectral_eq hH
  have htr : (H * ρ).trace.re =
      ∑ i : Fin dA, hermEigenvalues H i *
        (star (fun m => U m i) ⬝ᵥ (ρ *ᵥ fun m => U m i)).re := by
    have hC : (H * ρ).trace =
        ∑ i : Fin dA, (hermEigenvalues H i : ℂ) *
          (star (fun m => U m i) ⬝ᵥ (ρ *ᵥ fun m => U m i)) := by
      conv_lhs => rw [hspec]
      have hcyc : (U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ * ρ).trace =
          (Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * (Uᴴ * ρ * U)).trace := by
        calc (U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ * ρ).trace
            = (U * (Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * (Uᴴ * ρ))).trace := by
              simp only [Matrix.mul_assoc]
          _ = ((Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * (Uᴴ * ρ)) * U).trace :=
              Matrix.trace_mul_comm _ _
          _ = (Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * (Uᴴ * ρ * U)).trace := by
              simp only [Matrix.mul_assoc]
      rw [hcyc]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, hermEigenvalues_eq_eigenvalues hH]
        congr 1
        simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply,
          Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      · intro j _ hji; simp [Ne.symm hji]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hC, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => by
      simp [Complex.mul_re]
  have hsum_q : ∑ i : Fin dA, (star (fun m => U m i) ⬝ᵥ (ρ *ᵥ fun m => U m i)).re = 1 := by
    have h1 := sum_quadForm_unitary_eq_trace hU ρ
    have hre := congrArg Complex.re h1
    rw [Complex.re_sum, hρ.2] at hre
    simpa using hre
  have hbdd : BddBelow (Set.range (hermEigenvalues H)) := (Set.finite_range _).bddBelow
  rw [htr]
  calc minEig H = minEig H * ∑ i : Fin dA, (star (fun m => U m i) ⬝ᵥ (ρ *ᵥ fun m => U m i)).re := by
        rw [hsum_q, mul_one]
    _ = ∑ i : Fin dA, minEig H * (star (fun m => U m i) ⬝ᵥ (ρ *ᵥ fun m => U m i)).re :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ i : Fin dA, hermEigenvalues H i *
          (star (fun m => U m i) ⬝ᵥ (ρ *ᵥ fun m => U m i)).re := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hqnn : 0 ≤ (star (fun m => U m i) ⬝ᵥ (ρ *ᵥ fun m => U m i)).re := by
          simpa [RCLike.re_to_complex] using hρ.1.re_dotProduct_nonneg _
        exact mul_le_mul_of_nonneg_right (csInf_le hbdd ⟨i, rfl⟩) hqnn

private lemma trace_re_additiveHam {dA dA' : ℕ}
    (H : Matrix (Fin dA) (Fin dA) ℂ) (H' : Matrix (Fin dA') (Fin dA') ℂ)
    (ρ : Matrix (Fin dA × Fin dA') (Fin dA × Fin dA') ℂ) :
    (additiveHam H H' * ρ).trace.re = (H * ptraceR ρ).trace.re + (H' * ptraceL ρ).trace.re := by
  have hC : (additiveHam H H' * ρ).trace = (H * ptraceR ρ).trace + (H' * ptraceL ρ).trace := by
    unfold additiveHam
    rw [Matrix.add_mul, Matrix.trace_add]
    congr 1
    · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kronecker,
        Matrix.kroneckerMap_apply, Matrix.one_apply, ptraceR, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a1 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a2 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a1' _ => ?_
      rw [Finset.sum_eq_single a1']
      · simp
      · intro a2' _ ha2'; simp [Ne.symm ha2']
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kronecker,
        Matrix.kroneckerMap_apply, Matrix.one_apply, ptraceL, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a1' _ => ?_
      conv_lhs => arg 2; ext a1; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a2' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a1 _ => ?_
      rw [Finset.sum_eq_single a1]
      · simp
      · intro a2 _ ha2; simp [Ne.symm ha2]
      · intro h; exact absurd (Finset.mem_univ _) h
  rw [hC, Complex.add_re]

private lemma trace_re_additiveHam_kronecker {dA dA' : ℕ}
    (H : Matrix (Fin dA) (Fin dA) ℂ) (H' : Matrix (Fin dA') (Fin dA') ℂ)
    {ρ1 : Matrix (Fin dA) (Fin dA) ℂ} {ρ2 : Matrix (Fin dA') (Fin dA') ℂ}
    (hρ1tr : ρ1.trace = 1) (hρ2tr : ρ2.trace = 1) :
    (additiveHam H H' * Matrix.kronecker ρ1 ρ2).trace.re =
      (H * ρ1).trace.re + (H' * ρ2).trace.re := by
  rw [trace_re_additiveHam]
  have hpR : ptraceR (Matrix.kronecker ρ1 ρ2) = ρ1 := by
    ext a1 a2
    simp only [ptraceR, Matrix.kronecker, Matrix.kroneckerMap_apply, ← Finset.mul_sum]
    change ρ1 a1 a2 * ρ2.trace = ρ1 a1 a2
    rw [hρ2tr, mul_one]
  have hpL : ptraceL (Matrix.kronecker ρ1 ρ2) = ρ2 := by
    ext a1' a2'
    simp only [ptraceL, Matrix.kronecker, Matrix.kroneckerMap_apply, ← Finset.sum_mul]
    change ρ1.trace * ρ2 a1' a2' = ρ2 a1' a2'
    rw [hρ1tr, one_mul]
  rw [hpR, hpL]

private lemma holevoAt_pow_avg_exists (hVuong : VuongTwoRowCompression)
    {dA dB dE : ℕ} {V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ}
    (hV : IsCPTP V) (hdim : dB ≤ 2 ∨ dE ≤ 2)
    (H : Matrix (Fin dA) (Fin dA) ℂ) :
    ∀ (n : ℕ) (ρ : Matrix (Fin (dA ^ (n + 1))) (Fin (dA ^ (n + 1))) ℂ),
      IsDensityMatrix ρ →
      ∃ ρbar : Matrix (Fin dA) (Fin dA) ℂ,
        IsDensityMatrix ρbar ∧
        (H * ρbar).trace.re = ((n + 1 : ℝ)⁻¹) * (additiveHamPow H (n + 1) * ρ).trace.re ∧
        holevoAt (cpTensorPow V (n + 1)) ρ ≤ (n + 1 : ℝ) * holevoAt V ρbar
  | 0, ρ, hρ => by
    let eA : Fin (dA ^ 1) ≃ Fin dA := finProdFinEquiv.symm.trans (Equiv.uniqueProd (Fin dA) (Fin 1))
    let eB : Fin (dB ^ 1) ≃ Fin dB := finProdFinEquiv.symm.trans (Equiv.uniqueProd (Fin dB) (Fin 1))
    let eE : Fin (dE ^ 1) ≃ Fin dE := finProdFinEquiv.symm.trans (Equiv.uniqueProd (Fin dE) (Fin 1))
    let ρbar := Matrix.reindex eA eA ρ
    refine ⟨ρbar, reindex_isDensityMatrix eA hρ, ?_, ?_⟩
    · have hH1 : additiveHamPow H 1 = Matrix.reindex eA.symm eA.symm H := by
        ext p q
        change additiveHamFin (0 : Matrix (Fin 1) (Fin 1) ℂ) H p q = H (eA p) (eA q)
        simp only [additiveHamFin, additiveHam, Matrix.add_apply, Matrix.kronecker,
          Matrix.kroneckerMap_apply, Matrix.zero_apply, zero_mul, zero_add, Matrix.one_apply]
        have hsub : (finProdFinEquiv.symm p : Fin 1 × Fin dA).1 =
            (finProdFinEquiv.symm q : Fin 1 × Fin dA).1 := Subsingleton.elim _ _
        simp only [hsub, ↓reduceIte, one_mul]
        rfl
      have htr : (H * ρbar).trace = (additiveHamPow H 1 * ρ).trace := by
        rw [hH1]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, ρbar,
          Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
        rw [← eA.sum_comp]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← eA.sum_comp]
        refine Finset.sum_congr rfl fun j _ => by simp
      rw [htr]; norm_num
    · have hV1 : V = Matrix.reindex (eB.prodCongr eE) eA (cpTensorPow V 1) := by
        ext ⟨b, e⟩ a
        change V (b, e) a = cpTensorFin (cpTensorPow V 0) V (eB.symm b, eE.symm e) (eA.symm a)
        simp only [cpTensorFin, cpTensorPow, one_mul]
        change V (b, e) a = V (eB (eB.symm b), eE (eE.symm e)) (eA (eA.symm a))
        simp
      have hH_eq : holevoAt V ρbar = holevoAt (cpTensorPow V 1) ρ := by
        conv_lhs => rw [hV1]
        exact holevoAt_reindex eA eB eE (cpTensorPow V 1) ρ hρ.1
      rw [hH_eq]; norm_num
  | n + 1, ρ, hρ => by
    let eIn : Fin (dA ^ (n + 1)) × Fin dA ≃ Fin (dA ^ (n + 2)) := finProdFinEquiv
    let eOut : Fin (dB ^ (n + 1)) × Fin dB ≃ Fin (dB ^ (n + 2)) := finProdFinEquiv
    let eEnv : Fin (dE ^ (n + 1)) × Fin dE ≃ Fin (dE ^ (n + 2)) := finProdFinEquiv
    let ρ' : Matrix (Fin (dA ^ (n + 1)) × Fin dA) (Fin (dA ^ (n + 1)) × Fin dA) ℂ :=
      Matrix.reindex eIn.symm eIn.symm ρ
    have hρ' : IsDensityMatrix ρ' := reindex_isDensityMatrix eIn.symm hρ
    let ρ1 := ptraceR ρ'
    let ρ2 := ptraceL ρ'
    have hρ1 : IsDensityMatrix ρ1 := ptraceR_isDensityMatrix hρ'
    have hρ2 : IsDensityMatrix ρ2 := ptraceL_isDensityMatrix hρ'
    have hVstep : cpTensorPow V (n + 2) =
        Matrix.reindex (eOut.prodCongr eEnv) eIn (cpTensor (cpTensorPow V (n + 1)) V) := by
      ext ⟨b, e⟩ a
      change cpTensorFin (cpTensorPow V (n + 1)) V (b, e) a =
        cpTensor (cpTensorPow V (n + 1)) V (eOut.symm b, eEnv.symm e) (eIn.symm a)
      rfl
    have hρ_back : ρ = Matrix.reindex eIn eIn ρ' := by
      ext i j; simp [ρ', Matrix.reindex_apply, Matrix.submatrix_apply]
    have hH_eq : holevoAt (cpTensorPow V (n + 2)) ρ =
        holevoAt (cpTensor (cpTensorPow V (n + 1)) V) ρ' := by
      conv_lhs => rw [hVstep, hρ_back]
      exact holevoAt_reindex eIn eOut eEnv _ ρ' hρ'.1
    -- Swap V to left to apply holevoAt_subadd
    have hcomm_sub : holevoAt (cpTensor (cpTensorPow V (n + 1)) V) ρ' ≤
        holevoAt (cpTensorPow V (n + 1)) ρ1 + holevoAt V ρ2 := by
      let ρ's := Matrix.reindex (Equiv.prodComm _ _) (Equiv.prodComm _ _) ρ'
      have hρ's : IsDensityMatrix ρ's := reindex_isDensityMatrix _ hρ'
      have hswapV : cpTensor V (cpTensorPow V (n + 1)) =
          Matrix.reindex ((Equiv.prodComm _ _).prodCongr (Equiv.prodComm _ _))
            (Equiv.prodComm _ _) (cpTensor (cpTensorPow V (n + 1)) V) := by
        ext ⟨⟨b1, b2⟩, ⟨e1, e2⟩⟩ ⟨a1, a2⟩
        simp [cpTensor, mul_comm, Equiv.prodCongr_symm, Equiv.prodCongr_apply]
      have hEq : holevoAt (cpTensor V (cpTensorPow V (n + 1))) ρ's =
          holevoAt (cpTensor (cpTensorPow V (n + 1)) V) ρ' := by
        conv_lhs => rw [hswapV]
        exact holevoAt_reindex _ _ _ _ ρ' hρ'.1
      have hsub := (holevoAt_subadd hVuong hV (cpTensorPow_isCPTP hV (n + 1)) hdim ρ's hρ's).2
      have hp1 : ptraceR ρ's = ρ2 := by ext i j; simp [ρ's, ρ2, ptraceR, ptraceL]
      have hp2 : ptraceL ρ's = ρ1 := by ext i j; simp [ρ's, ρ1, ptraceR, ptraceL]
      rw [hEq, hp1, hp2] at hsub
      linarith
    obtain ⟨ρbar1, hρbar1_dm, hE1, hH1⟩ := holevoAt_pow_avg_exists hVuong hV hdim H n ρ1 hρ1
    set w : ℝ := ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)
    have hw0 : 0 ≤ w := by dsimp only [w]; positivity
    have hw1 : w ≤ 1 := by
      dsimp only [w]; rw [div_le_one (by positivity)]; push_cast; linarith
    let ρbar : Matrix (Fin dA) (Fin dA) ℂ := (w : ℂ) • ρbar1 + ((1 - w : ℝ) : ℂ) • ρ2
    have hρbar_dm : IsDensityMatrix ρbar := by
      refine ⟨(hρbar1_dm.1.smul (Complex.le_def.mpr ⟨by simpa using hw0, by simp⟩)).add
          (hρ2.1.smul (Complex.le_def.mpr ⟨by simpa using sub_nonneg.mpr hw1, by simp⟩)), ?_⟩
      rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hρbar1_dm.2, hρ2.2]
      simp only [smul_eq_mul, mul_one, ← Complex.ofReal_add]
      norm_num
    refine ⟨ρbar, hρbar_dm, ?_, ?_⟩
    · have hH_tr : (additiveHamPow H (n + 2) * ρ).trace.re =
          (additiveHamPow H (n + 1) * ρ1).trace.re + (H * ρ2).trace.re := by
        have hre : (additiveHamPow H (n + 2) * ρ).trace =
            (additiveHam (additiveHamPow H (n + 1)) H * ρ').trace := by
          change ∑ x : Fin (dA ^ (n + 1) * dA), ∑ y : Fin (dA ^ (n + 1) * dA),
              additiveHam (additiveHamPow H (n + 1)) H (finProdFinEquiv.symm x) (finProdFinEquiv.symm y) *
                ρ y x =
            ∑ p : Fin (dA ^ (n + 1)) × Fin dA, ∑ q : Fin (dA ^ (n + 1)) × Fin dA,
              additiveHam (additiveHamPow H (n + 1)) H p q *
                ρ (finProdFinEquiv q) (finProdFinEquiv p)
          have hinner : ∀ x : Fin (dA ^ (n + 1) * dA),
              ∑ y : Fin (dA ^ (n + 1) * dA),
                additiveHam (additiveHamPow H (n + 1)) H (finProdFinEquiv.symm x) (finProdFinEquiv.symm y) *
                  ρ y x =
              ∑ q : Fin (dA ^ (n + 1)) × Fin dA,
                additiveHam (additiveHamPow H (n + 1)) H (finProdFinEquiv.symm x) q *
                  ρ (finProdFinEquiv q) x :=
            fun x => by
              simpa only [Equiv.apply_symm_apply] using
                finProdFinEquiv.symm.sum_comp fun q =>
                  additiveHam (additiveHamPow H (n + 1)) H (finProdFinEquiv.symm x) q *
                    ρ (finProdFinEquiv q) x
          simp_rw [hinner]
          simpa only [Equiv.apply_symm_apply] using
            finProdFinEquiv.symm.sum_comp fun p =>
              ∑ q : Fin (dA ^ (n + 1)) × Fin dA,
                additiveHam (additiveHamPow H (n + 1)) H p q *
                  ρ (finProdFinEquiv q) (finProdFinEquiv p)
        rw [hre]
        exact trace_re_additiveHam (additiveHamPow H (n + 1)) H ρ'
      have hcomb_tr : (H * ρbar).trace.re = w * (H * ρbar1).trace.re + (1 - w) * (H * ρ2).trace.re := by
        simp only [ρbar, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
          smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
      rw [hcomb_tr, hE1, hH_tr]
      dsimp only [w]
      have hne1 : (n + 1 : ℝ) ≠ 0 := by positivity
      have hne2 : (n + 2 : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp [hne1, hne2]
      ring
    · have hconc := holevoAt_concave_two hV hρbar1_dm hρ2 hw0 hw1
      have hpos2 : (0 : ℝ) < (n + 2 : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hconc (le_of_lt hpos2)
      have hLHS_eq : (n + 2 : ℝ) * (w * holevoAt V ρbar1 + (1 - w) * holevoAt V ρ2) =
          (n + 1 : ℝ) * holevoAt V ρbar1 + holevoAt V ρ2 := by
        dsimp only [w]
        have hne2 : (n + 2 : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp [hne2]
        ring
      rw [hLHS_eq] at hmul
      have hgoal_cast : ((n + 1 : ℕ) + 1 : ℝ) = (n : ℝ) + 2 := by push_cast; ring
      rw [hgoal_cast]
      linarith [hH_eq, hcomm_sub, hH1, hmul]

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
  intro hVuong
  refine ⟨fun _ _ _ V ρ hV hρ => outputEntropyRoof_eq_eof_stinespring V ρ hV hρ, ?_⟩
  intro dA dB dE dA' dB' dE' V W hV hW hdim hdA hdA'
  have hcap_eq := holevoCap_cpTensor_eq hVuong hV hW hdim hdA hdA'
  refine ⟨fun ρ hρ => holevoAt_subadd hVuong hV hW hdim ρ hρ,
          hcap_eq, by rw [holevoCap_cpTensorFin_eq, hcap_eq], ?_, ?_⟩
  · -- Eq. (1.8): Energy-constrained Holevo budget splitting
    intro H H' E E' hH hH' hE hE'
    obtain ⟨ρ0, hρ0_dm, hρ0_E⟩ := minEig_attained hH hdA
    obtain ⟨σ0, hσ0_dm, hσ0_E⟩ := minEig_attained hH' hdA'
    have hprod_dm : ∀ {ρ1 : Matrix (Fin dA) (Fin dA) ℂ} {ρ2 : Matrix (Fin dA') (Fin dA') ℂ},
        IsDensityMatrix ρ1 → IsDensityMatrix ρ2 → IsDensityMatrix (Matrix.kronecker ρ1 ρ2) := by
      intro ρ1 ρ2 h1 h2
      refine ⟨kronecker_posSemidef h1.1 h2.1, ?_⟩
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.kronecker, Matrix.kroneckerMap_apply,
        Fintype.sum_prod_type]
      have hm : ∑ a : Fin dA, ∑ a' : Fin dA', ρ1 a a * ρ2 a' a' = ρ1.trace * ρ2.trace := by
        rw [Matrix.trace, Matrix.trace, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
      rw [hm, h1.2, h2.2, mul_one]
    have hneL : { u : ℝ | ∃ ρ : Matrix (Fin dA × Fin dA') (Fin dA × Fin dA') ℂ,
        IsDensityMatrix ρ ∧ (additiveHam H H' * ρ).trace.re ≤ E + E' ∧
        u = holevoAt (cpTensor V W) ρ }.Nonempty := by
      refine ⟨_, Matrix.kronecker ρ0 σ0, hprod_dm hρ0_dm hσ0_dm, ?_, rfl⟩
      rw [trace_re_additiveHam_kronecker H H' hρ0_dm.2 hσ0_dm.2, hρ0_E, hσ0_E]
      linarith
    have hneR : { u : ℝ | ∃ E1 E2 : ℝ, minEig H ≤ E1 ∧ minEig H' ≤ E2 ∧ E1 + E2 ≤ E + E' ∧
        u = holevoCapConstrained V H E1 + holevoCapConstrained W H' E2 }.Nonempty :=
      ⟨_, E, E', hE, hE', le_rfl, rfl⟩
    have hbddL : BddAbove { u : ℝ | ∃ ρ : Matrix (Fin dA × Fin dA') (Fin dA × Fin dA') ℂ,
        IsDensityMatrix ρ ∧ (additiveHam H H' * ρ).trace.re ≤ E + E' ∧
        u = holevoAt (cpTensor V W) ρ } := by
      refine ⟨((dB * dB' : ℕ) : ℝ) * (Real.exp 1)⁻¹, ?_⟩
      rintro u ⟨ρ, hρ, _, rfl⟩
      have h := holevoAt_le_bound (cpTensorFin_isCPTP hV hW)
        (reindex_isDensityMatrix finProdFinEquiv hρ)
      have heq : cpTensorFin V W =
          Matrix.reindex (finProdFinEquiv.prodCongr finProdFinEquiv) finProdFinEquiv (cpTensor V W) := by
        ext ⟨b, e⟩ a; simp [cpTensorFin, cpTensor, Equiv.prodCongr_symm, Equiv.prodCongr_apply]
      rw [heq, holevoAt_reindex finProdFinEquiv finProdFinEquiv finProdFinEquiv _ ρ hρ.1] at h
      exact h
    have hbddR : BddAbove { u : ℝ | ∃ E1 E2 : ℝ, minEig H ≤ E1 ∧ minEig H' ≤ E2 ∧
        E1 + E2 ≤ E + E' ∧ u = holevoCapConstrained V H E1 + holevoCapConstrained W H' E2 } := by
      refine ⟨(dB : ℝ) * (Real.exp 1)⁻¹ + (dB' : ℝ) * (Real.exp 1)⁻¹, ?_⟩
      rintro u ⟨E1, E2, hE1, hE2, _, rfl⟩
      have hne1 : { v : ℝ | ∃ ρ : Matrix (Fin dA) (Fin dA) ℂ,
          IsDensityMatrix ρ ∧ (H * ρ).trace.re ≤ E1 ∧ v = holevoAt V ρ }.Nonempty :=
        ⟨_, ρ0, hρ0_dm, by linarith, rfl⟩
      have hne2 : { v : ℝ | ∃ ρ : Matrix (Fin dA') (Fin dA') ℂ,
          IsDensityMatrix ρ ∧ (H' * ρ).trace.re ≤ E2 ∧ v = holevoAt W ρ }.Nonempty :=
        ⟨_, σ0, hσ0_dm, by linarith, rfl⟩
      exact add_le_add
        (csSup_le hne1 (by rintro v ⟨ρ, hρ, _, rfl⟩; exact holevoAt_le_bound hV hρ))
        (csSup_le hne2 (by rintro v ⟨ρ, hρ, _, rfl⟩; exact holevoAt_le_bound hW hρ))
    apply le_antisymm
    · refine csSup_le hneL ?_
      rintro u ⟨ρ, hρ, hEρ, rfl⟩
      set E1 := (H * ptraceR ρ).trace.re
      set E2 := (H' * ptraceL ρ).trace.re
      have hE1 : minEig H ≤ E1 := minEig_le_trace_re hH (ptraceR_isDensityMatrix hρ)
      have hE2 : minEig H' ≤ E2 := minEig_le_trace_re hH' (ptraceL_isDensityMatrix hρ)
      have hsumE : E1 + E2 ≤ E + E' := by
        rw [← trace_re_additiveHam H H' ρ]; exact hEρ
      have hsub := (holevoAt_subadd hVuong hV hW hdim ρ hρ).2
      have h1 : holevoAt V (ptraceR ρ) ≤ holevoCapConstrained V H E1 :=
        le_csSup (holevoCapConstrained_bddAbove hV H E1) ⟨ptraceR ρ, ptraceR_isDensityMatrix hρ, le_rfl, rfl⟩
      have h2 : holevoAt W (ptraceL ρ) ≤ holevoCapConstrained W H' E2 :=
        le_csSup (holevoCapConstrained_bddAbove hW H' E2) ⟨ptraceL ρ, ptraceL_isDensityMatrix hρ, le_rfl, rfl⟩
      have h3 : holevoCapConstrained V H E1 + holevoCapConstrained W H' E2 ≤
          sSup { u : ℝ | ∃ E1 E2 : ℝ, minEig H ≤ E1 ∧ minEig H' ≤ E2 ∧ E1 + E2 ≤ E + E' ∧
            u = holevoCapConstrained V H E1 + holevoCapConstrained W H' E2 } :=
        le_csSup hbddR ⟨E1, E2, hE1, hE2, hsumE, rfl⟩
      linarith
    · refine csSup_le hneR ?_
      rintro u ⟨E1, E2, hE1, hE2, hsumE, rfl⟩
      have hne1 : { v : ℝ | ∃ ρ : Matrix (Fin dA) (Fin dA) ℂ,
          IsDensityMatrix ρ ∧ (H * ρ).trace.re ≤ E1 ∧ v = holevoAt V ρ }.Nonempty :=
        ⟨_, ρ0, hρ0_dm, by linarith, rfl⟩
      have hne2 : { v : ℝ | ∃ ρ : Matrix (Fin dA') (Fin dA') ℂ,
          IsDensityMatrix ρ ∧ (H' * ρ).trace.re ≤ E2 ∧ v = holevoAt W ρ }.Nonempty :=
        ⟨_, σ0, hσ0_dm, by linarith, rfl⟩
      by_contra hlt
      push Not at hlt
      set ε := (holevoCapConstrained V H E1 + holevoCapConstrained W H' E2 -
        holevoCapConstrained (cpTensor V W) (additiveHam H H') (E + E')) / 4
      have hε : 0 < ε := by dsimp only [ε]; linarith
      obtain ⟨v1, ⟨ρ1, hρ1, hEρ1, rfl⟩, hv1⟩ :=
        exists_lt_of_lt_csSup hne1 (sub_lt_self (holevoCapConstrained V H E1) hε)
      obtain ⟨v2, ⟨ρ2, hρ2, hEρ2, rfl⟩, hv2⟩ :=
        exists_lt_of_lt_csSup hne2 (sub_lt_self (holevoCapConstrained W H' E2) hε)
      have hE12 : (additiveHam H H' * Matrix.kronecker ρ1 ρ2).trace.re ≤ E + E' := by
        rw [trace_re_additiveHam_kronecker H H' hρ1.2 hρ2.2]; linarith
      have hle : holevoAt (cpTensor V W) (Matrix.kronecker ρ1 ρ2) ≤
          holevoCapConstrained (cpTensor V W) (additiveHam H H') (E + E') :=
        le_csSup hbddL ⟨Matrix.kronecker ρ1 ρ2, hprod_dm hρ1 hρ2, hE12, rfl⟩
      have hge := holevoAt_kronecker hV hW hρ1 hρ2
      dsimp only [ε] at hv1 hv2
      linarith
  · -- Operational unconstrained & energy-constrained capacities via [Hol98]
    intro hc
    refine ⟨?_, ?_, ?_⟩
    · have hpow_eq : ∀ n : ℕ,
          holevoCap (cpTensorPow V (n + 1)) = ((n + 1 : ℕ) : ℝ) * holevoCap V := by
        intro n
        induction n with
        | zero =>
          change holevoCap (cpTensorFin trivialOneV V) = ((0 + 1 : ℕ) : ℝ) * holevoCap V
          rw [holevoCap_cpTensorFin_unit_left V]
          norm_num
        | succ n ih =>
          change holevoCap (cpTensorFin (cpTensorPow V (n + 1)) V) = _
          rw [holevoCap_cpTensorFin_comm, holevoCap_cpTensorFin_eq,
              holevoCap_cpTensor_eq hVuong hV (cpTensorPow_isCPTP hV (n + 1)) hdim hdA
                (pow_pos hdA (n + 1)), ih]
          push_cast; ring
      have hlim_const : Tendsto
          (fun n : ℕ => ((n + 1 : ℝ)⁻¹) * holevoCap (cpTensorPow V (n + 1)))
          atTop (nhds (holevoCap V)) := by
        have hconst : (fun n : ℕ => ((n + 1 : ℝ)⁻¹) * holevoCap (cpTensorPow V (n + 1))) =
            fun _ => holevoCap V := by
          ext n
          rw [hpow_eq n]
          have hne : (n + 1 : ℝ) ≠ 0 := by positivity
          push_cast; field_simp [hne]
        rw [hconst]
        exact tendsto_const_nhds
      exact tendsto_nhds_unique (hc.hC_reg V hV hdA) hlim_const
    · have hpeel : ∀ n : ℕ,
          holevoCap (cpTensorPow (cpTensorFin V W) (n + 1)) =
            ((n + 1 : ℕ) : ℝ) * holevoCap V + holevoCap (cpTensorPow W (n + 1)) := by
        intro n
        have h := holevoCap_pow_peel hVuong hV hW hdim hdA hdA' (n + 1)
          trivialOneV trivialOneV_isCPTP Nat.zero_lt_one
        rw [holevoCap_cpTensorFin_unit_right, holevoCap_cpTensorFin_unit_right] at h
        exact h
      have hlim_sum : Tendsto
          (fun n : ℕ => ((n + 1 : ℝ)⁻¹) * holevoCap (cpTensorPow (cpTensorFin V W) (n + 1)))
          atTop (nhds (holevoCap V + hc.C W)) := by
        have hlim := tendsto_const_nhds (x := holevoCap V) |>.add (hc.hC_reg W hW hdA')
        refine hlim.congr fun n => ?_
        rw [hpeel n]
        have hne : (n + 1 : ℝ) ≠ 0 := by positivity
        push_cast; field_simp [hne]
      exact tendsto_nhds_unique
        (hc.hC_reg (cpTensorFin V W) (cpTensorFin_isCPTP hV hW) (Nat.mul_pos hdA hdA')) hlim_sum
    · intro H E hH hE
      apply le_antisymm
      · -- Weak converse via holevoAt_pow_avg_exists
        refine hc.hCE_converse V H E (holevoCapConstrained V H E) hV hdA hH hE ?_
        intro n ρ hρ hEρ
        obtain ⟨ρbar, hρbar_dm, hEbar, hHbar⟩ := holevoAt_pow_avg_exists hVuong hV hdim H n ρ hρ
        have hEbar_le : (H * ρbar).trace.re ≤ E := by
          rw [hEbar]
          have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
          calc ((n + 1 : ℝ)⁻¹) * (additiveHamPow H (n + 1) * ρ).trace.re
              ≤ ((n + 1 : ℝ)⁻¹) * ((n + 1 : ℝ) * E) :=
                mul_le_mul_of_nonneg_left hEρ (by positivity)
            _ = E := by field_simp [ne_of_gt hpos]
        have hcap_ge : holevoAt V ρbar ≤ holevoCapConstrained V H E :=
          le_csSup (holevoCapConstrained_bddAbove hV H E) ⟨ρbar, hρbar_dm, hEbar_le, rfl⟩
        calc holevoAt (cpTensorPow V (n + 1)) ρ
            ≤ (n + 1 : ℝ) * holevoAt V ρbar := hHbar
          _ ≤ (n + 1 : ℝ) * holevoCapConstrained V H E :=
              mul_le_mul_of_nonneg_left hcap_ge (by positivity)
      · -- Achievability: boundary E = minEig H vs interior minEig H < E via ρ_t = (1-t)ρ + t ρ0
        rcases eq_or_lt_of_le hE with hEq | hLt
        · rw [← hEq]
          exact hc.hCE_achiev_min V H hV hdA hH
        · obtain ⟨ρ0, hρ0_dm, hρ0_E⟩ := minEig_attained hH hdA
          have hne : { u : ℝ | ∃ ρ : Matrix (Fin dA) (Fin dA) ℂ,
              IsDensityMatrix ρ ∧ (H * ρ).trace.re ≤ E ∧ u = holevoAt V ρ }.Nonempty :=
            ⟨_, ρ0, hρ0_dm, by linarith, rfl⟩
          refine csSup_le hne ?_
          rintro u ⟨ρ, hρ, hEρ, rfl⟩
          have hline : ∀ t : ℝ, 0 < t → t < 1 →
              (1 - t) * holevoAt V ρ + t * holevoAt V ρ0 ≤ hc.CE V H E := by
            intro t ht0 ht1
            let ρt : Matrix (Fin dA) (Fin dA) ℂ := ((1 - t : ℝ) : ℂ) • ρ + (t : ℂ) • ρ0
            have hρt_dm : IsDensityMatrix ρt := by
              refine ⟨(hρ.1.smul (Complex.le_def.mpr ⟨by simpa using sub_nonneg.mpr (le_of_lt ht1), by simp⟩)).add
                  (hρ0_dm.1.smul (Complex.le_def.mpr ⟨by simpa using le_of_lt ht0, by simp⟩)), ?_⟩
              rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hρ.2, hρ0_dm.2]
              simp only [smul_eq_mul, mul_one, ← Complex.ofReal_add]
              norm_num
            set δ := t * (E - minEig H)
            have hδ_pos : 0 < δ := mul_pos ht0 (sub_pos.mpr hLt)
            have hδ_le : minEig H ≤ E - δ := by
              dsimp only [δ]
              nlinarith
            have hEρt : (H * ρt).trace.re ≤ E - δ := by
              have htr : (H * ρt).trace.re = (1 - t) * (H * ρ).trace.re + t * (H * ρ0).trace.re := by
                simp only [ρt, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
                  smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
                  zero_mul, sub_zero]
              rw [htr, hρ0_E]
              dsimp only [δ]
              nlinarith
            have hconc := holevoAt_concave_two hV hρ hρ0_dm (w := 1 - t) (by linarith) (by linarith)
            have h1m : 1 - (1 - t) = t := by ring
            rw [h1m] at hconc
            have hcap_le : holevoAt V ρt ≤ holevoCapConstrained V H (E - δ) :=
              le_csSup (holevoCapConstrained_bddAbove hV H (E - δ)) ⟨ρt, hρt_dm, hEρt, rfl⟩
            have hslack := hc.hCE_achiev_slack V H E δ hV hdA hH hδ_pos hδ_le
            exact le_trans hconc (le_trans hcap_le hslack)
          by_contra hgt
          push Not at hgt
          have hlim : Tendsto (fun t : ℝ => (1 - t) * holevoAt V ρ + t * holevoAt V ρ0)
              (nhdsWithin 0 (Set.Ioi 0)) (nhds (holevoAt V ρ)) := by
            have h : Tendsto (fun t : ℝ => (1 - t) * holevoAt V ρ + t * holevoAt V ρ0)
                (nhdsWithin 0 (Set.Ioi 0))
                (nhds ((1 - 0) * holevoAt V ρ + 0 * holevoAt V ρ0)) :=
              ((tendsto_nhdsWithin_of_tendsto_nhds
                (tendsto_const_nhds.sub tendsto_id)).mul_const _).add
                ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const _)
            simpa using h
          have hle : holevoAt V ρ ≤ hc.CE V H E := by
            refine le_of_tendsto hlim ?_
            filter_upwards [self_mem_nhdsWithin,
              nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with t ht0 ht1
            exact hline t ht0 ht1
          linarith

end Theorem13Proof

end QubitAdditivity
