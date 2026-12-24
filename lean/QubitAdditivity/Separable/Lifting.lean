/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import QubitAdditivity.Separable.Mixture

/-!
# Lifting an ensemble of a finite block to the whole state

A Schur complement: if `T ≥ 0` on a finite block satisfies `T G T ≤ c T`, where `G` is the block of
`ρ`, then `c⁻¹ ρ_{XF} T ρ_{FX} ≤ ρ`.
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder ENNReal Topology
open MeasureTheory Filter

/-- The Schur complement for finite matrices, as a sum of two positive matrices. -/
lemma schur_identity {S φ : Type*} [Fintype S] [Fintype φ] [DecidableEq S] {R : Matrix S S ℂ}
    (hR : R.IsHermitian) (E : Matrix S φ ℂ) {T : Matrix φ φ ℂ} (hT : T.IsHermitian) {c : ℂ}
    (hc : c ≠ 0) (hcr : star c = c) :
    R - c⁻¹ • (R * E * T * (Eᴴ * R)) =
      (1 - c⁻¹ • (E * T * (Eᴴ * R)))ᴴ * R * (1 - c⁻¹ • (E * T * (Eᴴ * R))) +
        (c⁻¹ * c⁻¹) • ((Eᴴ * R)ᴴ * (c • T - T * (Eᴴ * R * E) * T) * (Eᴴ * R)) := by
  have hcr' : star c⁻¹ = c⁻¹ := by rw [star_inv₀, hcr]
  have e1 : (1 - c⁻¹ • (E * T * (Eᴴ * R)))ᴴ = 1 - c⁻¹ • (R * E * T * Eᴴ) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hcr',
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hR.eq, hT.eq]
    simp only [Matrix.mul_assoc]
  have e2 : (Eᴴ * R)ᴴ = R * E := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hR.eq]
  rw [e1, e2]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_assoc, smul_sub, smul_smul]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- The matrix `ρ_{XF} T ρ_{FX}` for a finite block `F` with the inclusion `g`. -/
def liftedPart {X φ : Type*} [Fintype φ] (ρ : Matrix X X ℂ) (g : φ → X) (T : Matrix φ φ ℂ) :
    Matrix X X ℂ :=
  fun x y => ∑ a, ∑ b, ρ x (g a) * T a b * ρ (g b) y

/-- **The part of a state that belongs to a finite block.** -/
theorem posSemidef_sub_lift {X φ : Type*} [Fintype φ] {ρ : Matrix X X ℂ}
    (hρ : ρ.PosSemidef) (g : φ → X) {T : Matrix φ φ ℂ} (hT : T.PosSemidef) {c : ℝ} (hc : 0 < c)
    (h : ((c : ℂ) • T - T * ρ.submatrix g g * T).PosSemidef) :
    (ρ - ((c⁻¹ : ℝ) : ℂ) • liftedPart ρ g T).PosSemidef := by
  classical
  refine posSemidef_of_finite fun S => ?_
  let S' := S ∪ Finset.univ.image g
  suffices hS' : ((ρ - ((c⁻¹ : ℝ) : ℂ) • liftedPart ρ g T).submatrix (Subtype.val : S' → X) Subtype.val).PosSemidef from
    hS'.submatrix (Set.inclusion (Finset.subset_union_left : S ⊆ S'))
  let R : Matrix S' S' ℂ := ρ.submatrix Subtype.val Subtype.val
  have hR : R.PosSemidef := hρ.submatrix _
  let g' : φ → S' := fun a =>
    ⟨g a, Finset.mem_union_right _ (Finset.mem_image_of_mem g (Finset.mem_univ a))⟩
  obtain ⟨E, hE⟩ : ∃ E : Matrix S' φ ℂ, ∀ s a, E s a = if s = g' a then 1 else 0 :=
    ⟨Matrix.of fun s a => if s = g' a then 1 else 0, fun _ _ => rfl⟩
  have hRE : R * E = Matrix.of fun (s : S') (a : φ) => ρ s (g a) := by
    ext s a
    rw [Matrix.mul_apply, Finset.sum_eq_single (g' a)]
    · rw [hE, if_pos rfl, mul_one]; rfl
    · intro b _ hb; rw [hE, if_neg hb, mul_zero]
    · intro hb; exact absurd (Finset.mem_univ _) hb
  have hER : Eᴴ * R = Matrix.of fun (a : φ) (s : S') => ρ (g a) s := by
    ext a s
    rw [Matrix.mul_apply, Finset.sum_eq_single (g' a)]
    · rw [Matrix.conjTranspose_apply, hE, if_pos rfl, star_one, one_mul]; rfl
    · intro b _ hb; rw [Matrix.conjTranspose_apply, hE, if_neg hb, star_zero, zero_mul]
    · intro hb; exact absurd (Finset.mem_univ _) hb
  have hERE : Eᴴ * R * E = ρ.submatrix g g := by
    rw [hER]
    ext a b
    rw [Matrix.mul_apply, Finset.sum_eq_single (g' b)]
    · rw [hE, if_pos rfl, mul_one]; rfl
    · intro d _ hd; rw [hE, if_neg hd, mul_zero]
    · intro hb; exact absurd (Finset.mem_univ _) hb
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hid := schur_identity hR.isHermitian E hT.isHermitian hcC (Complex.conj_ofReal c)
  have hleft : (ρ - ((c⁻¹ : ℝ) : ℂ) • liftedPart ρ g T).submatrix (Subtype.val : S' → X) Subtype.val =
        R - (c : ℂ)⁻¹ • (R * E * T * (Eᴴ * R)) := by
    rw [hRE, hER]
    ext s s'
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Complex.ofReal_inv, Finset.sum_mul, R, liftedPart]
    rw [Finset.sum_comm]
    rfl
  rw [hleft, hid, hERE]
  refine (hR.conjTranspose_mul_mul_same _).add ?_
  have h2 := (h.conjTranspose_mul_mul_same (Eᴴ * R)).smul
    (Complex.zero_le_real.mpr (by positivity : (0 : ℝ) ≤ c⁻¹ * c⁻¹))
  rwa [Complex.ofReal_mul, Complex.ofReal_inv] at h2

end QubitAdditivity
