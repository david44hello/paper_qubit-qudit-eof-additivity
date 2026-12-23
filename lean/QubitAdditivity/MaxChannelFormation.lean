/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib
public import QubitAdditivity.Core
public import QubitAdditivity.Matching
public import QubitAdditivity.EntanglementOfFormation
public import QubitAdditivity.HolevoClassicalCapacity
public import QubitAdditivity.ConcaveRoofAndSimCost

/-!
# Subadditivity of the maximal entanglement of formation of a channel output

For any two channels, `max_ψ E_F((N ⊗ M ⊗ I)(ψ)) ≤ max_ψ E_F((N ⊗ I)(ψ)) + max_ψ E_F((M ⊗ I)(ψ))`.
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder

/-- Every spectral real power of a matrix is Hermitian. -/
lemma mx_psdPower_conjTranspose {α : Type*} [Fintype α] [DecidableEq α] (s : ℝ)
    (A : Matrix α α ℂ) : (psdPower s A)ᴴ = psdPower s A := by
  unfold psdPower
  split_ifs with h
  · rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    congr 3
    ext i
    simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
  · exact Matrix.conjTranspose_zero

/-- Polar form of a wide matrix: `Ψ = Φ U` with `Φ` square and `U Uᴴ = 1`. -/
lemma mx_exists_square_mul_coisometry {dA dR : ℕ} (hAR : dA ≤ dR)
    (Ψ : Matrix (Fin dA) (Fin dR) ℂ) :
    ∃ (Φ : Matrix (Fin dA) (Fin dA) ℂ) (U : Matrix (Fin dA) (Fin dR) ℂ),
      U * Uᴴ = 1 ∧ Ψ = Φ * U := by
  let ι : Fin dA → Fin dR := Fin.castLE hAR
  have hι : Function.Injective ι := Fin.castLE_injective hAR
  let Z : Matrix (Fin dR) (Fin dR) ℂ :=
    fun r s => if h : s.val < dA then star (Ψ ⟨s.val, h⟩ r) else 0
  have hZι : ∀ r a, Z r (ι a) = star (Ψ a r) := by
    intro r a
    simp only [Z, ι, Fin.val_castLE, Fin.is_lt, ↓reduceDIte, Fin.eta]
  have hZ0 : ∀ r s, s ∉ Set.range ι → Z r s = 0 := by
    intro r s hs
    have hlt : ¬ s.val < dA := fun hlt => hs ⟨⟨s.val, hlt⟩, Fin.ext rfl⟩
    simp only [Z, hlt, ↓reduceDIte]
  obtain ⟨W, hW, hWZ⟩ := exists_polar_unitary Z
  set P : Matrix (Fin dR) (Fin dR) ℂ := psdPower (1 / 2) (Zᴴ * Z)
  have hPH : Pᴴ = P := mx_psdPower_conjTranspose _ _
  have hP0 : ∀ r s, s ∉ Set.range ι → P r s = 0 := by
    intro r s hs
    rw [← hWZ, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun x _ => by rw [hZ0 x s hs, mul_zero]
  have hZP : Zᴴ = P * W := by
    calc Zᴴ = Zᴴ * (Wᴴ * W) := by rw [hW, Matrix.mul_one]
      _ = (W * Z)ᴴ * W := by rw [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = P * W := by rw [hWZ, hPH]
  have hWW : W * Wᴴ = 1 := unitary_mul_conjTranspose_eq_one hW
  refine ⟨P.submatrix ι ι, W.submatrix ι id, ?_, ?_⟩
  · ext a b
    have h := congrFun (congrFun hWW (ι a)) (ι b)
    rw [Matrix.mul_apply] at h ⊢
    simp only [Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply,
      hι.eq_iff] at h ⊢
    exact h
  · ext a r
    have h := congrFun (congrFun hZP (ι a)) r
    rw [Matrix.conjTranspose_apply, hZι, star_star, Matrix.mul_apply] at h
    rw [h, Matrix.mul_apply]
    exact (Fintype.sum_of_injective ι hι _ _
      (fun s hs => by rw [hP0 _ s hs, zero_mul]) (fun _ => rfl)).symm

/-- Expansion of a weighted sum of products of two linear forms. -/
lemma mx_sum_bilin {J A : Type*} [Fintype J] [Fintype A] (c : J → ℂ) (x y : J → A → ℂ)
    (u v : A → ℂ) :
    ∑ j, c j * ((∑ a, x j a * u a) * star (∑ a, y j a * v a)) =
      ∑ a, ∑ a', (∑ j, c j * (x j a * star (y j a'))) * (u a * star (v a')) := by
  have hL : ∀ j, c j * ((∑ a, x j a * u a) * star (∑ a, y j a * v a)) =
      ∑ a, ∑ a', c j * (x j a * star (y j a')) * (u a * star (v a')) := by
    intro j
    rw [star_sum, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [star_mul']
    ring
  simp_rw [hL]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a' _ => (Finset.sum_mul _ _ _).symm

/-- The same expansion with all weights equal to one. -/
lemma mx_sum_bilin_one {J A : Type*} [Fintype J] [Fintype A] (x y : J → A → ℂ) (u v : A → ℂ) :
    ∑ j, (∑ a, x j a * u a) * star (∑ a, y j a * v a) =
      ∑ a, ∑ a', (∑ j, x j a * star (y j a')) * (u a * star (v a')) := by
  have h := mx_sum_bilin (fun _ : J => (1 : ℂ)) x y u v
  simpa only [one_mul] using h

/-- An isometry preserves inner products, in coordinates. -/
lemma mx_isometry_sum {P C : Type*} [Fintype P] [Fintype C] [DecidableEq C]
    {W : Matrix P C ℂ} (hW : Wᴴ * W = 1) (u v : C → ℂ) :
    ∑ p, (∑ c, W p c * u c) * star (∑ c, W p c * v c) = ∑ c, u c * star (v c) := by
  refine (mx_sum_bilin_one (fun p c => W p c) (fun p c => W p c) u v).trans ?_
  refine Finset.sum_congr rfl fun c _ => ?_
  have hentry : ∀ c', ∑ p, W p c * star (W p c') = if c' = c then 1 else 0 := by
    intro c'
    have h := congrFun (congrFun hW c') c
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    rw [← h]
    exact Finset.sum_congr rfl fun p _ => by rw [Matrix.conjTranspose_apply, mul_comm]
  simp_rw [hentry, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ c, ite_eq_left (Finset.mem_univ c)]

/-- Entries of `(N ⊗ I_R)(ψ)` for a pure input. -/
lemma mx_channelWithRef_pure_apply {A B E R : Type*} [Fintype A] [Fintype B] [Fintype E]
    [Fintype R] [DecidableEq A] [DecidableEq B] [DecidableEq E] [DecidableEq R]
    (V : Matrix (B × E) A ℂ) (ψ : A × R → ℂ) (p q : B × R) :
    channelWithRef V (pureProj ψ) p q =
      ∑ e, (∑ a, V (p.1, e) a * ψ (a, p.2)) * star (∑ a, V (q.1, e) a * ψ (a, q.2)) := by
  simp only [channelWithRef, pureProj]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [star_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ => ?_
  rw [star_mul']
  ring

/-- A vector with the same left marginal as a unit vector is a unit vector. -/
lemma mx_isUnitVec_of_ptraceR_eq {B R R' : Type*} [Fintype B] [Fintype R] [Fintype R']
    {ξ : B × R → ℂ} {ξ' : B × R' → ℂ} (h : ptraceR (pureProj ξ') = ptraceR (pureProj ξ))
    (hξ : isUnitVec ξ) : isUnitVec ξ' := by
  have htr := congrArg Matrix.trace h
  rw [ptraceR_trace, ptraceR_trace, pureProj_trace, pureProj_trace] at htr
  exact (Complex.ofReal_injective htr).trans hξ

/-- A coisometry on the reference system does not increase the entanglement of formation. -/
lemma mx_eof_le_of_coisometry {B A R : Type*} [Fintype B] [Fintype A] [Fintype R]
    [DecidableEq B] [DecidableEq A] [DecidableEq R]
    {ρ : Matrix (B × A) (B × A) ℂ} {ρ' : Matrix (B × R) (B × R) ℂ} {U : Matrix A R ℂ}
    (hU : U * Uᴴ = 1) (hρ : IsDensityMatrix ρ)
    (hρ' : ∀ p q, ρ' p q =
      ∑ a, ∑ a', ρ (p.1, a) (q.1, a') * (U a p.2 * star (U a' q.2))) :
    entanglementOfFormation ρ' ≤ entanglementOfFormation ρ := by
  refine le_csInf (entanglementOfFormation_nonempty hρ) ?_
  rintro v ⟨k, t, ξ, ⟨ht_nn, ht_sum, hξ_unit, hdec⟩, rfl⟩
  let ξ' : Fin k → B × R → ℂ := fun j p => ∑ a, ξ j (p.1, a) * U a p.2
  have hmarg : ∀ j, ptraceR (pureProj (ξ' j)) = ptraceR (pureProj (ξ j)) := by
    intro j
    let X : Matrix B A ℂ := fun b a => ξ j (b, a)
    have h1 : ptraceR (pureProj (ξ' j)) = (X * U) * (X * U)ᴴ := by
      ext b b'
      rw [Matrix.mul_apply]
      rfl
    have h2 : ptraceR (pureProj (ξ j)) = X * Xᴴ := by
      ext b b'
      rw [Matrix.mul_apply]
      rfl
    rw [h1, h2, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U, hU,
      Matrix.one_mul]
  have hdec' : IsPureDecomp ρ' k t ξ' := by
    refine ⟨ht_nn, ht_sum, fun j => mx_isUnitVec_of_ptraceR_eq (hmarg j) (hξ_unit j), ?_⟩
    ext p q
    rw [hρ' p q, ← hdec]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pureProj, ξ']
    exact mx_sum_bilin (fun j => (t j : ℂ)) (fun j a => ξ j (p.1, a)) (fun j a => ξ j (q.1, a))
      (fun a => U a p.2) (fun a => U a q.2)
  refine (entanglementOfFormation_le_of_isPureDecomp hdec').trans (le_of_eq ?_)
  exact Finset.sum_congr rfl fun j _ => by rw [hmarg j]

/-- A purification with a larger reference system gives no more: `E_F((N ⊗ I_R)(ψ)) ≤ max_φ
E_F((N ⊗ I)(φ))` for every unit vector `ψ` on `A ⊗ R` with `dim A ≤ dim R`. -/
lemma entanglementOfFormation_channelWithRef_le {dA dB dE dR : ℕ}
    {V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ} (hV : IsCPTP V) (hAR : dA ≤ dR)
    {ψ : Fin dA × Fin dR → ℂ} (hψ : isUnitVec ψ) :
    entanglementOfFormation (channelWithRef V (pureProj ψ)) ≤ maxChannelEoF V := by
  let Ψ : Matrix (Fin dA) (Fin dR) ℂ := fun a r => ψ (a, r)
  obtain ⟨Φ, U, hU, hΨ⟩ := mx_exists_square_mul_coisometry hAR Ψ
  let φ : Fin dA × Fin dA → ℂ := fun p => Φ p.1 p.2
  have hψφ : ∀ a r, ψ (a, r) = ∑ a', φ (a, a') * U a' r := by
    intro a r
    have h := congrFun (congrFun hΨ a) r
    rw [Matrix.mul_apply] at h
    exact h
  have hφ : isUnitVec φ := by
    refine mx_isUnitVec_of_ptraceR_eq (ξ := ψ) ?_ hψ
    have h1 : ptraceR (pureProj ψ) = Ψ * Ψᴴ := by
      ext b b'
      rw [Matrix.mul_apply]
      rfl
    have h2 : ptraceR (pureProj φ) = Φ * Φᴴ := by
      ext b b'
      rw [Matrix.mul_apply]
      rfl
    rw [h1, h2, hΨ, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U, hU,
      Matrix.one_mul]
  have hlin : ∀ (b : Fin dB) (e : Fin dE) (r : Fin dR),
      ∑ a, V (b, e) a * ψ (a, r) = ∑ a', (∑ a, V (b, e) a * φ (a, a')) * U a' r := by
    intro b e r
    simp_rw [hψφ, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun a _ => (mul_assoc _ _ _).symm
  refine (mx_eof_le_of_coisometry hU (cr_channelWithRef_isDensityMatrix hV hφ) ?_).trans
    (le_csSup (cr_maxChannelEoF_bddAbove hV) ⟨φ, hφ, rfl⟩)
  intro p q
  simp_rw [mx_channelWithRef_pure_apply, hlin]
  exact mx_sum_bilin_one (fun e a' => ∑ a, V (p.1, e) a * φ (a, a'))
    (fun e a' => ∑ a, V (q.1, e) a * φ (a, a')) (fun a => U a p.2) (fun a => U a q.2)

/-- A change of the labels of the reference system is a reindexing of the output state. -/
lemma mx_channelWithRef_ref_reindex {dA dB dE : ℕ} {R R' : Type*} [Fintype R] [Fintype R']
    [DecidableEq R] [DecidableEq R'] (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ)
    (e : R ≃ R') (ψ : Fin dA × R → ℂ) :
    channelWithRef V (pureProj fun p : Fin dA × R' => ψ (p.1, e.symm p.2)) =
      Matrix.reindex ((Equiv.refl (Fin dB)).prodCongr e) ((Equiv.refl (Fin dB)).prodCongr e)
        (channelWithRef V (pureProj ψ)) := by
  ext p q
  rfl

/-- A change of the labels of the reference system keeps the norm. -/
lemma mx_isUnitVec_ref_reindex {A R R' : Type*} [Fintype A] [Fintype R] [Fintype R']
    (e : R ≃ R') {ψ : A × R → ℂ} (hψ : isUnitVec ψ) :
    isUnitVec fun p : A × R' => ψ (p.1, e.symm p.2) :=
  (((Equiv.refl A).prodCongr e).symm.sum_comp fun p : A × R => ‖ψ p‖ ^ 2).trans hψ

/-- The output state `(N ⊗ I_R)(ψ)` is a density matrix, for any finite reference system. -/
lemma mx_channelWithRef_isDensityMatrix {dA dB dE : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    {V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ} (hV : IsCPTP V)
    {ψ : Fin dA × R → ℂ} (hψ : isUnitVec ψ) :
    IsDensityMatrix (channelWithRef V (pureProj ψ)) := by
  let e : R ≃ Fin (Fintype.card R) := Fintype.equivFin R
  let f := (Equiv.refl (Fin dB)).prodCongr e
  have h := cr_channelWithRef_isDensityMatrix hV (mx_isUnitVec_ref_reindex e hψ)
  rw [mx_channelWithRef_ref_reindex V e ψ] at h
  have h2 := reindex_isDensityMatrix f.symm h
  have hback : Matrix.reindex f.symm f.symm (Matrix.reindex f f (channelWithRef V (pureProj ψ))) =
      channelWithRef V (pureProj ψ) := by
    ext p q
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Equiv.symm_apply_apply]
  rwa [hback] at h2

/-- `entanglementOfFormation_channelWithRef_le` for any finite reference system. -/
lemma mx_eof_channelWithRef_le {dA dB dE : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    {V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ} (hV : IsCPTP V) (hAR : dA ≤ Fintype.card R)
    {ψ : Fin dA × R → ℂ} (hψ : isUnitVec ψ) :
    entanglementOfFormation (channelWithRef V (pureProj ψ)) ≤ maxChannelEoF V := by
  let e : R ≃ Fin (Fintype.card R) := Fintype.equivFin R
  have h := entanglementOfFormation_channelWithRef_le hV hAR (mx_isUnitVec_ref_reindex e hψ)
  rwa [mx_channelWithRef_ref_reindex V e ψ, entanglementOfFormation_reindex] at h

/-- The state `(I_B ⊗ M ⊗ I_R)(ξ)` on `(B × D) × R`, for a vector `ξ` on `B × (C × R)`. -/
def mx_stepState {dB dC dD dF : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (W : Matrix (Fin dD × Fin dF) (Fin dC) ℂ) (ξ : Fin dB × (Fin dC × R) → ℂ) :
    Matrix ((Fin dB × Fin dD) × R) ((Fin dB × Fin dD) × R) ℂ :=
  fun p q => channelWithRef W
    (pureProj fun x : Fin dC × (Fin dB × R) => ξ (x.2.1, (x.1, x.2.2)))
    (p.1.2, (p.1.1, p.2)) (q.1.2, (q.1.1, q.2))

/-- The regrouping `D × (B × R) ≃ (B × D) × R`. -/
def mx_regroup (B D R : Type*) : D × (B × R) ≃ (B × D) × R where
  toFun x := ((x.2.1, x.1), x.2.2)
  invFun y := (y.1.2, (y.1.1, y.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- A regrouping of the three systems keeps the norm. -/
lemma mx_isUnitVec_regroup {B D R : Type*} [Fintype B] [Fintype D] [Fintype R]
    {η : D × (B × R) → ℂ} (hη : isUnitVec η) :
    isUnitVec fun y : (B × D) × R => η (y.1.2, (y.1.1, y.2)) :=
  ((mx_regroup B D R).symm.sum_comp fun x => ‖η x‖ ^ 2).trans hη

/-- The vector `ξ` on `B × (C × R)`, read on `C × (B × R)`, is a unit vector. -/
lemma mx_isUnitVec_swap {B C R : Type*} [Fintype B] [Fintype C] [Fintype R]
    {ξ : B × (C × R) → ℂ} (hξ : isUnitVec ξ) :
    isUnitVec fun x : C × (B × R) => ξ (x.2.1, (x.1, x.2.2)) :=
  (((mx_regroup B C R).trans (Equiv.prodAssoc B C R)).sum_comp fun x => ‖ξ x‖ ^ 2).trans hξ

/-- `(I_B ⊗ M ⊗ I_R)(ξ)` is a density matrix. -/
lemma mx_stepState_isDensityMatrix {dB dC dD dF : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    {W : Matrix (Fin dD × Fin dF) (Fin dC) ℂ} (hW : IsCPTP W)
    {ξ : Fin dB × (Fin dC × R) → ℂ} (hξ : isUnitVec ξ) :
    IsDensityMatrix (mx_stepState W ξ) :=
  reindex_isDensityMatrix (mx_regroup (Fin dB) (Fin dD) R)
    (mx_channelWithRef_isDensityMatrix hW (mx_isUnitVec_swap hξ))

/-- The channel on `C` does not change the `B` marginal. -/
lemma mx_ptraceR_ptraceR_stepState {dB dC dD dF : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    {W : Matrix (Fin dD × Fin dF) (Fin dC) ℂ} (hW : IsCPTP W)
    (ξ : Fin dB × (Fin dC × R) → ℂ) :
    ptraceR (ptraceR (mx_stepState W ξ)) = ptraceR (pureProj ξ) := by
  ext b b'
  simp only [ptraceR, mx_stepState, mx_channelWithRef_pure_apply, pureProj]
  rw [Finset.sum_comm, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← mx_isometry_sum hW (fun c => ξ (b, (c, r))) (fun c => ξ (b', (c, r))),
    Fintype.sum_prod_type]

/-- One step of the proof: the second channel adds at most its own maximum to the entropy of the
`B` marginal. -/
lemma mx_eof_stepState_le {dB dC dD dF : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    {W : Matrix (Fin dD × Fin dF) (Fin dC) ℂ} (hW : IsCPTP W)
    (hCR : dC ≤ Fintype.card (Fin dB × R))
    {ξ : Fin dB × (Fin dC × R) → ℂ} (hξ : isUnitVec ξ) :
    entanglementOfFormation (mx_stepState W ξ) ≤
      vnEntropy (ptraceR (pureProj ξ)) + maxChannelEoF W := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hξ' := mx_isUnitVec_swap hξ
  have hmax := mx_eof_channelWithRef_le hW hCR hξ'
  obtain ⟨v, ⟨k, t, η, ⟨ht_nn, ht_sum, hη_unit, hdec⟩, rfl⟩, hv⟩ :=
    exists_lt_of_csInf_lt (entanglementOfFormation_nonempty
      (mx_channelWithRef_isDensityMatrix hW hξ')) (lt_of_le_of_lt hmax (lt_add_of_pos_right _ hε))
  let η' : Fin k → (Fin dB × Fin dD) × R → ℂ := fun j y => η j (y.1.2, (y.1.1, y.2))
  have hη'_unit : ∀ j, isUnitVec (η' j) := fun j => mx_isUnitVec_regroup (hη_unit j)
  have hdec_sum : ∑ j, (t j : ℂ) • pureProj (η' j) = mx_stepState W ξ := by
    ext p q
    have h := congrFun (congrFun hdec (p.1.2, (p.1.1, p.2))) (q.1.2, (q.1.1, q.2))
    simp only [Matrix.sum_apply, Matrix.smul_apply] at h ⊢
    exact h
  have hσ : ∀ j, IsDensityMatrix (ptraceR (pureProj (η' j))) := fun j =>
    ptraceR_isDensityMatrix (pureProj_isDensityMatrix (hη'_unit j))
  have hD : ∀ j, ptraceL (ptraceR (pureProj (η' j))) = ptraceR (pureProj (η j)) := by
    intro j
    ext d d'
    simp only [ptraceL, ptraceR, Fintype.sum_prod_type]
    rfl
  have hB : ∑ j, (t j : ℂ) • ptraceR (ptraceR (pureProj (η' j))) = ptraceR (pureProj ξ) := by
    rw [← ptraceR_sum_smul, ← ptraceR_sum_smul, hdec_sum, mx_ptraceR_ptraceR_stepState hW]
  have hconc := vnEntropy_concave t (fun j => ptraceR (ptraceR (pureProj (η' j)))) ht_nn ht_sum
    (fun j => (ptraceR_isDensityMatrix (hσ j)).1)
    (fun j => by rw [(ptraceR_isDensityMatrix (hσ j)).2, Complex.one_re])
  rw [hB] at hconc
  have hle := entanglementOfFormation_le_of_isPureDecomp
    (show IsPureDecomp (mx_stepState W ξ) k t η' from ⟨ht_nn, ht_sum, hη'_unit, hdec_sum⟩)
  have hsub : ∑ j, t j * vnEntropy (ptraceR (pureProj (η' j))) ≤
      ∑ j, t j * vnEntropy (ptraceR (ptraceR (pureProj (η' j)))) +
        ∑ j, t j * vnEntropy (ptraceR (pureProj (η j))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← mul_add, ← hD j]
    exact mul_le_mul_of_nonneg_left (vnEntropy_subadd (hσ j)) (ht_nn j)
  linarith

/-- The two channels one after the other: a decomposition of `(N ⊗ I)(ψ)` gives a decomposition
of `(N ⊗ M ⊗ I)(ψ)` into the states `(I ⊗ M ⊗ I)(ξ_i)`. -/
lemma mx_sum_stepState {dA dB dE dC dD dF : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ) (W : Matrix (Fin dD × Fin dF) (Fin dC) ℂ)
    (ψ : (Fin dA × Fin dC) × R → ℂ) {k : ℕ} {t : Fin k → ℝ}
    {ξ : Fin k → Fin dB × (Fin dC × R) → ℂ}
    (hdec : ∑ i, (t i : ℂ) • pureProj (ξ i) = channelWithRef V
      (pureProj fun x : Fin dA × (Fin dC × R) => ψ ((x.1, x.2.1), x.2.2))) :
    ∑ i, (t i : ℂ) • mx_stepState W (ξ i) = channelWithRef (cpTensor V W) (pureProj ψ) := by
  ext ⟨⟨b, d⟩, r⟩ ⟨⟨b', d'⟩, r'⟩
  let y : Fin dB → Fin dE → R → Fin dC → ℂ := fun b0 e r0 c =>
    ∑ a, V (b0, e) a * ψ ((a, c), r0)
  have hentry : ∀ c c', ∑ i, (t i : ℂ) * (ξ i (b, (c, r)) * star (ξ i (b', (c', r')))) =
      ∑ e, y b e r c * star (y b' e r' c') := by
    intro c c'
    have h := congrFun (congrFun hdec (b, (c, r))) (b', (c', r'))
    rw [mx_channelWithRef_pure_apply] at h
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pureProj] at h
    exact h
  have hprod : ∀ (b0 : Fin dB) (d0 : Fin dD) (r0 : R) (e : Fin dE) (f : Fin dF),
      ∑ x : Fin dA × Fin dC, cpTensor V W ((b0, d0), (e, f)) x * ψ (x, r0) =
        ∑ c, y b0 e r0 c * W (d0, f) c := by
    intro b0 d0 r0 e f
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [cpTensor]
    ring
  have hright : channelWithRef (cpTensor V W) (pureProj ψ) ((b, d), r) ((b', d'), r') =
      ∑ f, ∑ c, ∑ c', (∑ e, y b e r c * star (y b' e r' c')) *
        (W (d, f) c * star (W (d', f) c')) := by
    rw [mx_channelWithRef_pure_apply, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [hprod]
    exact mx_sum_bilin_one (fun e c => y b e r c) (fun e c => y b' e r' c)
      (fun c => W (d, f) c) (fun c => W (d', f) c)
  rw [hright]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mx_stepState,
    mx_channelWithRef_pure_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  have h := mx_sum_bilin (fun i => (t i : ℂ)) (fun i c => ξ i (b, (c, r)))
    (fun i c => ξ i (b', (c, r'))) (fun c => W (d, f) c) (fun c => W (d', f) c)
  simp only [hentry] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_comm (W _ _)]

/-- Subadditivity for one input vector with any finite reference system. -/
lemma mx_eof_cpTensor_le {dA dB dE dC dD dF : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    {V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ} {W : Matrix (Fin dD × Fin dF) (Fin dC) ℂ}
    (hV : IsCPTP V) (hW : IsCPTP W) (hA : dA ≤ Fintype.card (Fin dC × R))
    (hC : dC ≤ Fintype.card (Fin dB × R))
    {ψ : (Fin dA × Fin dC) × R → ℂ} (hψ : isUnitVec ψ) :
    entanglementOfFormation (channelWithRef (cpTensor V W) (pureProj ψ)) ≤
      maxChannelEoF V + maxChannelEoF W := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hψ' : isUnitVec fun x : Fin dA × (Fin dC × R) => ψ ((x.1, x.2.1), x.2.2) :=
    ((Equiv.prodAssoc (Fin dA) (Fin dC) R).symm.sum_comp fun x => ‖ψ x‖ ^ 2).trans hψ
  have hmax := mx_eof_channelWithRef_le hV hA hψ'
  obtain ⟨v, ⟨k, t, ξ, ⟨ht_nn, ht_sum, hξ_unit, hdec⟩, rfl⟩, hv⟩ :=
    exists_lt_of_csInf_lt (entanglementOfFormation_nonempty
      (mx_channelWithRef_isDensityMatrix hV hψ')) (lt_of_le_of_lt hmax (lt_add_of_pos_right _ hε))
  have hconv := entanglementOfFormation_convex t (fun i => mx_stepState W (ξ i)) ht_nn ht_sum
    (fun i => mx_stepState_isDensityMatrix hW (hξ_unit i))
  rw [mx_sum_stepState V W ψ hdec] at hconv
  have hstep : ∑ i, t i * entanglementOfFormation (mx_stepState W (ξ i)) ≤
      ∑ i, t i * vnEntropy (ptraceR (pureProj (ξ i))) + maxChannelEoF W := by
    calc ∑ i, t i * entanglementOfFormation (mx_stepState W (ξ i))
        ≤ ∑ i, t i * (vnEntropy (ptraceR (pureProj (ξ i))) + maxChannelEoF W) :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (mx_eof_stepState_le hW hC (hξ_unit i)) (ht_nn i)
      _ = ∑ i, t i * vnEntropy (ptraceR (pureProj (ξ i))) + maxChannelEoF W := by
          simp_rw [mul_add]
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ht_sum, one_mul]
  linarith

/-- Subadditivity of the maximal entanglement of formation for two channels. -/
theorem maxChannelEoF_subadd {dA dB dE dC dD dF : ℕ}
    {V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ} {W : Matrix (Fin dD × Fin dF) (Fin dC) ℂ}
    (hV : IsCPTP V) (hW : IsCPTP W) (hdA : 0 < dA) (hdC : 0 < dC) :
    maxChannelEoF (cpTensorFin V W) ≤ maxChannelEoF V + maxChannelEoF W := by
  have hdB : 0 < dB := sr_pos_dOut_of_isCPTP hV hdA
  refine csSup_le (cr_maxChannelEoF_nonempty (Nat.mul_pos hdA hdC) _) ?_
  rintro u ⟨ψ, hψ, rfl⟩
  let eA : Fin dA × Fin dC ≃ Fin (dA * dC) := finProdFinEquiv
  let eB : Fin dB × Fin dD ≃ Fin (dB * dD) := finProdFinEquiv
  let ψ' : (Fin dA × Fin dC) × Fin (dA * dC) → ℂ := fun x => ψ (eA x.1, x.2)
  have hψ' : isUnitVec ψ' :=
    ((eA.prodCongr (Equiv.refl (Fin (dA * dC)))).sum_comp fun x => ‖ψ x‖ ^ 2).trans hψ
  have hre : channelWithRef (cpTensorFin V W) (pureProj ψ) =
      Matrix.reindex (eB.prodCongr (Equiv.refl (Fin (dA * dC))))
        (eB.prodCongr (Equiv.refl (Fin (dA * dC))))
        (channelWithRef (cpTensor V W) (pureProj ψ')) := by
    ext p q
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, mx_channelWithRef_pure_apply,
      mx_channelWithRef_pure_apply, ← finProdFinEquiv.sum_comp]
    have hin : ∀ (b : Fin (dB * dD)) (e : Fin dE × Fin dF) (r : Fin (dA * dC)),
        ∑ a, cpTensorFin V W (b, finProdFinEquiv e) a * ψ (a, r) =
          ∑ x, cpTensor V W (eB.symm b, e) x * ψ' (x, r) := by
      intro b e r
      rw [← eA.sum_comp]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [cpTensorFin, cpTensor, ψ', eA, eB, Equiv.symm_apply_apply]
    simp only [hin]
    rfl
  rw [hre, entanglementOfFormation_reindex]
  refine mx_eof_cpTensor_le hV hW ?_ ?_ hψ'
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact (Nat.le_mul_of_pos_right dA hdC).trans (Nat.le_mul_of_pos_left _ hdC)
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact (Nat.le_mul_of_pos_left dC hdA).trans (Nat.le_mul_of_pos_left _ hdB)

end QubitAdditivity
