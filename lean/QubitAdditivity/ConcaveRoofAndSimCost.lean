/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib
public import QubitAdditivity.Core
public import QubitAdditivity.TwoRowAnalysis
public import QubitAdditivity.Matching
public import QubitAdditivity.EntanglementOfFormation
public import QubitAdditivity.SchattenMultiplicativity
public import QubitAdditivity.ConcaveRoofDuality
public import QubitAdditivity.SandwichedRenyi

/-!
# Concave-Roof Multiplicativity, Dilution Strong-Converse Exponent, Parallel Simulation Cost,
and Qutrit Choi Boundary (Section 7)

Proves `thm5_thm6_concave_roof_and_sim_cost`:
- **Theorem 1.5(1)--(2):** Complete multiplicativity of `L_r` (`1 ≤ r ≤ ∞`), `F_sep`,
  additivity of `E_G^{log}`, and the geometric entanglement composition law for `dA ≤ 2`;
- **Theorem 1.5(3):** Exact single-letter LOCC dilution strong-converse exponent `E_dil(ρ, R)`,
  sharp threshold at `E_F(ρ)`, and zero-rate value `E_dil(ρ, 0) = E_G^{log}(ρ)` via `[GA26]`;
- **Theorem 1.6:** Exact single-letter parallel LOCC channel simulation cost
  `E_C^{par}(V) = max_ψ E_F((V ⊗ I)(ψ))` and strong additivity `E_C^{par}(V ⊗ W) = E_C^{par}(V) + E_C^{par}(W)`
  for `dA ≤ 2 ∨ dB ≤ 2` via `[BBCW15]`;
- **Remark 7.2 (unconditional):** Qutrit Kraus-rank-2 channel `remark72QutritV` whose Choi state
  has rank `2` while both marginals are maximally mixed `(1/3) I_3`.
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder
open Filter

section ConcaveRoofHelpers

private lemma cr_trace_mul_im_zero_of_hermitian {α : Type*} [Fintype α]
    {A B : Matrix α α ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A * B).trace.im = 0 := by
  have hstar : star (A * B).trace = (A * B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq,
      Matrix.trace_mul_comm]
  have hconj : starRingEnd ℂ (A * B).trace = (A * B).trace := hstar
  have him := congrArg Complex.im hconj
  simp only [Complex.conj_im] at him
  linarith

private lemma cr_trace_re_mul_nonneg_of_posDef {α : Type*} [Fintype α] [DecidableEq α]
    {H M : Matrix α α ℂ} (hH : H.PosDef) (hM : M.PosSemidef) :
    0 ≤ (H * M).trace.re := by
  let U : Matrix α α ℂ := (hH.isHermitian.eigenvectorUnitary : Matrix α α ℂ)
  have htr : (H * M).trace =
      (Matrix.diagonal (fun i => (hH.isHermitian.eigenvalues i : ℂ)) * (Uᴴ * M * U)).trace := by
    calc (H * M).trace
        = (U * Matrix.diagonal (fun i => (hH.isHermitian.eigenvalues i : ℂ)) * Uᴴ * M).trace := by
            rw [← spectral_eq hH.isHermitian]
      _ = (U * (Matrix.diagonal (fun i => (hH.isHermitian.eigenvalues i : ℂ)) * Uᴴ * M)).trace := by
            simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal (fun i => (hH.isHermitian.eigenvalues i : ℂ)) * Uᴴ * M * U).trace := by
            rw [Matrix.trace_mul_comm]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [htr, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.diagonal_mul, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  refine mul_nonneg (hH.posSemidef.eigenvalues_nonneg i) ?_
  have hq : (Uᴴ * M * U) i i = star (fun k => U k i) ⬝ᵥ (M *ᵥ fun k => U k i) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec,
      Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => by ring
  rw [hq]
  simpa [RCLike.re_to_complex] using hM.re_dotProduct_nonneg (fun k => U k i)

private lemma cr_isHermitian_of_isSeparable {α β : Type*} [Fintype α] [Fintype β]
    {τ : Matrix (α × β) (α × β) ℂ} (hτ : IsSeparable τ) : τ.IsHermitian := by
  rcases hτ with ⟨k, q, a, b, _, _, _, _, hsum⟩
  rw [← hsum]
  ext p r
  simp only [Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply, pureProj,
    smul_eq_mul, star_sum, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma cr_schattenInftyNorm_le_schattenNorm {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.PosSemidef) {r : ℝ} (hr : 1 ≤ r) :
    schattenInftyNorm A ≤ schattenNorm r A := by
  rw [schattenInftyNorm_eq_of_posSemidef hA, schattenNorm_eq_of_posSemidef hA hr]
  have hr_pos : 0 < r := by linarith
  have hnn_rhs : 0 ≤ (∑ i : α, (hermEigenvalues A i) ^ r) ^ (1 / r) :=
    Real.rpow_nonneg (Finset.sum_nonneg fun i _ =>
      Real.rpow_nonneg (hermEigenvalues_nonneg hA i) r) _
  have hle_each : ∀ i : α, hermEigenvalues A i ≤
      (∑ j : α, (hermEigenvalues A j) ^ r) ^ (1 / r) := by
    intro i
    have hni := hermEigenvalues_nonneg hA i
    calc hermEigenvalues A i
        = ((hermEigenvalues A i) ^ r) ^ (1 / r) := by
            rw [← Real.rpow_mul hni, mul_one_div_cancel (ne_of_gt hr_pos), Real.rpow_one]
      _ ≤ (∑ j : α, (hermEigenvalues A j) ^ r) ^ (1 / r) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hni r)
              (Finset.single_le_sum (fun j _ => Real.rpow_nonneg (hermEigenvalues_nonneg hA j) r)
                (Finset.mem_univ i))
              (by positivity)
  have hfold : ∀ (s : Finset α) (b : ℝ), b ≤ (∑ j : α, (hermEigenvalues A j) ^ r) ^ (1 / r) →
      s.fold max b (hermEigenvalues A) ≤ (∑ j : α, (hermEigenvalues A j) ^ r) ^ (1 / r) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro b hb; simpa using hb
    | @insert a s ha ih =>
        intro b hb
        rw [Finset.fold_insert ha]
        exact max_le (hle_each a) (ih b hb)
  exact hfold Finset.univ 0 hnn_rhs

private lemma cr_concaveRoofL_nonempty {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {r : ℝ} {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsDensityMatrix ρ) :
    { v : ℝ | ∃ (k : ℕ) (t : Fin k → ℝ) (ψ : Fin k → α × β → ℂ),
      IsPureDecomp ρ k t ψ ∧ v = ∑ j, t j * schattenNorm r (ptraceR (pureProj (ψ j))) }.Nonempty := by
  obtain ⟨k, t, ψ, hdec⟩ := exists_pureDecomp_of_isDensityMatrix hρ
  exact ⟨_, k, t, ψ, hdec, rfl⟩

private lemma cr_concaveRoofLInfty_nonempty {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsDensityMatrix ρ) :
    { v : ℝ | ∃ (k : ℕ) (t : Fin k → ℝ) (ψ : Fin k → α × β → ℂ),
      IsPureDecomp ρ k t ψ ∧ v = ∑ j, t j * schattenInftyNorm (ptraceR (pureProj (ψ j))) }.Nonempty := by
  obtain ⟨k, t, ψ, hdec⟩ := exists_pureDecomp_of_isDensityMatrix hρ
  exact ⟨_, k, t, ψ, hdec, rfl⟩

private lemma cr_concaveRoofL_bddAbove {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {r : ℝ} (hr : 1 ≤ r) (ρ : Matrix (α × β) (α × β) ℂ) :
    BddAbove { v : ℝ | ∃ (k : ℕ) (t : Fin k → ℝ) (ψ : Fin k → α × β → ℂ),
      IsPureDecomp ρ k t ψ ∧ v = ∑ j, t j * schattenNorm r (ptraceR (pureProj (ψ j))) } := by
  refine ⟨1, ?_⟩
  rintro v ⟨k, t, ψ, ⟨ht_nn, ht_sum, hψ_u, _⟩, rfl⟩
  calc ∑ j : Fin k, t j * schattenNorm r (ptraceR (pureProj (ψ j)))
      ≤ ∑ j : Fin k, t j * 1 := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (ht_nn j)
          have hdm := ptraceR_isDensityMatrix (pureProj_isDensityMatrix (hψ_u j))
          have hle := schattenNorm_le_trace_re hdm.1 hr
          rwa [hdm.2, Complex.one_re] at hle
    _ = ∑ j : Fin k, t j := by simp
    _ = 1 := ht_sum

private lemma cr_concaveRoofLInfty_bddAbove {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (ρ : Matrix (α × β) (α × β) ℂ) :
    BddAbove { v : ℝ | ∃ (k : ℕ) (t : Fin k → ℝ) (ψ : Fin k → α × β → ℂ),
      IsPureDecomp ρ k t ψ ∧ v = ∑ j, t j * schattenInftyNorm (ptraceR (pureProj (ψ j))) } := by
  refine ⟨1, ?_⟩
  rintro v ⟨k, t, ψ, ⟨ht_nn, ht_sum, hψ_u, _⟩, rfl⟩
  calc ∑ j : Fin k, t j * schattenInftyNorm (ptraceR (pureProj (ψ j)))
      ≤ ∑ j : Fin k, t j * 1 := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (ht_nn j)
          have hdm := ptraceR_isDensityMatrix (pureProj_isDensityMatrix (hψ_u j))
          have hle := schattenInftyNorm_le_trace_re hdm.1
          rwa [hdm.2, Complex.one_re] at hle
    _ = ∑ j : Fin k, t j := by simp
    _ = 1 := ht_sum

private lemma cr_concaveRoofLInfty_le_one {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsDensityMatrix ρ) :
    concaveRoofLInfty ρ ≤ 1 := by
  refine csSup_le (cr_concaveRoofLInfty_nonempty hρ) ?_
  rintro v ⟨k, t, ψ, ⟨ht_nn, ht_sum, hψ_u, _⟩, rfl⟩
  calc ∑ j : Fin k, t j * schattenInftyNorm (ptraceR (pureProj (ψ j)))
      ≤ ∑ j : Fin k, t j * 1 := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (ht_nn j)
          have hdm := ptraceR_isDensityMatrix (pureProj_isDensityMatrix (hψ_u j))
          have hle := schattenInftyNorm_le_trace_re hdm.1
          rwa [hdm.2, Complex.one_re] at hle
    _ = 1 := by simp [ht_sum]

private lemma cr_concaveRoofL_pos {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {r : ℝ} (hr : 1 ≤ r) {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsDensityMatrix ρ) :
    0 < concaveRoofL r ρ := by
  obtain ⟨k, t, ψ, ht_nn, ht_sum, hψ_u, hdecomp⟩ := exists_pureDecomp_of_isDensityMatrix hρ
  have hex : ∃ j0 : Fin k, 0 < t j0 := by
    by_contra hall
    push Not at hall
    have h0 : ∑ j : Fin k, t j = 0 :=
      Finset.sum_eq_zero fun j _ => le_antisymm (hall j) (ht_nn j)
    linarith
  obtain ⟨j0, hj0⟩ := hex
  have hpos_j0 : 0 < schattenNorm r (ptraceR (pureProj (ψ j0))) :=
    schattenNorm_pos_of_isDensityMatrix (ptraceR_isDensityMatrix (pureProj_isDensityMatrix (hψ_u j0))) hr
  have hterm_pos : 0 < ∑ j : Fin k, t j * schattenNorm r (ptraceR (pureProj (ψ j))) := by
    refine lt_of_lt_of_le (mul_pos hj0 hpos_j0) ?_
    exact Finset.single_le_sum
      (f := fun j => t j * schattenNorm r (ptraceR (pureProj (ψ j))))
      (fun j _ => mul_nonneg (ht_nn j) (schattenNorm_nonneg r (ptraceR (pureProj (ψ j)))))
      (Finset.mem_univ j0)
  exact lt_of_lt_of_le hterm_pos
    (le_csSup (cr_concaveRoofL_bddAbove hr ρ) ⟨k, t, ψ, ⟨ht_nn, ht_sum, hψ_u, hdecomp⟩, rfl⟩)

private lemma cr_concaveRoofLInfty_pos {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsDensityMatrix ρ) :
    0 < concaveRoofLInfty ρ := by
  obtain ⟨k, t, ψ, ht_nn, ht_sum, hψ_u, hdecomp⟩ := exists_pureDecomp_of_isDensityMatrix hρ
  have hex : ∃ j0 : Fin k, 0 < t j0 := by
    by_contra hall
    push Not at hall
    have h0 : ∑ j : Fin k, t j = 0 :=
      Finset.sum_eq_zero fun j _ => le_antisymm (hall j) (ht_nn j)
    linarith
  obtain ⟨j0, hj0⟩ := hex
  have hpos_j0 : 0 < schattenInftyNorm (ptraceR (pureProj (ψ j0))) :=
    schattenInftyNorm_pos_of_isDensityMatrix (ptraceR_isDensityMatrix (pureProj_isDensityMatrix (hψ_u j0)))
  have hterm_pos : 0 < ∑ j : Fin k, t j * schattenInftyNorm (ptraceR (pureProj (ψ j))) := by
    refine lt_of_lt_of_le (mul_pos hj0 hpos_j0) ?_
    exact Finset.single_le_sum
      (f := fun j => t j * schattenInftyNorm (ptraceR (pureProj (ψ j))))
      (fun j _ => mul_nonneg (ht_nn j) (schattenInftyNorm_nonneg (ptraceR (pureProj (ψ j)))))
      (Finset.mem_univ j0)
  exact lt_of_lt_of_le hterm_pos
    (le_csSup (cr_concaveRoofLInfty_bddAbove ρ) ⟨k, t, ψ, ⟨ht_nn, ht_sum, hψ_u, hdecomp⟩, rfl⟩)

private lemma cr_concaveRoofLInfty_le_concaveRoofL {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {r : ℝ} (hr : 1 ≤ r) {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsDensityMatrix ρ) :
    concaveRoofLInfty ρ ≤ concaveRoofL r ρ := by
  refine csSup_le (cr_concaveRoofLInfty_nonempty hρ) ?_
  rintro v ⟨k, t, ψ, hdec, rfl⟩
  have hle : ∑ j : Fin k, t j * schattenInftyNorm (ptraceR (pureProj (ψ j))) ≤
      ∑ j : Fin k, t j * schattenNorm r (ptraceR (pureProj (ψ j))) :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (cr_schattenInftyNorm_le_schattenNorm (ptraceR_posSemidef (pureProj_posSemidef (ψ j))) hr)
      (hdec.1 j)
  exact le_trans hle (le_csSup (cr_concaveRoofL_bddAbove hr ρ) ⟨k, t, ψ, hdec, rfl⟩)

private lemma cr_concaveRoofL_reindex {α β α' β' : Type*}
    [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
    [DecidableEq α] [DecidableEq β] [DecidableEq α'] [DecidableEq β']
    (eA : α ≃ α') (eB : β ≃ β') {r : ℝ} (hr : 1 ≤ r)
    (ρ : Matrix (α × β) (α × β) ℂ) :
    concaveRoofL r (Matrix.reindex (eA.prodCongr eB) (eA.prodCongr eB) ρ) = concaveRoofL r ρ := by
  have hpush : ∀ (ψ : α × β → ℂ),
      ptraceR (pureProj (fun p : α' × β' => ψ (eA.symm p.1, eB.symm p.2))) =
        Matrix.reindex eA eA (ptraceR (pureProj ψ)) := by
    intro ψ
    ext a1' a2'
    simp only [ptraceR, pureProj, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [← eB.sum_comp]
    simp
  unfold concaveRoofL
  congr 1
  ext v
  constructor
  · rintro ⟨k, t, ψ', ⟨ht_nn, ht_sum, hψ'_u, hdec'⟩, rfl⟩
    let ψ : Fin k → α × β → ℂ := fun j p => ψ' j (eA p.1, eB p.2)
    refine ⟨k, t, ψ, ⟨ht_nn, ht_sum, fun j => ?_, ?_⟩, ?_⟩
    · unfold isUnitVec
      have hcomp := (eA.prodCongr eB).sum_comp (fun p : α' × β' => ‖ψ' j p‖ ^ 2)
      exact hcomp.trans (hψ'_u j)
    · ext p q
      have h := congrFun (congrFun hdec' (eA p.1, eB p.2)) (eA q.1, eB q.2)
      simpa [ψ, pureProj, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sum_apply,
        Matrix.smul_apply] using h
    · refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      have hψ'_eq : ψ' j = fun p : α' × β' => ψ j (eA.symm p.1, eB.symm p.2) := by
        ext p; simp [ψ]
      rw [hψ'_eq, hpush (ψ j), schattenNorm_reindex eA eA _ (by linarith)]
  · rintro ⟨k, t, ψ, ⟨ht_nn, ht_sum, hψ_u, hdec⟩, rfl⟩
    let ψ' : Fin k → α' × β' → ℂ := fun j p => ψ j (eA.symm p.1, eB.symm p.2)
    refine ⟨k, t, ψ', ⟨ht_nn, ht_sum, fun j => ?_, ?_⟩, ?_⟩
    · unfold isUnitVec
      have hcomp := (eA.prodCongr eB).symm.sum_comp (fun p : α × β => ‖ψ j p‖ ^ 2)
      exact hcomp.trans (hψ_u j)
    · ext ⟨p1, p2⟩ ⟨q1, q2⟩
      have h := congrFun (congrFun hdec (eA.symm p1, eB.symm p2)) (eA.symm q1, eB.symm q2)
      simpa [ψ', pureProj, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sum_apply,
        Matrix.smul_apply] using h
    · refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      rw [hpush (ψ j), schattenNorm_reindex eA eA _ (by linarith)]

private lemma cr_concaveRoofLInfty_reindex {α β α' β' : Type*}
    [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
    [DecidableEq α] [DecidableEq β] [DecidableEq α'] [DecidableEq β']
    (eA : α ≃ α') (eB : β ≃ β')
    (ρ : Matrix (α × β) (α × β) ℂ) :
    concaveRoofLInfty (Matrix.reindex (eA.prodCongr eB) (eA.prodCongr eB) ρ) = concaveRoofLInfty ρ := by
  have hpush : ∀ (ψ : α × β → ℂ),
      ptraceR (pureProj (fun p : α' × β' => ψ (eA.symm p.1, eB.symm p.2))) =
        Matrix.reindex eA eA (ptraceR (pureProj ψ)) := by
    intro ψ
    ext a1' a2'
    simp only [ptraceR, pureProj, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [← eB.sum_comp]
    simp
  unfold concaveRoofLInfty
  congr 1
  ext v
  constructor
  · rintro ⟨k, t, ψ', ⟨ht_nn, ht_sum, hψ'_u, hdec'⟩, rfl⟩
    let ψ : Fin k → α × β → ℂ := fun j p => ψ' j (eA p.1, eB p.2)
    refine ⟨k, t, ψ, ⟨ht_nn, ht_sum, fun j => ?_, ?_⟩, ?_⟩
    · unfold isUnitVec
      have hcomp := (eA.prodCongr eB).sum_comp (fun p : α' × β' => ‖ψ' j p‖ ^ 2)
      exact hcomp.trans (hψ'_u j)
    · ext p q
      have h := congrFun (congrFun hdec' (eA p.1, eB p.2)) (eA q.1, eB q.2)
      simpa [ψ, pureProj, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sum_apply,
        Matrix.smul_apply] using h
    · refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      have hψ'_eq : ψ' j = fun p : α' × β' => ψ j (eA.symm p.1, eB.symm p.2) := by
        ext p; simp [ψ]
      rw [hψ'_eq, hpush (ψ j), schattenInftyNorm_reindex eA eA]
  · rintro ⟨k, t, ψ, ⟨ht_nn, ht_sum, hψ_u, hdec⟩, rfl⟩
    let ψ' : Fin k → α' × β' → ℂ := fun j p => ψ j (eA.symm p.1, eB.symm p.2)
    refine ⟨k, t, ψ', ⟨ht_nn, ht_sum, fun j => ?_, ?_⟩, ?_⟩
    · unfold isUnitVec
      have hcomp := (eA.prodCongr eB).symm.sum_comp (fun p : α × β => ‖ψ j p‖ ^ 2)
      exact hcomp.trans (hψ_u j)
    · ext ⟨p1, p2⟩ ⟨q1, q2⟩
      have h := congrFun (congrFun hdec (eA.symm p1, eB.symm p2)) (eA.symm q1, eB.symm q2)
      simpa [ψ', pureProj, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sum_apply,
        Matrix.smul_apply] using h
    · refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      rw [hpush (ψ j), schattenInftyNorm_reindex eA eA]

private lemma cr_sepFidelity_reindex {α β α' β' : Type*}
    [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
    [DecidableEq α] [DecidableEq β] [DecidableEq α'] [DecidableEq β']
    (eA : α ≃ α') (eB : β ≃ β')
    {ρ : Matrix (α × β) (α × β) ℂ} (hρ : ρ.IsHermitian) :
    sepFidelity (Matrix.reindex (eA.prodCongr eB) (eA.prodCongr eB) ρ) = sepFidelity ρ := by
  let e := eA.prodCongr eB
  have hfid : ∀ (τ : Matrix (α × β) (α × β) ℂ), τ.IsHermitian →
      uhlmannSqFidelity (Matrix.reindex e e ρ) (Matrix.reindex e e τ) = uhlmannSqFidelity ρ τ := by
    intro τ hτ
    unfold uhlmannSqFidelity
    rw [sr_psdPower_reindex e hρ, sr_psdPower_reindex e hτ, ← sr_reindex_mul,
      schattenNorm_reindex e e _ zero_lt_one]
  unfold sepFidelity
  congr 1
  ext u
  constructor
  · rintro ⟨τ', hτ'_sep, rfl⟩
    let τ : Matrix (α × β) (α × β) ℂ := Matrix.reindex e.symm e.symm τ'
    have hτ_eq : Matrix.reindex e e τ = τ' := by
      ext p q; simp [τ, Matrix.reindex_apply, Matrix.submatrix_apply]
    have hτ_sep : IsSeparable τ := by
      rcases hτ'_sep with ⟨k, q, a', b', hq_nn, hq_sum, ha'_u, hb'_u, hsum'⟩
      refine ⟨k, q, fun j x => a' j (eA x), fun j y => b' j (eB y), hq_nn, hq_sum,
        fun j => ?_, fun j => ?_, ?_⟩
      · exact (eA.sum_comp (fun x => ‖a' j x‖ ^ 2)).trans (ha'_u j)
      · exact (eB.sum_comp (fun y => ‖b' j y‖ ^ 2)).trans (hb'_u j)
      · ext p r
        have h := congrFun (congrFun hsum' (e p)) (e r)
        simpa [τ, e, pureProj, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sum_apply,
          Matrix.smul_apply] using h
    refine ⟨τ, hτ_sep, ?_⟩
    rw [← hτ_eq, hfid τ (cr_isHermitian_of_isSeparable hτ_sep)]
  · rintro ⟨τ, hτ_sep, rfl⟩
    let τ' : Matrix (α' × β') (α' × β') ℂ := Matrix.reindex e e τ
    have hτ'_sep : IsSeparable τ' := by
      rcases hτ_sep with ⟨k, q, a, b, hq_nn, hq_sum, ha_u, hb_u, hsum⟩
      refine ⟨k, q, fun j x => a j (eA.symm x), fun j y => b j (eB.symm y), hq_nn, hq_sum,
        fun j => ?_, fun j => ?_, ?_⟩
      · exact (eA.symm.sum_comp (fun x => ‖a j x‖ ^ 2)).trans (ha_u j)
      · exact (eB.symm.sum_comp (fun y => ‖b j y‖ ^ 2)).trans (hb_u j)
      · ext p r
        have h := congrFun (congrFun hsum (e.symm p)) (e.symm r)
        simpa [τ', e, pureProj, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sum_apply,
          Matrix.smul_apply] using h
    exact ⟨τ', hτ'_sep, (hfid τ (cr_isHermitian_of_isSeparable hτ_sep)).symm⟩

/-- Input-reindexing invariance of `nuR` and `nuInfty`. -/
private lemma cr_nuR_input_reindex {α α' β γ : Type*}
    [Fintype α] [Fintype α'] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq α'] [DecidableEq β] [DecidableEq γ]
    (e : α ≃ α') (r : ℝ) (V : Matrix (β × γ) α ℂ) :
    nuR r (fun p a' => V p (e.symm a')) = nuR r V := by
  let V' : Matrix (β × γ) α' ℂ := fun p a' => V p (e.symm a')
  have hcp : ∀ (ψ : α → ℂ), cpApply V' (pureProj (fun a' => ψ (e.symm a'))) = cpApply V (pureProj ψ) := by
    intro ψ
    ext b1 b2
    simp only [cpApply, ptraceR, pureProj, V', Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun a2 _ => ?_
    congr 1
    · change ∑ a1' : α', V (b1, c) (e.symm a1') * (ψ (e.symm a1') * star (ψ (e.symm (e a2)))) = _
      rw [← e.sum_comp]
      simp
    · change star (V (b2, c) (e.symm (e a2))) = star (V (b2, c) a2)
      rw [Equiv.symm_apply_apply]
  unfold nuR
  congr 1; ext u
  constructor
  · rintro ⟨ψ', hψ', rfl⟩
    let ψ : α → ℂ := fun a => ψ' (e a)
    have hψ : isUnitVec ψ := (e.sum_comp (fun a' => ‖ψ' a'‖ ^ 2)).trans hψ'
    have hψ'_eq : ψ' = fun a' => ψ (e.symm a') := by ext a'; simp [ψ]
    exact ⟨ψ, hψ, by rw [hψ'_eq, hcp ψ]⟩
  · rintro ⟨ψ, hψ, rfl⟩
    let ψ' : α' → ℂ := fun a' => ψ (e.symm a')
    have hψ' : isUnitVec ψ' := (e.symm.sum_comp (fun a => ‖ψ a‖ ^ 2)).trans hψ
    exact ⟨ψ', hψ', by rw [hcp ψ]⟩

private lemma cr_nuInfty_input_reindex {α α' β γ : Type*}
    [Fintype α] [Fintype α'] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq α'] [DecidableEq β] [DecidableEq γ]
    (e : α ≃ α') (V : Matrix (β × γ) α ℂ) :
    nuInfty (fun p a' => V p (e.symm a')) = nuInfty V := by
  let V' : Matrix (β × γ) α' ℂ := fun p a' => V p (e.symm a')
  have hcp : ∀ (ψ : α → ℂ), cpApply V' (pureProj (fun a' => ψ (e.symm a'))) = cpApply V (pureProj ψ) := by
    intro ψ
    ext b1 b2
    simp only [cpApply, ptraceR, pureProj, V', Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun a2 _ => ?_
    congr 1
    · change ∑ a1' : α', V (b1, c) (e.symm a1') * (ψ (e.symm a1') * star (ψ (e.symm (e a2)))) = _
      rw [← e.sum_comp]
      simp
    · change star (V (b2, c) (e.symm (e a2))) = star (V (b2, c) a2)
      rw [Equiv.symm_apply_apply]
  unfold nuInfty
  congr 1; ext u
  constructor
  · rintro ⟨ψ', hψ', rfl⟩
    let ψ : α → ℂ := fun a => ψ' (e a)
    have hψ : isUnitVec ψ := (e.sum_comp (fun a' => ‖ψ' a'‖ ^ 2)).trans hψ'
    have hψ'_eq : ψ' = fun a' => ψ (e.symm a') := by ext a'; simp [ψ]
    exact ⟨ψ, hψ, by rw [hψ'_eq, hcp ψ]⟩
  · rintro ⟨ψ, hψ, rfl⟩
    let ψ' : α' → ℂ := fun a' => ψ (e.symm a')
    have hψ' : isUnitVec ψ' := (e.symm.sum_comp (fun a => ‖ψ a‖ ^ 2)).trans hψ
    exact ⟨ψ', hψ', by rw [hcp ψ]⟩

/-- Lower bound `L_r(ρ) * L_r(σ) ≤ L_r(ρ ⊗ σ)` by tensoring pure decompositions. -/
private lemma cr_concaveRoofL_supermult {dA dB dA' dB' : ℕ} {r : ℝ} (hr : 1 ≤ r)
    {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    {σ : Matrix (Fin dA' × Fin dB') (Fin dA' × Fin dB') ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    concaveRoofL r ρ * concaveRoofL r σ ≤ concaveRoofL r (bipartiteTensor ρ σ) := by
  have hpair : ∀ (k1 k2 : ℕ) (t1 : Fin k1 → ℝ) (t2 : Fin k2 → ℝ)
      (ψ1 : Fin k1 → Fin dA × Fin dB → ℂ) (ψ2 : Fin k2 → Fin dA' × Fin dB' → ℂ),
      IsPureDecomp ρ k1 t1 ψ1 → IsPureDecomp σ k2 t2 ψ2 →
      (∑ j1 : Fin k1, t1 j1 * schattenNorm r (ptraceR (pureProj (ψ1 j1)))) *
      (∑ j2 : Fin k2, t2 j2 * schattenNorm r (ptraceR (pureProj (ψ2 j2)))) ≤
      concaveRoofL r (bipartiteTensor ρ σ) := by
    intro k1 k2 t1 t2 ψ1 ψ2 ⟨ht1_nn, ht1_sum, hψ1_u, hdec1⟩ ⟨ht2_nn, ht2_sum, hψ2_u, hdec2⟩
    let t : Fin (k1 * k2) → ℝ := fun j =>
      t1 (finProdFinEquiv.symm j).1 * t2 (finProdFinEquiv.symm j).2
    let ψ : Fin (k1 * k2) → (Fin dA × Fin dA') × (Fin dB × Fin dB') → ℂ := fun j p =>
      ψ1 (finProdFinEquiv.symm j).1 (p.1.1, p.2.1) * ψ2 (finProdFinEquiv.symm j).2 (p.1.2, p.2.2)
    have hdec : IsPureDecomp (bipartiteTensor ρ σ) (k1 * k2) t ψ := by
      refine ⟨fun j => mul_nonneg (ht1_nn _) (ht2_nn _), ?_, fun j => ?_, ?_⟩
      · rw [← finProdFinEquiv.sum_comp]
        simp only [t, Equiv.symm_apply_apply, Fintype.sum_prod_type, ← Finset.mul_sum,
          ht1_sum, ht2_sum, mul_one]
      · unfold isUnitVec
        let e := regroupEquiv (Fin dA) (Fin dA') (Fin dB) (Fin dB')
        rw [← e.symm.sum_comp]
        simp only [ψ, e, regroupEquiv, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type, norm_mul,
          mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
        have h1 : ∑ a : Fin dA, ∑ b : Fin dB, ‖ψ1 (finProdFinEquiv.symm j).1 (a, b)‖ ^ 2 = 1 := by
          simpa [isUnitVec, Fintype.sum_prod_type] using hψ1_u (finProdFinEquiv.symm j).1
        have h2 : ∑ a' : Fin dA', ∑ b' : Fin dB', ‖ψ2 (finProdFinEquiv.symm j).2 (a', b')‖ ^ 2 = 1 := by
          simpa [isUnitVec, Fintype.sum_prod_type] using hψ2_u (finProdFinEquiv.symm j).2
        rw [h2, mul_one]
        simpa [← Finset.sum_mul] using h1
      · ext p q
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, bipartiteTensor]
        rw [← finProdFinEquiv.sum_comp]
        simp only [t, ψ, pureProj, Equiv.symm_apply_apply, Fintype.sum_prod_type, star_mul',
          Complex.ofReal_mul]
        have h1 := congrFun (congrFun hdec1 (p.1.1, p.2.1)) (q.1.1, q.2.1)
        have h2 := congrFun (congrFun hdec2 (p.1.2, p.2.2)) (q.1.2, q.2.2)
        simp only [Matrix.sum_apply, Matrix.smul_apply, pureProj, smul_eq_mul] at h1 h2
        rw [← h1, ← h2, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j1 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j2 _ => by ring
    have hptr : ∀ j : Fin (k1 * k2),
        ptraceR (pureProj (ψ j)) =
          Matrix.kronecker (ptraceR (pureProj (ψ1 (finProdFinEquiv.symm j).1)))
            (ptraceR (pureProj (ψ2 (finProdFinEquiv.symm j).2))) := by
      intro j
      ext a1 a2
      simp only [ptraceR, pureProj, ψ, Matrix.kronecker, Matrix.kroneckerMap_apply,
        Fintype.sum_prod_type, star_mul', Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b2 _ => Finset.sum_congr rfl fun b1 _ => by ring
    have hsum_eq :
        ∑ j : Fin (k1 * k2), t j * schattenNorm r (ptraceR (pureProj (ψ j))) =
        (∑ j1 : Fin k1, t1 j1 * schattenNorm r (ptraceR (pureProj (ψ1 j1)))) *
        (∑ j2 : Fin k2, t2 j2 * schattenNorm r (ptraceR (pureProj (ψ2 j2)))) := by
      rw [← finProdFinEquiv.sum_comp]
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j2 _ => ?_
      have hj := hptr (finProdFinEquiv (j1, j2))
      simp only [Equiv.symm_apply_apply] at hj
      rw [hj, schattenNorm_kronecker_psd
        (ptraceR_posSemidef (pureProj_posSemidef (ψ1 j1)))
        (ptraceR_posSemidef (pureProj_posSemidef (ψ2 j2))) hr]
      simp only [t, Equiv.symm_apply_apply]
      ring
    rw [← hsum_eq]
    exact le_csSup (cr_concaveRoofL_bddAbove hr (bipartiteTensor ρ σ)) ⟨k1 * k2, t, ψ, hdec, rfl⟩
  have hpos_ρ := cr_concaveRoofL_pos hr hρ
  have hstep1 : ∀ (k2 : ℕ) (t2 : Fin k2 → ℝ) (ψ2 : Fin k2 → Fin dA' × Fin dB' → ℂ),
      IsPureDecomp σ k2 t2 ψ2 →
      concaveRoofL r ρ * (∑ j2 : Fin k2, t2 j2 * schattenNorm r (ptraceR (pureProj (ψ2 j2)))) ≤
      concaveRoofL r (bipartiteTensor ρ σ) := by
    intro k2 t2 ψ2 hdec2
    set c2 := ∑ j2 : Fin k2, t2 j2 * schattenNorm r (ptraceR (pureProj (ψ2 j2)))
    have hc2_nn : 0 ≤ c2 := Finset.sum_nonneg fun j2 _ =>
      mul_nonneg (hdec2.1 j2) (schattenNorm_nonneg r (ptraceR (pureProj (ψ2 j2))))
    by_cases hc2_0 : c2 = 0
    · rw [hc2_0, mul_zero]
      exact le_of_lt (cr_concaveRoofL_pos hr (bipartiteTensor_isDensityMatrix hρ hσ))
    · have hc2_pos : 0 < c2 := lt_of_le_of_ne hc2_nn (Ne.symm hc2_0)
      rw [← le_div_iff₀ hc2_pos]
      refine csSup_le (cr_concaveRoofL_nonempty hρ) ?_
      rintro v ⟨k1, t1, ψ1, hdec1, rfl⟩
      rw [le_div_iff₀ hc2_pos]
      exact hpair k1 k2 t1 t2 ψ1 ψ2 hdec1 hdec2
  rw [mul_comm, ← le_div_iff₀ hpos_ρ]
  refine csSup_le (cr_concaveRoofL_nonempty hσ) ?_
  rintro v ⟨k2, t2, ψ2, hdec2, rfl⟩
  rw [le_div_iff₀ hpos_ρ, mul_comm]
  exact hstep1 k2 t2 ψ2 hdec2

/-- Lower bound `L_∞(ρ) * L_∞(σ) ≤ L_∞(ρ ⊗ σ)` by tensoring pure decompositions. -/
private lemma cr_concaveRoofLInfty_supermult {dA dB dA' dB' : ℕ}
    {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    {σ : Matrix (Fin dA' × Fin dB') (Fin dA' × Fin dB') ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    concaveRoofLInfty ρ * concaveRoofLInfty σ ≤ concaveRoofLInfty (bipartiteTensor ρ σ) := by
  have hpair : ∀ (k1 k2 : ℕ) (t1 : Fin k1 → ℝ) (t2 : Fin k2 → ℝ)
      (ψ1 : Fin k1 → Fin dA × Fin dB → ℂ) (ψ2 : Fin k2 → Fin dA' × Fin dB' → ℂ),
      IsPureDecomp ρ k1 t1 ψ1 → IsPureDecomp σ k2 t2 ψ2 →
      (∑ j1 : Fin k1, t1 j1 * schattenInftyNorm (ptraceR (pureProj (ψ1 j1)))) *
      (∑ j2 : Fin k2, t2 j2 * schattenInftyNorm (ptraceR (pureProj (ψ2 j2)))) ≤
      concaveRoofLInfty (bipartiteTensor ρ σ) := by
    intro k1 k2 t1 t2 ψ1 ψ2 ⟨ht1_nn, ht1_sum, hψ1_u, hdec1⟩ ⟨ht2_nn, ht2_sum, hψ2_u, hdec2⟩
    let t : Fin (k1 * k2) → ℝ := fun j =>
      t1 (finProdFinEquiv.symm j).1 * t2 (finProdFinEquiv.symm j).2
    let ψ : Fin (k1 * k2) → (Fin dA × Fin dA') × (Fin dB × Fin dB') → ℂ := fun j p =>
      ψ1 (finProdFinEquiv.symm j).1 (p.1.1, p.2.1) * ψ2 (finProdFinEquiv.symm j).2 (p.1.2, p.2.2)
    have hdec : IsPureDecomp (bipartiteTensor ρ σ) (k1 * k2) t ψ := by
      refine ⟨fun j => mul_nonneg (ht1_nn _) (ht2_nn _), ?_, fun j => ?_, ?_⟩
      · rw [← finProdFinEquiv.sum_comp]
        simp only [t, Equiv.symm_apply_apply, Fintype.sum_prod_type, ← Finset.mul_sum,
          ht1_sum, ht2_sum, mul_one]
      · unfold isUnitVec
        let e := regroupEquiv (Fin dA) (Fin dA') (Fin dB) (Fin dB')
        rw [← e.symm.sum_comp]
        simp only [ψ, e, regroupEquiv, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type, norm_mul,
          mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
        have h1 : ∑ a : Fin dA, ∑ b : Fin dB, ‖ψ1 (finProdFinEquiv.symm j).1 (a, b)‖ ^ 2 = 1 := by
          simpa [isUnitVec, Fintype.sum_prod_type] using hψ1_u (finProdFinEquiv.symm j).1
        have h2 : ∑ a' : Fin dA', ∑ b' : Fin dB', ‖ψ2 (finProdFinEquiv.symm j).2 (a', b')‖ ^ 2 = 1 := by
          simpa [isUnitVec, Fintype.sum_prod_type] using hψ2_u (finProdFinEquiv.symm j).2
        rw [h2, mul_one]
        simpa [← Finset.sum_mul] using h1
      · ext p q
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, bipartiteTensor]
        rw [← finProdFinEquiv.sum_comp]
        simp only [t, ψ, pureProj, Equiv.symm_apply_apply, Fintype.sum_prod_type, star_mul',
          Complex.ofReal_mul]
        have h1 := congrFun (congrFun hdec1 (p.1.1, p.2.1)) (q.1.1, q.2.1)
        have h2 := congrFun (congrFun hdec2 (p.1.2, p.2.2)) (q.1.2, q.2.2)
        simp only [Matrix.sum_apply, Matrix.smul_apply, pureProj, smul_eq_mul] at h1 h2
        rw [← h1, ← h2, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j1 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j2 _ => by ring
    have hptr : ∀ j : Fin (k1 * k2),
        ptraceR (pureProj (ψ j)) =
          Matrix.kronecker (ptraceR (pureProj (ψ1 (finProdFinEquiv.symm j).1)))
            (ptraceR (pureProj (ψ2 (finProdFinEquiv.symm j).2))) := by
      intro j
      ext a1 a2
      simp only [ptraceR, pureProj, ψ, Matrix.kronecker, Matrix.kroneckerMap_apply,
        Fintype.sum_prod_type, star_mul', Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b2 _ => Finset.sum_congr rfl fun b1 _ => by ring
    have hsum_eq :
        ∑ j : Fin (k1 * k2), t j * schattenInftyNorm (ptraceR (pureProj (ψ j))) =
        (∑ j1 : Fin k1, t1 j1 * schattenInftyNorm (ptraceR (pureProj (ψ1 j1)))) *
        (∑ j2 : Fin k2, t2 j2 * schattenInftyNorm (ptraceR (pureProj (ψ2 j2)))) := by
      rw [← finProdFinEquiv.sum_comp]
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j2 _ => ?_
      have hj := hptr (finProdFinEquiv (j1, j2))
      simp only [Equiv.symm_apply_apply] at hj
      rw [hj, schattenInftyNorm_kronecker_psd
        (ptraceR_posSemidef (pureProj_posSemidef (ψ1 j1)))
        (ptraceR_posSemidef (pureProj_posSemidef (ψ2 j2)))]
      simp only [t, Equiv.symm_apply_apply]
      ring
    rw [← hsum_eq]
    exact le_csSup (cr_concaveRoofLInfty_bddAbove (bipartiteTensor ρ σ)) ⟨k1 * k2, t, ψ, hdec, rfl⟩
  have hpos_ρ := cr_concaveRoofLInfty_pos hρ
  have hstep1 : ∀ (k2 : ℕ) (t2 : Fin k2 → ℝ) (ψ2 : Fin k2 → Fin dA' × Fin dB' → ℂ),
      IsPureDecomp σ k2 t2 ψ2 →
      concaveRoofLInfty ρ * (∑ j2 : Fin k2, t2 j2 * schattenInftyNorm (ptraceR (pureProj (ψ2 j2)))) ≤
      concaveRoofLInfty (bipartiteTensor ρ σ) := by
    intro k2 t2 ψ2 hdec2
    set c2 := ∑ j2 : Fin k2, t2 j2 * schattenInftyNorm (ptraceR (pureProj (ψ2 j2)))
    have hc2_nn : 0 ≤ c2 := Finset.sum_nonneg fun j2 _ =>
      mul_nonneg (hdec2.1 j2) (schattenInftyNorm_nonneg (ptraceR (pureProj (ψ2 j2))))
    by_cases hc2_0 : c2 = 0
    · rw [hc2_0, mul_zero]
      exact le_of_lt (cr_concaveRoofLInfty_pos (bipartiteTensor_isDensityMatrix hρ hσ))
    · have hc2_pos : 0 < c2 := lt_of_le_of_ne hc2_nn (Ne.symm hc2_0)
      rw [← le_div_iff₀ hc2_pos]
      refine csSup_le (cr_concaveRoofLInfty_nonempty hρ) ?_
      rintro v ⟨k1, t1, ψ1, hdec1, rfl⟩
      rw [le_div_iff₀ hc2_pos]
      exact hpair k1 k2 t1 t2 ψ1 ψ2 hdec1 hdec2
  rw [mul_comm, ← le_div_iff₀ hpos_ρ]
  refine csSup_le (cr_concaveRoofLInfty_nonempty hσ) ?_
  rintro v ⟨k2, t2, ψ2, hdec2, rfl⟩
  rw [le_div_iff₀ hpos_ρ, mul_comm]
  exact hstep1 k2 t2 ψ2 hdec2

/-- Identity matrix `1` is always feasible in the dual of `L_r` and `L_∞`. -/
private lemma cr_one_feasible_L {dA dB : ℕ} {r : ℝ} (hr : 1 ≤ r) (z : Fin dA × Fin dB → ℂ) :
    schattenNorm r (ptraceR (pureProj z)) ≤ (star z ⬝ᵥ ((1 : Matrix _ _ ℂ) *ᵥ z)).re := by
  have hle := schattenNorm_le_trace_re (ptraceR_posSemidef (pureProj_posSemidef z)) hr
  rw [ptraceR_trace, pureProj_trace, Complex.ofReal_re] at hle
  have hq : (star z ⬝ᵥ ((1 : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) *ᵥ z)).re =
      ∑ p : Fin dA × Fin dB, ‖z p‖ ^ 2 := by
    simp only [Matrix.one_mulVec, dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hq]
  exact hle

private lemma cr_one_feasible_LInfty {dA dB : ℕ} (z : Fin dA × Fin dB → ℂ) :
    schattenInftyNorm (ptraceR (pureProj z)) ≤ (star z ⬝ᵥ ((1 : Matrix _ _ ℂ) *ᵥ z)).re := by
  have hle := schattenInftyNorm_le_trace_re (ptraceR_posSemidef (pureProj_posSemidef z))
  rw [ptraceR_trace, pureProj_trace, Complex.ofReal_re] at hle
  have hq : (star z ⬝ᵥ ((1 : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) *ᵥ z)).re =
      ∑ p : Fin dA × Fin dB, ‖z p‖ ^ 2 := by
    simp only [Matrix.one_mulVec, dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hq]
  exact hle

/-- Upper bound `L_r(ρ ⊗ σ) ≤ L_r(ρ) * L_r(σ)` via Lemma 7.1 duality and Theorem 1.2. -/
private lemma cr_concaveRoofL_submult (hVuong : VuongTwoRowCompression)
    {dA dB dA' dB' : ℕ} {r : ℝ} (hr : 1 ≤ r) (hdA : dA ≤ 2)
    {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    {σ : Matrix (Fin dA' × Fin dB') (Fin dA' × Fin dB') ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    concaveRoofL r (bipartiteTensorFin ρ σ) ≤ concaveRoofL r ρ * concaveRoofL r σ := by
  have hdual1 := sec7_concave_roof_duality_and_fidelity.1 dA dB r ρ hr hρ
  have hdual2 := sec7_concave_roof_duality_and_fidelity.1 dA' dB' r σ hr hσ
  have hdual12 := sec7_concave_roof_duality_and_fidelity.1 (dA * dA') (dB * dB') r
    (bipartiteTensorFin ρ σ) hr (bipartiteTensorFin_isDensityMatrix hρ hσ)
  let e12 : (Fin dA × Fin dB) × (Fin dA' × Fin dB') ≃ Fin (dA * dA') × Fin (dB * dB') :=
    (regroupEquiv (Fin dA) (Fin dA') (Fin dB) (Fin dB')).symm.trans
      (finProdFinEquiv.prodCongr finProdFinEquiv)
  have hbtf_eq : ∀ (A : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
      (B : Matrix (Fin dA' × Fin dB') (Fin dA' × Fin dB') ℂ),
      bipartiteTensorFin A B = Matrix.reindex e12 e12 (Matrix.kronecker A B) := by
    intro A B
    rw [bipartiteTensorFin_eq_reindex, bipartiteTensor_eq_reindex_kronecker]
    ext p q
    simp [e12, regroupEquiv, Matrix.reindex_apply, Matrix.submatrix_apply]
  have hbdd12 : BddBelow { u : ℝ | ∃ H : Matrix (Fin (dA * dA') × Fin (dB * dB'))
      (Fin (dA * dA') × Fin (dB * dB')) ℂ,
      H.IsHermitian ∧
      (∀ z : Fin (dA * dA') × Fin (dB * dB') → ℂ,
        schattenNorm r (ptraceR (pureProj z)) ≤ (star z ⬝ᵥ (H *ᵥ z)).re) ∧
      u = (H * bipartiteTensorFin ρ σ).trace.re } := by
    refine ⟨0, ?_⟩
    rintro u ⟨H, hH_herm, hH_feas, rfl⟩
    exact cr_trace_re_mul_nonneg_of_posDef (hdual12.2.1 H hH_herm hH_feas).1
      (bipartiteTensorFin_isDensityMatrix hρ hσ).1
  have hpair : ∀ (H1 : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
      (H2 : Matrix (Fin dA' × Fin dB') (Fin dA' × Fin dB') ℂ),
      H1.IsHermitian →
      (∀ z : Fin dA × Fin dB → ℂ, schattenNorm r (ptraceR (pureProj z)) ≤ (star z ⬝ᵥ (H1 *ᵥ z)).re) →
      H2.IsHermitian →
      (∀ z : Fin dA' × Fin dB' → ℂ, schattenNorm r (ptraceR (pureProj z)) ≤ (star z ⬝ᵥ (H2 *ᵥ z)).re) →
      concaveRoofL r (bipartiteTensorFin ρ σ) ≤ (H1 * ρ).trace.re * (H2 * σ).trace.re := by
    intro H1 H2 hH1_herm hH1_feas hH2_herm hH2_feas
    have ⟨hH1_pd, hnu1⟩ := hdual1.2.1 H1 hH1_herm hH1_feas
    have ⟨hH2_pd, hnu2⟩ := hdual2.2.1 H2 hH2_herm hH2_feas
    let H12 : Matrix (Fin (dA * dA') × Fin (dB * dB')) (Fin (dA * dA') × Fin (dB * dB')) ℂ :=
      bipartiteTensorFin H1 H2
    have hH12_pd : H12.PosDef := by
      dsimp only [H12]; rw [hbtf_eq]
      exact sr_posDef_reindex e12 (sr_posDef_kronecker hH1_pd hH2_pd)
    have hdual_eq : dualFilterStinespring H12 =
        Matrix.reindex e12 e12
          (Matrix.kronecker (dualFilterStinespring H1) (dualFilterStinespring H2)) := by
      unfold dualFilterStinespring
      dsimp only [H12]
      rw [hbtf_eq, sr_psdPower_reindex e12 (kronecker_posSemidef hH1_pd.posSemidef hH2_pd.posSemidef).isHermitian,
        sr_psdPower_kronecker hH1_pd.posSemidef hH2_pd.posSemidef]
    let V1 : Matrix (Fin dA × Fin dB) (Fin (dA * dB)) ℂ :=
      fun p a => dualFilterStinespring H1 p (finProdFinEquiv.symm a)
    let V2 : Matrix (Fin dA' × Fin dB') (Fin (dA' * dB')) ℂ :=
      fun p a => dualFilterStinespring H2 p (finProdFinEquiv.symm a)
    have hnuV1 : nuR r V1 = nuR r (dualFilterStinespring H1) :=
      cr_nuR_input_reindex finProdFinEquiv r (dualFilterStinespring H1)
    have hnuV2 : nuR r V2 = nuR r (dualFilterStinespring H2) :=
      cr_nuR_input_reindex finProdFinEquiv r (dualFilterStinespring H2)
    let eIn : (Fin (dA * dA') × Fin (dB * dB')) ≃ Fin ((dA * dB) * (dA' * dB')) :=
      e12.symm.trans ((finProdFinEquiv.prodCongr finProdFinEquiv).trans finProdFinEquiv)
    have hV12_eq : cpTensorFin V1 V2 = fun p a' => dualFilterStinespring H12 p (eIn.symm a') := by
      ext p a'
      rw [hdual_eq]
      simp only [cpTensorFin, V1, V2, eIn, e12, regroupEquiv, Matrix.reindex_apply,
        Matrix.submatrix_apply, Matrix.kronecker, Matrix.kroneckerMap_apply, Equiv.symm_trans_apply,
        Equiv.symm_symm, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd,
        Equiv.coe_fn_mk, Equiv.symm_apply_apply]
    have hnu12 : nuR r (dualFilterStinespring H12) ≤ 1 := by
      rw [← cr_nuR_input_reindex eIn r (dualFilterStinespring H12), ← hV12_eq]
      have hmult := ((thm2_all_order_schatten_multiplicativity hVuong
        (dA * dB) dA dB (dA' * dB') dA' dB' V1 V2 (Or.inl hdA)).1 r hr).2
      rw [hmult, hnuV1, hnuV2]
      calc nuR r (dualFilterStinespring H1) * nuR r (dualFilterStinespring H2)
          ≤ 1 * 1 := mul_le_mul hnu1 hnu2 (nuR_nonneg hr _) zero_le_one
        _ = 1 := one_mul 1
    have hH12_feas := hdual12.2.2 H12 hH12_pd hnu12
    have htr12 : (H12 * bipartiteTensorFin ρ σ).trace.re = (H1 * ρ).trace.re * (H2 * σ).trace.re := by
      have hmul : H12 * bipartiteTensorFin ρ σ =
          Matrix.reindex e12 e12 (Matrix.kronecker (H1 * ρ) (H2 * σ)) := by
        dsimp only [H12]
        rw [hbtf_eq H1 H2, hbtf_eq ρ σ, ← sr_reindex_mul, sr_kronecker_mul]
      rw [hmul, reindex_trace, sr_trace_kronecker, Complex.mul_re,
        cr_trace_mul_im_zero_of_hermitian hH1_herm hρ.1.isHermitian,
        cr_trace_mul_im_zero_of_hermitian hH2_herm hσ.1.isHermitian]
      ring
    rw [hdual12.1, ← htr12]
    exact csInf_le hbdd12 ⟨H12, hH12_pd.isHermitian, hH12_feas, rfl⟩
  have hne1 : { u : ℝ | ∃ H1 : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ,
      H1.IsHermitian ∧
      (∀ z : Fin dA × Fin dB → ℂ, schattenNorm r (ptraceR (pureProj z)) ≤ (star z ⬝ᵥ (H1 *ᵥ z)).re) ∧
      u = (H1 * ρ).trace.re }.Nonempty :=
    ⟨_, 1, Matrix.isHermitian_one, cr_one_feasible_L hr, rfl⟩
  have hne2 : { u : ℝ | ∃ H2 : Matrix (Fin dA' × Fin dB') (Fin dA' × Fin dB') ℂ,
      H2.IsHermitian ∧
      (∀ z : Fin dA' × Fin dB' → ℂ, schattenNorm r (ptraceR (pureProj z)) ≤ (star z ⬝ᵥ (H2 *ᵥ z)).re) ∧
      u = (H2 * σ).trace.re }.Nonempty :=
    ⟨_, 1, Matrix.isHermitian_one, cr_one_feasible_L hr, rfl⟩
  have hpos_ρ := cr_concaveRoofL_pos hr hρ
  have hpos_σ := cr_concaveRoofL_pos hr hσ
  have hstep1 : ∀ (H2 : Matrix (Fin dA' × Fin dB') (Fin dA' × Fin dB') ℂ),
      H2.IsHermitian →
      (∀ z : Fin dA' × Fin dB' → ℂ, schattenNorm r (ptraceR (pureProj z)) ≤ (star z ⬝ᵥ (H2 *ᵥ z)).re) →
      concaveRoofL r (bipartiteTensorFin ρ σ) ≤ concaveRoofL r ρ * (H2 * σ).trace.re := by
    intro H2 hH2_herm hH2_feas
    have hH2_ge : concaveRoofL r σ ≤ (H2 * σ).trace.re := by
      have hbdd2 : BddBelow { u : ℝ | ∃ H : Matrix (Fin dA' × Fin dB') (Fin dA' × Fin dB') ℂ,
          H.IsHermitian ∧
          (∀ z : Fin dA' × Fin dB' → ℂ,
            schattenNorm r (ptraceR (pureProj z)) ≤ (star z ⬝ᵥ (H *ᵥ z)).re) ∧
          u = (H * σ).trace.re } := by
        refine ⟨0, ?_⟩
        rintro u ⟨H, hH_herm, hH_feas, rfl⟩
        exact cr_trace_re_mul_nonneg_of_posDef (hdual2.2.1 H hH_herm hH_feas).1 hσ.1
      rw [hdual2.1]
      exact csInf_le hbdd2 ⟨H2, hH2_herm, hH2_feas, rfl⟩
    have hH2_pos : 0 < (H2 * σ).trace.re := lt_of_lt_of_le hpos_σ hH2_ge
    have hdiv : concaveRoofL r (bipartiteTensorFin ρ σ) / (H2 * σ).trace.re ≤ concaveRoofL r ρ := by
      rw [hdual1.1]
      refine le_csInf hne1 ?_
      rintro u ⟨H1, hH1_herm, hH1_feas, rfl⟩
      rw [div_le_iff₀ hH2_pos]
      exact hpair H1 H2 hH1_herm hH1_feas hH2_herm hH2_feas
    exact (div_le_iff₀ hH2_pos).mp hdiv
  have hdiv2 : concaveRoofL r (bipartiteTensorFin ρ σ) / concaveRoofL r ρ ≤ concaveRoofL r σ := by
    rw [hdual2.1]
    refine le_csInf hne2 ?_
    rintro u ⟨H2, hH2_herm, hH2_feas, rfl⟩
    rw [div_le_iff₀ hpos_ρ]
    linarith [hstep1 H2 hH2_herm hH2_feas]
  have hfin := (div_le_iff₀ hpos_ρ).mp hdiv2
  linarith

/-- Upper bound `L_∞(ρ ⊗ σ) ≤ L_∞(ρ) * L_∞(σ)` via Lemma 7.1 duality and Theorem 1.2. -/
private lemma cr_concaveRoofLInfty_submult (hVuong : VuongTwoRowCompression)
    {dA dB dA' dB' : ℕ} (hdA : dA ≤ 2)
    {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    {σ : Matrix (Fin dA' × Fin dB') (Fin dA' × Fin dB') ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    concaveRoofLInfty (bipartiteTensorFin ρ σ) ≤ concaveRoofLInfty ρ * concaveRoofLInfty σ := by
  have hdual1 := sec7_concave_roof_duality_and_fidelity.2.1 dA dB ρ hρ
  have hdual2 := sec7_concave_roof_duality_and_fidelity.2.1 dA' dB' σ hσ
  have hdual12 := sec7_concave_roof_duality_and_fidelity.2.1 (dA * dA') (dB * dB')
    (bipartiteTensorFin ρ σ) (bipartiteTensorFin_isDensityMatrix hρ hσ)
  let e12 : (Fin dA × Fin dB) × (Fin dA' × Fin dB') ≃ Fin (dA * dA') × Fin (dB * dB') :=
    (regroupEquiv (Fin dA) (Fin dA') (Fin dB) (Fin dB')).symm.trans
      (finProdFinEquiv.prodCongr finProdFinEquiv)
  have hbtf_eq : ∀ (A : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
      (B : Matrix (Fin dA' × Fin dB') (Fin dA' × Fin dB') ℂ),
      bipartiteTensorFin A B = Matrix.reindex e12 e12 (Matrix.kronecker A B) := by
    intro A B
    rw [bipartiteTensorFin_eq_reindex, bipartiteTensor_eq_reindex_kronecker]
    ext p q
    simp [e12, regroupEquiv, Matrix.reindex_apply, Matrix.submatrix_apply]
  have hbdd12 : BddBelow { u : ℝ | ∃ H : Matrix (Fin (dA * dA') × Fin (dB * dB'))
      (Fin (dA * dA') × Fin (dB * dB')) ℂ,
      H.IsHermitian ∧
      (∀ z : Fin (dA * dA') × Fin (dB * dB') → ℂ,
        schattenInftyNorm (ptraceR (pureProj z)) ≤ (star z ⬝ᵥ (H *ᵥ z)).re) ∧
      u = (H * bipartiteTensorFin ρ σ).trace.re } := by
    refine ⟨0, ?_⟩
    rintro u ⟨H, hH_herm, hH_feas, rfl⟩
    exact cr_trace_re_mul_nonneg_of_posDef (hdual12.2.1 H hH_herm hH_feas).1
      (bipartiteTensorFin_isDensityMatrix hρ hσ).1
  have hpair : ∀ (H1 : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
      (H2 : Matrix (Fin dA' × Fin dB') (Fin dA' × Fin dB') ℂ),
      H1.IsHermitian →
      (∀ z : Fin dA × Fin dB → ℂ, schattenInftyNorm (ptraceR (pureProj z)) ≤ (star z ⬝ᵥ (H1 *ᵥ z)).re) →
      H2.IsHermitian →
      (∀ z : Fin dA' × Fin dB' → ℂ, schattenInftyNorm (ptraceR (pureProj z)) ≤ (star z ⬝ᵥ (H2 *ᵥ z)).re) →
      concaveRoofLInfty (bipartiteTensorFin ρ σ) ≤ (H1 * ρ).trace.re * (H2 * σ).trace.re := by
    intro H1 H2 hH1_herm hH1_feas hH2_herm hH2_feas
    have ⟨hH1_pd, hnu1⟩ := hdual1.2.1 H1 hH1_herm hH1_feas
    have ⟨hH2_pd, hnu2⟩ := hdual2.2.1 H2 hH2_herm hH2_feas
    let H12 : Matrix (Fin (dA * dA') × Fin (dB * dB')) (Fin (dA * dA') × Fin (dB * dB')) ℂ :=
      bipartiteTensorFin H1 H2
    have hH12_pd : H12.PosDef := by
      dsimp only [H12]; rw [hbtf_eq]
      exact sr_posDef_reindex e12 (sr_posDef_kronecker hH1_pd hH2_pd)
    have hdual_eq : dualFilterStinespring H12 =
        Matrix.reindex e12 e12
          (Matrix.kronecker (dualFilterStinespring H1) (dualFilterStinespring H2)) := by
      unfold dualFilterStinespring
      dsimp only [H12]
      rw [hbtf_eq, sr_psdPower_reindex e12 (kronecker_posSemidef hH1_pd.posSemidef hH2_pd.posSemidef).isHermitian,
        sr_psdPower_kronecker hH1_pd.posSemidef hH2_pd.posSemidef]
    let V1 : Matrix (Fin dA × Fin dB) (Fin (dA * dB)) ℂ :=
      fun p a => dualFilterStinespring H1 p (finProdFinEquiv.symm a)
    let V2 : Matrix (Fin dA' × Fin dB') (Fin (dA' * dB')) ℂ :=
      fun p a => dualFilterStinespring H2 p (finProdFinEquiv.symm a)
    have hnuV1 : nuInfty V1 = nuInfty (dualFilterStinespring H1) :=
      cr_nuInfty_input_reindex finProdFinEquiv (dualFilterStinespring H1)
    have hnuV2 : nuInfty V2 = nuInfty (dualFilterStinespring H2) :=
      cr_nuInfty_input_reindex finProdFinEquiv (dualFilterStinespring H2)
    let eIn : (Fin (dA * dA') × Fin (dB * dB')) ≃ Fin ((dA * dB) * (dA' * dB')) :=
      e12.symm.trans ((finProdFinEquiv.prodCongr finProdFinEquiv).trans finProdFinEquiv)
    have hV12_eq : cpTensorFin V1 V2 = fun p a' => dualFilterStinespring H12 p (eIn.symm a') := by
      ext p a'
      rw [hdual_eq]
      simp only [cpTensorFin, V1, V2, eIn, e12, regroupEquiv, Matrix.reindex_apply,
        Matrix.submatrix_apply, Matrix.kronecker, Matrix.kroneckerMap_apply, Equiv.symm_trans_apply,
        Equiv.symm_symm, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd,
        Equiv.coe_fn_mk, Equiv.symm_apply_apply]
    have hnu12 : nuInfty (dualFilterStinespring H12) ≤ 1 := by
      rw [← cr_nuInfty_input_reindex eIn (dualFilterStinespring H12), ← hV12_eq]
      have hmult := (thm2_all_order_schatten_multiplicativity hVuong
        (dA * dB) dA dB (dA' * dB') dA' dB' V1 V2 (Or.inl hdA)).2.1.2
      rw [hmult, hnuV1, hnuV2]
      calc nuInfty (dualFilterStinespring H1) * nuInfty (dualFilterStinespring H2)
          ≤ 1 * 1 := mul_le_mul hnu1 hnu2 (nuInfty_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hH12_feas := hdual12.2.2 H12 hH12_pd hnu12
    have htr12 : (H12 * bipartiteTensorFin ρ σ).trace.re = (H1 * ρ).trace.re * (H2 * σ).trace.re := by
      have hmul : H12 * bipartiteTensorFin ρ σ =
          Matrix.reindex e12 e12 (Matrix.kronecker (H1 * ρ) (H2 * σ)) := by
        dsimp only [H12]
        rw [hbtf_eq H1 H2, hbtf_eq ρ σ, ← sr_reindex_mul, sr_kronecker_mul]
      rw [hmul, reindex_trace, sr_trace_kronecker, Complex.mul_re,
        cr_trace_mul_im_zero_of_hermitian hH1_herm hρ.1.isHermitian,
        cr_trace_mul_im_zero_of_hermitian hH2_herm hσ.1.isHermitian]
      ring
    rw [hdual12.1, ← htr12]
    exact csInf_le hbdd12 ⟨H12, hH12_pd.isHermitian, hH12_feas, rfl⟩
  have hne1 : { u : ℝ | ∃ H1 : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ,
      H1.IsHermitian ∧
      (∀ z : Fin dA × Fin dB → ℂ, schattenInftyNorm (ptraceR (pureProj z)) ≤ (star z ⬝ᵥ (H1 *ᵥ z)).re) ∧
      u = (H1 * ρ).trace.re }.Nonempty :=
    ⟨_, 1, Matrix.isHermitian_one, cr_one_feasible_LInfty, rfl⟩
  have hne2 : { u : ℝ | ∃ H2 : Matrix (Fin dA' × Fin dB') (Fin dA' × Fin dB') ℂ,
      H2.IsHermitian ∧
      (∀ z : Fin dA' × Fin dB' → ℂ, schattenInftyNorm (ptraceR (pureProj z)) ≤ (star z ⬝ᵥ (H2 *ᵥ z)).re) ∧
      u = (H2 * σ).trace.re }.Nonempty :=
    ⟨_, 1, Matrix.isHermitian_one, cr_one_feasible_LInfty, rfl⟩
  have hpos_ρ := cr_concaveRoofLInfty_pos hρ
  have hpos_σ := cr_concaveRoofLInfty_pos hσ
  have hstep1 : ∀ (H2 : Matrix (Fin dA' × Fin dB') (Fin dA' × Fin dB') ℂ),
      H2.IsHermitian →
      (∀ z : Fin dA' × Fin dB' → ℂ, schattenInftyNorm (ptraceR (pureProj z)) ≤ (star z ⬝ᵥ (H2 *ᵥ z)).re) →
      concaveRoofLInfty (bipartiteTensorFin ρ σ) ≤ concaveRoofLInfty ρ * (H2 * σ).trace.re := by
    intro H2 hH2_herm hH2_feas
    have hH2_ge : concaveRoofLInfty σ ≤ (H2 * σ).trace.re := by
      have hbdd2 : BddBelow { u : ℝ | ∃ H : Matrix (Fin dA' × Fin dB') (Fin dA' × Fin dB') ℂ,
          H.IsHermitian ∧
          (∀ z : Fin dA' × Fin dB' → ℂ,
            schattenInftyNorm (ptraceR (pureProj z)) ≤ (star z ⬝ᵥ (H *ᵥ z)).re) ∧
          u = (H * σ).trace.re } := by
        refine ⟨0, ?_⟩
        rintro u ⟨H, hH_herm, hH_feas, rfl⟩
        exact cr_trace_re_mul_nonneg_of_posDef (hdual2.2.1 H hH_herm hH_feas).1 hσ.1
      rw [hdual2.1]
      exact csInf_le hbdd2 ⟨H2, hH2_herm, hH2_feas, rfl⟩
    have hH2_pos : 0 < (H2 * σ).trace.re := lt_of_lt_of_le hpos_σ hH2_ge
    have hdiv : concaveRoofLInfty (bipartiteTensorFin ρ σ) / (H2 * σ).trace.re ≤ concaveRoofLInfty ρ := by
      rw [hdual1.1]
      refine le_csInf hne1 ?_
      rintro u ⟨H1, hH1_herm, hH1_feas, rfl⟩
      rw [div_le_iff₀ hH2_pos]
      exact hpair H1 H2 hH1_herm hH1_feas hH2_herm hH2_feas
    exact (div_le_iff₀ hH2_pos).mp hdiv
  have hdiv2 : concaveRoofLInfty (bipartiteTensorFin ρ σ) / concaveRoofLInfty ρ ≤ concaveRoofLInfty σ := by
    rw [hdual2.1]
    refine le_csInf hne2 ?_
    rintro u ⟨H2, hH2_herm, hH2_feas, rfl⟩
    rw [div_le_iff₀ hpos_ρ]
    linarith [hstep1 H2 hH2_herm hH2_feas]
  have hfin := (div_le_iff₀ hpos_ρ).mp hdiv2
  linarith

private lemma cr_concaveRoofL_bipartiteTensorFin_comm {dA dB dA' dB' : ℕ} {r : ℝ} (hr : 1 ≤ r)
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
    (σ : Matrix (Fin dA' × Fin dB') (Fin dA' × Fin dB') ℂ) :
    concaveRoofL r (bipartiteTensorFin σ ρ) = concaveRoofL r (bipartiteTensorFin ρ σ) := by
  let eA : Fin (dA * dA') ≃ Fin (dA' * dA) :=
    finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans finProdFinEquiv)
  let eB : Fin (dB * dB') ≃ Fin (dB' * dB) :=
    finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans finProdFinEquiv)
  have heq : bipartiteTensorFin σ ρ =
      Matrix.reindex (eA.prodCongr eB) (eA.prodCongr eB) (bipartiteTensorFin ρ σ) := by
    ext p q
    simp only [bipartiteTensorFin, eA, eB, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd,
      Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.prodComm_symm,
      Equiv.symm_apply_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    ring
  rw [heq, cr_concaveRoofL_reindex eA eB hr]

private lemma cr_concaveRoofLInfty_bipartiteTensorFin_comm {dA dB dA' dB' : ℕ}
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
    (σ : Matrix (Fin dA' × Fin dB') (Fin dA' × Fin dB') ℂ) :
    concaveRoofLInfty (bipartiteTensorFin σ ρ) = concaveRoofLInfty (bipartiteTensorFin ρ σ) := by
  let eA : Fin (dA * dA') ≃ Fin (dA' * dA) :=
    finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans finProdFinEquiv)
  let eB : Fin (dB * dB') ≃ Fin (dB' * dB) :=
    finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans finProdFinEquiv)
  have heq : bipartiteTensorFin σ ρ =
      Matrix.reindex (eA.prodCongr eB) (eA.prodCongr eB) (bipartiteTensorFin ρ σ) := by
    ext p q
    simp only [bipartiteTensorFin, eA, eB, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd,
      Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.prodComm_symm,
      Equiv.symm_apply_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    ring
  rw [heq, cr_concaveRoofLInfty_reindex eA eB]

private lemma cr_bipartiteTensorPow_one_eq_reindex {dA dB : ℕ}
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    bipartiteTensorPow ρ 1 =
      Matrix.reindex ((finCongr (pow_one dA).symm).prodCongr (finCongr (pow_one dB).symm))
        ((finCongr (pow_one dA).symm).prodCongr (finCongr (pow_one dB).symm)) ρ := by
  have he1 : ∀ {d : ℕ} (x : Fin (d ^ 1)),
      (@finProdFinEquiv (d ^ 0) d).symm x = (⟨0, by simp⟩, (finCongr (pow_one d).symm).symm x) := by
    intro d x
    apply Prod.ext
    · apply Fin.ext
      have hval := finProdFinEquiv_symm_apply (m := d ^ 0) (n := d) x
      simp only [hval, Fin.divNat, Fin.val_mk]
      exact Nat.div_eq_of_lt (by simpa using x.isLt)
    · apply Fin.ext
      have hval := finProdFinEquiv_symm_apply (m := d ^ 0) (n := d) x
      simp only [hval, Fin.modNat, Fin.val_mk]
      exact Nat.mod_eq_of_lt (by simpa using x.isLt)
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  change bipartiteTensorFin (bipartiteTensorPow ρ 0) ρ (p1, p2) (q1, q2) = _
  simp only [bipartiteTensorFin, bipartiteTensorPow, one_mul, he1,
    Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Prod.map_apply]

end ConcaveRoofHelpers

section ParallelSimCostHelpers

private lemma cr_channelWithRef_isDensityMatrix {dA dB dE dR : ℕ}
    {V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ} (hV : IsCPTP V)
    {ψ : Fin dA × Fin dR → ℂ} (hψ : isUnitVec ψ) :
    IsDensityMatrix (channelWithRef V (pureProj ψ)) := by
  let M : Matrix (Fin dB × Fin dR) (Fin dE) ℂ := fun p e =>
    ∑ a : Fin dA, V (p.1, e) a * ψ (a, p.2)
  have hMM : channelWithRef V (pureProj ψ) = M * Mᴴ := by
    ext p q
    simp only [channelWithRef, pureProj, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun e _ => ?_
    dsimp only [M]
    simp only [star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ => by ring
  refine ⟨by rw [hMM]; exact Matrix.posSemidef_self_mul_conjTranspose M, ?_⟩
  simp only [Matrix.trace, Matrix.diag_apply, channelWithRef, pureProj, Fintype.sum_prod_type]
  have hswap :
      ∑ b : Fin dB, ∑ r : Fin dR, ∑ e : Fin dE, ∑ a1 : Fin dA, ∑ a2 : Fin dA,
        V (b, e) a1 * (ψ (a1, r) * star (ψ (a2, r))) * star (V (b, e) a2) =
      ∑ r : Fin dR, ∑ a1 : Fin dA, ∑ a2 : Fin dA,
        (∑ p : Fin dB × Fin dE, star (V p a2) * V p a1) * (ψ (a1, r) * star (ψ (a2, r))) := by
    simp only [Fintype.sum_prod_type, Finset.sum_mul]
    have hL :
        ∑ b : Fin dB, ∑ r : Fin dR, ∑ e : Fin dE, ∑ a1 : Fin dA, ∑ a2 : Fin dA,
          V (b, e) a1 * (ψ (a1, r) * star (ψ (a2, r))) * star (V (b, e) a2) =
        ∑ t : (((Fin dB × Fin dR) × Fin dE) × Fin dA) × Fin dA,
          V (t.1.1.1.1, t.1.1.2) t.1.2 * (ψ (t.1.2, t.1.1.1.2) * star (ψ (t.2, t.1.1.1.2))) *
            star (V (t.1.1.1.1, t.1.1.2) t.2) := by simp only [Fintype.sum_prod_type]
    have hR :
        ∑ r : Fin dR, ∑ a1 : Fin dA, ∑ a2 : Fin dA, ∑ b : Fin dB, ∑ e : Fin dE,
          star (V (b, e) a2) * V (b, e) a1 * (ψ (a1, r) * star (ψ (a2, r))) =
        ∑ t : (((Fin dR × Fin dA) × Fin dA) × Fin dB) × Fin dE,
          star (V (t.1.2, t.2) t.1.1.2) * V (t.1.2, t.2) t.1.1.1.2 *
            (ψ (t.1.1.1.2, t.1.1.1.1) * star (ψ (t.1.1.2, t.1.1.1.1))) := by
      simp only [Fintype.sum_prod_type]
    rw [hL, hR]
    let e5 : ((((Fin dB × Fin dR) × Fin dE) × Fin dA) × Fin dA) ≃
        ((((Fin dR × Fin dA) × Fin dA) × Fin dB) × Fin dE) :=
      { toFun := fun t => ((((t.1.1.1.2, t.1.2), t.2), t.1.1.1.1), t.1.1.2)
        invFun := fun s => ((((s.1.2, s.1.1.1.1), s.2), s.1.1.1.2), s.1.1.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    refine Fintype.sum_equiv e5 _ _ fun t => by simp [e5]; ring
  rw [hswap]
  have hVentry : ∀ a2 a1 : Fin dA,
      ∑ p : Fin dB × Fin dE, star (V p a2) * V p a1 = if a2 = a1 then 1 else 0 := by
    intro a2 a1
    have h := congrFun (congrFun hV a2) a1
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  simp only [hVentry]
  have hcol : ∑ r : Fin dR, ∑ a1 : Fin dA, ∑ a2 : Fin dA,
      (if a2 = a1 then (1 : ℂ) else 0) * (ψ (a1, r) * star (ψ (a2, r))) =
      ∑ p : Fin dA × Fin dR, ((‖ψ p‖ ^ 2 : ℝ) : ℂ) := by
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single a1]
    · simp only [↓reduceIte, one_mul, Complex.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
    · intro a2 _ ha2; simp [ha2]
    · intro h; exact absurd (Finset.mem_univ a1) h
  rw [hcol, ← Complex.ofReal_sum, hψ, Complex.ofReal_one]

private lemma cr_swap_bipartiteTensorPow {dA dB : ℕ}
    (ω : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) (n : ℕ) :
    bipartiteTensorPow (swapBipartite ω) n = swapBipartite (bipartiteTensorPow ω n) := by
  induction n with
  | zero => ext p q; rfl
  | succ n ih =>
      ext p q
      simp only [bipartiteTensorPow, bipartiteTensorFin, swapBipartite]
      rw [ih]
      rfl

private lemma cr_swapBipartite_isDensityMatrix {dA dB : ℕ}
    {ω : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ} (hω : IsDensityMatrix ω) :
    IsDensityMatrix (swapBipartite ω) := by
  let e : Fin dA × Fin dB ≃ Fin dB × Fin dA := Equiv.prodComm _ _
  have hsw : swapBipartite ω = Matrix.reindex e e ω := by
    ext ⟨p1, p2⟩ ⟨q1, q2⟩
    simp [swapBipartite, e, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [hsw]
  exact ⟨reindex_posSemidef e hω.1, by rw [reindex_trace, hω.2]⟩

private lemma cr_ec_swap (ec : EntanglementCostRegularization) {dA dB : ℕ}
    {ω : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ} (hω : IsDensityMatrix ω) :
    ec.EC (swapBipartite ω) = ec.EC ω := by
  have hlim1 := ec.hEC_reg (swapBipartite ω) (cr_swapBipartite_isDensityMatrix hω)
  have hlim2 := ec.hEC_reg ω hω
  have hfun : (fun n : ℕ => ((n + 1 : ℝ)⁻¹) *
      entanglementOfFormation (bipartiteTensorPow (swapBipartite ω) (n + 1))) =
      (fun n : ℕ => ((n + 1 : ℝ)⁻¹) *
      entanglementOfFormation (bipartiteTensorPow ω (n + 1))) := by
    ext n
    rw [cr_swap_bipartiteTensorPow, entanglementOfFormation_swap]
  rw [hfun] at hlim1
  exact tendsto_nhds_unique hlim1 hlim2

private lemma cr_eof_le_dim {dA dB : ℕ} {ω : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    (hω : IsDensityMatrix ω) :
    entanglementOfFormation ω ≤ (dA : ℝ) := by
  obtain ⟨k, t, ψ, ht_nn, ht_sum, hψ_u, hdec⟩ := exists_pureDecomp_of_isDensityMatrix hω
  refine le_trans (entanglementOfFormation_le_of_isPureDecomp ⟨ht_nn, ht_sum, hψ_u, hdec⟩) ?_
  have hvn_le : ∀ τ : Matrix (Fin dA) (Fin dA) ℂ, IsDensityMatrix τ → vnEntropy τ ≤ (dA : ℝ) := by
    intro τ _
    unfold vnEntropy
    rw [neg_le]
    have hterm : ∀ i : Fin dA, -(1 : ℝ) ≤ xLogx (hermEigenvalues τ i) := by
      intro i
      unfold xLogx
      split_ifs with hle
      · linarith
      · push Not at hle
        have hinv : Real.log ((hermEigenvalues τ i)⁻¹) ≤ (hermEigenvalues τ i)⁻¹ - 1 :=
          Real.log_le_sub_one_of_pos (inv_pos.mpr hle)
        rw [Real.log_inv] at hinv
        have hmul := mul_le_mul_of_nonneg_left hinv (le_of_lt hle)
        have hmul_eq : hermEigenvalues τ i * ((hermEigenvalues τ i)⁻¹ - 1) = 1 - hermEigenvalues τ i := by
          field_simp
        rw [hmul_eq] at hmul
        linarith
    calc -(dA : ℝ) = ∑ _i : Fin dA, -(1 : ℝ) := by simp
      _ ≤ ∑ i : Fin dA, xLogx (hermEigenvalues τ i) := Finset.sum_le_sum fun i _ => hterm i
  calc ∑ j : Fin k, t j * vnEntropy (ptraceR (pureProj (ψ j)))
      ≤ ∑ j : Fin k, t j * (dA : ℝ) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
            (hvn_le _ (ptraceR_isDensityMatrix (pureProj_isDensityMatrix (hψ_u j)))) (ht_nn j)
    _ = (∑ j : Fin k, t j) * (dA : ℝ) := by rw [← Finset.sum_mul]
    _ = (dA : ℝ) := by rw [ht_sum, one_mul]

private lemma cr_maxChannelEoF_bddAbove {dA dB dE : ℕ}
    {V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ} (hV : IsCPTP V) :
    BddAbove { u : ℝ | ∃ ψ : Fin dA × Fin dA → ℂ, isUnitVec ψ ∧
      u = entanglementOfFormation (channelWithRef V (pureProj ψ)) } := by
  refine ⟨(dB : ℝ), ?_⟩
  rintro u ⟨ψ, hψ, rfl⟩
  exact cr_eof_le_dim (cr_channelWithRef_isDensityMatrix hV hψ)

private lemma cr_maxChannelEoF_nonempty {dA dB dE : ℕ} (hdA : 0 < dA)
    (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ) :
    { u : ℝ | ∃ ψ : Fin dA × Fin dA → ℂ, isUnitVec ψ ∧
      u = entanglementOfFormation (channelWithRef V (pureProj ψ)) }.Nonempty := by
  let ψ0 : Fin dA × Fin dA → ℂ := Pi.single (⟨0, hdA⟩, ⟨0, hdA⟩) 1
  have hψ0 : isUnitVec ψ0 := by
    unfold isUnitVec
    rw [Finset.sum_eq_single ((⟨0, hdA⟩, ⟨0, hdA⟩) : Fin dA × Fin dA)]
    · simp [ψ0]
    · intro p _ hp; simp [ψ0, Pi.single_eq_of_ne hp]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact ⟨_, ψ0, hψ0, rfl⟩

private lemma cr_maxChannelEoF_reindex {dA dB dE dA' dB' dE' : ℕ}
    {V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ}
    {V' : Matrix (Fin dB' × Fin dE') (Fin dA') ℂ}
    (hre : IsStinespringReindex V V') :
    maxChannelEoF V' = maxChannelEoF V := by
  obtain ⟨eA, eB, eE, hVeq⟩ := hre
  have hpush : ∀ (ψ : Fin dA × Fin dA → ℂ),
      channelWithRef V' (pureProj (fun p : Fin dA' × Fin dA' => ψ (eA.symm p.1, eA.symm p.2))) =
        Matrix.reindex (eB.prodCongr eA) (eB.prodCongr eA) (channelWithRef V (pureProj ψ)) := by
    intro ψ
    ext p q
    simp only [channelWithRef, pureProj, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, hVeq]
    rw [← eE.sum_comp]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← eA.sum_comp]
    refine Finset.sum_congr rfl fun a1 _ => ?_
    rw [← eA.sum_comp]
    simp
  unfold maxChannelEoF
  congr 1; ext u
  constructor
  · rintro ⟨ψ', hψ', rfl⟩
    let ψ : Fin dA × Fin dA → ℂ := fun p => ψ' (eA p.1, eA p.2)
    have hψ : isUnitVec ψ :=
      ((eA.prodCongr eA).sum_comp (fun p : Fin dA' × Fin dA' => ‖ψ' p‖ ^ 2)).trans hψ'
    have hψ'_eq : ψ' = fun p : Fin dA' × Fin dA' => ψ (eA.symm p.1, eA.symm p.2) := by
      ext p; simp [ψ]
    exact ⟨ψ, hψ, by rw [hψ'_eq, hpush ψ, entanglementOfFormation_reindex eB eA]⟩
  · rintro ⟨ψ, hψ, rfl⟩
    let ψ' : Fin dA' × Fin dA' → ℂ := fun p => ψ (eA.symm p.1, eA.symm p.2)
    have hψ' : isUnitVec ψ' :=
      ((eA.prodCongr eA).symm.sum_comp (fun p : Fin dA × Fin dA => ‖ψ p‖ ^ 2)).trans hψ
    exact ⟨ψ', hψ', by rw [hpush ψ, entanglementOfFormation_reindex eB eA]⟩

private def cr_prodRefVec {dA dC : ℕ}
    (φ1 : Fin dA × Fin dA → ℂ) (φ2 : Fin dC × Fin dC → ℂ) :
    Fin (dA * dC) × Fin (dA * dC) → ℂ :=
  fun p =>
    φ1 ((finProdFinEquiv.symm p.1).1, (finProdFinEquiv.symm p.2).1) *
    φ2 ((finProdFinEquiv.symm p.1).2, (finProdFinEquiv.symm p.2).2)

private lemma cr_prodRefVec_isUnitVec {dA dC : ℕ}
    {φ1 : Fin dA × Fin dA → ℂ} {φ2 : Fin dC × Fin dC → ℂ}
    (h1 : isUnitVec φ1) (h2 : isUnitVec φ2) :
    isUnitVec (cr_prodRefVec φ1 φ2) := by
  unfold isUnitVec cr_prodRefVec
  let e : (Fin dA × Fin dA) × (Fin dC × Fin dC) ≃ Fin (dA * dC) × Fin (dA * dC) :=
    (regroupEquiv (Fin dA) (Fin dC) (Fin dA) (Fin dC)).symm.trans
      (finProdFinEquiv.prodCongr finProdFinEquiv)
  rw [← e.sum_comp]
  simp only [e, regroupEquiv, Equiv.trans_apply, Equiv.coe_fn_symm_mk, Equiv.prodCongr_apply,
    Prod.map_fst, Prod.map_snd, Equiv.symm_apply_apply, Fintype.sum_prod_type, norm_mul,
    mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
  have h1' : ∑ x : Fin dA, ∑ y : Fin dA, ‖φ1 (x, y)‖ ^ 2 = 1 := by
    simpa [isUnitVec, Fintype.sum_prod_type] using h1
  have h2' : ∑ x : Fin dC, ∑ y : Fin dC, ‖φ2 (x, y)‖ ^ 2 = 1 := by
    simpa [isUnitVec, Fintype.sum_prod_type] using h2
  rw [h2', mul_one]
  simpa [← Finset.sum_mul] using h1'

private lemma cr_channelWithRef_cpTensorFin {dA dB dE dC dD dE' : ℕ}
    (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ)
    (W : Matrix (Fin dD × Fin dE') (Fin dC) ℂ)
    (φ1 : Fin dA × Fin dA → ℂ) (φ2 : Fin dC × Fin dC → ℂ) :
    channelWithRef (cpTensorFin V W) (pureProj (cr_prodRefVec φ1 φ2)) =
      bipartiteTensorFin (channelWithRef V (pureProj φ1)) (channelWithRef W (pureProj φ2)) := by
  ext p q
  simp only [channelWithRef, cpTensorFin, bipartiteTensorFin, pureProj, cr_prodRefVec]
  rw [← finProdFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
  have hinner : ∀ (e1 : Fin dE) (e2 : Fin dE'),
      ∑ a1 : Fin (dA * dC), ∑ a2 : Fin (dA * dC),
        V ((finProdFinEquiv.symm p.1).1, e1) (finProdFinEquiv.symm a1).1 *
        W ((finProdFinEquiv.symm p.1).2, e2) (finProdFinEquiv.symm a1).2 *
        (φ1 ((finProdFinEquiv.symm a1).1, (finProdFinEquiv.symm p.2).1) *
         φ2 ((finProdFinEquiv.symm a1).2, (finProdFinEquiv.symm p.2).2) *
         star (φ1 ((finProdFinEquiv.symm a2).1, (finProdFinEquiv.symm q.2).1) *
               φ2 ((finProdFinEquiv.symm a2).2, (finProdFinEquiv.symm q.2).2))) *
        star (V ((finProdFinEquiv.symm q.1).1, e1) (finProdFinEquiv.symm a2).1 *
              W ((finProdFinEquiv.symm q.1).2, e2) (finProdFinEquiv.symm a2).2) =
      (∑ x1 : Fin dA, ∑ y1 : Fin dA,
        V ((finProdFinEquiv.symm p.1).1, e1) x1 *
        (φ1 (x1, (finProdFinEquiv.symm p.2).1) * star (φ1 (y1, (finProdFinEquiv.symm q.2).1))) *
        star (V ((finProdFinEquiv.symm q.1).1, e1) y1)) *
      (∑ x2 : Fin dC, ∑ y2 : Fin dC,
        W ((finProdFinEquiv.symm p.1).2, e2) x2 *
        (φ2 (x2, (finProdFinEquiv.symm p.2).2) * star (φ2 (y2, (finProdFinEquiv.symm q.2).2))) *
        star (W ((finProdFinEquiv.symm q.1).2, e2) y2)) := by
    intro e1 e2
    rw [← finProdFinEquiv.sum_comp]
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
    have hstep : ∀ (x1 : Fin dA) (x2 : Fin dC),
        ∑ a2 : Fin (dA * dC),
          V ((finProdFinEquiv.symm p.1).1, e1) x1 *
          W ((finProdFinEquiv.symm p.1).2, e2) x2 *
          (φ1 (x1, (finProdFinEquiv.symm p.2).1) * φ2 (x2, (finProdFinEquiv.symm p.2).2) *
           star (φ1 ((finProdFinEquiv.symm a2).1, (finProdFinEquiv.symm q.2).1) *
                 φ2 ((finProdFinEquiv.symm a2).2, (finProdFinEquiv.symm q.2).2))) *
          star (V ((finProdFinEquiv.symm q.1).1, e1) (finProdFinEquiv.symm a2).1 *
                W ((finProdFinEquiv.symm q.1).2, e2) (finProdFinEquiv.symm a2).2) =
        (∑ y1 : Fin dA,
          V ((finProdFinEquiv.symm p.1).1, e1) x1 *
          (φ1 (x1, (finProdFinEquiv.symm p.2).1) * star (φ1 (y1, (finProdFinEquiv.symm q.2).1))) *
          star (V ((finProdFinEquiv.symm q.1).1, e1) y1)) *
        (∑ y2 : Fin dC,
          W ((finProdFinEquiv.symm p.1).2, e2) x2 *
          (φ2 (x2, (finProdFinEquiv.symm p.2).2) * star (φ2 (y2, (finProdFinEquiv.symm q.2).2))) *
          star (W ((finProdFinEquiv.symm q.1).2, e2) y2)) := by
      intro x1 x2
      rw [← finProdFinEquiv.sum_comp]
      simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, star_mul',
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y2 _ => Finset.sum_congr rfl fun y1 _ => by ring
    simp only [hstep, ← Finset.mul_sum, ← Finset.sum_mul]
  simp only [hinner, ← Finset.mul_sum, ← Finset.sum_mul]

private def cr_powRefVec {dA : ℕ} (ψ : Fin dA × Fin dA → ℂ) :
    (n : ℕ) → Fin (dA ^ n) × Fin (dA ^ n) → ℂ
  | 0 => fun _ => 1
  | n + 1 => cr_prodRefVec (cr_powRefVec ψ n) ψ

private lemma cr_powRefVec_isUnitVec {dA : ℕ} {ψ : Fin dA × Fin dA → ℂ} (hψ : isUnitVec ψ) (n : ℕ) :
    isUnitVec (cr_powRefVec ψ n) := by
  induction n with
  | zero =>
      simp only [isUnitVec, cr_powRefVec, norm_one, one_pow, Finset.sum_const, nsmul_eq_mul,
        mul_one, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, pow_zero, Nat.cast_one]
  | succ n ih => exact cr_prodRefVec_isUnitVec ih hψ

private lemma cr_channelWithRef_cpTensorPow {dA dB dE : ℕ}
    (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ) (ψ : Fin dA × Fin dA → ℂ) (n : ℕ) :
    channelWithRef (cpTensorPow V n) (pureProj (cr_powRefVec ψ n)) =
      bipartiteTensorPow (channelWithRef V (pureProj ψ)) n := by
  induction n with
  | zero =>
      ext p q
      simp only [cpTensorPow, cr_powRefVec, bipartiteTensorPow, channelWithRef, pureProj,
        one_mul, star_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, pow_zero,
        one_smul]
  | succ n ih =>
      change channelWithRef (cpTensorFin (cpTensorPow V n) V)
        (pureProj (cr_prodRefVec (cr_powRefVec ψ n) ψ)) =
        bipartiteTensorFin (bipartiteTensorPow (channelWithRef V (pureProj ψ)) n)
          (channelWithRef V (pureProj ψ))
      rw [cr_channelWithRef_cpTensorFin, ih]

end ParallelSimCostHelpers

section Remark72Helpers

private lemma cr_remark72_unconditional :
    IsCPTP remark72QutritV ∧
      let φ3 : Fin 3 × Fin 3 → ℂ := fun p =>
        if p.1 = p.2 then ((Real.sqrt 3 : ℝ)⁻¹ : ℂ) else 0
      let choi := channelWithRef remark72QutritV (pureProj φ3)
      choi.rank = 2 ∧
      ptraceR choi = ((3 : ℂ)⁻¹) • (1 : Matrix (Fin 3) (Fin 3) ℂ) ∧
      ptraceL choi = ((3 : ℂ)⁻¹) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hζ_star : star ζ = Complex.exp (-(2 * Real.pi * Complex.I / 3)) := by
    dsimp only [ζ]
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hζ_unit : star ζ * ζ = 1 := by
    rw [hζ_star, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hζ_pow_unit : ∀ n : ℕ, star (ζ ^ n) * ζ ^ n = 1 := by
    intro n
    rw [star_pow, ← mul_pow, hζ_unit, one_pow]
  have hζ_cube : ζ ^ 3 = 1 := by
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    have harg : (3 : ℕ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_two_pi_mul_I]
  have hζ_ne1 : ζ ≠ 1 := by
    intro h1
    have him := congrArg Complex.im h1
    have harg : (2 * Real.pi * Complex.I / 3) = (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    have hζ_im : ζ.im = Real.sin (2 * Real.pi / 3) := by
      dsimp only [ζ]
      rw [harg, Complex.exp_ofReal_mul_I_im]
    rw [hζ_im, Complex.one_im] at him
    have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_three]
    rw [hsin] at him
    have hpos : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
    linarith
  have hζ_sum : 1 + ζ + ζ ^ 2 = 0 := by
    have hfac : (ζ - 1) * (1 + ζ + ζ ^ 2) = 0 := by
      linear_combination hζ_cube
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hζ_ne1)
  have hsqrt2 : star (((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) * (((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) = (2 : ℂ)⁻¹ := by
    rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num)]
    push_cast; rfl
  have hsqrt3 : (((Real.sqrt 3 : ℝ)⁻¹ : ℂ)) * star (((Real.sqrt 3 : ℝ)⁻¹ : ℂ)) = (3 : ℂ)⁻¹ := by
    rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num)]
    push_cast; rfl
  have hCPTP : IsCPTP remark72QutritV := by
    ext a1 a2
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Fintype.sum_prod_type, remark72QutritV]
    by_cases ha : a1 = a2
    · subst ha
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single a1]
      · rw [Fin.sum_univ_two]
        simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero, star_mul]
        change star ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) +
            star (ζ ^ a1.val) * star ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) *
              (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ζ ^ a1.val) = 1
        calc star ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) +
              star (ζ ^ a1.val) * star ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) *
                (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ζ ^ a1.val)
            = (star ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) +
              (star ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) *
                (star (ζ ^ a1.val) * ζ ^ a1.val) := by ring
          _ = (2 : ℂ)⁻¹ + (2 : ℂ)⁻¹ * 1 := by rw [hsqrt2, hζ_pow_unit]
          _ = 1 := by norm_num
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ a1) h
    · simp only [ha, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun e _ => ?_
      by_cases hb1 : b = a1
      · subst hb1; simp [ha]
      · simp [hb1]
  refine ⟨hCPTP, ?_⟩
  dsimp only
  let φ3 : Fin 3 × Fin 3 → ℂ := fun p =>
    if p.1 = p.2 then ((Real.sqrt 3 : ℝ)⁻¹ : ℂ) else 0
  let choi := channelWithRef remark72QutritV (pureProj φ3)
  let v0 : Fin 3 × Fin 3 → ℂ := fun p => if p.1 = p.2 then 1 else 0
  let v1 : Fin 3 × Fin 3 → ℂ := fun p => if p.1 = p.2 then ζ ^ p.2.val else 0
  have hchoi_eq : choi = ((6 : ℂ)⁻¹) • (pureProj v0 + pureProj v1) := by
    ext p q
    simp only [choi, channelWithRef, pureProj, φ3, remark72QutritV, Matrix.smul_apply,
      Matrix.add_apply, smul_eq_mul, v0, v1]
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
    by_cases hp : p.1 = p.2
    · by_cases hq : q.1 = q.2
      · simp only [hp, hq, ↓reduceIte]
        have hsum_e0 : ∑ a1 : Fin 3, ∑ a2 : Fin 3,
            (if p.2 = a1 then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) else 0) *
            ((if a1 = p.2 then ((Real.sqrt 3 : ℝ)⁻¹ : ℂ) else 0) *
             star (if a2 = q.2 then ((Real.sqrt 3 : ℝ)⁻¹ : ℂ) else 0)) *
            star (if q.2 = a2 then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) else 0) = (6 : ℂ)⁻¹ := by
          rw [Finset.sum_eq_single p.2]
          · rw [Finset.sum_eq_single q.2]
            · simp only [↓reduceIte]
              calc ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) *
                    (((Real.sqrt 3 : ℝ)⁻¹ : ℂ) * star ((Real.sqrt 3 : ℝ)⁻¹ : ℂ)) *
                    star ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
                  = (star ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) *
                    (((Real.sqrt 3 : ℝ)⁻¹ : ℂ) * star ((Real.sqrt 3 : ℝ)⁻¹ : ℂ)) := by ring
                _ = (2 : ℂ)⁻¹ * (3 : ℂ)⁻¹ := by rw [hsqrt2, hsqrt3]
                _ = (6 : ℂ)⁻¹ := by norm_num
            · intro a2 _ ha2; simp [Ne.symm ha2]
            · intro h; exact absurd (Finset.mem_univ q.2) h
          · intro a1 _ ha1; simp [Ne.symm ha1]
          · intro h; exact absurd (Finset.mem_univ p.2) h
        have hsum_e1 : ∑ a1 : Fin 3, ∑ a2 : Fin 3,
            (if p.2 = a1 then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ζ ^ a1.val else 0) *
            ((if a1 = p.2 then ((Real.sqrt 3 : ℝ)⁻¹ : ℂ) else 0) *
             star (if a2 = q.2 then ((Real.sqrt 3 : ℝ)⁻¹ : ℂ) else 0)) *
            star (if q.2 = a2 then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ζ ^ a2.val else 0) =
            (6 : ℂ)⁻¹ * (ζ ^ p.2.val * star (ζ ^ q.2.val)) := by
          rw [Finset.sum_eq_single p.2]
          · rw [Finset.sum_eq_single q.2]
            · simp only [↓reduceIte, star_mul]
              calc ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ζ ^ p.2.val *
                    (((Real.sqrt 3 : ℝ)⁻¹ : ℂ) * star ((Real.sqrt 3 : ℝ)⁻¹ : ℂ)) *
                    (star (ζ ^ q.2.val) * star ((Real.sqrt 2 : ℝ)⁻¹ : ℂ))
                  = (star ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) *
                    (((Real.sqrt 3 : ℝ)⁻¹ : ℂ) * star ((Real.sqrt 3 : ℝ)⁻¹ : ℂ)) *
                    (ζ ^ p.2.val * star (ζ ^ q.2.val)) := by ring
                _ = (2 : ℂ)⁻¹ * (3 : ℂ)⁻¹ * (ζ ^ p.2.val * star (ζ ^ q.2.val)) := by
                    rw [hsqrt2, hsqrt3]
                _ = (6 : ℂ)⁻¹ * (ζ ^ p.2.val * star (ζ ^ q.2.val)) := by norm_num
            · intro a2 _ ha2; simp [Ne.symm ha2]
            · intro h; exact absurd (Finset.mem_univ q.2) h
          · intro a1 _ ha1; simp [Ne.symm ha1]
          · intro h; exact absurd (Finset.mem_univ p.2) h
        change (∑ a1 : Fin 3, ∑ a2 : Fin 3,
            (if p.2 = a1 then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) else 0) *
            ((if a1 = p.2 then ((Real.sqrt 3 : ℝ)⁻¹ : ℂ) else 0) *
             star (if a2 = q.2 then ((Real.sqrt 3 : ℝ)⁻¹ : ℂ) else 0)) *
            star (if q.2 = a2 then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) else 0)) +
          (∑ a1 : Fin 3, ∑ a2 : Fin 3,
            (if p.2 = a1 then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ζ ^ a1.val else 0) *
            ((if a1 = p.2 then ((Real.sqrt 3 : ℝ)⁻¹ : ℂ) else 0) *
             star (if a2 = q.2 then ((Real.sqrt 3 : ℝ)⁻¹ : ℂ) else 0)) *
            star (if q.2 = a2 then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ζ ^ a2.val else 0)) = _
        rw [hsum_e0, hsum_e1]
        simp only [mul_one, star_one]
        ring
      · simp only [hp, hq, ↓reduceIte]
        have hzero : ∀ (f : Fin 3 → ℂ),
            ∑ a1 : Fin 3, ∑ a2 : Fin 3,
              (if p.2 = a1 then f a1 else 0) *
              ((if a1 = p.2 then ((Real.sqrt 3 : ℝ)⁻¹ : ℂ) else 0) *
               star (if a2 = q.2 then ((Real.sqrt 3 : ℝ)⁻¹ : ℂ) else 0)) *
              star (if q.1 = a2 then f a2 else 0) = 0 := by
          intro f
          refine Finset.sum_eq_zero fun a1 _ => Finset.sum_eq_zero fun a2 _ => ?_
          by_cases h1 : a2 = q.2
          · subst h1; simp [hq]
          · simp [h1]
        rw [hzero (fun _ => ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)),
            hzero (fun a => ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ζ ^ a.val)]
        simp
    · simp only [hp, ↓reduceIte]
      have hzero : ∀ (f : Fin 3 → ℂ),
          ∑ a1 : Fin 3, ∑ a2 : Fin 3,
            (if p.1 = a1 then f a1 else 0) *
            ((if a1 = p.2 then ((Real.sqrt 3 : ℝ)⁻¹ : ℂ) else 0) *
             star (if a2 = q.2 then ((Real.sqrt 3 : ℝ)⁻¹ : ℂ) else 0)) *
            star (if q.1 = a2 then f a2 else 0) = 0 := by
        intro f
        refine Finset.sum_eq_zero fun a1 _ => Finset.sum_eq_zero fun a2 _ => ?_
        by_cases h1 : a1 = p.2
        · subst h1; simp [hp]
        · simp [h1]
      rw [hzero (fun _ => ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)),
          hzero (fun a => ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ζ ^ a.val)]
      simp
  -- Marginals
  have hptrR : ptraceR choi = ((3 : ℂ)⁻¹) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    ext b1 b2
    rw [hchoi_eq]
    simp only [ptraceR, Matrix.smul_apply, Matrix.add_apply, pureProj, v0, v1, smul_eq_mul,
      Matrix.one_apply]
    by_cases hb : b1 = b2
    · subst hb
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single b1]
      · simp only [↓reduceIte, mul_one, star_one]
        rw [mul_comm (ζ ^ b1.val), hζ_pow_unit]
        norm_num
      · intro a _ ha; simp [Ne.symm ha]
      · intro h; exact absurd (Finset.mem_univ b1) h
    · simp only [hb, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases h1 : b1 = a
      · subst h1; simp [Ne.symm hb]
      · simp [h1]
  have hptrL : ptraceL choi = ((3 : ℂ)⁻¹) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    ext a1 a2
    rw [hchoi_eq]
    simp only [ptraceL, Matrix.smul_apply, Matrix.add_apply, pureProj, v0, v1, smul_eq_mul,
      Matrix.one_apply]
    by_cases ha : a1 = a2
    · subst ha
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single a1]
      · simp only [↓reduceIte, mul_one, star_one]
        rw [mul_comm (ζ ^ a1.val), hζ_pow_unit]
        norm_num
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ a1) h
    · simp only [ha, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases h1 : b = a1
      · subst h1; simp [ha]
      · simp [h1]
  -- Rank = 2
  have hdot00 : star v0 ⬝ᵥ v0 = 3 := by
    simp only [dotProduct, Pi.star_apply, v0, Fintype.sum_prod_type]
    have hrow : ∀ i : Fin 3, ∑ j : Fin 3, star (if i = j then (1 : ℂ) else 0) *
        (if i = j then 1 else 0) = 1 := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro h; exact absurd (Finset.mem_univ i) h
    simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    norm_num
  have hdot11 : star v1 ⬝ᵥ v1 = 3 := by
    simp only [dotProduct, Pi.star_apply, v1, Fintype.sum_prod_type]
    have hrow : ∀ i : Fin 3, ∑ j : Fin 3, star (if i = j then ζ ^ j.val else 0) *
        (if i = j then ζ ^ j.val else 0) = 1 := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte]; exact hζ_pow_unit i.val
      · intro j _ hj; simp [Ne.symm hj]
      · intro h; exact absurd (Finset.mem_univ i) h
    simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    norm_num
  have hdot01 : star v0 ⬝ᵥ v1 = 0 := by
    simp only [dotProduct, Pi.star_apply, v0, v1, Fintype.sum_prod_type]
    have hrow : ∀ i : Fin 3, ∑ j : Fin 3, star (if i = j then (1 : ℂ) else 0) *
        (if i = j then ζ ^ j.val else 0) = ζ ^ i.val := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro h; exact absurd (Finset.mem_univ i) h
    simp only [hrow, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one]
    exact hζ_sum
  have hdot10 : star v1 ⬝ᵥ v0 = 0 := by
    have h : star (star v0 ⬝ᵥ v1) = star v1 ⬝ᵥ v0 := by
      simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
      refine Finset.sum_congr rfl fun p _ => mul_comm _ _
    rw [← h, hdot01, star_zero]
  have hmulVec : ∀ x : Fin 3 × Fin 3 → ℂ,
      choi *ᵥ x = (((6 : ℂ)⁻¹ * (star v0 ⬝ᵥ x)) • v0) + (((6 : ℂ)⁻¹ * (star v1 ⬝ᵥ x)) • v1) := by
    intro x
    ext p
    rw [hchoi_eq]
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.add_apply, pureProj,
      Pi.add_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => by ring
  have hrange : LinearMap.range choi.mulVecLin = Submodule.span ℂ (Set.range ![v0, v1]) := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      change choi *ᵥ x ∈ _
      rw [hmulVec x]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact Submodule.subset_span ⟨1, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · refine ⟨(2 : ℂ) • v0, ?_⟩
        change choi *ᵥ ((2 : ℂ) • v0) = v0
        rw [hmulVec, dotProduct_smul, dotProduct_smul, hdot00, hdot10]
        simp only [smul_eq_mul, mul_zero, zero_smul, add_zero]
        ext p; simp; ring
      · refine ⟨(2 : ℂ) • v1, ?_⟩
        change choi *ᵥ ((2 : ℂ) • v1) = v1
        rw [hmulVec, dotProduct_smul, dotProduct_smul, hdot01, hdot11]
        simp only [smul_eq_mul, mul_zero, zero_smul, zero_add]
        ext p; simp; ring
  have hli : LinearIndependent ℂ (![v0, v1] : Fin 2 → Fin 3 × Fin 3 → ℂ) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hsum : g 0 • v0 + g 1 • v1 = 0 := by
      simpa [Fin.sum_univ_two] using hg
    fin_cases i
    · have h0 := congrArg (fun w => star v0 ⬝ᵥ w) hsum
      simp only [dotProduct_add, dotProduct_smul, dotProduct_zero, hdot00, hdot01,
        smul_eq_mul, mul_zero, add_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_right (by norm_num)
    · have h1 := congrArg (fun w => star v1 ⬝ᵥ w) hsum
      simp only [dotProduct_add, dotProduct_smul, dotProduct_zero, hdot10, hdot11,
        smul_eq_mul, mul_zero, zero_add] at h1
      exact (mul_eq_zero.mp h1).resolve_right (by norm_num)
  have hrank : choi.rank = 2 := by
    unfold Matrix.rank
    rw [hrange, finrank_span_eq_card hli, Fintype.card_fin]
  exact ⟨hrank, hptrR, hptrL⟩

end Remark72Helpers

/-- **9. Theorems 1.5 and 1.6 (Concave-Roof Multiplicativity, Logarithmic Geometric Measure,
LOCC Dilution Strong-Converse Exponent, Parallel LOCC Channel Simulation Cost, and Remark 7.2
Qutrit Boundary, Section 7).** -/
theorem thm5_thm6_concave_roof_and_sim_cost :
    (VuongTwoRowCompression →
      -- Theorem 1.5(1)--(2): complete multiplicativity of L_r, F_sep, E_G^{log}, E_G
      (∀ (dA dB dA' dB' : ℕ)
        (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
        (σ : Matrix (Fin dA' × Fin dB') (Fin dA' × Fin dB') ℂ),
        dA ≤ 2 → IsDensityMatrix ρ → IsDensityMatrix σ →
        (∀ r : ℝ, 1 ≤ r →
          concaveRoofL r (bipartiteTensor ρ σ) = concaveRoofL r ρ * concaveRoofL r σ ∧
          concaveRoofL r (bipartiteTensorFin ρ σ) = concaveRoofL r ρ * concaveRoofL r σ) ∧
        concaveRoofLInfty (bipartiteTensor ρ σ) = concaveRoofLInfty ρ * concaveRoofLInfty σ ∧
        concaveRoofLInfty (bipartiteTensorFin ρ σ) = concaveRoofLInfty ρ * concaveRoofLInfty σ ∧
        sepFidelity (bipartiteTensor ρ σ) = sepFidelity ρ * sepFidelity σ ∧
        logGeomEntanglement (bipartiteTensor ρ σ) =
          logGeomEntanglement ρ + logGeomEntanglement σ ∧
        geomEntanglement (bipartiteTensor ρ σ) =
          geomEntanglement ρ + geomEntanglement σ - geomEntanglement ρ * geomEntanglement σ) ∧
      -- Theorem 1.5(3): exact single-letter LOCC dilution strong-converse exponent via [GA26]
      (∀ (dil : DilutionExponentInterface) (dA dB : ℕ)
        (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) (R : ℝ),
        dA ≤ 2 → IsDensityMatrix ρ → 0 ≤ R →
        dil.Edil ρ R =
          sSup { u : ℝ | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
            u = (if t = 0 then 0
                 else if t = 1 then - Real.log (concaveRoofLInfty ρ)
                 else - Real.log (concaveRoofL (1 / (1 - t)) ρ)) - t * R } ∧
        (R < entanglementOfFormation ρ → 0 < dil.Edil ρ R) ∧
        (entanglementOfFormation ρ ≤ R → dil.Edil ρ R = 0) ∧
        dil.Edil ρ 0 = logGeomEntanglement ρ) ∧
      -- Theorem 1.6: exact parallel LOCC channel simulation cost & strong additivity via [BBCW15]
      (∀ (ps : ParallelSimCostInterface) (dA dB dE dC dD dE' : ℕ)
        (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ)
        (W : Matrix (Fin dD × Fin dE') (Fin dC) ℂ),
        IsCPTP V → IsCPTP W → (dA ≤ 2 ∨ dB ≤ 2) → 0 < dA → 0 < dC →
        ps.ECpar V = maxChannelEoF V ∧
        ps.ECpar (cpTensorFin V W) = ps.ECpar V + ps.ECpar W)) ∧
    -- Remark 7.2 (unconditional): qutrit Kraus-rank-2 channel whose Choi state has rank 2
    -- while both marginals are maximally mixed (rank 3)
    (IsCPTP remark72QutritV ∧
      let φ3 : Fin 3 × Fin 3 → ℂ := fun p =>
        if p.1 = p.2 then ((Real.sqrt 3 : ℝ)⁻¹ : ℂ) else 0
      let choi := channelWithRef remark72QutritV (pureProj φ3)
      choi.rank = 2 ∧
      ptraceR choi = ((3 : ℂ)⁻¹) • (1 : Matrix (Fin 3) (Fin 3) ℂ) ∧
      ptraceL choi = ((3 : ℂ)⁻¹) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) := by
  refine ⟨fun hVuong => ⟨?_, ?_, ?_⟩, cr_remark72_unconditional⟩
  · -- Theorem 1.5(1)--(2)
    intro dA dB dA' dB' ρ σ hdA hρ hσ
    have hLr : ∀ r : ℝ, 1 ≤ r →
        concaveRoofL r (bipartiteTensor ρ σ) = concaveRoofL r ρ * concaveRoofL r σ ∧
        concaveRoofL r (bipartiteTensorFin ρ σ) = concaveRoofL r ρ * concaveRoofL r σ := by
      intro r hr
      have hre : concaveRoofL r (bipartiteTensorFin ρ σ) = concaveRoofL r (bipartiteTensor ρ σ) := by
        rw [bipartiteTensorFin_eq_reindex]
        exact cr_concaveRoofL_reindex finProdFinEquiv finProdFinEquiv hr (bipartiteTensor ρ σ)
      have hfin : concaveRoofL r (bipartiteTensorFin ρ σ) = concaveRoofL r ρ * concaveRoofL r σ :=
        le_antisymm (cr_concaveRoofL_submult hVuong hr hdA hρ hσ)
          (by rw [hre]; exact cr_concaveRoofL_supermult hr hρ hσ)
      exact ⟨by rw [← hre, hfin], hfin⟩
    have hLinf_re : concaveRoofLInfty (bipartiteTensorFin ρ σ) =
        concaveRoofLInfty (bipartiteTensor ρ σ) := by
      rw [bipartiteTensorFin_eq_reindex]
      exact cr_concaveRoofLInfty_reindex finProdFinEquiv finProdFinEquiv (bipartiteTensor ρ σ)
    have hLinf_fin : concaveRoofLInfty (bipartiteTensorFin ρ σ) =
        concaveRoofLInfty ρ * concaveRoofLInfty σ :=
      le_antisymm (cr_concaveRoofLInfty_submult hVuong hdA hρ hσ)
        (by rw [hLinf_re]; exact cr_concaveRoofLInfty_supermult hρ hσ)
    have hLinf : concaveRoofLInfty (bipartiteTensor ρ σ) =
        concaveRoofLInfty ρ * concaveRoofLInfty σ := by
      rw [← hLinf_re, hLinf_fin]
    have hFsep_re : sepFidelity (bipartiteTensorFin ρ σ) = sepFidelity (bipartiteTensor ρ σ) := by
      rw [bipartiteTensorFin_eq_reindex]
      exact cr_sepFidelity_reindex finProdFinEquiv finProdFinEquiv
        (bipartiteTensor_isDensityMatrix hρ hσ).1.isHermitian
    have hFsep : sepFidelity (bipartiteTensor ρ σ) = sepFidelity ρ * sepFidelity σ := by
      rw [← hFsep_re,
        sec7_concave_roof_duality_and_fidelity.2.2.1 (dA * dA') (dB * dB')
          (bipartiteTensorFin ρ σ) (bipartiteTensorFin_isDensityMatrix hρ hσ),
        sec7_concave_roof_duality_and_fidelity.2.2.1 dA dB ρ hρ,
        sec7_concave_roof_duality_and_fidelity.2.2.1 dA' dB' σ hσ,
        hLinf_fin]
    have hlogG : logGeomEntanglement (bipartiteTensor ρ σ) =
        logGeomEntanglement ρ + logGeomEntanglement σ := by
      unfold logGeomEntanglement
      have hpos1 : 0 < sepFidelity ρ := by
        rw [sec7_concave_roof_duality_and_fidelity.2.2.1 dA dB ρ hρ]
        exact cr_concaveRoofLInfty_pos hρ
      have hpos2 : 0 < sepFidelity σ := by
        rw [sec7_concave_roof_duality_and_fidelity.2.2.1 dA' dB' σ hσ]
        exact cr_concaveRoofLInfty_pos hσ
      rw [hFsep, Real.log_mul (ne_of_gt hpos1) (ne_of_gt hpos2)]
      ring
    have hG : geomEntanglement (bipartiteTensor ρ σ) =
        geomEntanglement ρ + geomEntanglement σ - geomEntanglement ρ * geomEntanglement σ := by
      unfold geomEntanglement
      rw [hFsep]
      ring
    exact ⟨hLr, hLinf, hLinf_fin, hFsep, hlogG, hG⟩
  · -- Theorem 1.5(3): LOCC dilution strong-converse exponent
    intro dil dA dB ρ R hdA hρ hR
    have hpow_Lr : ∀ (r : ℝ), 1 ≤ r → ∀ n : ℕ,
        concaveRoofL r (bipartiteTensorPow ρ (n + 1)) = (concaveRoofL r ρ) ^ (n + 1) := by
      intro r hr n
      induction n with
      | zero =>
          change concaveRoofL r (bipartiteTensorPow ρ 1) = concaveRoofL r ρ ^ 1
          rw [pow_one (concaveRoofL r ρ), cr_bipartiteTensorPow_one_eq_reindex,
            cr_concaveRoofL_reindex _ _ hr]
      | succ n ih =>
          have hcomm : concaveRoofL r (bipartiteTensorPow ρ (n + 2)) =
              concaveRoofL r (bipartiteTensorFin ρ (bipartiteTensorPow ρ (n + 1))) :=
            cr_concaveRoofL_bipartiteTensorFin_comm hr ρ (bipartiteTensorPow ρ (n + 1))
          have hre := cr_concaveRoofL_reindex finProdFinEquiv finProdFinEquiv hr
            (bipartiteTensor ρ (bipartiteTensorPow ρ (n + 1)))
          rw [← bipartiteTensorFin_eq_reindex] at hre
          have hmult : concaveRoofL r (bipartiteTensorFin ρ (bipartiteTensorPow ρ (n + 1))) =
              concaveRoofL r ρ * concaveRoofL r (bipartiteTensorPow ρ (n + 1)) :=
            le_antisymm
              (cr_concaveRoofL_submult hVuong hr hdA hρ (bipartiteTensorPow_isDensityMatrix hρ (n + 1)))
              (by rw [hre]; exact cr_concaveRoofL_supermult hr hρ (bipartiteTensorPow_isDensityMatrix hρ (n + 1)))
          rw [hcomm, hmult, ih]
          ring
    have hpow_Linf : ∀ n : ℕ,
        concaveRoofLInfty (bipartiteTensorPow ρ (n + 1)) = (concaveRoofLInfty ρ) ^ (n + 1) := by
      intro n
      induction n with
      | zero =>
          change concaveRoofLInfty (bipartiteTensorPow ρ 1) = concaveRoofLInfty ρ ^ 1
          rw [pow_one (concaveRoofLInfty ρ), cr_bipartiteTensorPow_one_eq_reindex,
            cr_concaveRoofLInfty_reindex]
      | succ n ih =>
          have hcomm : concaveRoofLInfty (bipartiteTensorPow ρ (n + 2)) =
              concaveRoofLInfty (bipartiteTensorFin ρ (bipartiteTensorPow ρ (n + 1))) :=
            cr_concaveRoofLInfty_bipartiteTensorFin_comm ρ (bipartiteTensorPow ρ (n + 1))
          have hre := cr_concaveRoofLInfty_reindex finProdFinEquiv finProdFinEquiv
            (bipartiteTensor ρ (bipartiteTensorPow ρ (n + 1)))
          rw [← bipartiteTensorFin_eq_reindex] at hre
          have hmult : concaveRoofLInfty (bipartiteTensorFin ρ (bipartiteTensorPow ρ (n + 1))) =
              concaveRoofLInfty ρ * concaveRoofLInfty (bipartiteTensorPow ρ (n + 1)) :=
            le_antisymm
              (cr_concaveRoofLInfty_submult hVuong hdA hρ (bipartiteTensorPow_isDensityMatrix hρ (n + 1)))
              (by rw [hre]; exact cr_concaveRoofLInfty_supermult hρ (bipartiteTensorPow_isDensityMatrix hρ (n + 1)))
          rw [hcomm, hmult, ih]
          ring
    have haReg_fin : ∀ t : ℝ, 0 < t → t < 1 →
        dil.aReg ρ t = - Real.log (concaveRoofL (1 / (1 - t)) ρ) := by
      intro t ht0 ht1
      have hr : 1 ≤ 1 / (1 - t) := by
        rw [one_le_div (by linarith)]; linarith
      have hlim := dil.haReg_finite ρ t hρ ht0 ht1
      have hconst : (fun n : ℕ =>
          - ((n + 1 : ℝ)⁻¹) * Real.log (concaveRoofL (1 / (1 - t)) (bipartiteTensorPow ρ (n + 1)))) =
          fun _ : ℕ => - Real.log (concaveRoofL (1 / (1 - t)) ρ) := by
        ext n
        rw [hpow_Lr _ hr n, Real.log_pow]
        have hne : (n + 1 : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp
      rw [hconst] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
    have haReg_one : dil.aReg ρ 1 = - Real.log (concaveRoofLInfty ρ) := by
      have hlim := dil.haReg_one ρ hρ
      have hconst : (fun n : ℕ =>
          - ((n + 1 : ℝ)⁻¹) * Real.log (concaveRoofLInfty (bipartiteTensorPow ρ (n + 1)))) =
          fun _ : ℕ => - Real.log (concaveRoofLInfty ρ) := by
        ext n
        rw [hpow_Linf n, Real.log_pow]
        have hne : (n + 1 : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp
      rw [hconst] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
    let f : ℝ → ℝ := fun t =>
      if t = 0 then 0
      else if t = 1 then - Real.log (concaveRoofLInfty ρ)
      else - Real.log (concaveRoofL (1 / (1 - t)) ρ)
    have haReg_eq : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → dil.aReg ρ t = f t := by
      intro t ht0 ht1
      dsimp only [f]
      by_cases h0 : t = 0
      · subst h0; simp [dil.haReg_zero ρ hρ]
      · simp only [h0, ↓reduceIte]
        by_cases h1 : t = 1
        · subst h1; simp [haReg_one]
        · simp only [h1, ↓reduceIte]
          exact haReg_fin t (lt_of_le_of_ne ht0 (Ne.symm h0)) (lt_of_le_of_ne ht1 h1)
    have hEdil_eq : ∀ R' : ℝ, 0 ≤ R' →
        dil.Edil ρ R' = sSup { u : ℝ | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ u = f t - t * R' } := by
      intro R' hR'
      rw [dil.hEdil_formula ρ R' hρ hR']
      congr 1; ext u
      constructor
      · rintro ⟨t, ht0, ht1, rfl⟩; exact ⟨t, ht0, ht1, by rw [haReg_eq t ht0 ht1]⟩
      · rintro ⟨t, ht0, ht1, rfl⟩; exact ⟨t, ht0, ht1, by rw [haReg_eq t ht0 ht1]⟩
    have hf_le_one : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → f t ≤ - Real.log (concaveRoofLInfty ρ) := by
      intro t ht0 ht1
      dsimp only [f]
      by_cases h0 : t = 0
      · simp only [h0, ↓reduceIte]
        have hle1 := cr_concaveRoofLInfty_le_one hρ
        have hpos := cr_concaveRoofLInfty_pos hρ
        linarith [Real.log_nonpos (le_of_lt hpos) hle1]
      · simp only [h0, ↓reduceIte]
        by_cases h1 : t = 1
        · simp [h1]
        · simp only [h1, ↓reduceIte]
          have ht0' : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h0)
          have ht1' : t < 1 := lt_of_le_of_ne ht1 h1
          have hr : 1 ≤ 1 / (1 - t) := by rw [one_le_div (by linarith)]; linarith
          have hle := cr_concaveRoofLInfty_le_concaveRoofL hr hρ
          have hpos := cr_concaveRoofLInfty_pos hρ
          linarith [Real.log_le_log hpos hle]
    have hsec7_4 := sec7_concave_roof_duality_and_fidelity.2.2.2 dA dB ρ hdA hρ
    have hf_le_tEF : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → f t ≤ t * entanglementOfFormation ρ := by
      intro t ht0 ht1
      dsimp only [f]
      by_cases h0 : t = 0
      · subst h0; simp
      · simp only [h0, ↓reduceIte]
        by_cases h1 : t = 1
        · subst h1; simpa using hsec7_4.2.1
        · simp only [h1, ↓reduceIte]
          exact hsec7_4.1 t (lt_of_le_of_ne ht0 (Ne.symm h0)) (lt_of_le_of_ne ht1 h1)
    have hbdd_R : ∀ R' : ℝ, 0 ≤ R' →
        BddAbove { u : ℝ | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ u = f t - t * R' } := by
      intro R' hR'
      refine ⟨- Real.log (concaveRoofLInfty ρ), ?_⟩
      rintro u ⟨t, ht0, ht1, rfl⟩
      have h1 := hf_le_one t ht0 ht1
      have h2 : 0 ≤ t * R' := mul_nonneg ht0 hR'
      linarith
    have hne_R : ∀ R' : ℝ,
        { u : ℝ | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ u = f t - t * R' }.Nonempty := by
      intro R'
      exact ⟨0, 0, le_rfl, zero_le_one, by simp [f]⟩
    refine ⟨hEdil_eq R hR, ?_, ?_, ?_⟩
    · intro hRlt
      rw [hEdil_eq R hR]
      have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          R < (- Real.log (concaveRoofL (1 / (1 - t)) ρ)) / t :=
        hsec7_4.2.2.eventually (Ioi_mem_nhds hRlt)
      have hev1 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t ∈ Set.Ioo (0 : ℝ) 1 := by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht0 ht1
        exact ⟨ht0, ht1⟩
      obtain ⟨t0, ht0_gt, ⟨ht0_pos, ht0_lt1⟩⟩ := (hev.and hev1).exists
      have hft0 : f t0 = - Real.log (concaveRoofL (1 / (1 - t0)) ρ) := by
        dsimp only [f]
        simp only [ne_of_gt ht0_pos, ne_of_lt ht0_lt1, ↓reduceIte]
      have hpos_val : 0 < f t0 - t0 * R := by
        rw [hft0]
        have hmul := (lt_div_iff₀ ht0_pos).mp ht0_gt
        linarith
      exact lt_of_lt_of_le hpos_val
        (le_csSup (hbdd_R R hR) ⟨t0, le_of_lt ht0_pos, le_of_lt ht0_lt1, rfl⟩)
    · intro hEFle
      rw [hEdil_eq R hR]
      refine le_antisymm ?_ (le_csSup (hbdd_R R hR) ⟨0, le_rfl, zero_le_one, by simp [f]⟩)
      refine csSup_le (hne_R R) ?_
      rintro u ⟨t, ht0, ht1, rfl⟩
      have h1 := hf_le_tEF t ht0 ht1
      nlinarith
    · rw [hEdil_eq 0 le_rfl]
      unfold logGeomEntanglement
      rw [sec7_concave_roof_duality_and_fidelity.2.2.1 dA dB ρ hρ]
      refine le_antisymm ?_ ?_
      · refine csSup_le (hne_R 0) ?_
        rintro u ⟨t, ht0, ht1, rfl⟩
        simpa using hf_le_one t ht0 ht1
      · exact le_csSup (hbdd_R 0 le_rfl) ⟨1, zero_le_one, le_rfl, by simp [f]⟩
  · -- Theorem 1.6: parallel LOCC channel simulation cost
    intro ps dA dB dE dC dD dE' V W hV hW hdim hdA hdC
    have hthm1 := thm1_strong_superadditivity_and_cost hVuong
    have hEoF_add : ∀ (d1 d2 : ℕ)
        (ω : Matrix (Fin dB × Fin dA) (Fin dB × Fin dA) ℂ)
        (τ : Matrix (Fin d1 × Fin d2) (Fin d1 × Fin d2) ℂ),
        IsDensityMatrix ω → IsDensityMatrix τ →
        entanglementOfFormation (bipartiteTensorFin ω τ) =
          entanglementOfFormation ω + entanglementOfFormation τ := by
      intro d1 d2 ω τ hω hτ
      rw [entanglementOfFormation_bipartiteTensorFin]
      rcases hdim with hdA2 | hdB2
      · have hswap_bt : swapBipartite (bipartiteTensor ω τ) =
            bipartiteTensor (swapBipartite ω) (swapBipartite τ) := by
          ext p q; rfl
        rw [← entanglementOfFormation_swap (bipartiteTensor ω τ), hswap_bt,
          hthm1.2.2.1 dA dB d2 d1 (swapBipartite ω) (swapBipartite τ) hdA2
            (cr_swapBipartite_isDensityMatrix hω) (cr_swapBipartite_isDensityMatrix hτ),
          entanglementOfFormation_swap, entanglementOfFormation_swap]
      · exact hthm1.2.2.1 dB dA d1 d2 ω τ hdB2 hω hτ
    have hEC_eq : ∀ (ω : Matrix (Fin dB × Fin dA) (Fin dB × Fin dA) ℂ),
        IsDensityMatrix ω → ps.ec.EC ω = entanglementOfFormation ω := by
      intro ω hω
      rcases hdim with hdA2 | hdB2
      · have hsw_dm := cr_swapBipartite_isDensityMatrix hω
        rw [← cr_ec_swap ps.ec hω,
          (hthm1.2.2.2 ps.ec dA dB dA dB (swapBipartite ω) (swapBipartite ω) hdA2 hsw_dm hsw_dm).1,
          entanglementOfFormation_swap]
      · exact (hthm1.2.2.2 ps.ec dB dA dB dA ω ω hdB2 hω hω).1
    have hECpar_V : ps.ECpar V = maxChannelEoF V := by
      refine le_antisymm (ps.hECpar_upper V hV hdA) ?_
      refine csSup_le (cr_maxChannelEoF_nonempty hdA V) ?_
      rintro u ⟨ψ, hψ, rfl⟩
      rw [← hEC_eq _ (cr_channelWithRef_isDensityMatrix hV hψ)]
      exact ps.hECpar_lower V ψ hV hdA hψ
    refine ⟨hECpar_V, ?_⟩
    have hVW : IsCPTP (cpTensorFin V W) := cpTensorFin_isCPTP hV hW
    have hdVW : 0 < dA * dC := Nat.mul_pos hdA hdC
    refine le_antisymm (ps.hECpar_subadd V W hV hW hdA hdC) ?_
    rw [hECpar_V]
    have hEoF_pow_add : ∀ (ω0 : Matrix (Fin dB × Fin dA) (Fin dB × Fin dA) ℂ),
        IsDensityMatrix ω0 →
        ∀ (n : ℕ) (d1 d2 : ℕ) (τ : Matrix (Fin d1 × Fin d2) (Fin d1 × Fin d2) ℂ),
        IsDensityMatrix τ →
        entanglementOfFormation (bipartiteTensorFin (bipartiteTensorPow ω0 (n + 1)) τ) =
          ((n + 1 : ℝ)) * entanglementOfFormation ω0 + entanglementOfFormation τ := by
      intro ω0 hω0 n
      induction n with
      | zero =>
          intro d1 d2 τ hτ
          have hre_pow : bipartiteTensorFin (bipartiteTensorPow ω0 1) τ =
              Matrix.reindex
                ((finProdFinEquiv.symm.trans (((finCongr (pow_one dB).symm).prodCongr (Equiv.refl (Fin d1))).trans finProdFinEquiv)).prodCongr
                 (finProdFinEquiv.symm.trans (((finCongr (pow_one dA).symm).prodCongr (Equiv.refl (Fin d2))).trans finProdFinEquiv)))
                ((finProdFinEquiv.symm.trans (((finCongr (pow_one dB).symm).prodCongr (Equiv.refl (Fin d1))).trans finProdFinEquiv)).prodCongr
                 (finProdFinEquiv.symm.trans (((finCongr (pow_one dA).symm).prodCongr (Equiv.refl (Fin d2))).trans finProdFinEquiv)))
                (bipartiteTensorFin ω0 τ) := by
            ext p q
            rw [cr_bipartiteTensorPow_one_eq_reindex]
            simp [bipartiteTensorFin, Matrix.reindex_apply, Matrix.submatrix_apply]
          rw [hre_pow, entanglementOfFormation_reindex, hEoF_add d1 d2 ω0 τ hω0 hτ]
          simp
      | succ n ih =>
          intro d1 d2 τ hτ
          let swap3 : ∀ a b c : ℕ, Fin ((a * b) * c) ≃ Fin (b * (a * c)) := fun a b c =>
            finProdFinEquiv.symm.trans
              ((finProdFinEquiv.symm.prodCongr (Equiv.refl (Fin c))).trans
                (((Equiv.prodComm (Fin a) (Fin b)).prodCongr (Equiv.refl (Fin c))).trans
                  ((Equiv.prodAssoc (Fin b) (Fin a) (Fin c)).trans
                    (((Equiv.refl (Fin b)).prodCongr finProdFinEquiv).trans finProdFinEquiv))))
          have hswap3 : ∀ {a b c : ℕ} (x : Fin ((a * b) * c)),
              finProdFinEquiv.symm (swap3 a b c x) =
                ((finProdFinEquiv.symm (finProdFinEquiv.symm x).1).2,
                 finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm x).1).1,
                   (finProdFinEquiv.symm x).2)) := by
            intro a b c x
            simp [swap3]
          have hre_step : bipartiteTensorFin (bipartiteTensorPow ω0 (n + 2)) τ =
              Matrix.reindex
                ((swap3 (dB ^ (n + 1)) dB d1).symm.prodCongr (swap3 (dA ^ (n + 1)) dA d2).symm)
                ((swap3 (dB ^ (n + 1)) dB d1).symm.prodCongr (swap3 (dA ^ (n + 1)) dA d2).symm)
                (bipartiteTensorFin ω0 (bipartiteTensorFin (bipartiteTensorPow ω0 (n + 1)) τ)) := by
            ext p q
            change bipartiteTensorFin (bipartiteTensorFin (bipartiteTensorPow ω0 (n + 1)) ω0) τ p q =
              bipartiteTensorFin ω0 (bipartiteTensorFin (bipartiteTensorPow ω0 (n + 1)) τ)
                (swap3 (dB ^ (n + 1)) dB d1 p.1, swap3 (dA ^ (n + 1)) dA d2 p.2)
                (swap3 (dB ^ (n + 1)) dB d1 q.1, swap3 (dA ^ (n + 1)) dA d2 q.2)
            simp only [bipartiteTensorFin]
            rw [hswap3 (a := dB ^ (n + 1)) (b := dB) (c := d1) p.1,
                hswap3 (a := dA ^ (n + 1)) (b := dA) (c := d2) p.2,
                hswap3 (a := dB ^ (n + 1)) (b := dB) (c := d1) q.1,
                hswap3 (a := dA ^ (n + 1)) (b := dA) (c := d2) q.2]
            simp only [Equiv.symm_apply_apply]
            ring
          have hstep : entanglementOfFormation (bipartiteTensorFin (bipartiteTensorPow ω0 (n + 2)) τ) =
              entanglementOfFormation
                (bipartiteTensorFin ω0 (bipartiteTensorFin (bipartiteTensorPow ω0 (n + 1)) τ)) := by
            rw [← entanglementOfFormation_reindex
              (swap3 (dB ^ (n + 1)) dB d1).symm (swap3 (dA ^ (n + 1)) dA d2).symm]
            congr 1
          rw [hstep,
            hEoF_add _ _ ω0 (bipartiteTensorFin (bipartiteTensorPow ω0 (n + 1)) τ) hω0
              (bipartiteTensorFin_isDensityMatrix (bipartiteTensorPow_isDensityMatrix hω0 (n + 1)) hτ),
            ih d1 d2 τ hτ]
          push_cast; ring
    have hfor_psi : ∀ (ψ0 : Fin dA × Fin dA → ℂ), isUnitVec ψ0 →
        entanglementOfFormation (channelWithRef V (pureProj ψ0)) + ps.ECpar W ≤
          ps.ECpar (cpTensorFin V W) := by
      intro ψ0 hψ0
      set ω0 := channelWithRef V (pureProj ψ0)
      have hω0 : IsDensityMatrix ω0 := cr_channelWithRef_isDensityMatrix hV hψ0
      have hper_n : ∀ n : ℕ,
          entanglementOfFormation ω0 + ((n + 1 : ℝ)⁻¹) * maxChannelEoF (cpTensorPow W (n + 1)) ≤
            ((n + 1 : ℝ)⁻¹) * maxChannelEoF (cpTensorPow (cpTensorFin V W) (n + 1)) := by
        intro n
        have hre := sr_isStinespringReindex_symm
          (sr_isStinespringReindex_cpTensorPow_prod V W (n + 1))
        rw [cr_maxChannelEoF_reindex hre]
        have hstep_le : ((n + 1 : ℝ)) * entanglementOfFormation ω0 +
            maxChannelEoF (cpTensorPow W (n + 1)) ≤
            maxChannelEoF (cpTensorFin (cpTensorPow V (n + 1)) (cpTensorPow W (n + 1))) := by
          have hsub_le : maxChannelEoF (cpTensorPow W (n + 1)) ≤
              maxChannelEoF (cpTensorFin (cpTensorPow V (n + 1)) (cpTensorPow W (n + 1))) -
                ((n + 1 : ℝ)) * entanglementOfFormation ω0 := by
            refine csSup_le (cr_maxChannelEoF_nonempty (pow_pos hdC (n + 1)) _) ?_
            rintro u ⟨Ψn, hΨn, rfl⟩
            let Φn := cr_prodRefVec (cr_powRefVec ψ0 (n + 1)) Ψn
            have hΦn : isUnitVec Φn := cr_prodRefVec_isUnitVec (cr_powRefVec_isUnitVec hψ0 (n + 1)) hΨn
            have hch : channelWithRef (cpTensorFin (cpTensorPow V (n + 1)) (cpTensorPow W (n + 1)))
                (pureProj Φn) =
                bipartiteTensorFin (bipartiteTensorPow ω0 (n + 1))
                  (channelWithRef (cpTensorPow W (n + 1)) (pureProj Ψn)) := by
              rw [cr_channelWithRef_cpTensorFin, cr_channelWithRef_cpTensorPow]
            have hmem : entanglementOfFormation
                (channelWithRef (cpTensorFin (cpTensorPow V (n + 1)) (cpTensorPow W (n + 1)))
                  (pureProj Φn)) ≤
                maxChannelEoF (cpTensorFin (cpTensorPow V (n + 1)) (cpTensorPow W (n + 1))) :=
              le_csSup
                (cr_maxChannelEoF_bddAbove
                  (cpTensorFin_isCPTP (cpTensorPow_isCPTP hV (n + 1)) (cpTensorPow_isCPTP hW (n + 1))))
                ⟨Φn, hΦn, rfl⟩
            rw [hch, hEoF_pow_add ω0 hω0 n _ _ _
              (cr_channelWithRef_isDensityMatrix (cpTensorPow_isCPTP hW (n + 1)) hΨn)] at hmem
            linarith
          linarith
        have hpos_n : (0 : ℝ) < (n + 1 : ℝ) := by positivity
        have hmul := mul_le_mul_of_nonneg_left hstep_le (inv_nonneg.mpr (le_of_lt hpos_n))
        rw [mul_add, inv_mul_cancel_left₀ (ne_of_gt hpos_n)] at hmul
        exact hmul
      have hlim1 : Filter.Tendsto
          (fun n : ℕ => entanglementOfFormation ω0 +
            ((n + 1 : ℝ)⁻¹) * maxChannelEoF (cpTensorPow W (n + 1)))
          Filter.atTop (nhds (entanglementOfFormation ω0 + ps.ECpar W)) :=
        tendsto_const_nhds.add (ps.hECpar_reg W hW hdC)
      have hlim2 := ps.hECpar_reg (cpTensorFin V W) hVW hdVW
      exact le_of_tendsto_of_tendsto hlim1 hlim2 (Filter.Eventually.of_forall hper_n)
    have hle_diff : maxChannelEoF V ≤ ps.ECpar (cpTensorFin V W) - ps.ECpar W := by
      refine csSup_le (cr_maxChannelEoF_nonempty hdA V) ?_
      rintro u ⟨ψ0, hψ0, rfl⟩
      linarith [hfor_psi ψ0 hψ0]
    linarith

end QubitAdditivity
