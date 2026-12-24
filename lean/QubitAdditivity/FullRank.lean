/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import QubitAdditivity.Regularized
public import QubitAdditivity.Separable.FiniteNorm
public import QubitAdditivity.Coding.WordCode

/-!
# The divergence radius with full-rank states

The infimum over all states `σ` in the divergence radius is the infimum over the full-rank states
(Eq. (6.16)). For a state `σ` with the eigenvalues `q` take `σ_δ` with the same eigenvectors and the
eigenvalues `(1 - δ) q + δ / d`. Then `D̃_α(ρ ‖ σ_δ) ≤ D̃_α(ρ ‖ σ) - log (1 - δ)`.
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder Topology
open Filter Packing

section Monotone

variable {β : Type*} [Fintype β] [DecidableEq β]

/-- Schatten norms are monotone on positive semidefinite matrices. -/
lemma schattenNorm_mono {A B : Matrix β β ℂ} (hA : A.PosSemidef) (hAB : (B - A).PosSemidef) {r : ℝ}
    (hr : 1 ≤ r) : schattenNorm r A ≤ schattenNorm r B := by
  have hB : B.PosSemidef := by simpa using hAB.add hA
  let U : Matrix β β ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix β β ℂ)
  have hU : Uᴴ * U = 1 := eigUnitary_star_mul_self hA.isHermitian
  have hU' : U * Uᴴ = 1 := eigUnitary_mul_star_self hA.isHermitian
  have hBU : (Uᴴ * B * U).PosSemidef := hB.conjTranspose_mul_mul_same U
  have hinv := schattenNorm_conj_unitary_psd (U := Uᴴ) hB
    (by rw [Matrix.conjTranspose_conjTranspose, hU']) hr
  rw [Matrix.conjTranspose_conjTranspose] at hinv
  rw [← hinv, schattenNorm_eq_of_posSemidef hA hr, schattenNorm_eq_of_posSemidef hBU hr]
  have hdiagA : Uᴴ * A * U = Matrix.diagonal fun i => (hermEigenvalues A i : ℂ) := by
    conv_lhs => rw [spectral_eq hA.isHermitian]
    rw [hermEigenvalues_eq_eigenvalues hA.isHermitian]
    change Uᴴ * (U * _ * Uᴴ) * U = _
    simp only [Matrix.mul_assoc, hU, Matrix.mul_one]
    rw [← Matrix.mul_assoc, hU, Matrix.one_mul]
  have hdiag : ∀ i, hermEigenvalues A i ≤ ((Uᴴ * B * U) i i).re := by
    intro i
    have h1 := (hAB.conjTranspose_mul_mul_same U).diag_nonneg (i := i)
    have h2 := (Complex.le_def.mp h1).1
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, hdiagA, Matrix.diagonal_apply_eq,
      Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at h2
    linarith
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun i _ =>
    Real.rpow_nonneg (hermEigenvalues_nonneg hA i) _) ?_ (by positivity)
  exact (Finset.sum_le_sum fun i _ => Real.rpow_le_rpow (hermEigenvalues_nonneg hA i) (hdiag i)
    (by linarith)).trans (sum_convex_diag_le (convexOn_rpow hr) hBU)

lemma schattenNorm_filter_eq {X M : Matrix β β ℂ} (hX : X.PosSemidef) (hM : M.IsHermitian) {r : ℝ}
    (hr : 1 ≤ r) :
    schattenNorm r (M * X * M) = schattenNorm r (psdPower (1 / 2) X * (M * M) * psdPower (1 / 2) X) := by
  set R := psdPower (1 / 2) X with hR
  have hRH : R.IsHermitian := psdPower_isHermitian _ _
  have hRR : R * R = X := psdPower_half_mul_self hX
  have h1 : M * X * M = (M * R) * (R * M) := by
    rw [← hRR]
    simp only [Matrix.mul_assoc]
  have h2 : R * (M * M) * R = (R * M) * (M * R) := by simp only [Matrix.mul_assoc]
  have h3 : (M * R * (R * M)).PosSemidef := by
    have h := Matrix.posSemidef_self_mul_conjTranspose (M * R)
    rwa [Matrix.conjTranspose_mul, hRH.eq, hM.eq] at h
  have h4 : (R * M * (M * R)).PosSemidef := by
    have h := Matrix.posSemidef_self_mul_conjTranspose (R * M)
    rwa [Matrix.conjTranspose_mul, hRH.eq, hM.eq] at h
  rw [h1, h2, schattenNorm_eq_of_posSemidef h3 hr, schattenNorm_eq_of_posSemidef h4 hr]
  congr 1
  exact sum_hermEigenvalues_mul_comm h3.isHermitian h4.isHermitian (fun x => x ^ r)
    (Real.zero_rpow (by linarith))

/-- If `L² ≤ c K²` on the support of `X`, then `‖L X L‖_r ≤ c ‖K X K‖_r`. -/
lemma schattenNorm_filter_le {X K L : Matrix β β ℂ} (hX : X.PosSemidef) (hK : K.IsHermitian)
    (hL : L.IsHermitian) {c : ℝ} (hc : 0 ≤ c)
    (h : (psdPower (1 / 2) X * (c • (K * K) - L * L) * psdPower (1 / 2) X).PosSemidef) {r : ℝ}
    (hr : 1 ≤ r) : schattenNorm r (L * X * L) ≤ c * schattenNorm r (K * X * K) := by
  rw [schattenNorm_filter_eq hX hL hr, schattenNorm_filter_eq hX hK hr]
  set R := psdPower (1 / 2) X with hR
  have hRH : R.IsHermitian := psdPower_isHermitian _ _
  have hsq : ∀ M : Matrix β β ℂ, M.IsHermitian → (R * (M * M) * R).PosSemidef := by
    intro M hM
    have h1 := Matrix.posSemidef_self_mul_conjTranspose (R * M)
    rw [Matrix.conjTranspose_mul, hRH.eq, hM.eq] at h1
    simpa only [Matrix.mul_assoc] using h1
  rw [← schattenNorm_smul_nonneg_psd (hsq K hK) hc hr]
  refine schattenNorm_mono (hsq L hL) ?_ hr
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul] at h
  rwa [Complex.coe_smul]

end Monotone

section Radius

variable {d : ℕ}

lemma psdPower_spectralMatrix (U : Matrix.unitaryGroup (Fin d) ℂ) (q : Fin d → ℝ) (s : ℝ) :
    psdPower s (spectralMatrix U q) = spectralMatrix U fun i => if 0 < q i then q i ^ s else 0 :=
  sr_psdPower_eq_of_unitary_diag (spectralMatrix_hermitian U q) (Unitary.coe_star_mul_self U) q rfl s

/-- The eigenvalues of `σ_δ`. -/
noncomputable def mixedValues (q : Fin d → ℝ) (δ : ℝ) (i : Fin d) : ℝ := (1 - δ) * q i + δ / d

lemma mixedValues_pos {q : Fin d → ℝ} (hq : ∀ i, 0 ≤ q i) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (i : Fin d) : 0 < mixedValues q δ i := by
  have hd : (0 : ℝ) < d := by exact_mod_cast i.pos
  have h1 : 0 ≤ (1 - δ) * q i := mul_nonneg (by linarith) (hq i)
  have h2 : 0 < δ / d := div_pos hδ0 hd
  unfold mixedValues
  linarith

lemma mixedValues_state (U : Matrix.unitaryGroup (Fin d) ℂ) {q : Fin d → ℝ} (hq : ∀ i, 0 ≤ q i)
    (hqs : ∑ i, q i = 1) (hd : 0 < d) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    IsDensityMatrix (spectralMatrix U (mixedValues q δ)) ∧
      (spectralMatrix U (mixedValues q δ)).PosDef := by
  refine ⟨⟨spectralMatrix_posSemidef U _ fun i => (mixedValues_pos hq hδ0 hδ1 i).le, ?_⟩,
    sr_posDef_of_unitary_diag (Unitary.coe_star_mul_self U) _ (mixedValues_pos hq hδ0 hδ1) rfl⟩
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [spectralMatrix_trace]
  simp only [mixedValues, Finset.sum_add_distrib, ← Finset.mul_sum, hqs, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_div_cancel₀ _ hd']
  simp

/-- On the support of `σ` the negative power of `σ_δ` is at most the one of `(1 - δ) σ`. -/
lemma filter_mixed_le (U : Matrix.unitaryGroup (Fin d) ℂ) {q : Fin d → ℝ} (hq : ∀ i, 0 ≤ q i)
    {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.PosSemidef) (hsupp : SupportLe X (spectralMatrix U q))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {s : ℝ} (hs : s ≤ 0) {r : ℝ} (hr : 1 ≤ r) :
    schattenNorm r (psdPower s (spectralMatrix U (mixedValues q δ)) * X *
        psdPower s (spectralMatrix U (mixedValues q δ))) ≤
      ((1 - δ) ^ s) ^ 2 * schattenNorm r (psdPower s (spectralMatrix U q) * X *
        psdPower s (spectralMatrix U q)) := by
  refine schattenNorm_filter_le hX (psdPower_isHermitian _ _) (psdPower_isHermitian _ _)
    (sq_nonneg _) ?_ hr
  set R := psdPower (1 / 2) X with hR
  have hRH : R.IsHermitian := psdPower_isHermitian _ _
  have hRR : R * R = X := psdPower_half_mul_self hX
  set P := spectralMatrix U fun i => if 0 < q i then 1 else 0 with hP
  have hPH : P.IsHermitian := spectralMatrix_hermitian _ _
  have hσP : spectralMatrix U q * (1 - P) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, hP, spectralMatrix_mul, spectralMatrix_sub]
    have h0 : (fun i => q i - q i * if 0 < q i then (1 : ℝ) else 0) = fun _ => 0 := by
      funext i
      rcases (hq i).eq_or_lt with h | h
      · simp [← h]
      · simp [h]
    rw [h0]
    simp [spectralMatrix]
  have hXP : X * (1 - P) = 0 := by
    ext i j
    have h1 := hsupp (fun k => (1 - P) k j) (by
      funext k
      exact congrFun (congrFun hσP k) j)
    exact congrFun h1 i
  have hRP : R * (1 - P) = 0 := by
    rw [← Matrix.conjTranspose_mul_self_eq_zero, Matrix.conjTranspose_mul, hRH.eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc R R, hRR, hXP, Matrix.mul_zero]
  have hRP1 : R = R * P := by
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hRP
    exact hRP
  have hRP2 : R = P * R := by
    have h1 := congrArg Matrix.conjTranspose hRP1
    rwa [Matrix.conjTranspose_mul, hRH.eq, hPH.eq] at h1
  have hmid : (P * (((1 - δ) ^ s) ^ 2 • (psdPower s (spectralMatrix U q) *
      psdPower s (spectralMatrix U q)) - psdPower s (spectralMatrix U (mixedValues q δ)) *
      psdPower s (spectralMatrix U (mixedValues q δ))) * P).PosSemidef := by
    rw [psdPower_spectralMatrix, psdPower_spectralMatrix, spectralMatrix_mul, spectralMatrix_mul,
      spectralMatrix_smul, spectralMatrix_sub, hP, spectralMatrix_mul, spectralMatrix_mul]
    refine spectralMatrix_posSemidef _ _ fun i => ?_
    by_cases hi : 0 < q i
    · have hm := mixedValues_pos hq hδ0 hδ1 i
      have hd : (0 : ℝ) < d := by exact_mod_cast i.pos
      have h1 : 0 < (1 - δ) * q i := mul_pos (by linarith) hi
      have h2 : mixedValues q δ i ^ s ≤ (1 - δ) ^ s * q i ^ s := by
        rw [← Real.mul_rpow (by linarith) hi.le]
        refine Real.rpow_le_rpow_of_nonpos h1 ?_ hs
        unfold mixedValues
        linarith [div_pos hδ0 hd]
      have h3 : 0 ≤ mixedValues q δ i ^ s := Real.rpow_nonneg hm.le _
      simp only [if_pos hi, if_pos hm, one_mul, mul_one]
      nlinarith [mul_le_mul h2 h2 h3 (h3.trans h2)]
    · simp [hi]
  have h1 := hmid.conjTranspose_mul_mul_same R
  rw [hRH.eq] at h1
  have h2 : ∀ M : Matrix (Fin d) (Fin d) ℂ, R * M * R = R * (P * M * P) * R := by
    intro M
    calc R * M * R = (R * P) * M * (P * R) := by rw [← hRP1, ← hRP2]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [h2]
  exact h1

/-- `D̃_α(ρ ‖ σ_δ) ≤ D̃_α(ρ ‖ σ) - log (1 - δ)`, and `D̃_α(ρ ‖ σ)` has a bound that does not depend on
the state `ρ`. -/
lemma divergence_mixed_le (hd : 0 < d) (U : Matrix.unitaryGroup (Fin d) ℂ) {q : Fin d → ℝ}
    (hq : ∀ i, 0 ≤ q i) (hqs : ∑ i, q i = 1) {α : ℝ} (hα : 1 < α) {X : Matrix (Fin d) (Fin d) ℂ}
    (hX : IsDensityMatrix X) (hsupp : SupportLe X (spectralMatrix U q)) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) :
    0 < schattenNorm α (psdPower ((1 - α) / (2 * α)) (spectralMatrix U q) * X *
      psdPower ((1 - α) / (2 * α)) (spectralMatrix U q)) ∧
    sandwichedRenyiDiv α X (spectralMatrix U (mixedValues q δ)) ≤
      sandwichedRenyiDiv α X (spectralMatrix U q) - Real.log (1 - δ) := by
  obtain ⟨hstate, hpos⟩ := mixedValues_state U hq hqs hd hδ0 hδ1
  have hs : (1 - α) / (2 * α) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have h1 := filter_mixed_le U hq hX.1 hsupp hδ0 hδ1 hs hα.le
  have h2 := sr_schattenNorm_filtered_lower hd hα hX hstate hpos
  have h3 : (0 : ℝ) < 1 / d := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  set s := (1 - α) / (2 * α) with hsdef
  set N := schattenNorm α (psdPower s (spectralMatrix U q) * X * psdPower s (spectralMatrix U q))
    with hN
  have hc : 0 < ((1 - δ) ^ s) ^ 2 := by
    have : 0 < (1 - δ) ^ s := Real.rpow_pos_of_pos (by linarith) _
    positivity
  have hNpos : 0 < N := by
    by_contra hle
    have : ((1 - δ) ^ s) ^ 2 * N ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc.le (not_lt.mp hle)
    linarith
  refine ⟨hNpos, ?_⟩
  have h4 := Real.log_le_log (h3.trans_le h2) h1
  rw [Real.log_mul hc.ne' hNpos.ne', Real.log_pow, Real.log_rpow (by linarith)] at h4
  have hα' : 0 < α / (α - 1) := div_pos (by linarith) (by linarith)
  have h5 := mul_le_mul_of_nonneg_left h4 hα'.le
  change α / (α - 1) * Real.log _ ≤ α / (α - 1) * Real.log N - Real.log (1 - δ)
  refine h5.trans (le_of_eq ?_)
  have h6 : α / (α - 1) * (2 * s) = -1 := by
    have h7 : α - 1 ≠ 0 := by linarith
    have h8 : α ≠ 0 := by linarith
    rw [hsdef]
    field_simp
    ring
  push_cast
  linear_combination Real.log (1 - δ) * h6

lemma divergence_bddAbove (hd : 0 < d) (U : Matrix.unitaryGroup (Fin d) ℂ) {q : Fin d → ℝ}
    (hq : ∀ i, 0 ≤ q i) (hqs : ∑ i, q i = 1) {α : ℝ} (hα : 1 < α) :
    ∃ B : ℝ, ∀ X : Matrix (Fin d) (Fin d) ℂ, IsDensityMatrix X → SupportLe X (spectralMatrix U q) →
      sandwichedRenyiDiv α X (spectralMatrix U q) ≤ B := by
  set K := psdPower ((1 - α) / (2 * α)) (spectralMatrix U q) with hK
  have hKH : K.IsHermitian := psdPower_isHermitian _ _
  have hKK : (K * K).PosSemidef := by
    have h := Matrix.posSemidef_self_mul_conjTranspose K
    rwa [hKH.eq] at h
  refine ⟨α / (α - 1) * Real.log (K * K).trace.re, fun X hX hsupp => ?_⟩
  have h1 := (divergence_mixed_le hd U hq hqs hα hX hsupp (δ := 1 / 2) (by norm_num) (by norm_num)).1
  have hα' : 0 < α / (α - 1) := div_pos (by linarith) (by linarith)
  refine mul_le_mul_of_nonneg_left (Real.log_le_log h1 ?_) hα'.le
  have h2 : (K * X * K).PosSemidef := by
    have h := hX.1.conjTranspose_mul_mul_same K
    rwa [hKH.eq] at h
  refine (schattenNorm_le_trace_re h2 hα.le).trans ?_
  have h3 : (K * X * K).trace = (K * K * X).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  rw [h3]
  have h4 := state_measurement_prob_le_trace hX hKK
  exact h4

/-- **The radius may be taken over full-rank states** (Eq. (6.16)). -/
theorem sandwichedRadius_eq_fullRankRadius {dA dB dE : ℕ} {V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ}
    (hV : IsCPTP V) (hdA : 0 < dA) {α : ℝ} (hα : 1 < α) :
    sandwichedRadius α V = fullRankRadius α V := by
  have hdB := sr_pos_dOut_of_isCPTP hV hdA
  obtain ⟨ρ0, hρ0⟩ := exists_densityMatrix_fin hdA
  have hlow : ∀ u ∈ { u : ℝ | ∃ σ : Matrix (Fin dB) (Fin dB) ℂ,
      IsDensityMatrix σ ∧ (∀ ρ, IsDensityMatrix ρ → SupportLe (cpApply V ρ) σ) ∧
      u = sSup { v : ℝ | ∃ ρ : Matrix (Fin dA) (Fin dA) ℂ,
        IsDensityMatrix ρ ∧ v = sandwichedRenyiDiv α (cpApply V ρ) σ } }, fullRankRadius α V ≤ u := by
    rintro u ⟨σ, hσ, hsupp, rfl⟩
    obtain ⟨U, q, hq, hqs, rfl, _⟩ := exists_spectralMatrix hσ
    obtain ⟨B, hB⟩ := divergence_bddAbove hdB U hq hqs hα
    set S := sSup { v : ℝ | ∃ ρ : Matrix (Fin dA) (Fin dA) ℂ,
      IsDensityMatrix ρ ∧ v = sandwichedRenyiDiv α (cpApply V ρ) (spectralMatrix U q) } with hS
    have hle : ∀ δ : ℝ, 0 < δ → δ < 1 → fullRankRadius α V ≤ S - Real.log (1 - δ) := by
      intro δ hδ0 hδ1
      obtain ⟨hstate, hpos⟩ := mixedValues_state U hq hqs hdB hδ0 hδ1
      refine (csInf_le (sr_chiStar_radius_bddBelow hα hV hdA) ⟨_, hstate, hpos, rfl⟩).trans ?_
      refine csSup_le ⟨_, ρ0, hρ0, rfl⟩ ?_
      rintro v ⟨ρ, hρ, rfl⟩
      have h1 := (divergence_mixed_le hdB U hq hqs hα (cpApply_isDensityMatrix hV hρ) (hsupp ρ hρ)
        hδ0 hδ1).2
      have h2 : sandwichedRenyiDiv α (cpApply V ρ) (spectralMatrix U q) ≤ S := by
        refine le_csSup ⟨B, ?_⟩ ⟨ρ, hρ, rfl⟩
        rintro w ⟨ρ', hρ', rfl⟩
        exact hB _ (cpApply_isDensityMatrix hV hρ') (hsupp ρ' hρ')
      linarith
    have hlim : Tendsto (fun δ : ℝ => S - Real.log (1 - δ)) (𝓝[>] 0) (𝓝 S) := by
      have h1 : ContinuousAt (fun δ : ℝ => S - Real.log (1 - δ)) 0 := by
        refine continuousAt_const.sub (ContinuousAt.log (by fun_prop) (by norm_num))
      have h2 := h1.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using h2
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with δ hδ
    exact hle δ hδ.1 hδ.2
  refine le_antisymm ?_ (le_csInf ?_ hlow)
  · refine le_csInf (sr_chiStar_radius_nonempty hV hdA) ?_
    rintro u ⟨σ, hσ, hpos, rfl⟩
    refine csInf_le ⟨_, hlow⟩ ⟨σ, hσ, fun ρ _ v hv => ?_, rfl⟩
    have h1 : v = 0 := by
      by_contra hne
      have h2 := hpos.dotProduct_mulVec_pos hne
      rw [hv, dotProduct_zero] at h2
      exact lt_irrefl _ h2
    rw [h1, Matrix.mulVec_zero]
  · obtain ⟨u, σ, hσ, hpos, hu⟩ := sr_chiStar_radius_nonempty (α := α) hV hdA
    refine ⟨u, σ, hσ, fun ρ _ v hv => ?_, hu⟩
    have h1 : v = 0 := by
      by_contra hne
      have h2 := hpos.dotProduct_mulVec_pos hne
      rw [hv, dotProduct_zero] at h2
      exact lt_irrefl _ h2
    rw [h1, Matrix.mulVec_zero]

/-- The cited radius formula gives the one with full-rank states. -/
theorem MosonyiOgawaRadius.fullRank (hRadius : MosonyiOgawaRadius) : FullRankRadiusFormula :=
  fun α hα _ _ _ V hV hdA =>
    (hRadius α hα V hV hdA).trans (sandwichedRadius_eq_fullRankRadius hV hdA hα)

end Radius

end QubitAdditivity
