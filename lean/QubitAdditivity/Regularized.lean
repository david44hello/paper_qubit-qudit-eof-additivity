/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib
public import QubitAdditivity.Core
public import QubitAdditivity.Auxiliary
public import QubitAdditivity.EntanglementOfFormation
public import QubitAdditivity.HolevoClassicalCapacity
public import QubitAdditivity.SandwichedRenyi
public import QubitAdditivity.ConcaveRoofAndSimCost
public import QubitAdditivity.MaxChannelFormation

/-!
# The regularized quantities

The limits in the definitions of `entanglementCost`, `classicalCapacity`, `sandwichedCapacity` and
`parallelCostFormula` exist, by Fekete's lemma. This file proves it and collects the laws that
the main theorems use.
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

section Fekete

/-- Fekete's lemma for `n ↦ a (n + 1) / (n + 1)`, with the limit written as `limUnder`. -/
lemma tendsto_limUnder_of_subadditive {a : ℕ → ℝ} {c : ℝ} (hsub : Subadditive a)
    (hbelow : ∀ n : ℕ, -(n * c) ≤ a n) :
    Tendsto (fun n : ℕ => ((n + 1 : ℝ)⁻¹) * a (n + 1)) atTop
      (𝓝 (limUnder atTop fun n : ℕ => ((n + 1 : ℝ)⁻¹) * a (n + 1))) := by
  have hbdd : BddBelow (Set.range fun n : ℕ => a n / n) := by
    refine ⟨min (-c) 0, ?_⟩
    rintro _ ⟨n, rfl⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      refine le_trans (min_le_left _ _) ?_
      rw [le_div_iff₀ hpos]
      linarith [hbelow n]
  have hlim := (tendsto_add_atTop_iff_nat 1).2 (hsub.tendsto_lim hbdd)
  have hfun : (fun n : ℕ => a (n + 1) / ((n + 1 : ℕ) : ℝ)) =
      fun n : ℕ => ((n + 1 : ℝ)⁻¹) * a (n + 1) := by
    funext n
    push_cast
    rw [div_eq_inv_mul]
  rw [hfun] at hlim
  exact tendsto_nhds_limUnder ⟨_, hlim⟩

/-- The same for a superadditive sequence that grows at most linearly. -/
lemma tendsto_limUnder_of_superadditive {a : ℕ → ℝ} {c : ℝ}
    (hsup : ∀ m n : ℕ, a m + a n ≤ a (m + n)) (habove : ∀ n : ℕ, a n ≤ n * c) :
    Tendsto (fun n : ℕ => ((n + 1 : ℝ)⁻¹) * a (n + 1)) atTop
      (𝓝 (limUnder atTop fun n : ℕ => ((n + 1 : ℝ)⁻¹) * a (n + 1))) := by
  have hneg := tendsto_limUnder_of_subadditive (a := fun n => -a n) (c := c)
    (fun m n => by linarith [hsup m n]) (fun n => by linarith [habove n])
  have hneg2 := hneg.neg
  refine tendsto_nhds_limUnder ⟨_, hneg2.congr fun n => ?_⟩
  ring

end Fekete

section TensorPowers

/-- Reassociation of three Stinespring operators. -/
lemma isStinespringReindex_assoc {a1 a2 a3 b1 b2 b3 e1 e2 e3 : ℕ}
    (U : Matrix (Fin b1 × Fin e1) (Fin a1) ℂ)
    (V : Matrix (Fin b2 × Fin e2) (Fin a2) ℂ)
    (W : Matrix (Fin b3 × Fin e3) (Fin a3) ℂ) :
    IsStinespringReindex (cpTensorFin U (cpTensorFin V W)) (cpTensorFin (cpTensorFin U V) W) := by
  let shift : ∀ a b c : ℕ, Fin (a * (b * c)) ≃ Fin ((a * b) * c) := fun a b c =>
    (finProdFinEquiv.symm.trans ((finProdFinEquiv.symm.prodCongr (Equiv.refl (Fin c))).trans
      ((Equiv.prodAssoc (Fin a) (Fin b) (Fin c)).trans
        (((Equiv.refl (Fin a)).prodCongr finProdFinEquiv).trans finProdFinEquiv)))).symm
  refine ⟨shift a1 a2 a3, shift b1 b2 b3, shift e1 e2 e3, fun p a => ?_⟩
  simp [cpTensorFin, shift, mul_assoc]

/-- `V^{⊗(m+n)}` is `V^{⊗m} ⊗ V^{⊗n}` up to reindexing. -/
lemma isStinespringReindex_pow_add {dA dB dE : ℕ} (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ)
    (m n : ℕ) :
    IsStinespringReindex (cpTensorFin (cpTensorPow V m) (cpTensorPow V n)) (cpTensorPow V (m + n)) := by
  induction n with
  | zero =>
      refine sr_isStinespringReindex_symm ⟨finCongr (by simp), finCongr (by simp),
        finCongr (by simp), fun p a => ?_⟩
      simp only [cpTensorFin, cpTensorPow, mul_one, Nat.add_zero]
      congr 1
      · apply Prod.ext <;> apply Fin.ext <;> simp [finProdFinEquiv, Fin.divNat] <;> rfl
      · apply Fin.ext; simp [finProdFinEquiv, Fin.divNat]; rfl
  | succ n ih =>
      exact sr_isStinespringReindex_trans
        (isStinespringReindex_assoc (cpTensorPow V m) (cpTensorPow V n) V)
        (sr_isStinespringReindex_cpTensorFin ih (sr_isStinespringReindex_refl V))

/-- `E_F(ρ^{⊗(m+n)} ⊗ τ) = E_F(ρ^{⊗m} ⊗ (ρ^{⊗n} ⊗ τ))`. -/
lemma entanglementOfFormation_pow_add_tensor {dA dB : ℕ}
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) (m : ℕ) :
    ∀ (n : ℕ) {d1 d2 : ℕ} (τ : Matrix (Fin d1 × Fin d2) (Fin d1 × Fin d2) ℂ),
      entanglementOfFormation (bipartiteTensorFin (bipartiteTensorPow ρ (m + n)) τ) =
        entanglementOfFormation
          (bipartiteTensorFin (bipartiteTensorPow ρ m) (bipartiteTensorFin (bipartiteTensorPow ρ n) τ))
  | 0, _, _, τ => by
      have hunit : entanglementOfFormation (bipartiteTensorFin (bipartiteTensorPow ρ m)
          (bipartiteTensorFin trivialOneState τ)) =
          entanglementOfFormation (bipartiteTensorFin (bipartiteTensorPow ρ m) τ) := by
        rw [entanglementOfFormation_bipartiteTensorFin_swap12,
          entanglementOfFormation_bipartiteTensorFin_unit_left]
      exact hunit.symm
  | n + 1, _, _, τ => by
      have h1 : entanglementOfFormation
          (bipartiteTensorFin (bipartiteTensorPow ρ (m + (n + 1))) τ) =
          entanglementOfFormation
            (bipartiteTensorFin (bipartiteTensorPow ρ (m + n)) (bipartiteTensorFin ρ τ)) :=
        entanglementOfFormation_bipartiteTensorFin_assoc (bipartiteTensorPow ρ (m + n)) ρ τ
      rw [h1, entanglementOfFormation_pow_add_tensor ρ m n]
      exact (entanglementOfFormation_bipartiteTensorFin_assoc_right
        (bipartiteTensorPow ρ m) (bipartiteTensorPow ρ n) ρ τ).symm

end TensorPowers

section Cost

/-- The limit in the definition of the entanglement cost exists for every state. -/
theorem entanglementCost_tendsto {dA dB : ℕ}
    (ω : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) (hω : IsDensityMatrix ω) :
    Tendsto
      (fun n : ℕ => ((n + 1 : ℝ)⁻¹) * entanglementOfFormation (bipartiteTensorPow ω (n + 1)))
      atTop (𝓝 (entanglementCost ω)) := by
  refine tendsto_limUnder_of_subadditive
    (a := fun n => entanglementOfFormation (bipartiteTensorPow ω n)) (c := 0) ?_ ?_
  · intro m n
    have h := entanglementOfFormation_pow_add_tensor ω m n trivialOneState
    have hright : entanglementOfFormation (bipartiteTensorFin (bipartiteTensorPow ω m)
        (bipartiteTensorFin (bipartiteTensorPow ω n) trivialOneState)) =
        entanglementOfFormation
          (bipartiteTensorFin (bipartiteTensorPow ω m) (bipartiteTensorPow ω n)) := by
      have h2 := entanglementOfFormation_pow_add_tensor ω m n trivialOneState
      rw [← entanglementOfFormation_bipartiteTensorFin_assoc,
        entanglementOfFormation_bipartiteTensorFin_unit_right]
    rw [entanglementOfFormation_bipartiteTensorFin_unit_right, hright] at h
    change entanglementOfFormation (bipartiteTensorPow ω (m + n)) ≤ _
    rw [h, entanglementOfFormation_bipartiteTensorFin]
    exact entanglementOfFormation_subadd (bipartiteTensorPow_isDensityMatrix hω m)
      (bipartiteTensorPow_isDensityMatrix hω n)
  · intro n
    simp only [mul_zero, neg_zero]
    refine Real.sInf_nonneg ?_
    rintro v ⟨k, t, ψ, hdec, rfl⟩
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hdec.1 j)
      (vnEntropy_nonneg_of_isDensityMatrix
        (ptraceR_isDensityMatrix (pureProj_isDensityMatrix (hdec.2.2.1 j))))

/-- The laws of the entanglement cost. -/
noncomputable def costLaws : CostLaws where
  EC := fun ω => entanglementCost ω
  hEC_reg := fun ω hω => entanglementCost_tendsto ω hω

end Cost

section Capacity

/-- The von Neumann entropy is at most the logarithm of the dimension. -/
lemma vnEntropy_le_log_dim {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensityMatrix ρ) :
    vnEntropy ρ ≤ Real.log d := by
  have hsum : ∑ i, hermEigenvalues ρ i = 1 := by
    have htr : ρ.trace.re = 1 := by rw [hρ.2, Complex.one_re]
    have heig : hermEigenvalues ρ = hρ.1.isHermitian.eigenvalues := by
      simp [hermEigenvalues, hρ.1.isHermitian]
    rw [heig]
    exact (herm_trace_re_eq_sum_eigs hρ.1.isHermitian).symm.trans htr
  have hnn : ∀ i, 0 ≤ hermEigenvalues ρ i := by
    intro i
    simp only [hermEigenvalues, hρ.1.isHermitian, dite_true]
    exact hρ.1.eigenvalues_nonneg i
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp at hsum
    · exact hd
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hterm : ∀ i, -xLogx (hermEigenvalues ρ i) ≤
      hermEigenvalues ρ i * Real.log d + ((d : ℝ)⁻¹ - hermEigenvalues ρ i) := by
    intro i
    unfold xLogx
    split_ifs with hle
    · have h0 : hermEigenvalues ρ i = 0 := le_antisymm hle (hnn i)
      rw [h0]; simp
    · push Not at hle
      have hlog := Real.log_le_sub_one_of_pos (mul_pos (inv_pos.mpr hd') (inv_pos.mpr hle))
      rw [Real.log_mul (inv_ne_zero hd'.ne') (inv_ne_zero hle.ne'), Real.log_inv, Real.log_inv] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hle.le
      have hsimp : hermEigenvalues ρ i * ((d : ℝ)⁻¹ * (hermEigenvalues ρ i)⁻¹ - 1) =
          (d : ℝ)⁻¹ - hermEigenvalues ρ i := by
        field_simp
      rw [hsimp] at hmul
      nlinarith
  unfold vnEntropy
  rw [← Finset.sum_neg_distrib]
  refine le_trans (Finset.sum_le_sum fun i _ => hterm i) (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum, Finset.sum_sub_distrib, hsum]
  simp [hd'.ne']

/-- `χ(N) ≤ log d_B`. -/
lemma holevoCap_le_log_dim {dA dB dE : ℕ} {V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ}
    (hV : IsCPTP V) (hdA : 0 < dA) : holevoCap V ≤ Real.log dB := by
  obtain ⟨ρ0, hρ0⟩ := exists_densityMatrix_fin hdA
  refine csSup_le ⟨_, ρ0, hρ0, rfl⟩ ?_
  rintro u ⟨ρ, hρ, rfl⟩
  have h1 := vnEntropy_le_log_dim (cpApply_isDensityMatrix hV hρ)
  have h2 := outputEntropyRoof_nonneg hV hρ
  unfold holevoAt
  linarith

/-- `χ(N) + χ(M) ≤ χ(N ⊗ M)` for all channels. -/
lemma holevoCap_superadd {dA dB dE dA' dB' dE' : ℕ}
    {V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ} {W : Matrix (Fin dB' × Fin dE') (Fin dA') ℂ}
    (hV : IsCPTP V) (hW : IsCPTP W) (hdA : 0 < dA) (hdA' : 0 < dA') :
    holevoCap V + holevoCap W ≤ holevoCap (cpTensorFin V W) := by
  obtain ⟨ρ0, hρ0⟩ := exists_densityMatrix_fin hdA
  obtain ⟨σ0, hσ0⟩ := exists_densityMatrix_fin hdA'
  have hpair : ∀ ρ σ, IsDensityMatrix ρ → IsDensityMatrix σ →
      holevoAt V ρ + holevoAt W σ ≤ holevoCap (cpTensorFin V W) := by
    intro ρ σ hρ hσ
    refine le_trans (holevoAt_kronecker hV hW hρ hσ) ?_
    have hkr : IsDensityMatrix (Matrix.kronecker ρ σ) := by
      refine ⟨kronecker_posSemidef hρ.1 hσ.1, ?_⟩
      rw [sr_trace_kronecker, hρ.2, hσ.2, mul_one]
    have heq : cpTensorFin V W =
        Matrix.reindex (finProdFinEquiv.prodCongr finProdFinEquiv) finProdFinEquiv
          (cpTensor V W) := by
      ext ⟨b, e⟩ a; simp [cpTensorFin, cpTensor, Equiv.prodCongr_symm, Equiv.prodCongr_apply]
    rw [← holevoAt_reindex finProdFinEquiv finProdFinEquiv finProdFinEquiv (cpTensor V W) _ hkr.1,
      ← heq]
    exact le_csSup (holevoCap_bddAbove (cpTensorFin_isCPTP hV hW))
      ⟨_, reindex_isDensityMatrix finProdFinEquiv hkr, rfl⟩
  have h1 : ∀ σ, IsDensityMatrix σ →
      holevoCap V ≤ holevoCap (cpTensorFin V W) - holevoAt W σ := by
    intro σ hσ
    refine csSup_le ⟨_, ρ0, hρ0, rfl⟩ ?_
    rintro u ⟨ρ, hρ, rfl⟩
    linarith [hpair ρ σ hρ hσ]
  have h2 : holevoCap W ≤ holevoCap (cpTensorFin V W) - holevoCap V := by
    refine csSup_le ⟨_, σ0, hσ0, rfl⟩ ?_
    rintro u ⟨σ, hσ, rfl⟩
    linarith [h1 σ hσ]
  linarith

/-- `χ` does not change under reindexing. -/
lemma holevoCap_of_isStinespringReindex {dA dB dE dA' dB' dE' : ℕ}
    {V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ} {V' : Matrix (Fin dB' × Fin dE') (Fin dA') ℂ}
    (h : IsStinespringReindex V V') : holevoCap V' = holevoCap V := by
  obtain ⟨eA, eB, eE, hV⟩ := h
  have heq : V' = Matrix.reindex (eB.prodCongr eE) eA V := by
    ext ⟨b, e⟩ a; simp [hV, Equiv.prodCongr_symm, Equiv.prodCongr_apply]
  rw [heq, holevoCap_reindex]

/-- The limit in the definition of the classical capacity exists for every channel. -/
theorem classicalCapacity_tendsto {dA dB dE : ℕ} (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ)
    (hV : IsCPTP V) (hdA : 0 < dA) :
    Tendsto (fun n : ℕ => ((n + 1 : ℝ)⁻¹) * holevoCap (cpTensorPow V (n + 1))) atTop
      (𝓝 (classicalCapacity V)) := by
  refine tendsto_limUnder_of_superadditive (a := fun n => holevoCap (cpTensorPow V n))
    (c := Real.log dB) ?_ ?_
  · intro m n
    rw [holevoCap_of_isStinespringReindex (isStinespringReindex_pow_add V m n)]
    exact holevoCap_superadd (cpTensorPow_isCPTP hV m) (cpTensorPow_isCPTP hV n)
      (pow_pos hdA m) (pow_pos hdA n)
  · intro n
    have h := holevoCap_le_log_dim (cpTensorPow_isCPTP hV n) (pow_pos hdA n)
    rwa [Nat.cast_pow, Real.log_pow] at h

/-- The laws of the classical capacity. -/
noncomputable def capacityLaws : CapacityLaws where
  C := fun V => classicalCapacity V
  hC_reg := fun V hV hdA => classicalCapacity_tendsto V hV hdA

end Capacity

section Sandwiched

/-- The limit in the definition of the regularized Rényi capacity exists for every channel, given
the results of Beigi and of Mosonyi and Ogawa. -/
theorem sandwichedCapacity_tendsto (hBeigi : BeigiSuperadditivity) (hRadius : FullRankRadiusFormula)
    (α : ℝ) (hα : 1 < α) {dA dB dE : ℕ} (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ)
    (hV : IsCPTP V) (hdA : 0 < dA) :
    Tendsto (fun n : ℕ => ((n + 1 : ℝ)⁻¹) * sandwichedHolevo α (cpTensorPow V (n + 1))) atTop
      (𝓝 (sandwichedCapacity α V)) := by
  refine tendsto_limUnder_of_superadditive (a := fun n => sandwichedHolevo α (cpTensorPow V n))
    (c := Real.log dB) ?_ ?_
  · intro m n
    have hVm := cpTensorPow_isCPTP hV m
    have hVn := cpTensorPow_isCPTP hV n
    have hdm := pow_pos hdA m
    have hdn := pow_pos hdA n
    refine le_trans (hBeigi α hα _ _ hVm hVn hdm hdn) (le_of_eq ?_)
    rw [hRadius α hα _ (cpTensorFin_isCPTP hVm hVn) (Nat.mul_pos hdm hdn),
      hRadius α hα _ (cpTensorPow_isCPTP hV (m + n)) (pow_pos hdA (m + n))]
    exact (fullRankRadius_reindex hα (cpTensorFin_isCPTP hVm hVn)
      (cpTensorPow_isCPTP hV (m + n)) (Nat.mul_pos hdm hdn)
      (pow_pos hdA (m + n)) (isStinespringReindex_pow_add V m n)).symm
  · intro n
    rw [hRadius α hα _ (cpTensorPow_isCPTP hV n) (pow_pos hdA n)]
    have h := fullRankRadius_le_log_dim hα (cpTensorPow_isCPTP hV n) (pow_pos hdA n)
    rwa [Nat.cast_pow, Real.log_pow] at h

/-- The laws of the sandwiched quantities, given the results of Beigi and of Mosonyi and Ogawa. -/
noncomputable def sandwichedLaws (hBeigi : BeigiSuperadditivity) (hRadius : FullRankRadiusFormula) :
    SandwichedLaws where
  chiStar := fun α _ _ _ V => sandwichedHolevo α V
  CAlpha := fun α _ _ _ V => sandwichedCapacity α V
  Esc := fun R _ _ _ V => strongConverseExponentFormula R V
  hChiStar_radius := fun α hα _ _ _ V hV hdA => hRadius α hα V hV hdA
  hChiStar_superadd := fun α hα _ _ _ _ _ _ V W hV hW h1 h2 => hBeigi α hα V W hV hW h1 h2
  hCAlpha_reg := fun α hα _ _ _ V hV hdA =>
    sandwichedCapacity_tendsto hBeigi hRadius α hα V hV hdA
  hEsc_formula := fun _ _ _ _ _ _ _ _ => rfl

end Sandwiched

section Dilution

/-- For a qubit `A` the sequence in the definition of `a(t)` is constant, `0 ≤ t ≤ 1`. -/
lemma roofExponent_pow (hVuong : VuongTwoRowCompression) {dA dB : ℕ}
    {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ} (hdA : dA ≤ 2) (hρ : IsDensityMatrix ρ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (n : ℕ) :
    ((n + 1 : ℝ)⁻¹) * roofExponent (bipartiteTensorPow ρ (n + 1)) t = roofExponent ρ t := by
  have hne : (n + 1 : ℝ) ≠ 0 := by positivity
  unfold roofExponent
  split_ifs with h
  · rw [cr_concaveRoofLInfty_pow hVuong hdA hρ n, Real.log_pow]
    push_cast; field_simp
  · have hlt : t < 1 := lt_of_le_of_ne ht1 h
    have hr : 1 ≤ 1 / (1 - t) := by rw [one_le_div (by linarith)]; linarith
    rw [cr_concaveRoofL_pow hVuong hdA hρ _ hr n, Real.log_pow]
    push_cast; field_simp

/-- For a qubit `A` the limit `a(t)` exists and is `-log L_{1/(1-t)}(ρ)`. -/
lemma regularizedRoofExponent_eq (hVuong : VuongTwoRowCompression) {dA dB : ℕ}
    {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ} (hdA : dA ≤ 2) (hρ : IsDensityMatrix ρ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    regularizedRoofExponent ρ t = roofExponent ρ t := by
  unfold regularizedRoofExponent
  simp only [roofExponent_pow hVuong hdA hρ ht0 ht1]
  exact tendsto_const_nhds.limUnder_eq

/-- `L_1(ρ) = 1`, so the exponent at `t = 0` is `0`. -/
lemma roofExponent_zero {dA dB : ℕ} {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    (hρ : IsDensityMatrix ρ) : roofExponent ρ 0 = 0 := by
  have hone : ∀ τ : Matrix (Fin dA) (Fin dA) ℂ, IsDensityMatrix τ → schattenNorm 1 τ = 1 := by
    intro τ hτ
    have htr : τ.trace.re = 1 := by rw [hτ.2, Complex.one_re]
    have hsum := (herm_trace_re_eq_sum_eigs hτ.1.isHermitian).symm.trans htr
    rw [schattenNorm_psd_eq τ hτ.1 1]
    simp [hsum]
  have hL : concaveRoofL 1 ρ = 1 := by
    have hset : { v : ℝ | ∃ (k : ℕ) (t : Fin k → ℝ) (ψ : Fin k → Fin dA × Fin dB → ℂ),
        IsPureDecomp ρ k t ψ ∧ v = ∑ j, t j * schattenNorm 1 (ptraceR (pureProj (ψ j))) } = {1} := by
      ext v
      constructor
      · rintro ⟨k, t, ψ, hdec, rfl⟩
        have hterm : ∀ j, t j * schattenNorm 1 (ptraceR (pureProj (ψ j))) = t j := fun j => by
          rw [hone _ (ptraceR_isDensityMatrix (pureProj_isDensityMatrix (hdec.2.2.1 j))), mul_one]
        simp [hterm, hdec.2.1]
      · rintro rfl
        obtain ⟨k, t, ψ, hdec⟩ := exists_pureDecomp_of_isDensityMatrix hρ
        refine ⟨k, t, ψ, hdec, ?_⟩
        have hterm : ∀ j, t j * schattenNorm 1 (ptraceR (pureProj (ψ j))) = t j := fun j => by
          rw [hone _ (ptraceR_isDensityMatrix (pureProj_isDensityMatrix (hdec.2.2.1 j))), mul_one]
        simp [hterm, hdec.2.1]
    unfold concaveRoofL
    rw [hset, csSup_singleton]
  unfold roofExponent
  rw [if_neg zero_ne_one, sub_zero, div_one, hL, Real.log_one, neg_zero]

/-- The laws of the dilution exponent of a state with a qubit `A`. -/
noncomputable def dilutionLaws (hVuong : VuongTwoRowCompression) {dA dB : ℕ}
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) (hdA : dA ≤ 2) (hρ : IsDensityMatrix ρ) :
    DilutionLaws ρ where
  Edil := fun R => dilutionExponentFormula ρ R
  aReg := fun t => regularizedRoofExponent ρ t
  haReg_zero := by
    rw [regularizedRoofExponent_eq hVuong hdA hρ le_rfl zero_le_one, roofExponent_zero hρ]
  haReg_finite := by
    intro t ht0 ht1
    rw [regularizedRoofExponent_eq hVuong hdA hρ ht0.le ht1.le]
    refine (tendsto_const_nhds (x := roofExponent ρ t)).congr fun n => ?_
    rw [← roofExponent_pow hVuong hdA hρ ht0.le ht1.le n]
    simp only [roofExponent, ht1.ne, if_false]
    ring
  haReg_one := by
    rw [regularizedRoofExponent_eq hVuong hdA hρ zero_le_one le_rfl]
    refine (tendsto_const_nhds (x := roofExponent ρ 1)).congr fun n => ?_
    rw [← roofExponent_pow hVuong hdA hρ zero_le_one le_rfl n]
    simp only [roofExponent, ite_true]
    ring
  hEdil_formula := fun _ _ => rfl

end Dilution

section Simulation

/-- `0 ≤ max_ψ E_F((N ⊗ I)(ψ))`. -/
lemma maxChannelEoF_nonneg {dA dB dE : ℕ} (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ) :
    0 ≤ maxChannelEoF V := by
  refine Real.sSup_nonneg ?_
  rintro u ⟨ψ, _, rfl⟩
  refine Real.sInf_nonneg ?_
  rintro v ⟨k, t, φ, hdec, rfl⟩
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hdec.1 j)
    (vnEntropy_nonneg_of_isDensityMatrix
      (ptraceR_isDensityMatrix (pureProj_isDensityMatrix (hdec.2.2.1 j))))

/-- Subadditivity on tensor powers. -/
lemma maxChannelEoF_pow_add {dA dB dE : ℕ} {V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ}
    (hV : IsCPTP V) (hdA : 0 < dA) (m n : ℕ) :
    maxChannelEoF (cpTensorPow V (m + n)) ≤
      maxChannelEoF (cpTensorPow V m) + maxChannelEoF (cpTensorPow V n) := by
  rw [cr_maxChannelEoF_reindex (isStinespringReindex_pow_add V m n)]
  exact maxChannelEoF_subadd (cpTensorPow_isCPTP hV m) (cpTensorPow_isCPTP hV n)
    (pow_pos hdA m) (pow_pos hdA n)

/-- The limit in the definition of the parallel simulation cost exists for every channel. -/
theorem parallelCostFormula_tendsto {dA dB dE : ℕ} (V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ)
    (hV : IsCPTP V) (hdA : 0 < dA) :
    Tendsto (fun n : ℕ => ((n + 1 : ℝ)⁻¹) * maxChannelEoF (cpTensorPow V (n + 1))) atTop
      (𝓝 (parallelCostFormula V)) := by
  refine tendsto_limUnder_of_subadditive (a := fun n => maxChannelEoF (cpTensorPow V n)) (c := 0)
    (fun m n => maxChannelEoF_pow_add hV hdA m n) fun n => ?_
  simpa using maxChannelEoF_nonneg (cpTensorPow V n)

/-- `max_ψ E_F((N^{⊗(n+1)} ⊗ I)(ψ)) ≤ (n+1) max_ψ E_F((N ⊗ I)(ψ))`. -/
lemma maxChannelEoF_pow_le {dA dB dE : ℕ} {V : Matrix (Fin dB × Fin dE) (Fin dA) ℂ}
    (hV : IsCPTP V) (hdA : 0 < dA) (n : ℕ) :
    maxChannelEoF (cpTensorPow V (n + 1)) ≤ (n + 1 : ℝ) * maxChannelEoF V := by
  induction n with
  | zero =>
      rw [cr_maxChannelEoF_reindex (sr_isStinespringReindex_cpTensorPow_one V)]
      simp
  | succ n ih =>
      have h := maxChannelEoF_pow_add hV hdA (n + 1) 1
      rw [cr_maxChannelEoF_reindex (sr_isStinespringReindex_cpTensorPow_one V)] at h
      push_cast
      linarith

/-- The laws of the parallel simulation cost. -/
noncomputable def simulationLaws : SimulationLaws where
  ec := costLaws
  ECpar := fun V => parallelCostFormula V
  hECpar_reg := fun V hV hdA => parallelCostFormula_tendsto V hV hdA
  hECpar_lower := by
    intro dA dB dE V ψ hV hdA hψ
    refine le_of_tendsto_of_tendsto
      (entanglementCost_tendsto _ (cr_channelWithRef_isDensityMatrix hV hψ))
      (parallelCostFormula_tendsto V hV hdA) (Eventually.of_forall fun n => ?_)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← cr_channelWithRef_cpTensorPow]
    exact le_csSup (cr_maxChannelEoF_bddAbove (cpTensorPow_isCPTP hV (n + 1)))
      ⟨_, cr_powRefVec_isUnitVec hψ (n + 1), rfl⟩
  hECpar_upper := by
    intro dA dB dE V hV hdA
    refine le_of_tendsto (parallelCostFormula_tendsto V hV hdA) (Eventually.of_forall fun n => ?_)
    have hpos : (0 : ℝ) < n + 1 := by positivity
    rw [inv_mul_le_iff₀ hpos]
    exact maxChannelEoF_pow_le hV hdA n
  hECpar_subadd := by
    intro dA dB dE dA' dB' dE' V W hV hW hdA hdA'
    refine le_of_tendsto_of_tendsto
      (parallelCostFormula_tendsto _ (cpTensorFin_isCPTP hV hW) (Nat.mul_pos hdA hdA'))
      ((parallelCostFormula_tendsto V hV hdA).add (parallelCostFormula_tendsto W hW hdA'))
      (Eventually.of_forall fun n => ?_)
    dsimp only
    rw [← mul_add, cr_maxChannelEoF_reindex (sr_isStinespringReindex_symm
      (sr_isStinespringReindex_cpTensorPow_prod V W (n + 1)))]
    exact mul_le_mul_of_nonneg_left (maxChannelEoF_subadd (cpTensorPow_isCPTP hV (n + 1))
      (cpTensorPow_isCPTP hW (n + 1)) (pow_pos hdA (n + 1)) (pow_pos hdA' (n + 1))) (by positivity)

end Simulation

end QubitAdditivity
