/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import QubitAdditivity.Separable.FiniteNorm
public import QubitAdditivity.Separable.Entropy

/-!
# The norms of a reduced state from finite blocks

For a unit vector `ψ` of `ℓ²(α × β)` and `1 ≤ r ≤ ∞` the norm of order `r` of `Tr_B |ψ⟩⟨ψ|` is the
supremum of the norms of the finite blocks of `ψ`.
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder ENNReal InnerProductSpace
open Filter Topology

variable {α β : Type*}

/-- The norm of order `r` of the block `s × t` of a vector. -/
noncomputable def blockNorm [DecidableEq α] [DecidableEq β] (r : ℝ≥0∞) (s : Finset α)
    (t : Finset β) (ψ : α × β → ℂ) : ℝ :=
  pureNorm r fun p : s × t => ψ (p.1, p.2)

section Finite

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {K : Type*} [DecidableEq K] {c : σ × K → ℂ}
  {R : Matrix σ σ ℂ} {r : ℝ≥0∞}

lemma posSemidef_of_hasSum (hR : ∀ a j, HasSum (fun k => c (a, k) * star (c (j, k))) (R a j)) :
    R.PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨isHermitian_of_hasSum hR, fun x => ?_⟩
  have hc : Continuous fun M : σ → σ → ℂ => star x ⬝ᵥ ((M : Matrix σ σ ℂ) *ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec]
    fun_prop
  have ht : Tendsto (fun F : Finset K => (ptraceR (pureProj fun p : σ × F => c (p.1, p.2)) :
      σ → σ → ℂ)) atTop (𝓝 (R : σ → σ → ℂ)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => by
      simp only [ptraceR_block]
      exact hR i j
  exact ge_of_tendsto ((hc.tendsto _).comp ht) (Eventually.of_forall fun F =>
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp (ptraceR_pureProj_posSemidef'
      fun p : σ × F => c (p.1, p.2))).2 x)

lemma tendsto_pureNorm_sum (hr : 1 ≤ r)
    (hR : ∀ a j, HasSum (fun k => c (a, k) * star (c (j, k))) (R a j)) :
    Tendsto (fun F : Finset K => pureNorm r fun p : σ × F => c (p.1, p.2)) atTop
      (𝓝 (matNorm r R)) := by
  refine tendsto_matNorm (fun F => ptraceR_pureProj_posSemidef' _) (posSemidef_of_hasSum hR)
    (fun i j => ?_) hr
  simp only [ptraceR_block]
  exact hR i j

lemma pureNorm_le_sum (hr : 1 ≤ r)
    (hR : ∀ a j, HasSum (fun k => c (a, k) * star (c (j, k))) (R a j)) (F : Finset K) :
    pureNorm r (fun p : σ × F => c (p.1, p.2)) ≤ matNorm r R :=
  ge_of_tendsto (tendsto_pureNorm_sum hr hR) ((eventually_ge_atTop F).mono fun F' hF' =>
    pureNorm_comp_snd_le hr (fun p : σ × F' => c (p.1, p.2)) (f := Set.inclusion hF')
      (Set.inclusion_injective hF'))

end Finite

/-! ### The spectral side -/

section Sup

variable {N : Type*} [DecidableEq N] {q : N → ℝ} {r : ℝ≥0∞}

/-- The norm of finitely many eigenvalues. -/
noncomputable def weightNorm (r : ℝ≥0∞) (q : N → ℝ) (M : Finset N) : ℝ :=
  matNorm r (Matrix.diagonal fun i : M => (q i : ℂ))

lemma iSup_weightNorm_real (hq : ∀ n, 0 ≤ q n) {r : ℝ} (hr : 1 ≤ r) :
    (∑' n, ENNReal.ofReal (q n) ^ r) ^ (1 / r) =
      ⨆ M : Finset N, ENNReal.ofReal (weightNorm (ENNReal.ofReal r) q M) := by
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hr
  rw [ENNReal.tsum_eq_iSup_sum]
  have h1 := (ENNReal.orderIsoRpow (1 / r) (by positivity)).map_iSup
    fun M : Finset N => ∑ n ∈ M, ENNReal.ofReal (q n) ^ r
  simp only [ENNReal.orderIsoRpow_apply] at h1
  rw [h1]
  refine iSup_congr fun M => ?_
  rw [weightNorm, matNorm_ofReal hr0.le, schattenNorm_diagonal (d := fun i : M => q i) (fun i => hq i) hr,
    ← ENNReal.ofReal_rpow_of_nonneg (x := ∑ i : M, q i ^ r)
      (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hq i) r) (by positivity),
    Finset.sum_coe_sort M fun n => q n ^ r,
    ENNReal.ofReal_sum_of_nonneg fun n _ => Real.rpow_nonneg (hq n) r]
  congr 1
  exact Finset.sum_congr rfl fun n _ => ENNReal.ofReal_rpow_of_nonneg (hq n) hr0.le

lemma iSup_weightNorm_top (hq : ∀ n, 0 ≤ q n) :
    ⨆ n, ENNReal.ofReal (q n) = ⨆ M : Finset N, ENNReal.ofReal (weightNorm ⊤ q M) := by
  refine le_antisymm (iSup_le fun n => ?_) (iSup_le fun M => ?_)
  · refine le_trans (ENNReal.ofReal_le_ofReal ?_)
      (le_iSup (fun M : Finset N => ENNReal.ofReal (weightNorm ⊤ q M)) {n})
    rw [weightNorm, matNorm_top]
    exact le_schattenInftyNorm_diagonal (d := fun i : ({n} : Finset N) => q i) (fun i => hq i)
      ⟨n, Finset.mem_singleton_self n⟩
  · by_cases htop : ⨆ n, ENNReal.ofReal (q n) = ⊤
    · rw [htop]; exact le_top
    rw [ENNReal.ofReal_le_iff_le_toReal htop, weightNorm, matNorm_top]
    refine schattenInftyNorm_diagonal_le (d := fun i : M => q i) (fun i => hq i)
      ENNReal.toReal_nonneg fun i => ?_
    rw [← ENNReal.ofReal_le_iff_le_toReal htop]
    exact le_iSup (fun n => ENNReal.ofReal (q n)) i

end Sup

section Blocks

variable [DecidableEq α] [DecidableEq β] {ψ : α × β → ℂ} {r : ℝ≥0∞}

lemma blockNorm_nonneg (hr : 1 ≤ r) (s : Finset α) (t : Finset β) (ψ : α × β → ℂ) :
    0 ≤ blockNorm r s t ψ := pureNorm_nonneg hr _

lemma blockNorm_mono (hr : 1 ≤ r) {s s' : Finset α} {t t' : Finset β} (hs : s ⊆ s') (ht : t ⊆ t')
    (ψ : α × β → ℂ) : blockNorm r s t ψ ≤ blockNorm r s' t' ψ :=
  pureNorm_comp_le hr (fun p : s' × t' => ψ (p.1, p.2)) (f := Set.inclusion hs)
    (g := Set.inclusion ht) (Set.inclusion_injective hs) (Set.inclusion_injective ht)

lemma continuous_blockNorm (hr : 1 ≤ r) (s : Finset α) (t : Finset β) :
    Continuous (blockNorm r s t : (α × β → ℂ) → ℝ) :=
  (continuous_pureNorm hr).comp (by fun_prop)

lemma tendsto_blockNorm (hr : 1 ≤ r) (hψ : HasSum (fun p => ‖ψ p‖ ^ 2) 1) (s : Finset α) :
    Tendsto (fun t : Finset β => blockNorm r s t ψ) atTop (𝓝 (matNorm r (reducedBlock ψ s))) :=
  tendsto_pureNorm_sum (c := fun p : s × β => ψ (p.1, p.2)) hr fun a j => hasSum_row_block hψ a j

lemma blockNorm_le_reducedBlock (hr : 1 ≤ r) (hψ : HasSum (fun p => ‖ψ p‖ ^ 2) 1) (s : Finset α)
    (t : Finset β) : blockNorm r s t ψ ≤ matNorm r (reducedBlock ψ s) :=
  pureNorm_le_sum (c := fun p : s × β => ψ (p.1, p.2)) hr (fun a j => hasSum_row_block hψ a j) t

section SpectralSide

variable {N : Type*} [DecidableEq N] {q : N → ℝ} {e : N → L2 α}

omit [DecidableEq β] in
lemma pureNorm_gram_swap (hr : 1 ≤ r) (M : Finset N) (s : Finset α) :
    pureNorm r (fun p : M × s => (Real.sqrt (q p.1) : ℂ) * e p.1 p.2) =
      pureNorm r fun p : s × M => scaledVec q e s (p.1, p.2) :=
  pureNorm_swap hr fun p : s × M => scaledVec q e s (p.1, p.2)

omit [DecidableEq β] in
lemma tendsto_gram (hr : 1 ≤ r) (hq : ∀ n, 0 ≤ q n) (he : Orthonormal ℂ e) (M : Finset N) :
    Tendsto (fun s : Finset α => pureNorm r fun p : s × M => scaledVec q e s (p.1, p.2)) atTop
      (𝓝 (weightNorm r q M)) := by
  have h := tendsto_pureNorm_sum (c := fun p : M × α => (Real.sqrt (q p.1) : ℂ) * e p.1 p.2) hr
    (hasSum_gram hq he M)
  exact h.congr fun s => pureNorm_gram_swap hr M s

omit [DecidableEq β] in
lemma scaledVec_le_weightNorm (hr : 1 ≤ r) (hq : ∀ n, 0 ≤ q n) (he : Orthonormal ℂ e)
    (M : Finset N) (s : Finset α) :
    pureNorm r (fun p : s × M => scaledVec q e s (p.1, p.2)) ≤ weightNorm r q M := by
  rw [← pureNorm_gram_swap hr M s]
  exact pureNorm_le_sum (c := fun p : M × α => (Real.sqrt (q p.1) : ℂ) * e p.1 p.2) hr
    (hasSum_gram hq he M) s

lemma blockNorm_le_of_weightNorm (hr : 1 ≤ r) (hψ : HasSum (fun p => ‖ψ p‖ ^ 2) 1)
    (hq : ∀ n, 0 ≤ q n) (he : Orthonormal ℂ e)
    (hentry : ∀ a j, HasSum (fun n => (q n : ℂ) * (e n a * star (e n j)))
      (traceRight (pureProj ψ) a j)) {G : ℝ} (hG : ∀ M, weightNorm r q M ≤ G) (s : Finset α)
    (t : Finset β) : blockNorm r s t ψ ≤ G :=
  (blockNorm_le_reducedBlock hr hψ s t).trans
    (le_of_tendsto (tendsto_pureNorm_sum hr (hasSum_scaledVec hq hentry s))
      (Eventually.of_forall fun M => (scaledVec_le_weightNorm hr hq he M s).trans (hG M)))

lemma weightNorm_le_of_blockNorm (hr : 1 ≤ r) (hψ : HasSum (fun p => ‖ψ p‖ ^ 2) 1)
    (hq : ∀ n, 0 ≤ q n) (he : Orthonormal ℂ e)
    (hentry : ∀ a j, HasSum (fun n => (q n : ℂ) * (e n a * star (e n j)))
      (traceRight (pureProj ψ) a j)) {G : ℝ} (hG : ∀ s t, blockNorm r s t ψ ≤ G) (M : Finset N) :
    weightNorm r q M ≤ G :=
  le_of_tendsto (tendsto_gram hr hq he M) (Eventually.of_forall fun s =>
    (pureNorm_le_sum hr (hasSum_scaledVec hq hentry s) M).trans
      (le_of_tendsto (tendsto_blockNorm hr hψ s) (Eventually.of_forall fun t => hG s t)))

/-- The supremum over the blocks is the supremum over the finite sets of eigenvalues. -/
lemma iSup_blockNorm_eq (hr : 1 ≤ r) (hψ : HasSum (fun p => ‖ψ p‖ ^ 2) 1)
    (hq : ∀ n, 0 ≤ q n) (he : Orthonormal ℂ e)
    (hentry : ∀ a j, HasSum (fun n => (q n : ℂ) * (e n a * star (e n j)))
      (traceRight (pureProj ψ) a j)) :
    ⨆ p : Finset α × Finset β, ENNReal.ofReal (blockNorm r p.1 p.2 ψ) =
      ⨆ M : Finset N, ENNReal.ofReal (weightNorm r q M) := by
  refine le_antisymm (iSup_le fun p => ?_) (iSup_le fun M => ?_)
  · by_cases htop : ⨆ M : Finset N, ENNReal.ofReal (weightNorm r q M) = ⊤
    · rw [htop]; exact le_top
    rw [ENNReal.ofReal_le_iff_le_toReal htop]
    refine blockNorm_le_of_weightNorm hr hψ hq he hentry (fun M => ?_) p.1 p.2
    rw [← ENNReal.ofReal_le_iff_le_toReal htop]
    exact le_iSup (fun M : Finset N => ENNReal.ofReal (weightNorm r q M)) M
  · by_cases htop : ⨆ p : Finset α × Finset β, ENNReal.ofReal (blockNorm r p.1 p.2 ψ) = ⊤
    · rw [htop]; exact le_top
    rw [ENNReal.ofReal_le_iff_le_toReal htop]
    refine weightNorm_le_of_blockNorm hr hψ hq he hentry (fun s t => ?_) M
    rw [← ENNReal.ofReal_le_iff_le_toReal htop]
    exact le_iSup (fun p : Finset α × Finset β => ENNReal.ofReal (blockNorm r p.1 p.2 ψ)) (s, t)

end SpectralSide

/-- **The norm of the reduced state is the supremum over the finite blocks.** -/
theorem stateNorm_eq_iSup (hr : 1 ≤ r) (hψ : HasSum (fun p => ‖ψ p‖ ^ 2) 1) :
    stateNorm r (traceRight (pureProj ψ)) =
      ⨆ p : Finset α × Finset β, ENNReal.ofReal (blockNorm r p.1 p.2 ψ) := by
  classical
  obtain ⟨N, q, e, hq, _, he, hentry, hS⟩ := exists_spectral hψ
  rw [iSup_blockNorm_eq hr hψ hq he hentry]
  by_cases htop : r = ⊤
  · subst htop
    rw [stateNorm, if_pos rfl, ← iSup_weightNorm_top hq]
    -- compare the two suprema through the numbers of eigenvalues above a level
    have hlevel : ∀ c : ℝ, 0 ≤ c → ((∀ x : ℝ,
        Module.finrank ℂ (eigenspaceOf (traceRight (pureProj ψ)) x) ≠ 0 → x ≤ c) ↔
          ∀ n, q n ≤ c) := by
      intro c hc
      have h1 := hS (fun x => if c < x then 1 else 0) (by simp [not_lt.mpr hc])
      constructor
      · intro h n
        have h2 : ∑' n, (if c < q n then (1 : ℝ≥0∞) else 0) = 0 := by
          rw [← h1, ENNReal.tsum_eq_zero]
          intro x
          by_cases hx : c < x
          · have h3 : Module.finrank ℂ (eigenspaceOf (traceRight (pureProj ψ)) x) = 0 := by
              by_contra h4
              exact absurd (h x h4) (not_le.mpr hx)
            simp [h3]
          · simp [hx]
        have h3 := ENNReal.tsum_eq_zero.mp h2 n
        by_contra h4
        simp [not_le.mp h4] at h3
      · intro h x hx
        have h2 : ∑' x : ℝ, (Module.finrank ℂ (eigenspaceOf (traceRight (pureProj ψ)) x) : ℝ≥0∞) *
            (if c < x then (1 : ℝ≥0∞) else 0) = 0 := by
          rw [h1, ENNReal.tsum_eq_zero]
          intro n
          simp [not_lt.mpr (h n)]
        have h3 := ENNReal.tsum_eq_zero.mp h2 x
        by_contra h4
        simp [not_le.mp h4, hx] at h3
    refine le_antisymm (iSup₂_le fun x hx => ?_) (iSup_le fun n => ?_)
    · by_cases hG : ⨆ n, ENNReal.ofReal (q n) = ⊤
      · rw [hG]; exact le_top
      rw [ENNReal.ofReal_le_iff_le_toReal hG]
      refine (hlevel _ ENNReal.toReal_nonneg).mpr (fun n => ?_) x hx
      rw [← ENNReal.ofReal_le_iff_le_toReal hG]
      exact le_iSup (fun n => ENNReal.ofReal (q n)) n
    · set G := ⨆ (x : ℝ) (_ : Module.finrank ℂ (eigenspaceOf (traceRight (pureProj ψ)) x) ≠ 0),
        ENNReal.ofReal x
      by_cases hG : G = ⊤
      · rw [hG]; exact le_top
      rw [ENNReal.ofReal_le_iff_le_toReal hG]
      refine (hlevel _ ENNReal.toReal_nonneg).mp (fun x hx => ?_) n
      rw [← ENNReal.ofReal_le_iff_le_toReal hG]
      exact le_iSup₂ (f := fun (x : ℝ) (_ : Module.finrank ℂ
        (eigenspaceOf (traceRight (pureProj ψ)) x) ≠ 0) => ENNReal.ofReal x) x hx
  · have hr1 : 1 ≤ r.toReal := by
      simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top htop).mpr hr
    have hr0 : 0 < r.toReal := lt_of_lt_of_le one_pos hr1
    rw [stateNorm, if_neg htop, hS (fun x => ENNReal.ofReal x ^ r.toReal) (by simp [hr0]),
      iSup_weightNorm_real hq hr1, ENNReal.ofReal_toReal htop]

end Blocks

end QubitAdditivity
