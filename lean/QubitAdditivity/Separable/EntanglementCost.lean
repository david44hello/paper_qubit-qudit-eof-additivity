/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import QubitAdditivity.Separable.Cost

/-!
# Theorem 1.7 (2)

The entanglement cost of a state with a local qubit is its measure convex roof, and it adds to the
cost of any state with one finite marginal entropy.
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder ENNReal Topology
open Filter

/-! ### Truncation -/

section Truncation

variable {α β : Type}

open scoped Classical in
/-- The truncation of Bob's system to the finite set `S`: a basis vector outside of `S` becomes the
flag `none`, and its name goes to the forgotten system. -/
noncomputable def cut (S : Finset β) (b : β) : Option S × Option β :=
  if h : b ∈ S then (some ⟨b, h⟩, none) else (none, some b)

lemma cut_injective (S : Finset β) : Function.Injective (cut S) := by
  intro b c h
  simp only [cut] at h
  split_ifs at h with h1 h2 h2 <;> simp_all

lemma bobFlag_cut_apply (S : Finset β) (ρ : Matrix (α × β) (α × β) ℂ) (a c : α) (s t : S) :
    bobFlag (cut S) ρ (a, some s) (c, some t) = ρ (a, s) (c, t) := by
  have hs : ∀ s : S, cut S s = (some s, none) := fun s => by simp [cut]
  rw [bobFlag, tsum_eq_single none]
  · rw [← hs s, ← hs t]
    exact extendMat_apply (cut_injective S) _ _ _
  · intro e he
    refine extendMat_left _ _ ?_
    rintro ⟨b, hb⟩
    simp only [cut] at hb
    split_ifs at hb with h
    · exact he (Prod.ext_iff.mp hb).2.symm
    · simp at hb

variable [Countable α] [Countable β]

/-- The measure convex roof is the supremum of the truncated ones. -/
theorem formationRoof_le_iSup_cut {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsState ρ) :
    formationRoof ρ ≤ ⨆ S : Finset β, formationRoof (bobFlag (cut S) ρ) := by
  classical
  set M := ⨆ S : Finset β, formationRoof (bobFlag (cut S) ρ)
  obtain ⟨s, hs⟩ := exists_seq_tendsto (atTop : Filter (Finset α))
  obtain ⟨t, ht⟩ := exists_seq_tendsto (atTop : Filter (Finset β))
  have h1 := tendsto_squareTrace hρ.2 hs ht
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h1.eventually (lt_mem_nhds (zero_lt_one' ℝ)))
  have hshift := tendsto_add_atTop_nat N
  let T : ℕ → ℝ := fun n => squareTrace ρ (s (n + N)) (t (n + N))
  have hT : ∀ n, 0 < T n := fun n => hN _ (Nat.le_add_left N n)
  have hT1 : Tendsto T atTop (𝓝 1) := h1.comp hshift
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε : ∀ n, 0 < ε n := fun n => by positivity
  choose μ ρ' hμ hρ' hI using fun n : ℕ =>
    exists_represents_extend (i := (Subtype.val : s (n + N) → α))
      (j := (Subtype.val : t (n + N) → β)) Subtype.val_injective Subtype.val_injective
      (isDensityMatrix_block hρ.1 (hT n)) (hε n)
  have hinv : Tendsto (fun n => (((T n)⁻¹ : ℝ) : ℂ)) atTop (𝓝 1) := by
    have h3 := (Complex.continuous_ofReal.tendsto _).comp (hT1.inv₀ one_ne_zero)
    rwa [inv_one, Complex.ofReal_one] at h3
  have hlim : ∀ p q, Tendsto (fun n => ρ' n p q) atTop (𝓝 (ρ p q)) := by
    intro p q
    have h2 := hinv.mul_const (ρ p q)
    rw [one_mul] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_mem (hs.comp hshift) p.1, eventually_mem (hs.comp hshift) q.1,
      eventually_mem (ht.comp hshift) p.2, eventually_mem (ht.comp hshift) q.2] with n h3 h4 h5 h6
    exact (hρ' n (⟨p.1, h3⟩, ⟨p.2, h5⟩) (⟨q.1, h4⟩, ⟨q.2, h6⟩)).symm
  refine (formationRoof_le_liminf hρ.2 hlim hμ).trans ?_
  -- the blocks of `ρ` are blocks of the truncated states
  have hblock : ∀ n, ENNReal.ofReal (T n * entanglementOfFormation ((((T n)⁻¹ : ℝ) : ℂ) •
      ρ.submatrix (Prod.map Subtype.val Subtype.val : s (n + N) × t (n + N) → α × β)
        (Prod.map Subtype.val Subtype.val))) ≤ M := by
    intro n
    refine le_trans (le_iInf₂ fun ν hν => ?_)
      (le_iSup (fun S : Finset β => formationRoof (bobFlag (cut S) ρ)) (t (n + N)))
    refine mul_eof_le_lintegral (i := (Subtype.val : s (n + N) → α))
      (j := (some : t (n + N) → Option (t (n + N)))) Subtype.val_injective
      (Option.some_injective _) hν (isDensityMatrix_block hρ.1 (hT n)) (hT n) fun p q => ?_
    rw [bobFlag_cut_apply, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (hT n).ne', Complex.ofReal_one, one_mul]
    rfl
  by_cases htop : M = ⊤
  · rw [htop]; exact le_top
  have hbound : ∀ n, ∫⁻ ψ, entropy (traceRight (pureProj ψ)) ∂(μ n) ≤
      ENNReal.ofReal ((T n)⁻¹ * M.toReal + ε n) := by
    intro n
    refine (hI n).trans (ENNReal.ofReal_le_ofReal (add_le_add_left ?_ _))
    have h2 := (ENNReal.ofReal_le_iff_le_toReal htop).mp (hblock n)
    rw [inv_mul_eq_div, le_div_iff₀ (hT n), mul_comm]
    exact h2
  have hlast : Tendsto (fun n => ENNReal.ofReal ((T n)⁻¹ * M.toReal + ε n)) atTop (𝓝 M) := by
    have h2 := ((hT1.inv₀ one_ne_zero).mul_const M.toReal).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [inv_one, one_mul, add_zero] at h2
    have h3 := ENNReal.tendsto_ofReal h2
    rwa [ENNReal.ofReal_toReal htop] at h3
  rw [← hlast.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall hbound)

end Truncation

/-! ### The theorems -/

section Main

variable {α α' β β' : Type} [Fintype α] [Countable β] [Countable α'] [Countable β']

/-- **Theorem 1.7 (2), first part.** Given Vuong's inequality and the theorem of Yamasaki, Kuroiwa,
Hayden and Lami: for `dim A ≤ 2` the entanglement cost is `E_F^c(ρ)`, for two-way protocols and for
both classes of one-way protocols. -/
theorem dilutionCost_eq (hVuong : VuongTwoRowCompression) (hCost : DilutionCostTheorem)
    (hα : Fintype.card α ≤ 2) {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsState ρ) (c : Communication) :
    dilutionCost c ρ = formationRoof ρ := by
  refine tendsto_nhds_unique
    (hCost α β ρ hρ (Or.inl (entropy_ne_top_of_finite _)) c) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn)
  rw [formationRoof_tensorPower hVuong hα hρ, ENNReal.mul_div_right_comm,
    ENNReal.div_self h0 (ENNReal.natCast_ne_top n), one_mul]

/-- The case in which the product and `σ` both have a finite marginal entropy. -/
lemma dilutionCost_tensor_of_finite (hVuong : VuongTwoRowCompression) (hCost : DilutionCostTheorem)
    (hα : Fintype.card α ≤ 2) {ρ : Matrix (α × β) (α × β) ℂ} {σ : Matrix (α' × β') (α' × β') ℂ}
    (hρ : IsState ρ) (hσ : IsState σ)
    (h1 : entropy (traceRight (bipartiteTensor ρ σ)) ≠ ⊤ ∨
      entropy (traceLeft (bipartiteTensor ρ σ)) ≠ ⊤)
    (h2 : entropy (traceRight σ) ≠ ⊤ ∨ entropy (traceLeft σ) ≠ ⊤) (c : Communication) :
    dilutionCost c (bipartiteTensor ρ σ) = formationRoof ρ + dilutionCost c σ := by
  refine tendsto_nhds_unique (hCost _ _ _ (hρ.tensor hσ) h1 c) ?_
  have h3 : Tendsto (fun n : ℕ => formationRoof ρ + formationRoof (tensorPower σ n) / n) atTop
      (𝓝 (formationRoof ρ + dilutionCost c σ)) :=
    tendsto_const_nhds.add (hCost _ _ σ hσ h2 c)
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn)
  rw [formationRoof_tensorPower_mul hVuong hα hρ hσ, ENNReal.add_div, ENNReal.mul_div_right_comm,
    ENNReal.div_self h0 (ENNReal.natCast_ne_top n), one_mul]

/-- **Theorem 1.7 (2), second part.** If one of the two marginal entropies of `σ` is finite, then
`E_C(ρ ⊗ σ) = E_F^c(ρ) + E_C(σ)`, for each class of protocols. The finite entropies of `ρ` and `σ`
need not be on the same side. -/
theorem dilutionCost_tensor (hVuong : VuongTwoRowCompression) (hCost : DilutionCostTheorem)
    (hα : Fintype.card α ≤ 2) {ρ : Matrix (α × β) (α × β) ℂ} {σ : Matrix (α' × β') (α' × β') ℂ}
    (hρ : IsState ρ) (hσ : IsState σ)
    (h : entropy (traceRight σ) ≠ ⊤ ∨ entropy (traceLeft σ) ≠ ⊤) (c : Communication) :
    dilutionCost c (bipartiteTensor ρ σ) = formationRoof ρ + dilutionCost c σ := by
  rcases h with h | h
  · refine dilutionCost_tensor_of_finite hVuong hCost hα hρ hσ (Or.inl ?_) (Or.inl h) c
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨entropy_ne_top_of_finite _, h⟩)
      (entropy_traceRight_tensor_le hρ hσ)
  · refine le_antisymm ?_ ?_
    · rw [← dilutionCost_eq hVuong hCost hα hρ c]
      exact dilutionCost_tensor_le hρ hσ
    · refine (add_le_add_left (formationRoof_le_iSup_cut hρ) _).trans ?_
      rw [ENNReal.iSup_add]
      refine iSup_le fun S => ?_
      have hS := hρ.bobFlag (cut_injective S)
      rw [← dilutionCost_tensor_of_finite hVuong hCost hα hS hσ (Or.inr (ne_top_of_le_ne_top
        (ENNReal.add_ne_top.mpr ⟨entropy_ne_top_of_finite _, h⟩)
        (entropy_traceLeft_tensor_le hS hσ))) (Or.inr h) c, ← bobFlag_tensor (cut_injective S)]
      exact dilutionCost_bobFlag_le (hρ.tensor hσ) (sideInj_injective (cut_injective S))

end Main

end QubitAdditivity
