/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import QubitAdditivity.Separable.Dyadic

/-!
# The fidelity of dilution is supermultiplicative

`F_ρ^*(n, k) F_ρ^*(m, l) ≤ F_ρ^*(n + m, k l)`: two protocols side by side.
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder ENNReal

section Tensor

variable {α β α' β' : Type}

/-- The regrouping of the indices of the product of two purifications. -/
def purificationEquiv (α β α' β' : Type) :
    ((α × α') × (β × β')) × ℕ ≃ ((α × β) × ℕ) × ((α' × β') × ℕ) :=
  ((Equiv.prodProdProdComm α α' β β').prodCongr Nat.pairEquiv.symm).trans
    (Equiv.prodProdProdComm (α × β) (α' × β') ℕ ℕ)

/-- The product of two purifications. -/
def tensorPurification (ψ : (α × β) × ℕ → ℂ) (ψ' : (α' × β') × ℕ → ℂ) :
    ((α × α') × (β × β')) × ℕ → ℂ :=
  fun p => ψ (purificationEquiv α β α' β' p).1 * ψ' (purificationEquiv α β α' β' p).2

lemma IsPurification.tensor {ρ : Matrix (α × β) (α × β) ℂ} {σ : Matrix (α' × β') (α' × β') ℂ}
    {ψ : (α × β) × ℕ → ℂ} {ψ' : (α' × β') × ℕ → ℂ} (h : IsPurification ψ ρ)
    (h' : IsPurification ψ' σ) :
    IsPurification (tensorPurification ψ ψ') (bipartiteTensor ρ σ) := by
  intro p q
  have h1 := hasSum_mul_tsum (h (p.1.1, p.2.1) (q.1.1, q.2.1)).summable
    (h' (p.1.2, p.2.2) (q.1.2, q.2.2))
  rw [(h (p.1.1, p.2.1) (q.1.1, q.2.1)).tsum_eq] at h1
  refine (congrArg₂ HasSum (funext fun n => ?_) rfl).mp (Nat.pairEquiv.symm.hasSum_iff.mpr h1)
  simp only [Function.comp_apply, tensorPurification, purificationEquiv, Equiv.trans_apply,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.prodProdProdComm_apply, star_mul']
  ring

/-- The squared fidelity of a product is at least the product. -/
theorem squaredFidelity_mul_le (ρ ω : Matrix (α × β) (α × β) ℂ)
    (ρ' ω' : Matrix (α' × β') (α' × β') ℂ) :
    squaredFidelity ρ ω * squaredFidelity ρ' ω' ≤
      squaredFidelity (bipartiteTensor ρ ρ') (bipartiteTensor ω ω') := by
  have key : ∀ ψ φ ψ' φ', IsPurification ψ ρ → IsPurification φ ω → IsPurification ψ' ρ' →
      IsPurification φ' ω' → ENNReal.ofReal (‖∑' p, star (ψ p) * φ p‖ ^ 2) *
        ENNReal.ofReal (‖∑' p, star (ψ' p) * φ' p‖ ^ 2) ≤
        squaredFidelity (bipartiteTensor ρ ρ') (bipartiteTensor ω ω') := by
    intro ψ φ ψ' φ' hψ hφ hψ' hφ'
    by_cases hs : Summable fun p => star (ψ p) * φ p
    swap
    · rw [tsum_eq_zero_of_not_summable hs]
      simp
    by_cases hs' : Summable fun p => star (ψ' p) * φ' p
    swap
    · rw [tsum_eq_zero_of_not_summable hs']
      simp
    have h1 : ∑' p, star (tensorPurification ψ ψ' p) * tensorPurification φ φ' p =
        (∑' p, star (ψ p) * φ p) * ∑' p, star (ψ' p) * φ' p := by
      rw [tsum_mul_tsum_of_summable_norm hs.norm hs'.norm,
        ← (purificationEquiv α β α' β').tsum_eq]
      refine tsum_congr fun p => ?_
      simp only [tensorPurification, star_mul']
      ring
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow, ← norm_mul, ← h1]
    exact le_iSup₂_of_le (tensorPurification ψ ψ') (tensorPurification φ φ')
      (le_iSup₂_of_le (hψ.tensor hψ') (hφ.tensor hφ') le_rfl)
  conv_lhs => rw [squaredFidelity, squaredFidelity]
  simp only [ENNReal.iSup_mul, ENNReal.mul_iSup]
  exact iSup₂_le fun ψ' φ' => iSup₂_le fun hψ' hφ' => iSup₂_le fun ψ φ => iSup₂_le fun hψ hφ =>
    key ψ φ ψ' φ' hψ hφ hψ' hφ'

lemma squaredFidelity_le_submatrix {ι ι' : Type} (e : ι' ≃ ι) (ρ ω : Matrix ι ι ℂ) :
    squaredFidelity ρ ω ≤ squaredFidelity (ρ.submatrix e e) (ω.submatrix e e) := by
  refine iSup₂_le fun ψ φ => iSup₂_le fun hψ hφ => ?_
  refine le_iSup₂_of_le (fun p => ψ (e p.1, p.2)) (fun p => φ (e p.1, p.2))
    (le_iSup₂_of_le (fun i j => hψ (e i) (e j)) (fun i j => hφ (e i) (e j)) (le_of_eq ?_))
  congr 3
  exact ((e.prodCongr (Equiv.refl ℕ)).tsum_eq fun p => star (ψ p) * φ p).symm

end Tensor

variable {α β : Type} [Countable α] [Countable β]

omit [Countable α] [Countable β] in
lemma tensorPower_add (ρ : Matrix (α × β) (α × β) ℂ) (n m : ℕ) :
    relabel (Fin.appendEquiv n m).symm (Fin.appendEquiv n m).symm
      (bipartiteTensor (tensorPower ρ n) (tensorPower ρ m)) = tensorPower ρ (n + m) := by
  ext p q
  simp [relabel, tensorPower, bipartiteTensor, Fin.prod_univ_add]

/-- **Two protocols of dilution side by side.** -/
theorem dilutionFidelity_mul_le (ρ : Matrix (α × β) (α × β) ℂ) (n m k l : ℕ) :
    dilutionFidelity ρ n k * dilutionFidelity ρ m l ≤ dilutionFidelity ρ (n + m) (k * l) := by
  conv_lhs => rw [dilutionFidelity, dilutionFidelity]
  simp only [ENNReal.iSup_mul, ENNReal.mul_iSup]
  refine iSup₂_le fun ω' hω' => iSup₂_le fun ω hω => ?_
  have h1 := (hω.tensor hω').relabel (Fin.appendEquiv n m).symm (Fin.appendEquiv n m).symm
  refine le_trans ?_ (le_iSup₂ (f := fun ω (_ : Prepares (k * l) ω .twoWay) =>
    squaredFidelity (tensorPower ρ (n + m)) ω) _ h1)
  refine (squaredFidelity_mul_le _ _ _ _).trans ?_
  rw [← tensorPower_add]
  exact squaredFidelity_le_submatrix ((Fin.appendEquiv n m).symm.prodCongr
    (Fin.appendEquiv n m).symm) _ _

end QubitAdditivity
