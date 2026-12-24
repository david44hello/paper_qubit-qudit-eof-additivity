/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import QubitAdditivity.Separable.Instrument
public import QubitAdditivity.Separable.Powers

/-!
# Protocols

Each of the three classes of protocols is closed under the renaming of the local bases of the
output and under running two protocols side by side.
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder ENNReal Topology
open Filter

variable {α₀ β₀ γ₀ δ₀ α β α' β' X X' : Type}

/-! ### Action of the instruments -/

lemma actFirst_rename (e : α' ≃ α) (y : Unit) (v : α × β → ℂ) :
    actFirst (renameKraus e y) v = fun p => v (e p.1, p.2) := by
  classical
  funext p
  rw [actFirst, tsum_eq_single (e p.1)]
  · simp [renameKraus]
  · intro a ha
    simp [renameKraus, ha]

lemma actSecond_rename (e : β' ≃ β) (y : Unit) (v : α × β → ℂ) :
    actSecond (renameKraus e y) v = fun p => v (p.1, e p.2) := by
  classical
  funext p
  rw [actSecond, tsum_eq_single (e p.2)]
  · simp [renameKraus]
  · intro a ha
    simp [renameKraus, ha]

/-- The vector after one round of a one-way protocol that starts with `Φ_k`. -/
lemma oneWay_apply {k : ℕ} (K : Matrix α (Fin k) ℂ) (L : Matrix β (Fin k) ℂ) (p : α × β) :
    actSecond L (actFirst K (maxEntangled k)) p =
      ((Real.sqrt k : ℝ) : ℂ)⁻¹ * ∑ i, K p.1 i * L p.2 i := by
  simp only [actSecond, actFirst, tsum_fintype, maxEntangled, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma oneWay_apply' {k : ℕ} (K : Matrix α (Fin k) ℂ) (L : Matrix β (Fin k) ℂ) (p : α × β) :
    actFirst K (actSecond L (maxEntangled k)) p =
      ((Real.sqrt k : ℝ) : ℂ)⁻¹ * ∑ i, K p.1 i * L p.2 i := by
  simp only [actSecond, actFirst, tsum_fintype, maxEntangled, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-! ### The outputs have trace at most one -/

lemma sum_maxEntangled_le (k : ℕ) :
    ∑' p, ENNReal.ofReal (‖maxEntangled k p‖ ^ 2) ≤ 1 := by
  rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg fun p _ => by positivity, ENNReal.ofReal_le_one,
    Fintype.sum_prod_type]
  have h1 : ∀ i j : Fin k, ‖maxEntangled k (i, j)‖ ^ 2 = if i = j then (k : ℝ)⁻¹ else 0 := by
    intro i j
    by_cases h : i = j
    · simp only [maxEntangled, if_pos h]
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
        Real.sq_sqrt (Nat.cast_nonneg k)]
    · simp [maxEntangled, h]
  simp only [h1, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos k with h | h
  · simp [h]
  · rw [mul_inv_cancel₀ (by exact_mod_cast h.ne')]

lemma mass_maxEntangled_le (k : ℕ) : mass (fun _ : Unit => maxEntangled k) ≤ 1 := by
  rw [mass, tsum_fintype]
  simpa using sum_maxEntangled_le k

lemma mass_aliceToBob_le {k : ℕ} {Y Z : Type} {K : Y → Matrix α (Fin k) ℂ}
    {L : Y → Z → Matrix β (Fin k) ℂ} (hK : IsInstrument K) (hL : ∀ y, IsInstrument (L y)) :
    mass (fun z : Y × Z => actSecond (L z.1 z.2) (actFirst (K z.1) (maxEntangled k))) ≤ 1 := by
  refine (mass_actSecond_le (v := fun y => actFirst (K y) (maxEntangled k)) hL).trans ?_
  refine le_trans (le_of_eq ?_) ((mass_actFirst_le (X := Unit) (K := fun _ => K)
    (v := fun _ => maxEntangled k) fun _ => hK).trans (mass_maxEntangled_le k))
  exact mass_rename (fun z : Unit × Y => actFirst (K z.2) (maxEntangled k)) (Equiv.punitProd Y).symm

lemma mass_bobToAlice_le {k : ℕ} {Y Z : Type} {L : Y → Matrix β (Fin k) ℂ}
    {K : Y → Z → Matrix α (Fin k) ℂ} (hL : IsInstrument L) (hK : ∀ y, IsInstrument (K y)) :
    mass (fun z : Y × Z => actFirst (K z.1 z.2) (actSecond (L z.1) (maxEntangled k))) ≤ 1 := by
  refine (mass_actFirst_le (v := fun y => actSecond (L y) (maxEntangled k)) hK).trans ?_
  refine le_trans (le_of_eq ?_) ((mass_actSecond_le (X := Unit) (L := fun _ => L)
    (v := fun _ => maxEntangled k) fun _ => hL).trans (mass_maxEntangled_le k))
  exact mass_rename (fun z : Unit × Y => actSecond (L z.2) (maxEntangled k))
    (Equiv.punitProd Y).symm

lemma mass_ne_top {v : X → α × β → ℂ} (h : mass v ≤ 1) : mass v ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top h

/-- Every output is the mean state of a family of vectors with mass at most one. -/
lemma Prepares.exists_family {k : ℕ} {ω : Matrix (α × β) (α × β) ℂ} {c : Communication}
    (h : Prepares k ω c) :
    ∃ (X : Type) (v : X → α × β → ℂ), mass v ≤ 1 ∧ ω = meanState v := by
  cases c with
  | aliceToBob =>
    obtain ⟨Y, Z, _, _, K, L, hK, hL, rfl⟩ := h
    exact ⟨_, _, mass_aliceToBob_le hK hL, rfl⟩
  | bobToAlice =>
    obtain ⟨Y, Z, _, _, L, K, hL, hK, rfl⟩ := h
    exact ⟨_, _, mass_bobToAlice_le hL hK, rfl⟩
  | twoWay =>
    obtain ⟨X, v, hv, rfl⟩ := h
    exact ⟨X, v, hv.mass_le.trans (sum_maxEntangled_le k), rfl⟩

/-! ### Renaming of the local bases -/

lemma meanState_relabel (eA : α' ≃ α) (eB : β' ≃ β) (v : X → α × β → ℂ) :
    relabel eA eB (meanState v) = meanState fun x p => v x (eA p.1, eB p.2) := rfl

lemma Reachable.relabel {ψ : α₀ × β₀ → ℂ} {v : X → α × β → ℂ} (h : Reachable ψ v)
    [Countable α'] [Countable β'] (eA : α' ≃ α) (eB : β' ≃ β) :
    Reachable ψ fun x (p : α' × β') => v x (eA p.1, eB p.2) := by
  have h1 := (h.alice (fun _ => renameKraus eA) fun _ => isInstrument_rename eA).bob
    (fun _ => renameKraus eB) fun _ => isInstrument_rename eB
  have h2 := h1.rename (((Equiv.prodPUnit X).symm).trans (Equiv.prodPUnit (X × Unit)).symm)
  simp only [actFirst_rename, actSecond_rename] at h2
  exact h2

lemma Prepares.relabel {k : ℕ} {ω : Matrix (α × β) (α × β) ℂ} {c : Communication}
    (h : Prepares k ω c) [Countable α'] [Countable β'] (eA : α' ≃ α) (eB : β' ≃ β) :
    Prepares k (relabel eA eB ω) c := by
  cases c with
  | aliceToBob =>
    obtain ⟨Y, Z, hY, hZ, K, L, hK, hL, rfl⟩ := h
    refine ⟨Y, Z, hY, hZ, fun y => (K y).submatrix eA id, fun y z => (L y z).submatrix eB id,
      hK.submatrix eA Function.injective_id, fun y => (hL y).submatrix eB Function.injective_id, ?_⟩
    rw [meanState_relabel]
    rfl
  | bobToAlice =>
    obtain ⟨Y, Z, hY, hZ, L, K, hL, hK, rfl⟩ := h
    refine ⟨Y, Z, hY, hZ, fun y => (L y).submatrix eB id, fun y z => (K y z).submatrix eA id,
      hL.submatrix eB Function.injective_id, fun y => (hK y).submatrix eA Function.injective_id, ?_⟩
    rw [meanState_relabel]
    rfl
  | twoWay =>
    obtain ⟨X, v, hv, rfl⟩ := h
    exact ⟨X, _, hv.relabel eA eB, meanState_relabel eA eB v⟩

/-! ### Two protocols side by side -/

lemma actFirst_tensor {Y : Type} (K : Y → Matrix α' α ℂ) (y : Y × Unit) (v : α × β → ℂ)
    (w : γ₀ × δ₀ → ℂ) :
    actFirst (prodKraus K (renameKraus (Equiv.refl γ₀)) y) (tensorVec v w) =
      tensorVec (actFirst (K y.1) v) w := by
  classical
  funext p
  have hinj : Function.Injective fun a : α => (a, p.1.2) := fun a b h => (Prod.ext_iff.mp h).1
  rw [actFirst, ← hinj.tsum_eq]
  · simp only [prodKraus, renameKraus, tensorVec, Equiv.refl_apply, if_true, mul_one, actFirst,
      ← tsum_mul_right]
    exact tsum_congr fun a => by ring
  · intro q hq
    have h1 : q.2 = p.1.2 := by
      by_contra h
      exact hq (by simp [prodKraus, renameKraus, h])
    exact ⟨q.1, Prod.ext rfl h1.symm⟩

lemma actFirst_tensor' {Y : Type} (K : Y → Matrix α' α ℂ) (y : Unit × Y) (v : γ₀ × δ₀ → ℂ)
    (w : α × β → ℂ) :
    actFirst (prodKraus (renameKraus (Equiv.refl γ₀)) K y) (tensorVec v w) =
      tensorVec v (actFirst (K y.2) w) := by
  classical
  funext p
  have hinj : Function.Injective fun a : α => (p.1.1, a) := fun a b h => (Prod.ext_iff.mp h).2
  rw [actFirst, ← hinj.tsum_eq]
  · simp only [prodKraus, renameKraus, tensorVec, Equiv.refl_apply, if_true, one_mul, actFirst,
      ← tsum_mul_left]
    exact tsum_congr fun a => by ring
  · intro q hq
    have h1 : q.1 = p.1.1 := by
      by_contra h
      exact hq (by simp [prodKraus, renameKraus, h])
    exact ⟨q.2, Prod.ext h1.symm rfl⟩

lemma actSecond_tensor {Y : Type} (L : Y → Matrix β' β ℂ) (y : Y × Unit) (v : α × β → ℂ)
    (w : γ₀ × δ₀ → ℂ) :
    actSecond (prodKraus L (renameKraus (Equiv.refl δ₀)) y) (tensorVec v w) =
      tensorVec (actSecond (L y.1) v) w := by
  classical
  funext p
  have hinj : Function.Injective fun a : β => (a, p.2.2) := fun a b h => (Prod.ext_iff.mp h).1
  rw [actSecond, ← hinj.tsum_eq]
  · simp only [prodKraus, renameKraus, tensorVec, Equiv.refl_apply, if_true, mul_one, actSecond,
      ← tsum_mul_right]
    exact tsum_congr fun a => by ring
  · intro q hq
    have h1 : q.2 = p.2.2 := by
      by_contra h
      exact hq (by simp [prodKraus, renameKraus, h])
    exact ⟨q.1, Prod.ext rfl h1.symm⟩

lemma actSecond_tensor' {Y : Type} (L : Y → Matrix β' β ℂ) (y : Unit × Y) (v : γ₀ × δ₀ → ℂ)
    (w : α × β → ℂ) :
    actSecond (prodKraus (renameKraus (Equiv.refl δ₀)) L y) (tensorVec v w) =
      tensorVec v (actSecond (L y.2) w) := by
  classical
  funext p
  have hinj : Function.Injective fun a : β => (p.2.1, a) := fun a b h => (Prod.ext_iff.mp h).2
  rw [actSecond, ← hinj.tsum_eq]
  · simp only [prodKraus, renameKraus, tensorVec, Equiv.refl_apply, if_true, one_mul, actSecond,
      ← tsum_mul_left]
    exact tsum_congr fun a => by ring
  · intro q hq
    have h1 : q.1 = p.2.1 := by
      by_contra h
      exact hq (by simp [prodKraus, renameKraus, h])
    exact ⟨q.2, Prod.ext h1.symm rfl⟩

lemma Reachable.tensor_left {ψ : α₀ × β₀ → ℂ} {v : X → α × β → ℂ} (h : Reachable ψ v)
    [Countable γ₀] [Countable δ₀] (φ : γ₀ × δ₀ → ℂ) :
    Reachable (tensorVec ψ φ) fun x => tensorVec (v x) φ := by
  induction h with
  | start => exact .start
  | rename h e ih => exact ih.rename e
  | @alice _ _ X _ Y _ _ v h K hK ih =>
    have h1 := (ih.alice (fun x => prodKraus (K x) (renameKraus (Equiv.refl γ₀))) fun x =>
      (hK x).prod (isInstrument_rename _)).rename
        ((Equiv.refl X).prodCongr (Equiv.prodPUnit Y).symm)
    simp only [actFirst_tensor] at h1
    exact h1
  | @bob _ _ X _ Y _ _ v h L hL ih =>
    have h1 := (ih.bob (fun x => prodKraus (L x) (renameKraus (Equiv.refl δ₀))) fun x =>
      (hL x).prod (isInstrument_rename _)).rename
        ((Equiv.refl X).prodCongr (Equiv.prodPUnit Y).symm)
    simp only [actSecond_tensor] at h1
    exact h1

/-- Two protocols, one after the other on separate systems. -/
lemma Reachable.tensor {ψ : α₀ × β₀ → ℂ} {φ : γ₀ × δ₀ → ℂ} {v : X → α × β → ℂ}
    {w : X' → α' × β' → ℂ} (hv : Reachable ψ v) (hw : Reachable φ w) [Countable γ₀] [Countable δ₀]
    [Countable α] [Countable β] :
    Reachable (tensorVec ψ φ) fun z : X × X' => tensorVec (v z.1) (w z.2) := by
  induction hw with
  | start => exact (hv.tensor_left φ).rename (Equiv.prodPUnit X)
  | rename h e ih => exact ih.rename ((Equiv.refl X).prodCongr e)
  | @alice _ _ X' _ Y _ _ w h K hK ih =>
    have h1 := (ih.alice (fun x => prodKraus (renameKraus (Equiv.refl α)) (K x.2)) fun x =>
      (isInstrument_rename _).prod (hK x.2)).rename
        (((Equiv.prodAssoc X X' Y).symm).trans
          ((Equiv.refl (X × X')).prodCongr (Equiv.punitProd Y).symm))
    simp only [actFirst_tensor'] at h1
    exact h1
  | @bob _ _ X' _ Y _ _ w h L hL ih =>
    have h1 := (ih.bob (fun x => prodKraus (renameKraus (Equiv.refl β)) (L x.2)) fun x =>
      (isInstrument_rename _).prod (hL x.2)).rename
        (((Equiv.prodAssoc X X' Y).symm).trans
          ((Equiv.refl (X × X')).prodCongr (Equiv.punitProd Y).symm))
    simp only [actSecond_tensor'] at h1
    exact h1

/-- A protocol can start with a pure state that another protocol prepares with certainty. -/
lemma Reachable.trans {ψ : α₀ × β₀ → ℂ} {φ : γ₀ × δ₀ → ℂ} (h : Reachable ψ fun _ : Unit => φ)
    {v : X → α × β → ℂ} (hv : Reachable φ v) : Reachable ψ v := by
  induction hv with
  | start => exact h
  | rename _ e ih => exact ih.rename e
  | alice _ K hK ih => exact ih.alice K hK
  | bob _ L hL ih => exact ih.bob L hL

lemma maxEntangled_mul (k l : ℕ) (p : (Fin k × Fin l) × (Fin k × Fin l)) :
    maxEntangled (k * l) (finProdFinEquiv p.1, finProdFinEquiv p.2) =
      tensorVec (maxEntangled k) (maxEntangled l) p := by
  simp only [maxEntangled, tensorVec, EmbeddingLike.apply_eq_iff_eq, Prod.ext_iff]
  by_cases h1 : p.1.1 = p.2.1 <;> by_cases h2 : p.1.2 = p.2.2 <;> simp [h1, h2, mul_comm]

lemma oneWay_tensor {k l : ℕ} (K : Matrix α (Fin k) ℂ) (L : Matrix β (Fin k) ℂ)
    (K' : Matrix α' (Fin l) ℂ) (L' : Matrix β' (Fin l) ℂ) (p : (α × α') × (β × β')) :
    ((Real.sqrt (k * l : ℕ) : ℝ) : ℂ)⁻¹ * ∑ i, (K p.1.1 (finProdFinEquiv.symm i).1 *
        K' p.1.2 (finProdFinEquiv.symm i).2) * (L p.2.1 (finProdFinEquiv.symm i).1 *
        L' p.2.2 (finProdFinEquiv.symm i).2) =
      (((Real.sqrt k : ℝ) : ℂ)⁻¹ * ∑ i, K p.1.1 i * L p.2.1 i) *
        (((Real.sqrt l : ℝ) : ℂ)⁻¹ * ∑ i, K' p.1.2 i * L' p.2.2 i) := by
  rw [finProdFinEquiv.symm.sum_comp fun q : Fin k × Fin l => (K p.1.1 q.1 * K' p.1.2 q.2) *
    (L p.2.1 q.1 * L' p.2.2 q.2), Fintype.sum_prod_type, mul_mul_mul_comm, Finset.sum_mul_sum]
  congr 1
  · rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg k), Complex.ofReal_mul, mul_inv]
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **Two protocols of the same class side by side.** -/
theorem Prepares.tensor {k l : ℕ} {ω : Matrix (α × β) (α × β) ℂ}
    {ω' : Matrix (α' × β') (α' × β') ℂ} {c : Communication} (h : Prepares k ω c)
    (h' : Prepares l ω' c) [Countable α] [Countable β] [Countable α'] [Countable β'] :
    Prepares (k * l) (bipartiteTensor ω ω') c := by
  cases c with
  | aliceToBob =>
    obtain ⟨Y, Z, hY, hZ, K, L, hK, hL, rfl⟩ := h
    obtain ⟨Y', Z', hY', hZ', K', L', hK', hL', rfl⟩ := h'
    refine ⟨Y × Y', Z × Z', inferInstance, inferInstance,
      fun y => (prodKraus K K' y).submatrix id finProdFinEquiv.symm,
      fun y z => (prodKraus (L y.1) (L' y.2) z).submatrix id finProdFinEquiv.symm,
      (hK.prod hK').submatrix (Equiv.refl _) finProdFinEquiv.symm.injective,
      fun y => ((hL y.1).prod (hL' y.2)).submatrix (Equiv.refl _) finProdFinEquiv.symm.injective, ?_⟩
    rw [← meanState_tensor (mass_ne_top (mass_aliceToBob_le hK hL))
      (mass_ne_top (mass_aliceToBob_le hK' hL')),
      ← meanState_rename _ (Equiv.prodProdProdComm Y Y' Z Z')]
    congr 1
    funext z p
    rw [oneWay_apply]
    refine Eq.trans ?_ (oneWay_tensor (K z.1.1) (L z.1.1 z.2.1) (K' z.1.2) (L' z.1.2 z.2.2) p).symm
    rw [tensorVec, oneWay_apply, oneWay_apply]
    rfl
  | bobToAlice =>
    obtain ⟨Y, Z, hY, hZ, L, K, hL, hK, rfl⟩ := h
    obtain ⟨Y', Z', hY', hZ', L', K', hL', hK', rfl⟩ := h'
    refine ⟨Y × Y', Z × Z', inferInstance, inferInstance,
      fun y => (prodKraus L L' y).submatrix id finProdFinEquiv.symm,
      fun y z => (prodKraus (K y.1) (K' y.2) z).submatrix id finProdFinEquiv.symm,
      (hL.prod hL').submatrix (Equiv.refl _) finProdFinEquiv.symm.injective,
      fun y => ((hK y.1).prod (hK' y.2)).submatrix (Equiv.refl _) finProdFinEquiv.symm.injective, ?_⟩
    rw [← meanState_tensor (mass_ne_top (mass_bobToAlice_le hL hK))
      (mass_ne_top (mass_bobToAlice_le hL' hK')),
      ← meanState_rename _ (Equiv.prodProdProdComm Y Y' Z Z')]
    congr 1
    funext z p
    rw [oneWay_apply']
    refine Eq.trans ?_ (oneWay_tensor (K z.1.1 z.2.1) (L z.1.1) (K' z.1.2 z.2.2) (L' z.1.2) p).symm
    rw [tensorVec, oneWay_apply', oneWay_apply']
    rfl
  | twoWay =>
    obtain ⟨X, v, hv, rfl⟩ := h
    obtain ⟨X', w, hw, rfl⟩ := h'
    refine ⟨X × X', _, ?_, (meanState_tensor (mass_ne_top (hv.mass_le.trans (sum_maxEntangled_le k)))
      (mass_ne_top (hw.mass_le.trans (sum_maxEntangled_le l)))).symm⟩
    refine Reachable.trans ?_ (hv.tensor hw)
    have h1 := (Reachable.start (ψ := maxEntangled (k * l))).relabel
      (finProdFinEquiv (m := k) (n := l)) (finProdFinEquiv (m := k) (n := l))
    simp only [maxEntangled_mul] at h1
    exact h1

end QubitAdditivity
