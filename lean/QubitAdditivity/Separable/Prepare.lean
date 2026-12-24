/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import QubitAdditivity.Separable.Overlap

/-!
# Preparation of mixtures of vectors of small Schmidt rank

From `Φ_k` one round from Alice to Bob prepares every finite mixture of unit vectors with at most `k`
terms in their Schmidt decomposition. So the fidelity `F_ρ^*(n, k)` grows with `k`.
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder ENNReal

variable {α₀ β₀ γ₀ δ₀ α β J X : Type} {k : ℕ}

/-- A sum over a product with a finite first factor. -/
lemma hasSum_fintype_prod {Y A : Type} [Fintype Y] {F : Y × A → ℂ} {g : Y → ℂ}
    (h : ∀ y, HasSum (fun a => F (y, a)) (g y)) : HasSum F (∑ y, g y) := by
  classical
  have h1 : ∀ y, HasSum (fun p : Y × A => if p.1 = y then F p else 0) (g y) := by
    intro y
    have hinj : Function.Injective fun a : A => (y, a) := fun a b hab => (Prod.ext_iff.mp hab).2
    refine (hinj.hasSum_iff fun p hp => ?_).mp ?_
    · exact if_neg fun hy => hp ⟨p.2, Prod.ext hy.symm rfl⟩
    · simpa [Function.comp_def] using h y
  have h2 := hasSum_sum (s := Finset.univ) fun y _ => h1 y
  simpa using h2

/-- The vectors `e i` with `i ∈ T` are orthonormal, and the others are `0`. -/
def IsPartialBasis (T : Finset (Fin k)) (e : Fin k → α → ℂ) : Prop :=
  ∀ i i', HasSum (fun a => e i a * star (e i' a)) (if i = i' ∧ i ∈ T then 1 else 0)

/-- Alice draws `j` with the probability `q j` and measures the shift `m`. -/
noncomputable def prepareAlice [NeZero k] (q : J → ℝ) (s : J → Fin k → ℝ) (e : J → Fin k → α → ℂ)
    (y : J × Fin k) : Matrix α (Fin k) ℂ :=
  fun a x => ((Real.sqrt (q y.1) * s y.1 (x - y.2) : ℝ) : ℂ) * e y.1 (x - y.2) a

open scoped Classical in
/-- Bob undoes the shift `m`. The outcomes `some t` only complete his measurement. -/
noncomputable def prepareBob [NeZero k] (T : Finset (Fin k)) (f : Fin k → β → ℂ) (b₀ : β)
    (m : Fin k) : Option (Fin k) → Matrix β (Fin k) ℂ
  | none => fun b x => f (x - m) b
  | some t => fun b x => if x - m = t ∧ t ∉ T ∧ b = b₀ then 1 else 0

lemma isInstrument_prepareAlice [NeZero k] [Fintype J] {q : J → ℝ} (hq0 : ∀ j, 0 ≤ q j)
    (hq1 : ∑ j, q j = 1) {s : J → Fin k → ℝ} {T : J → Finset (Fin k)}
    (hsT : ∀ j, ∀ i ∉ T j, s j i = 0) (hs1 : ∀ j, ∑ i, s j i ^ 2 = 1) {e : J → Fin k → α → ℂ}
    (he : ∀ j, IsPartialBasis (T j) (e j)) : IsInstrument (prepareAlice q s e) := by
  refine isInstrument_of_hasSum fun x x' => ?_
  have h1 : ∀ y : J × Fin k, HasSum (fun a => prepareAlice q s e y a x *
      star (prepareAlice q s e y a x'))
      (if x = x' then ((q y.1 * s y.1 (x - y.2) ^ 2 : ℝ) : ℂ) else 0) := by
    intro y
    have h2 := (he y.1 (x - y.2) (x' - y.2)).mul_left
      (((Real.sqrt (q y.1) * s y.1 (x - y.2) : ℝ) : ℂ) *
        ((Real.sqrt (q y.1) * s y.1 (x' - y.2) : ℝ) : ℂ))
    refine (congrArg₂ HasSum (funext fun a => ?_) ?_).mp h2
    · simp only [prepareAlice, star_mul', Complex.star_def, Complex.conj_ofReal]
      ring
    · by_cases hx : x = x'
      · subst hx
        rw [if_pos rfl]
        by_cases hT : x - y.2 ∈ T y.1
        · rw [if_pos ⟨rfl, hT⟩, mul_one, ← Complex.ofReal_mul]
          congr 1
          rw [mul_mul_mul_comm, Real.mul_self_sqrt (hq0 _)]
          ring
        · simp [hsT _ _ hT]
      · rw [if_neg hx, if_neg fun h => hx (sub_left_injective h.1), mul_zero]
  refine (congrArg (HasSum _) ?_).mp (hasSum_fintype_prod h1)
  by_cases hx : x = x'
  · simp only [if_pos hx]
    rw [← Complex.ofReal_sum, Fintype.sum_prod_type]
    have h3 : ∀ j, ∑ m, q j * s j (x - m) ^ 2 = q j := by
      intro j
      have h4 : ∑ i, s j (x - i) ^ 2 = 1 := by
        rw [← hs1 j]
        exact (Equiv.subLeft x).sum_comp fun i => s j i ^ 2
      rw [← Finset.mul_sum, h4, mul_one]
    simp only [h3, hq1, Complex.ofReal_one]
  · simp [hx]

lemma isInstrument_prepareBob [NeZero k] {T : Finset (Fin k)} {f : Fin k → β → ℂ}
    (hf : IsPartialBasis T f) (b₀ : β) (m : Fin k) : IsInstrument (prepareBob T f b₀ m) := by
  classical
  refine isInstrument_of_hasSum fun x x' => ?_
  have h1 : ∀ y : Option (Fin k), HasSum (fun b => prepareBob T f b₀ m y b x *
      star (prepareBob T f b₀ m y b x'))
      (match y with
        | none => if x - m = x' - m ∧ x - m ∈ T then 1 else 0
        | some t => if x - m = t ∧ x' - m = t ∧ t ∉ T then 1 else 0) := by
    intro y
    cases y with
    | none => exact hf (x - m) (x' - m)
    | some t =>
      refine (congrArg₂ HasSum (funext fun b => ?_) rfl).mp
        (hasSum_ite_eq b₀ (if x - m = t ∧ x' - m = t ∧ t ∉ T then (1 : ℂ) else 0))
      by_cases h2 : x - m = t <;> by_cases h3 : x' - m = t <;> by_cases h4 : t ∈ T <;>
        by_cases h5 : b = b₀ <;> simp [prepareBob, h2, h3, h4, h5]
  refine (congrArg (HasSum _) ?_).mp (hasSum_fintype_prod h1)
  rw [Fintype.sum_option]
  by_cases hx : x = x'
  · subst hx
    by_cases hT : x - m ∈ T
    · have h2 : ∀ t, ¬(x - m = t ∧ x - m = t ∧ t ∉ T) := fun t h => h.2.2 (h.1 ▸ hT)
      simp [hT, h2]
    · have h2 : ∀ t, (x - m = t ∧ x - m = t ∧ t ∉ T) ↔ x - m = t :=
        fun t => ⟨fun h => h.1, fun h => ⟨h, h, h ▸ hT⟩⟩
      simp [hT, h2]
  · have h2 : ¬x - m = x' - m := fun h => hx (sub_left_injective h)
    have h3 : ∀ t, ¬(x - m = t ∧ x' - m = t ∧ t ∉ T) := fun t h => h2 (h.1.trans h.2.1.symm)
    simp [hx, h2, h3]

/-- The vector `∑ s_i e_i ⊗ f_i`. -/
noncomputable def schmidtVec (s : Fin k → ℝ) (e : Fin k → α → ℂ) (f : Fin k → β → ℂ) :
    α × β → ℂ := fun p => ∑ i, (s i : ℂ) * (e i p.1 * f i p.2)

/-- The factor of the vector that belongs to the outcome `z`. -/
noncomputable def prepareCoeff (k : ℕ) (q : J → ℝ) (z : (J × Fin k) × Option (Fin k)) : ℝ :=
  if z.2 = none then Real.sqrt (q z.1.1) * (Real.sqrt k)⁻¹ else 0

lemma prepare_apply [NeZero k] (q : J → ℝ) {s : J → Fin k → ℝ} {T : J → Finset (Fin k)}
    (hsT : ∀ j, ∀ i ∉ T j, s j i = 0) (e : J → Fin k → α → ℂ) (f : J → Fin k → β → ℂ) (b₀ : β)
    (z : (J × Fin k) × Option (Fin k)) :
    actSecond (prepareBob (T z.1.1) (f z.1.1) b₀ z.1.2 z.2)
      (actFirst (prepareAlice q s e z.1) (maxEntangled k)) =
      fun p => (prepareCoeff k q z : ℂ) * schmidtVec (s z.1.1) (e z.1.1) (f z.1.1) p := by
  classical
  obtain ⟨⟨j, m⟩, y⟩ := z
  funext p
  rw [oneWay_apply]
  cases y with
  | none =>
    simp only [prepareCoeff, if_true, prepareAlice, prepareBob, schmidtVec]
    rw [← (Equiv.subRight m).sum_comp fun i => (s j i : ℂ) * (e j i p.1 * f j i p.2)]
    simp only [Equiv.subRight_apply, Complex.ofReal_mul, Complex.ofReal_inv, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  | some t =>
    have h1 : ∀ x, prepareAlice q s e (j, m) p.1 x *
        prepareBob (T j) (f j) b₀ m (some t) p.2 x = 0 := by
      intro x
      by_cases h : x - m = t ∧ t ∉ T j ∧ p.2 = b₀
      · simp [prepareAlice, h.1, hsT j t h.2.1]
      · simp [prepareBob, h]
    simp [prepareCoeff, h1]

lemma sum_prepareCoeff [NeZero k] [Fintype J] {q : J → ℝ} (hq0 : ∀ j, 0 ≤ q j) (g : J → ℂ) :
    ∑ z : (J × Fin k) × Option (Fin k), ((prepareCoeff k q z ^ 2 : ℝ) : ℂ) * g z.1.1 =
      ∑ j, (q j : ℂ) * g j := by
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_option, prepareCoeff, if_true, reduceCtorEq, if_false]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : (Real.sqrt (q j) * (Real.sqrt k)⁻¹) ^ 2 = q j * (k : ℝ)⁻¹ := by
    rw [mul_pow, inv_pow, Real.sq_sqrt (hq0 j), Real.sq_sqrt (Nat.cast_nonneg k)]
  simp only [h1]
  have h2 : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  simp
  field_simp

variable [Countable J]

/-- **One round from Alice to Bob prepares a mixture of vectors with at most `k` Schmidt terms.** -/
theorem prepares_mixture [NeZero k] [Fintype J] {q : J → ℝ} (hq0 : ∀ j, 0 ≤ q j)
    (hq1 : ∑ j, q j = 1) {s : J → Fin k → ℝ} {T : J → Finset (Fin k)}
    (hsT : ∀ j, ∀ i ∉ T j, s j i = 0) (hs1 : ∀ j, ∑ i, s j i ^ 2 = 1) {e : J → Fin k → α → ℂ}
    (he : ∀ j, IsPartialBasis (T j) (e j)) {f : J → Fin k → β → ℂ}
    (hf : ∀ j, IsPartialBasis (T j) (f j)) (b₀ : β) :
    Prepares k (fun p p' => ∑ j, (q j : ℂ) * (schmidtVec (s j) (e j) (f j) p *
      star (schmidtVec (s j) (e j) (f j) p'))) .aliceToBob := by
  refine ⟨J × Fin k, Option (Fin k), inferInstance, inferInstance, prepareAlice q s e,
    fun y => prepareBob (T y.1) (f y.1) b₀ y.2, isInstrument_prepareAlice hq0 hq1 hsT hs1 he,
    fun y => isInstrument_prepareBob (hf y.1) b₀ y.2, ?_⟩
  simp only [prepare_apply q hsT e f b₀]
  ext p p'
  simp only [meanState]
  rw [tsum_fintype, ← sum_prepareCoeff (k := k) hq0]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.ofReal_pow]
  ring

omit [Countable J] in
/-- A one-way protocol is a protocol with two rounds. -/
lemma Prepares.twoWay [Countable α] [Countable β] {ω : Matrix (α × β) (α × β) ℂ}
    (h : Prepares k ω .aliceToBob) : Prepares k ω .twoWay := by
  obtain ⟨Y, Z, _, _, K, L, hK, hL, rfl⟩ := h
  have h1 := (((Reachable.start (ψ := maxEntangled k)).alice (fun _ => K) fun _ => hK).bob
    (fun x => L x.2) fun x => hL x.2).rename ((Equiv.punitProd Y).symm.prodCongr (Equiv.refl Z))
  exact ⟨Y × Z, _, h1, rfl⟩

/-! ### Monotonicity in `k` -/

/-- A protocol for `φ`, after a protocol whose outcomes all leave multiples of `φ`. -/
lemma Reachable.trans_family {ψ : α₀ × β₀ → ℂ} {φ : γ₀ × δ₀ → ℂ} {M : Type} {c : M → ℂ}
    (h : Reachable ψ fun (m : M) p => c m * φ p) {v : X → α × β → ℂ} (hv : Reachable φ v) :
    Reachable ψ fun (z : M × X) p => c z.1 * v z.2 p := by
  induction hv with
  | start => exact h.rename (Equiv.prodPUnit M)
  | rename _ e ih => exact ih.rename ((Equiv.refl M).prodCongr e)
  | @alice α β X α' Y _ _ v _ K hK ih =>
    have h1 := (ih.alice (fun z => K z.2) fun z => hK z.2).rename (Equiv.prodAssoc M X Y).symm
    refine (congrArg (fun w : M × X × Y → α' × β → ℂ => Reachable ψ w) ?_).mp h1
    funext z p
    simp only [actFirst, Equiv.prodAssoc_symm_apply]
    rw [← tsum_mul_left]
    exact tsum_congr fun a => by ring
  | @bob α β X β' Y _ _ v _ L hL ih =>
    have h1 := (ih.bob (fun z => L z.2) fun z => hL z.2).rename (Equiv.prodAssoc M X Y).symm
    refine (congrArg (fun w : M × X × Y → α × β' → ℂ => Reachable ψ w) ?_).mp h1
    funext z p
    simp only [actSecond, Equiv.prodAssoc_symm_apply]
    rw [← tsum_mul_left]
    exact tsum_congr fun a => by ring

lemma isPartialBasis_castLE {k' : ℕ} (hk : k ≤ k') :
    IsPartialBasis (Finset.univ.filter fun i : Fin k' => i.val < k)
      fun (i : Fin k') (a : Fin k) => if i.val = a.val then (1 : ℂ) else 0 := by
  intro i i'
  by_cases hi : i.val < k
  · refine (congrArg₂ HasSum (funext fun a => ?_) ?_).mp
      (hasSum_ite_eq (⟨i.val, hi⟩ : Fin k) (if i = i' then (1 : ℂ) else 0))
    · by_cases h1 : i.val = a.val
      · have h2 : a = ⟨i.val, hi⟩ := Fin.ext h1.symm
        subst h2
        by_cases h3 : i = i'
        · simp [h3]
        · have h4 : ¬i'.val = i.val := fun h => h3 (Fin.ext h.symm)
          simp [h3, h4]
      · have h2 : a ≠ ⟨i.val, hi⟩ := fun h => h1 (congrArg Fin.val h).symm
        simp [h1, h2]
    · simp [hi]
  · have h1 : ∀ a : Fin k, ¬i.val = a.val := fun a h => hi (h ▸ a.isLt)
    simpa [hi, h1] using hasSum_zero (α := ℂ) (β := Fin k)

/-- `Φ_{k'}` gives `Φ_k` for `k ≤ k'`. -/
lemma exists_reachable_maxEntangled {k' : ℕ} (hk0 : 0 < k) (hk : k ≤ k') :
    ∃ (M : Type) (_ : Fintype M) (c : M → ℂ), ∑ m, c m * star (c m) = 1 ∧
      Reachable (maxEntangled k') fun (m : M) p => c m * maxEntangled k p := by
  haveI : NeZero k' := ⟨by omega⟩
  let T : Unit → Finset (Fin k') := fun _ => Finset.univ.filter fun i : Fin k' => i.val < k
  let s : Unit → Fin k' → ℝ := fun _ i => if i.val < k then (Real.sqrt k)⁻¹ else 0
  let e : Unit → Fin k' → Fin k → ℂ := fun _ i a => if i.val = a.val then 1 else 0
  have hsT : ∀ j, ∀ i ∉ T j, s j i = 0 := by
    intro j i hi
    have h1 : ¬i.val < k := by simpa [T] using hi
    simp [s, h1]
  have hs1 : ∀ j, ∑ i, s j i ^ 2 = 1 := by
    intro j
    have h1 : ∀ i : Fin k', s j i ^ 2 = if i.val < k then (k : ℝ)⁻¹ else 0 := by
      intro i
      by_cases h : i.val < k
      · simp only [s, if_pos h, inv_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
      · simp [s, h]
    have h2 : (Finset.univ.filter fun i : Fin k' => i.val < k).card = k := by
      rw [Fin.card_filter_val_lt]
      omega
    simp only [h1]
    rw [← Finset.sum_filter, Finset.sum_const, h2, nsmul_eq_mul,
      mul_inv_cancel₀ (by exact_mod_cast hk0.ne')]
  have hv : schmidtVec (s ()) (e ()) (e ()) = maxEntangled k := by
    funext p
    rw [schmidtVec, Finset.sum_eq_single (Fin.castLE hk p.1)]
    · by_cases h : p.1 = p.2
      · simp [s, e, maxEntangled, h]
      · have h1 : ¬p.1.val = p.2.val := fun h' => h (Fin.ext h')
        simp [s, e, maxEntangled, h, h1]
    · intro i _ hi
      have h1 : ¬i.val = p.1.val := fun h => hi (Fin.ext h)
      simp [e, h1]
    · simp
  have he : ∀ j, IsPartialBasis (T j) (e j) := fun _ => isPartialBasis_castLE hk
  let b₀ : Fin k := ⟨0, hk0⟩
  have hq0 : ∀ _ : Unit, (0 : ℝ) ≤ 1 := fun _ => zero_le_one
  have h1 := (((Reachable.start (ψ := maxEntangled k')).alice
    (fun _ => prepareAlice (fun _ : Unit => 1) s e) fun _ =>
      isInstrument_prepareAlice hq0 (by simp) hsT hs1 he).bob
    (fun x => prepareBob (T x.2.1) (e x.2.1) b₀ x.2.2) fun x =>
      isInstrument_prepareBob (he x.2.1) b₀ x.2.2).rename
        ((Equiv.punitProd (Unit × Fin k')).symm.prodCongr (Equiv.refl (Option (Fin k'))))
  refine ⟨(Unit × Fin k') × Option (Fin k'), inferInstance,
    fun z => (prepareCoeff k' (fun _ : Unit => 1) z : ℂ), ?_, ?_⟩
  · have h2 := sum_prepareCoeff (k := k') hq0 fun _ => 1
    simp only [mul_one, Finset.univ_unique, Finset.sum_singleton, Complex.ofReal_one] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Complex.star_def, Complex.conj_ofReal, Complex.ofReal_pow, sq]
  · refine (congrArg (fun w : (Unit × Fin k') × Option (Fin k') → Fin k × Fin k → ℂ =>
      Reachable (maxEntangled k') w) ?_).mp h1
    funext z
    have h2 := prepare_apply (fun _ : Unit => 1) hsT e e b₀ z
    rw [show schmidtVec (s z.1.1) (e z.1.1) (e z.1.1) = maxEntangled k from hv] at h2
    exact h2

lemma Prepares.mono [Countable α] [Countable β] {ω : Matrix (α × β) (α × β) ℂ} {k' : ℕ}
    (hk0 : 0 < k) (hk : k ≤ k') (h : Prepares k ω .twoWay) : Prepares k' ω .twoWay := by
  obtain ⟨X, v, hv, rfl⟩ := h
  obtain ⟨M, _, c, hc, hr⟩ := exists_reachable_maxEntangled hk0 hk
  refine ⟨M × X, _, hr.trans_family hv, ?_⟩
  ext p q
  have h1 := summable_entry (mass_ne_top (hv.mass_le.trans (sum_maxEntangled_le k))) p q
  have h2 : HasSum (fun z : M × X => c z.1 * v z.2 p * star (c z.1 * v z.2 q))
      (∑ m, c m * star (c m) * meanState v p q) := by
    refine hasSum_fintype_prod fun m => ?_
    refine (congrArg₂ HasSum (funext fun x => ?_) rfl).mp (h1.hasSum.mul_left (c m * star (c m)))
    simp only [star_mul']
    ring
  rw [← Finset.sum_mul, hc, one_mul] at h2
  exact h2.tsum_eq.symm

theorem dilutionFidelity_mono [Countable α] [Countable β] {ρ : Matrix (α × β) (α × β) ℂ}
    (hρ : IsState ρ) (n : ℕ) {k' : ℕ} (hk : k ≤ k') :
    dilutionFidelity ρ n k ≤ dilutionFidelity ρ n k' := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · refine (dilutionFidelity_le hρ n 0 zero_le_one le_rfl).trans ?_
    simp
  · exact iSup₂_le fun ω hω => le_iSup₂ (f := fun ω (_ : Prepares k' ω .twoWay) =>
      squaredFidelity (tensorPower ρ n) ω) ω (hω.mono hk0 hk)

end QubitAdditivity
