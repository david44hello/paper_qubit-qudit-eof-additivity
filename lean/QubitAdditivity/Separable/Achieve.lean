/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import QubitAdditivity.Separable.Prepare

/-!
# Lower bound of the fidelity of dilution

Let `∑ |v_l⟩⟨v_l|` be a finite block of `ρ^{⊗n}`, and let `T_l` be a set of at most `k` eigenvalues of
the reduced matrix of `v_l`. Then the sum of all these eigenvalues is at most `F_ρ^*(n, k)`.
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder ENNReal

/-! ### The largest terms of a Schmidt decomposition -/

section Schmidt

variable {σ κ : Type} [Fintype σ] [Fintype κ] [DecidableEq σ] {k : ℕ}

/-- Eigenvectors `u x` of the reduced matrix of `v`, and the rows `r x` of `v` in this basis. -/
lemma exists_rows (v : σ × κ → ℂ) : ∃ (u : σ → σ → ℂ) (r : σ → κ → ℂ),
    (∀ x y, ∑ a, u x a * star (u y a) = if x = y then 1 else 0) ∧
    (∀ x y, ∑ b, r x b * star (r y b) =
      if x = y then (hermEigenvalues (ptraceR (pureProj v)) x : ℂ) else 0) ∧
    ∀ x, ∑ p, star (v p) * (u x p.1 * r x p.2) =
      (hermEigenvalues (ptraceR (pureProj v)) x : ℂ) := by
  classical
  set A := ptraceR (pureProj v)
  have hA : A.IsHermitian := (ptraceR_pureProj_posSemidef' v).isHermitian
  let U : Matrix σ σ ℂ := hA.eigenvectorUnitary
  let M : Matrix σ κ ℂ := Matrix.of fun a b => v (a, b)
  have hU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
  have hM : M * Mᴴ = A := by
    ext a c
    rw [Matrix.mul_apply]
    rfl
  have hN : (Uᴴ * M) * (Uᴴ * M)ᴴ = Matrix.diagonal fun x => (hermEigenvalues A x : ℂ) := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc M, hM, hermEigenvalues_eq_eigenvalues hA]
    conv_lhs => rw [spectral_eq hA]
    change Uᴴ * (U * _ * Uᴴ * U) = _
    rw [Matrix.mul_assoc, hU, Matrix.mul_one, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  have hN' : ∀ x y, ∑ b, (Uᴴ * M) x b * star ((Uᴴ * M) y b) =
      if x = y then (hermEigenvalues A x : ℂ) else 0 := by
    intro x y
    have h1 := congrFun (congrFun hN x) y
    rw [Matrix.mul_apply, Matrix.diagonal_apply] at h1
    exact h1
  refine ⟨fun x a => U a x, fun x b => (Uᴴ * M) x b, fun x y => ?_, hN', fun x => ?_⟩
  · have h1 := congrFun (congrFun hU y) x
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    simp only [eq_comm (a := x) (b := y)]
    rw [← h1]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  · have h1 := hN' x x
    rw [if_pos rfl] at h1
    rw [← h1, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h2 : star ((Uᴴ * M) x b) = ∑ a, star (M a b) * U a x := by
      rw [Matrix.mul_apply, star_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [star_mul, Matrix.conjTranspose_apply, star_star]
    rw [h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    change star (M a b) * (U a x * (Uᴴ * M) x b) = _
    ring

omit [Fintype σ] [DecidableEq σ] in
lemma exists_enumeration {T : Finset σ} (hT : T.Nonempty) (hk : T.card ≤ k) :
    ∃ (g : Fin k → σ) (T' : Finset (Fin k)), Set.BijOn g T' T := by
  classical
  obtain ⟨x₀, _⟩ := hT
  obtain ⟨T', -, hT'⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin k)))
    (n := T.card) (by simpa using hk)
  let e : T' ≃ T := Finset.equivOfCardEq hT'
  have hg : ∀ (i : Fin k) (h : i ∈ T'), (if h : i ∈ T' then (e ⟨i, h⟩ : σ) else x₀) = e ⟨i, h⟩ :=
    fun i h => dif_pos h
  refine ⟨fun i => if h : i ∈ T' then e ⟨i, h⟩ else x₀, T', fun i hi => ?_, fun i hi i' hi' h => ?_,
    fun x hx => ?_⟩
  · have hi' : i ∈ T' := hi
    simp only [hg i hi']
    exact (e ⟨i, hi'⟩).2
  · have h1 : i ∈ T' := hi
    have h2 : i' ∈ T' := hi'
    simp only [hg i h1, hg i' h2] at h
    exact congrArg Subtype.val (e.injective (Subtype.ext h))
  · refine ⟨e.symm ⟨x, hx⟩, (e.symm ⟨x, hx⟩).2, ?_⟩
    have h1 := hg _ (e.symm ⟨x, hx⟩).2
    rw [Subtype.coe_eta, Equiv.apply_symm_apply] at h1
    exact h1

/-- The normalized part of `v` on at most `k` eigenvectors of its reduced matrix. -/
lemma exists_schmidt_pos (v : σ × κ → ℂ) {T : Finset σ} (hk : T.card ≤ k)
    (hpos : ∀ x ∈ T, 0 < hermEigenvalues (ptraceR (pureProj v)) x) (hT : T.Nonempty) :
    ∃ (s : Fin k → ℝ) (T' : Finset (Fin k)) (e : Fin k → σ → ℂ) (f : Fin k → κ → ℂ),
      (∀ i ∉ T', s i = 0) ∧ ∑ i, s i ^ 2 = 1 ∧ IsPartialBasis T' e ∧ IsPartialBasis T' f ∧
      ∑ p, star (v p) * schmidtVec s e f p =
        ((Real.sqrt (∑ x ∈ T, hermEigenvalues (ptraceR (pureProj v)) x) : ℝ) : ℂ) := by
  classical
  obtain ⟨u, r, hu, hr, hur⟩ := exists_rows v
  obtain ⟨g, T', hg⟩ := exists_enumeration hT hk
  set lam := hermEigenvalues (ptraceR (pureProj v))
  set S := ∑ x ∈ T, lam x
  have hS : 0 < S := Finset.sum_pos hpos hT
  have hlam : ∀ i ∈ T', 0 < lam (g i) := fun i hi => hpos _ (hg.mapsTo hi)
  have hsum : ∑ i ∈ T', lam (g i) = S :=
    Finset.sum_nbij g (fun i hi => hg.mapsTo hi) hg.injOn hg.surjOn fun _ _ => rfl
  have hif : ∀ i ∈ T', ∀ i' ∈ T', ∀ c : ℂ, (if g i = g i' then c else 0) =
      if i = i' then c else 0 := by
    intro i hi i' hi' c
    by_cases h : i = i'
    · simp [h]
    · rw [if_neg h, if_neg fun h' => h (hg.injOn hi hi' h')]
  refine ⟨fun i => if i ∈ T' then Real.sqrt (lam (g i) / S) else 0, T',
    fun i a => if i ∈ T' then u (g i) a else 0,
    fun i b => if i ∈ T' then ((Real.sqrt (lam (g i)))⁻¹ : ℝ) * r (g i) b else 0,
    fun i hi => if_neg hi, ?_, fun i i' => ?_, fun i i' => ?_, ?_⟩
  · have h1 : ∀ i, (if i ∈ T' then Real.sqrt (lam (g i) / S) else 0) ^ 2 =
        if i ∈ T' then lam (g i) / S else 0 := by
      intro i
      by_cases hi : i ∈ T'
      · simp only [if_pos hi]
        exact Real.sq_sqrt (div_nonneg (hlam i hi).le hS.le)
      · simp [hi]
    simp only [h1]
    rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div, hsum, div_self hS.ne']
  · refine (congrArg (HasSum _) ?_).mp (hasSum_fintype _)
    by_cases hi : i ∈ T' <;> by_cases hi' : i' ∈ T'
    · simp only [if_pos hi, if_pos hi', hu, hif i hi i' hi']
      simp [hi]
    · have h : i ≠ i' := fun h => hi' (h ▸ hi)
      simp [hi', h]
    · simp [hi]
    · simp [hi]
  · refine (congrArg (HasSum _) ?_).mp (hasSum_fintype _)
    by_cases hi : i ∈ T' <;> by_cases hi' : i' ∈ T'
    · simp only [if_pos hi, if_pos hi']
      have h1 : ∀ b, (((Real.sqrt (lam (g i)))⁻¹ : ℝ) : ℂ) * r (g i) b *
          star ((((Real.sqrt (lam (g i')))⁻¹ : ℝ) : ℂ) * r (g i') b) =
          (((Real.sqrt (lam (g i)))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (lam (g i')))⁻¹ : ℝ) : ℂ) *
            (r (g i) b * star (r (g i') b)) := by
        intro b
        rw [star_mul', Complex.star_def, Complex.conj_ofReal]
        ring
      simp only [h1]
      rw [← Finset.mul_sum, hr, hif i hi i' hi']
      by_cases h : i = i'
      · subst h
        rw [if_pos rfl, if_pos ⟨rfl, hi⟩, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
          ← mul_inv, Real.mul_self_sqrt (hlam i hi).le, inv_mul_cancel₀ (hlam i hi).ne',
          Complex.ofReal_one]
      · rw [if_neg h, if_neg fun h' => h h'.1, mul_zero]
    · have h : i ≠ i' := fun h => hi' (h ▸ hi)
      simp [hi', h]
    · simp [hi]
    · simp [hi]
  · have h1 : ∀ i ∈ T', Real.sqrt (lam (g i) / S) * ((Real.sqrt (lam (g i)))⁻¹ * lam (g i)) =
        lam (g i) * (Real.sqrt S)⁻¹ := by
      intro i hi
      have h2 : Real.sqrt (lam (g i)) ≠ 0 := (Real.sqrt_pos.mpr (hlam i hi)).ne'
      rw [Real.sqrt_div (hlam i hi).le, ← mul_assoc, div_mul_eq_mul_div, mul_inv_cancel₀ h2,
        one_div, mul_comm]
    have h3 : ∀ i, ∑ p : σ × κ, star (v p) *
        (((if i ∈ T' then Real.sqrt (lam (g i) / S) else 0 : ℝ) : ℂ) *
          ((if i ∈ T' then u (g i) p.1 else 0) *
            (if i ∈ T' then (((Real.sqrt (lam (g i)))⁻¹ : ℝ) : ℂ) * r (g i) p.2 else 0))) =
        if i ∈ T' then ((lam (g i) * (Real.sqrt S)⁻¹ : ℝ) : ℂ) else 0 := by
      intro i
      by_cases hi : i ∈ T'
      · simp only [if_pos hi]
        rw [← h1 i hi, Complex.ofReal_mul, Complex.ofReal_mul, ← hur (g i), Finset.mul_sum,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by ring
      · simp [hi]
    simp only [schmidtVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [h3]
    rw [Finset.sum_ite_mem, Finset.univ_inter, ← Complex.ofReal_sum, ← Finset.sum_mul, hsum]
    congr 1
    rw [← div_eq_mul_inv, Real.div_sqrt]

/-- The same for any set `T` of at most `k` eigenvalues whose sum is not `0`. -/
lemma exists_schmidt (v : σ × κ → ℂ) {T : Finset σ} (hk : T.card ≤ k)
    (hS : 0 < ∑ x ∈ T, hermEigenvalues (ptraceR (pureProj v)) x) :
    ∃ (s : Fin k → ℝ) (T' : Finset (Fin k)) (e : Fin k → σ → ℂ) (f : Fin k → κ → ℂ),
      (∀ i ∉ T', s i = 0) ∧ ∑ i, s i ^ 2 = 1 ∧ IsPartialBasis T' e ∧ IsPartialBasis T' f ∧
      ∑ p, star (v p) * schmidtVec s e f p =
        ((Real.sqrt (∑ x ∈ T, hermEigenvalues (ptraceR (pureProj v)) x) : ℝ) : ℂ) := by
  classical
  have h0 : ∀ x, 0 ≤ hermEigenvalues (ptraceR (pureProj v)) x :=
    hermEigenvalues_nonneg (ptraceR_pureProj_posSemidef' v)
  have h1 : ∑ x ∈ T with 0 < hermEigenvalues (ptraceR (pureProj v)) x,
      hermEigenvalues (ptraceR (pureProj v)) x =
      ∑ x ∈ T, hermEigenvalues (ptraceR (pureProj v)) x :=
    Finset.sum_filter_of_ne fun x _ hx => (h0 x).lt_of_ne' hx
  rw [← h1] at hS ⊢
  exact exists_schmidt_pos v ((Finset.card_filter_le _ _).trans hk)
    (fun x hx => (Finset.mem_filter.mp hx).2) (Finset.nonempty_of_sum_ne_zero hS.ne')

end Schmidt

/-! ### Lower bound of the fidelity by finitely many overlaps -/

section Lower

variable {α β σ κ : Type}

/-- An ensemble of a block of `ρ` is the restriction of an ensemble below `ρ`. -/
lemma exists_lift {X φ : Type*} [Fintype φ] [DecidableEq φ] {ρ : Matrix X X ℂ}
    (hρ : ρ.PosSemidef) (g : φ → X) {m : ℕ} (v : Fin m → φ → ℂ)
    (hv : ∑ l, pureProj (v l) = ρ.submatrix g g) :
    ∃ W : Fin m → X → ℂ, (∀ l a, W l (g a) = v l a) ∧
      (ρ - ∑ l, pureProj (W l)).PosSemidef := by
  obtain ⟨hG, hu, hGu⟩ := inverse_ensemble v hv
  refine ⟨fun l x => ∑ a, ρ x (g a) * (psdPower (-1) (ρ.submatrix g g) *ᵥ v l) a,
    fun l a => congrFun (hGu l) a, ?_⟩
  rw [sum_pureProj_lift hρ.isHermitian g fun l => psdPower (-1) (ρ.submatrix g g) *ᵥ v l, hu]
  have h := posSemidef_sub_lift hρ g (psdPower_posSemidef (-1) (ρ.submatrix g g)) one_pos (by
    rw [psdPower_neg_one_mul_mul hG, Complex.ofReal_one, one_smul, sub_self]
    exact Matrix.PosSemidef.zero)
  rwa [inv_one, Complex.ofReal_one, one_smul] at h

lemma exists_rest [Countable α] [Countable β] {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsState ρ)
    {m : ℕ} (W : Fin m → α × β → ℂ) (hD : (ρ - ∑ l, pureProj (W l)).PosSemidef) :
    ∃ w : ℕ → α × β → ℂ, ∀ p q, HasSum (fun n => w n p * star (w n q))
      ((ρ - ∑ l, pureProj (W l)) p q) := by
  set D := ρ - ∑ l, pureProj (W l)
  have h1 : ∀ p, 0 ≤ (D p p).re := fun p => (Complex.le_def.mp (hD.diag_nonneg (i := p))).1
  have h2 : ∀ p, (D p p).re ≤ (ρ p p).re := by
    intro p
    have h3 : (D p p).re = (ρ p p).re - ∑ l, ‖W l p‖ ^ 2 := by
      simp only [D, Matrix.sub_apply, Matrix.sum_apply, Complex.sub_re, Complex.re_sum, pureProj,
        mul_star_re, Complex.ofReal_re]
    rw [h3]
    have h4 : 0 ≤ ∑ l, ‖W l p‖ ^ 2 := Finset.sum_nonneg fun l _ => sq_nonneg _
    linarith
  have h5 : Summable fun p => (D p p).re :=
    Summable.of_nonneg_of_le h1 h2 (Complex.hasSum_re hρ.2).summable
  obtain ⟨hd, σ', hσ, hDσ⟩ := exists_state_smul hρ hD h5.hasSum
  obtain ⟨v, rfl, hv⟩ := hσ.exists_mean
  refine ⟨fun n p => ((Real.sqrt (∑' p, (D p p).re) : ℝ) : ℂ) * v n p, fun p q => ?_⟩
  rw [hDσ p q]
  have h6 := (summable_entry (mass_ne_top hv.le) p q).hasSum.mul_left
    ((∑' p, (D p p).re : ℝ) : ℂ)
  refine (congrArg₂ HasSum (funext fun n => ?_) rfl).mp h6
  rw [star_mul', Complex.star_def, Complex.conj_ofReal]
  have h7 : ((∑' p, (D p p).re : ℝ) : ℂ) = ((Real.sqrt (∑' p, (D p p).re) : ℝ) : ℂ) *
      ((Real.sqrt (∑' p, (D p p).re) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hd]
  rw [h7, ← Complex.star_def]
  ring

lemma hasSum_sum_type {A B : Type} {F : A ⊕ B → ℂ} {a b : ℂ}
    (ha : HasSum (fun x => F (Sum.inl x)) a) (hb : HasSum (fun x => F (Sum.inr x)) b) :
    HasSum F (a + b) := by
  have h1 : HasSum (Sum.elim (fun x => F (Sum.inl x)) fun _ : B => 0) a := by
    refine (Sum.inl_injective.hasSum_iff fun x hx => ?_).mp ha
    cases x with
    | inl x => exact absurd ⟨x, rfl⟩ hx
    | inr x => rfl
  have h2 : HasSum (Sum.elim (fun _ : A => 0) fun x => F (Sum.inr x)) b := by
    refine (Sum.inr_injective.hasSum_iff fun x hx => ?_).mp hb
    cases x with
    | inl x => rfl
    | inr x => exact absurd ⟨x, rfl⟩ hx
  refine (congrArg₂ HasSum (funext fun x => ?_) rfl).mp (h1.add h2)
  cases x <;> simp

variable [Countable α] [Countable β] [Fintype σ] [Fintype κ] [DecidableEq σ] [DecidableEq κ]

/-- Vectors `v_l` with `∑ |v_l⟩⟨v_l|` a block of `ρ`, and vectors `φ_l` on this block with
`⟨v_l, φ_l⟩ = √b_l`: the mixture of the `φ_l` with weights in the ratio of the `b_l` has a squared
fidelity of at least `∑ b_l`. -/
theorem le_squaredFidelity {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsState ρ) {i : σ → α} {j : κ → β}
    (hi : Function.Injective i) (hj : Function.Injective j) {m : ℕ} (v : Fin m → σ × κ → ℂ)
    (hv : ∀ p q, ∑ l, v l p * star (v l q) = ρ (i p.1, j p.2) (i q.1, j q.2))
    (φ : Fin m → α × β → ℂ) (hφ : ∀ l, ∀ x ∉ Set.range (Prod.map i j), φ l x = 0) (b : Fin m → ℝ)
    (hb : ∀ l, 0 ≤ b l) (hZ : 0 < ∑ l, b l)
    (hvφ : ∀ l, 0 < b l → ∑ p, star (v l p) * φ l (Prod.map i j p) = ((Real.sqrt (b l) : ℝ) : ℂ)) :
    ENNReal.ofReal (∑ l, b l) ≤ squaredFidelity ρ fun x y =>
      ∑ l, ((b l / ∑ l, b l : ℝ) : ℂ) * (φ l x * star (φ l y)) := by
  set Z := ∑ l, b l
  obtain ⟨W, hW, hD⟩ := exists_lift hρ.1 (Prod.map i j) v (by
    ext p q
    rw [Matrix.sum_apply]
    exact hv p q)
  obtain ⟨w, hw⟩ := exists_rest hρ W hD
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := Fin m ⊕ ℕ) (β := ℕ)
  let ψ : (α × β) × ℕ → ℂ := fun p => Sum.elim (fun l => W l p.1) (fun n => w n p.1) (e.symm p.2)
  let χ : (α × β) × ℕ → ℂ := fun p =>
    Sum.elim (fun l => ((Real.sqrt (b l / Z) : ℝ) : ℂ) * φ l p.1) (fun _ => 0) (e.symm p.2)
  have hψ : IsPurification ψ ρ := by
    intro x y
    refine (e.symm.hasSum_iff (f := fun z => Sum.elim (fun l => W l x) (fun n => w n x) z *
      star (Sum.elim (fun l => W l y) (fun n => w n y) z))).mpr ?_
    have h1 := hasSum_sum_type (F := fun z => Sum.elim (fun l => W l x) (fun n => w n x) z *
      star (Sum.elim (fun l => W l y) (fun n => w n y) z)) (hasSum_fintype _) (hw x y)
    refine (congrArg (HasSum _) ?_).mp h1
    simp only [Sum.elim_inl, Matrix.sub_apply, Matrix.sum_apply, pureProj]
    ring
  have hχ : IsPurification χ fun x y => ∑ l, ((b l / Z : ℝ) : ℂ) * (φ l x * star (φ l y)) := by
    intro x y
    refine (e.symm.hasSum_iff (f := fun z => Sum.elim (fun l => ((Real.sqrt (b l / Z) : ℝ) : ℂ) *
      φ l x) (fun _ => 0) z * star (Sum.elim (fun l => ((Real.sqrt (b l / Z) : ℝ) : ℂ) * φ l y)
      (fun _ => 0) z))).mpr ?_
    have h1 := hasSum_sum_type (F := fun z => Sum.elim (fun l => ((Real.sqrt (b l / Z) : ℝ) : ℂ) *
      φ l x) (fun _ : ℕ => 0) z * star (Sum.elim (fun l => ((Real.sqrt (b l / Z) : ℝ) : ℂ) * φ l y)
      (fun _ => 0) z)) (hasSum_fintype _) (b := 0) (by simpa using hasSum_zero)
    refine (congrArg (HasSum _) ?_).mp h1
    rw [add_zero]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h2 : ((b l / Z : ℝ) : ℂ) = ((Real.sqrt (b l / Z) : ℝ) : ℂ) *
        ((Real.sqrt (b l / Z) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg (hb l) hZ.le)]
    rw [h2]
    simp only [Sum.elim_inl, star_mul', Complex.star_def, Complex.conj_ofReal]
    ring
  let g : (σ × κ) × Fin m → (α × β) × ℕ := fun q => (Prod.map i j q.1, e (Sum.inl q.2))
  have hg : Function.Injective g := by
    intro q q' h
    have h1 := (Prod.ext_iff.mp h).1
    have h2 := (Prod.ext_iff.mp h).2
    exact Prod.ext ((hi.prodMap hj) h1) (Sum.inl_injective (e.injective h2))
  have hsupp : (Function.support fun p => star (ψ p) * χ p) ⊆ Set.range g := by
    intro p hp
    have h1 : χ p ≠ 0 := right_ne_zero_of_mul hp
    rcases h2 : e.symm p.2 with l | n
    · have h3 : p.1 ∈ Set.range (Prod.map i j) := by
        by_contra h
        exact h1 (by simp [χ, h2, hφ l p.1 h])
      obtain ⟨q, hq⟩ := h3
      refine ⟨(q, l), Prod.ext hq ?_⟩
      exact (e.symm_apply_eq.mp h2).symm
    · exact absurd (by simp [χ, h2]) h1
  have hover : ∑' p, star (ψ p) * χ p = ((Real.sqrt Z : ℝ) : ℂ) := by
    rw [← hg.tsum_eq hsupp, tsum_fintype, Fintype.sum_prod_type, Finset.sum_comm]
    have h1 : ∀ l, ∑ q, star (ψ (g (q, l))) * χ (g (q, l)) = ((b l / Real.sqrt Z : ℝ) : ℂ) := by
      intro l
      simp only [ψ, χ, g, Equiv.symm_apply_apply, Sum.elim_inl, hW]
      rcases (hb l).eq_or_lt with h0 | h0
      · simp [← h0]
      · calc ∑ q, star (v l q) * (((Real.sqrt (b l / Z) : ℝ) : ℂ) * φ l (Prod.map i j q)) =
              ((Real.sqrt (b l / Z) : ℝ) : ℂ) * ∑ q, star (v l q) * φ l (Prod.map i j q) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun q _ => by ring
          _ = _ := by
              rw [hvφ l h0, ← Complex.ofReal_mul, Real.sqrt_div (hb l), div_mul_eq_mul_div,
                Real.mul_self_sqrt (hb l)]
    simp only [h1]
    rw [← Complex.ofReal_sum, ← Finset.sum_div, Real.div_sqrt]
  have h1 := le_iSup₂_of_le (f := fun (ψ : (α × β) × ℕ → ℂ) (φ' : (α × β) × ℕ → ℂ) =>
    ⨆ (_ : IsPurification ψ ρ) (_ : IsPurification φ' fun x y =>
      ∑ l, ((b l / Z : ℝ) : ℂ) * (φ l x * star (φ l y))),
      ENNReal.ofReal (‖∑' p, star (ψ p) * φ' p‖ ^ 2)) ψ χ (le_iSup₂_of_le hψ hχ le_rfl)
  rw [hover, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hZ.le] at h1
  exact h1

omit [Countable α] [DecidableEq σ] in
lemma IsPartialBasis.extend {k : ℕ} {T : Finset (Fin k)} {e : Fin k → σ → ℂ}
    (he : IsPartialBasis T e) {i : σ → α} (hi : Function.Injective i) :
    IsPartialBasis T fun l => Function.extend i (e l) 0 := by
  intro l l'
  refine (hi.hasSum_iff fun x hx => ?_).mp ?_
  · change Function.extend i (e l) 0 x * _ = 0
    rw [Function.extend_apply' _ _ _ fun h => hx h, Pi.zero_apply, zero_mul]
  · refine (congrArg₂ HasSum (funext fun a => ?_) rfl).mp (he l l')
    simp only [Function.comp_apply, hi.extend_apply]

end Lower

/-! ### The fidelity of dilution -/

section Main

variable {α β σ κ : Type} [Countable α] [Countable β] [Fintype σ] [Fintype κ] [DecidableEq σ]
  [DecidableEq κ]

/-- Let `v_l` be an ensemble of a block of `ρ`, and `T_l` at most `k` eigenvalues of the reduced matrix
of `v_l`. There is a mixture of unit vectors with at most `k` Schmidt terms whose squared fidelity to
`ρ` is at least the sum of these eigenvalues. -/
theorem exists_mixture_le_squaredFidelity {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsState ρ) {k : ℕ}
    {i : σ → α} {j : κ → β} (hi : Function.Injective i) (hj : Function.Injective j) {m : ℕ}
    (v : Fin m → σ × κ → ℂ)
    (hv : ∀ p q, ∑ l, v l p * star (v l q) = ρ (i p.1, j p.2) (i q.1, j q.2))
    (T : Fin m → Finset σ) (hT : ∀ l, (T l).card ≤ k)
    (hZ : 0 < ∑ l, ∑ x ∈ T l, hermEigenvalues (ptraceR (pureProj (v l))) x) :
    ∃ (q : Fin m → ℝ) (s : Fin m → Fin k → ℝ) (T' : Fin m → Finset (Fin k))
      (e : Fin m → Fin k → α → ℂ) (f : Fin m → Fin k → β → ℂ), (∀ l, 0 ≤ q l) ∧ ∑ l, q l = 1 ∧
      (∀ l, ∀ x ∉ T' l, s l x = 0) ∧ (∀ l, ∑ x, s l x ^ 2 = 1) ∧
      (∀ l, IsPartialBasis (T' l) (e l)) ∧ (∀ l, IsPartialBasis (T' l) (f l)) ∧
      ENNReal.ofReal (∑ l, ∑ x ∈ T l, hermEigenvalues (ptraceR (pureProj (v l))) x) ≤
        squaredFidelity ρ fun p p' => ∑ l, (q l : ℂ) * (schmidtVec (s l) (e l) (f l) p *
          star (schmidtVec (s l) (e l) (f l) p')) := by
  set b : Fin m → ℝ := fun l => ∑ x ∈ T l, hermEigenvalues (ptraceR (pureProj (v l))) x
  have hb : ∀ l, 0 ≤ b l := fun l => Finset.sum_nonneg fun x _ =>
    hermEigenvalues_nonneg (ptraceR_pureProj_posSemidef' (v l)) x
  obtain ⟨l₀, -, hl₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hZ.ne'
  have hl₀' : 0 < b l₀ := (hb l₀).lt_of_ne' hl₀
  have hdata : ∀ l, ∃ (s : Fin k → ℝ) (T' : Finset (Fin k)) (e : Fin k → σ → ℂ)
      (f : Fin k → κ → ℂ), (∀ i ∉ T', s i = 0) ∧ ∑ i, s i ^ 2 = 1 ∧ IsPartialBasis T' e ∧
      IsPartialBasis T' f ∧ (0 < b l → ∑ p, star (v l p) * schmidtVec s e f p =
        ((Real.sqrt (b l) : ℝ) : ℂ)) := by
    intro l
    by_cases h : 0 < b l
    · obtain ⟨s, T', e, f, h1, h2, h3, h4, h5⟩ := exists_schmidt (v l) (hT l) h
      exact ⟨s, T', e, f, h1, h2, h3, h4, fun _ => h5⟩
    · obtain ⟨s, T', e, f, h1, h2, h3, h4, h5⟩ := exists_schmidt (v l₀) (hT l₀) hl₀'
      exact ⟨s, T', e, f, h1, h2, h3, h4, fun h' => absurd h' h⟩
  choose s T' e f hsT hs1 he hf hover using hdata
  let e' : Fin m → Fin k → α → ℂ := fun l x => Function.extend i (e l x) 0
  let f' : Fin m → Fin k → β → ℂ := fun l x => Function.extend j (f l x) 0
  let φ : Fin m → α × β → ℂ := fun l => schmidtVec (s l) (e' l) (f' l)
  have hφ1 : ∀ l p, φ l (Prod.map i j p) = schmidtVec (s l) (e l) (f l) p := by
    intro l p
    simp only [φ, schmidtVec, e', f', Prod.map_fst, Prod.map_snd, hi.extend_apply, hj.extend_apply]
  have hφ0 : ∀ l, ∀ x ∉ Set.range (Prod.map i j), φ l x = 0 := by
    intro l x hx
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases h1 : ∃ a, i a = x.1
    · have h2 : ¬∃ a, j a = x.2 := by
        rintro ⟨c, hc⟩
        obtain ⟨a, ha⟩ := h1
        exact hx ⟨(a, c), Prod.ext ha hc⟩
      simp only [f', Function.extend_apply' _ _ _ h2, Pi.zero_apply, mul_zero]
    · simp only [e', Function.extend_apply' _ _ _ h1, Pi.zero_apply, zero_mul, mul_zero]
  refine ⟨fun l => b l / ∑ l, b l, s, T', e', f', fun l => div_nonneg (hb l) hZ.le,
    by rw [← Finset.sum_div, div_self hZ.ne'], hsT, hs1, fun l => (he l).extend hi,
    fun l => (hf l).extend hj, ?_⟩
  exact le_squaredFidelity hρ hi hj v hv φ hφ0 b hb hZ fun l hl => by
    simp only [hφ1]
    exact hover l hl

/-- **Lower bound of `F_ρ^*(n, k)` by sums of at most `k` eigenvalues.** -/
theorem ofReal_sum_eigenvalues_le_dilutionFidelity {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsState ρ)
    (n : ℕ) {k : ℕ} (hk : 0 < k) {i : σ → Fin n → α} {j : κ → Fin n → β}
    (hi : Function.Injective i) (hj : Function.Injective j) {m : ℕ} (v : Fin m → σ × κ → ℂ)
    (hv : ∀ p q, ∑ l, v l p * star (v l q) = tensorPower ρ n (i p.1, j p.2) (i q.1, j q.2))
    (T : Fin m → Finset σ) (hT : ∀ l, (T l).card ≤ k) :
    ENNReal.ofReal (∑ l, ∑ x ∈ T l, hermEigenvalues (ptraceR (pureProj (v l))) x) ≤
      dilutionFidelity ρ n k := by
  haveI : NeZero k := ⟨hk.ne'⟩
  rcases (Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) => Finset.sum_nonneg fun x (_ : x ∈ T l) =>
    hermEigenvalues_nonneg (ptraceR_pureProj_posSemidef' (v l)) x).eq_or_lt with hZ | hZ
  · rw [← hZ, ENNReal.ofReal_zero]
    exact zero_le
  obtain ⟨q, s, T', e, f, hq0, hq1, hsT, hs1, he, hf, hle⟩ :=
    exists_mixture_le_squaredFidelity (hρ.tensorPower n) hi hj v hv T hT hZ
  have hne : Nonempty ((Fin n → α) × (Fin n → β)) := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact zero_ne_one (hasSum_empty.unique (hρ.tensorPower n).2)
  exact hle.trans (le_iSup₂ (f := fun ω (_ : Prepares k ω .twoWay) =>
    squaredFidelity (tensorPower ρ n) ω) _
      (prepares_mixture hq0 hq1 hsT hs1 he hf hne.some.2).twoWay)

end Main

end QubitAdditivity
