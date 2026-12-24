/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import QubitAdditivity.Separable.Protocol

/-!
# Bob embeds his system and forgets a part

An injection `j : β → β' × E` gives a local channel of Bob: he embeds `ℓ²(β)` into `ℓ²(β' × E)` and
forgets `E`. The truncation (B.2) and its powers are of this form. The three classes of protocols
are closed under such a channel at the end.
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder ENNReal Topology
open Filter

section Extend

variable {β β' E : Type} {j : β → β' × E}

/-- A vector, extended by zero along `j`. -/
noncomputable def extendVec (j : β → β' × E) (w : β → ℂ) : β' × E → ℂ := Function.extend j w 0

lemma extendVec_apply (hj : Function.Injective j) (w : β → ℂ) (b : β) :
    extendVec j w (j b) = w b := hj.extend_apply w 0 b

lemma extendVec_of_notMem (w : β → ℂ) {x : β' × E} (hx : x ∉ Set.range j) :
    extendVec j w x = 0 := Function.extend_apply' _ _ _ fun ⟨b, hb⟩ => hx ⟨b, hb⟩

/-- A matrix, extended by zero along `j`. -/
noncomputable def extendMat (j : β → β' × E) (X : β → β → ℂ) (x y : β' × E) : ℂ :=
  extendVec j (fun b => extendVec j (X b) y) x

lemma extendMat_apply (hj : Function.Injective j) (X : β → β → ℂ) (b c : β) :
    extendMat j X (j b) (j c) = X b c := by
  rw [extendMat, extendVec_apply hj, extendVec_apply hj]

lemma extendMat_left (X : β → β → ℂ) {x : β' × E} (y : β' × E) (hx : x ∉ Set.range j) :
    extendMat j X x y = 0 := extendVec_of_notMem _ hx

lemma extendMat_right (hj : Function.Injective j) (X : β → β → ℂ) (x : β' × E) {y : β' × E}
    (hy : y ∉ Set.range j) : extendMat j X x y = 0 := by
  by_cases hx : x ∈ Set.range j
  · obtain ⟨b, rfl⟩ := hx
    rw [extendMat, extendVec_apply hj, extendVec_of_notMem _ hy]
  · exact extendMat_left X y hx

lemma extendMat_mul (hj : Function.Injective j) (w w' : β → ℂ) (x y : β' × E) :
    extendMat j (fun b c => w b * star (w' c)) x y = extendVec j w x * star (extendVec j w' y) := by
  by_cases hx : x ∈ Set.range j
  · by_cases hy : y ∈ Set.range j
    · obtain ⟨b, rfl⟩ := hx
      obtain ⟨c, rfl⟩ := hy
      rw [extendMat_apply hj, extendVec_apply hj, extendVec_apply hj]
    · rw [extendMat_right hj _ _ hy, extendVec_of_notMem w' hy, star_zero, mul_zero]
  · rw [extendMat_left _ _ hx, extendVec_of_notMem w hx, zero_mul]

lemma extendMat_sub (hj : Function.Injective j) (X X' : β → β → ℂ) (x y : β' × E) :
    extendMat j (fun b c => X b c - X' b c) x y = extendMat j X x y - extendMat j X' x y := by
  by_cases hx : x ∈ Set.range j
  · by_cases hy : y ∈ Set.range j
    · obtain ⟨b, rfl⟩ := hx
      obtain ⟨c, rfl⟩ := hy
      rw [extendMat_apply hj, extendMat_apply hj, extendMat_apply hj]
    · rw [extendMat_right hj _ _ hy, extendMat_right hj _ _ hy, extendMat_right hj _ _ hy, sub_zero]
  · rw [extendMat_left _ _ hx, extendMat_left _ _ hx, extendMat_left _ _ hx, sub_zero]

lemma extendMat_tsum {X : Type} (hj : Function.Injective j) (F : X → β → β → ℂ) (x y : β' × E) :
    extendMat j (fun b c => ∑' z, F z b c) x y = ∑' z, extendMat j (F z) x y := by
  by_cases hx : x ∈ Set.range j
  · by_cases hy : y ∈ Set.range j
    · obtain ⟨b, rfl⟩ := hx
      obtain ⟨c, rfl⟩ := hy
      simp only [extendMat_apply hj]
    · simp only [extendMat_right hj _ _ hy, tsum_zero]
  · simp only [extendMat_left _ _ hx, tsum_zero]

end Extend

/-! ### The channel -/

section Channel

variable {α α' β β' E X Y Z : Type} {j : β → β' × E}

/-- The channel of Bob on a matrix. -/
noncomputable def bobFlag (j : β → β' × E) (ω : Matrix (α × β) (α × β) ℂ) :
    Matrix (α × β') (α × β') ℂ :=
  fun p q => ∑' e, extendMat j (fun b c => ω (p.1, b) (q.1, c)) (p.2, e) (q.2, e)

/-- The vector that belongs to the forgotten value `e`. -/
noncomputable def flagVec (j : β → β' × E) (e : E) (v : α × β → ℂ) : α × β' → ℂ :=
  fun p => extendVec j (fun b => v (p.1, b)) (p.2, e)

/-- Bob's Kraus operators, followed by the channel. -/
noncomputable def flagKraus (j : β → β' × E) (L : Z → Matrix β α ℂ) : Z × E → Matrix β' α ℂ :=
  fun z b' i => extendVec j (fun b => L z.1 b i) (b', z.2)

lemma IsInstrument.flag (hj : Function.Injective j) {L : Z → Matrix β α ℂ} (hL : IsInstrument L) :
    IsInstrument (flagKraus j L) := by
  let f : Z × β → (Z × E) × β' := fun p => ((p.1, (j p.2).2), (j p.2).1)
  have hf : Function.Injective f := fun p q h => by
    simp only [f, Prod.mk.injEq] at h
    exact Prod.ext h.1.1 (hj (Prod.ext h.2 h.1.2))
  have hval : ∀ i p, flagKraus j L (f p).1 (f p).2 i = L p.1 p.2 i := fun i p =>
    extendVec_apply hj (fun b => L p.1 b i) p.2
  have hzero : ∀ i, ∀ x ∉ Set.range f, flagKraus j L x.1 x.2 i = 0 := by
    intro i x hx
    refine extendVec_of_notMem _ fun ⟨b, hb⟩ => hx ⟨(x.1.1, b), ?_⟩
    have h1 := Prod.ext_iff.mp hb
    exact Prod.ext (Prod.ext rfl h1.2) h1.1
  refine ⟨fun i => ?_, fun i k hik => ?_⟩
  · refine (hf.hasSum_iff fun x hx => ?_).mp ((hL.1 i).congr_fun fun p => ?_)
    · rw [hzero i x hx]; simp
    · simp only [Function.comp_apply, hval]
  · refine (hf.hasSum_iff fun x hx => ?_).mp ((hL.2 i k hik).congr_fun fun p => ?_)
    · rw [hzero i x hx, zero_mul]
    · simp only [Function.comp_apply, hval]

open scoped Classical in
lemma isInstrument_one : IsInstrument fun _ : Unit => (1 : Matrix β β ℂ) := by
  have h := isInstrument_rename (Equiv.refl β)
  refine (congrArg IsInstrument ?_).mp h
  funext _ a b
  simp only [renameKraus, Equiv.refl_apply, Matrix.one_apply, eq_comm]

lemma actSecond_flag (hj : Function.Injective j) (L : Z → Matrix β α' ℂ) (z : Z × E)
    (w : α × α' → ℂ) :
    actSecond (flagKraus j L z) w = flagVec j z.2 (actSecond (L z.1) w) := by
  funext p
  by_cases hp : (p.2, z.2) ∈ Set.range j
  · obtain ⟨b, hb⟩ := hp
    simp only [actSecond, flagVec, flagKraus, ← hb, extendVec_apply hj]
  · simp only [actSecond, flagVec, flagKraus, extendVec_of_notMem _ hp, zero_mul, tsum_zero]

lemma actFirst_flag (hj : Function.Injective j) (K : Matrix α' α ℂ) (e : E) (w : α × β → ℂ) :
    actFirst K (flagVec j e w) = flagVec j e (actFirst K w) := by
  funext p
  by_cases hp : (p.2, e) ∈ Set.range j
  · obtain ⟨b, hb⟩ := hp
    simp only [actFirst, flagVec, ← hb, extendVec_apply hj]
  · simp only [actFirst, flagVec, extendVec_of_notMem _ hp, mul_zero, tsum_zero]

open scoped Classical in
lemma actSecond_one (w : α × β → ℂ) : actSecond (1 : Matrix β β ℂ) w = w := by
  funext p
  rw [actSecond, tsum_eq_single p.2]
  · simp
  · intro b hb
    rw [Matrix.one_apply_ne (Ne.symm hb), zero_mul]

/-- The channel does not change the mass. -/
lemma mass_flag (hj : Function.Injective j) (v : X → α × β → ℂ) :
    mass (fun z : X × E => flagVec j z.2 (v z.1)) = mass v := by
  unfold mass
  rw [ENNReal.tsum_prod']
  refine tsum_congr fun x => ?_
  let f : α × β → E × (α × β') := fun p => ((j p.2).2, (p.1, (j p.2).1))
  have hf : Function.Injective f := fun p q h => by
    simp only [f, Prod.mk.injEq] at h
    exact Prod.ext h.2.1 (hj (Prod.ext h.2.2 h.1))
  have h1 : ∑' q : E × (α × β'), ENNReal.ofReal (‖flagVec j q.1 (v x) q.2‖ ^ 2) =
      ∑' p, ENNReal.ofReal (‖v x p‖ ^ 2) := by
    rw [← hf.tsum_eq]
    · refine tsum_congr fun p => ?_
      have h2 : flagVec j (f p).1 (v x) (f p).2 = v x p :=
        extendVec_apply hj (fun b => v x (p.1, b)) p.2
      rw [h2]
    · intro q hq
      by_contra h
      refine hq ?_
      have h2 : flagVec j q.1 (v x) q.2 = 0 := by
        refine extendVec_of_notMem _ fun ⟨b, hb⟩ => h ⟨(q.2.1, b), ?_⟩
        have h3 := Prod.ext_iff.mp hb
        exact Prod.ext h3.2 (Prod.ext rfl h3.1)
      change ENNReal.ofReal (‖flagVec j q.1 (v x) q.2‖ ^ 2) = 0
      rw [h2]; simp
  rw [← h1, ENNReal.tsum_prod']

lemma summable_flag (hj : Function.Injective j) {v : X → α × β → ℂ} (hv : mass v ≠ ⊤)
    (p q : α × β') : Summable fun z : X × E =>
      flagVec j z.2 (v z.1) p * star (flagVec j z.2 (v z.1) q) :=
  summable_entry (v := fun z : X × E => flagVec j z.2 (v z.1)) (by rwa [mass_flag hj]) p q

lemma extendMat_meanState (hj : Function.Injective j) (v : X → α × β → ℂ) (p q : α × β') (e : E) :
    extendMat j (fun b c => meanState v (p.1, b) (q.1, c)) (p.2, e) (q.2, e) =
      ∑' x, flagVec j e (v x) p * star (flagVec j e (v x) q) := by
  have h1 := extendMat_tsum hj (fun x b c => v x (p.1, b) * star (v x (q.1, c))) (p.2, e) (q.2, e)
  refine h1.trans (tsum_congr fun x => ?_)
  exact extendMat_mul hj (fun b => v x (p.1, b)) (fun c => v x (q.1, c)) _ _

/-- **The channel on a mean state.** -/
lemma bobFlag_meanState (hj : Function.Injective j) {v : X → α × β → ℂ} (hv : mass v ≠ ⊤) :
    bobFlag j (meanState v) = meanState fun z : X × E => flagVec j z.2 (v z.1) := by
  ext p q
  have hs := summable_flag hj hv p q
  simp only [bobFlag, extendMat_meanState hj]
  exact (hs.prod_symm.tsum_prod.symm.trans ((Equiv.prodComm E X).tsum_eq fun z : X × E =>
    flagVec j z.2 (v z.1) p * star (flagVec j z.2 (v z.1) q)))

lemma summable_bobFlag (hj : Function.Injective j) {v : X → α × β → ℂ} (hv : mass v ≠ ⊤)
    (p q : α × β') : Summable fun e =>
      extendMat j (fun b c => meanState v (p.1, b) (q.1, c)) (p.2, e) (q.2, e) := by
  simp only [extendMat_meanState hj]
  exact (summable_flag hj hv p q).prod_symm.prod

/-- **Closure of the three classes under a channel of Bob at the end.** -/
theorem Prepares.bobFlag {k : ℕ} {ω : Matrix (α × β) (α × β) ℂ} {c : Communication}
    (h : Prepares k ω c) (hj : Function.Injective j) [Countable β'] [Countable E] :
    Prepares k (bobFlag j ω) c := by
  classical
  cases c with
  | aliceToBob =>
    obtain ⟨Y, Z, hY, hZ, K, L, hK, hL, rfl⟩ := h
    refine ⟨Y, Z × E, hY, inferInstance, K, fun y => flagKraus j (L y), hK,
      fun y => (hL y).flag hj, ?_⟩
    rw [bobFlag_meanState hj (mass_ne_top (mass_aliceToBob_le hK hL)),
      ← meanState_rename _ (Equiv.prodAssoc Y Z E).symm]
    simp only [actSecond_flag hj]
    rfl
  | bobToAlice =>
    obtain ⟨Y, Z, hY, hZ, L, K, hL, hK, rfl⟩ := h
    refine ⟨Y × E, Z, inferInstance, hZ, flagKraus j L, fun y => K y.1, hL.flag hj,
      fun y => hK y.1, ?_⟩
    rw [bobFlag_meanState hj (mass_ne_top (mass_bobToAlice_le hL hK)),
      ← meanState_rename _ (((Equiv.prodAssoc Y E Z).trans
        ((Equiv.refl Y).prodCongr (Equiv.prodComm E Z))).trans (Equiv.prodAssoc Y Z E).symm)]
    simp only [actSecond_flag hj, actFirst_flag hj]
    rfl
  | twoWay =>
    obtain ⟨X, v, hv, rfl⟩ := h
    refine ⟨X × E, _, ?_, bobFlag_meanState hj
      (mass_ne_top (hv.mass_le.trans (sum_maxEntangled_le k)))⟩
    have h1 := (hv.bob (fun _ => flagKraus j fun _ : Unit => (1 : Matrix β β ℂ)) fun _ =>
      isInstrument_one.flag hj).rename ((Equiv.refl X).prodCongr (Equiv.punitProd E).symm)
    simp only [actSecond_flag hj, actSecond_one] at h1
    exact h1

end Channel

end QubitAdditivity
