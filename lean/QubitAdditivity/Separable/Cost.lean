/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import QubitAdditivity.Separable.Close

/-!
# Theorem 1.7 (2): the entanglement cost

`E_C(ρ) = E_F^c(ρ)` for a state with a local qubit, and `E_C(ρ ⊗ σ) = E_F^c(ρ) + E_C(σ)` if one of
the marginal entropies of `σ` is finite, for each of the three classes of protocols.
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder ENNReal Topology
open Filter

/-! ### Powers and products of a channel of Bob -/

section Powers

variable {α α' β β' γ E : Type} {j : β → γ × E}

lemma hasSum_mul_tsum {A B : Type} {f : A → ℂ} {g : B → ℂ} {b : ℂ} (hf : Summable f)
    (hg : HasSum g b) : HasSum (fun p : A × B => f p.1 * g p.2) ((∑' a, f a) * b) :=
  hf.hasSum.mul hg (summable_mul_of_summable_norm hf.norm hg.summable.norm)

/-- A product of finitely many sums. -/
lemma hasSum_pi_prod {n : ℕ} {f : Fin n → E → ℂ} (h : ∀ i, Summable (f i)) :
    HasSum (fun e : Fin n → E => ∏ i, f i (e i)) (∏ i, ∑' e, f i e) := by
  induction n with
  | zero =>
    have h1 := hasSum_unique fun e : Fin 0 → E => ∏ i, f i (e i)
    simpa using h1
  | succ n ih =>
    have ih' : HasSum (fun e : Fin n → E => ∏ i : Fin n, f i.succ (e i))
        (∏ i : Fin n, ∑' e, f i.succ e) := ih (f := fun i => f i.succ) fun i => h i.succ
    have h1 := hasSum_mul_tsum (f := f 0) (g := fun e : Fin n → E => ∏ i : Fin n, f i.succ (e i))
      (h 0) ih'
    have h2 : (fun e : Fin (n + 1) → E => ∏ i, f i (e i)) ∘
        (Fin.consEquiv fun _ : Fin (n + 1) => E) =
        fun p : E × (Fin n → E) => f 0 p.1 * ∏ i, f i.succ (p.2 i) := by
      funext p
      simp [Fin.prod_univ_succ, Fin.consEquiv]
    rw [Fin.prod_univ_succ]
    refine (Fin.consEquiv fun _ : Fin (n + 1) => E).hasSum_iff.mp ?_
    rw [h2]
    exact h1

/-- `j` on each of `n` systems. -/
def piInj (j : β → γ × E) (n : ℕ) : (Fin n → β) → (Fin n → γ) × (Fin n → E) :=
  fun b => (fun i => (j (b i)).1, fun i => (j (b i)).2)

lemma piInj_injective (hj : Function.Injective j) (n : ℕ) : Function.Injective (piInj j n) := by
  intro b c h
  have h1 := Prod.ext_iff.mp h
  exact funext fun i => hj (Prod.ext (congrFun h1.1 i) (congrFun h1.2 i))

lemma piInj_mem_iff {n : ℕ} {x : (Fin n → γ) × (Fin n → E)} :
    x ∈ Set.range (piInj j n) ↔ ∀ i, (x.1 i, x.2 i) ∈ Set.range j := by
  constructor
  · rintro ⟨b, rfl⟩ i
    exact ⟨b i, rfl⟩
  · intro h
    choose b hb using h
    exact ⟨b, Prod.ext (funext fun i => congrArg Prod.fst (hb i))
      (funext fun i => congrArg Prod.snd (hb i))⟩

lemma extendMat_pi (hj : Function.Injective j) {n : ℕ} (X : Fin n → β → β → ℂ)
    (x y : (Fin n → γ) × (Fin n → E)) :
    extendMat (piInj j n) (fun b c => ∏ i, X i (b i) (c i)) x y =
      ∏ i, extendMat j (X i) (x.1 i, x.2 i) (y.1 i, y.2 i) := by
  by_cases hx : x ∈ Set.range (piInj j n)
  · by_cases hy : y ∈ Set.range (piInj j n)
    · obtain ⟨b, rfl⟩ := hx
      obtain ⟨c, rfl⟩ := hy
      rw [extendMat_apply (piInj_injective hj n)]
      exact Finset.prod_congr rfl fun i _ => (extendMat_apply hj (X i) (b i) (c i)).symm
    · rw [extendMat_right (piInj_injective hj n) _ _ hy]
      rw [piInj_mem_iff, not_forall] at hy
      obtain ⟨i, hi⟩ := hy
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (extendMat_right hj _ _ hi)).symm
  · rw [extendMat_left _ _ hx]
    rw [piInj_mem_iff, not_forall] at hx
    obtain ⟨i, hi⟩ := hx
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (extendMat_left _ _ hi)).symm

/-- The channel on each of `n` copies. -/
lemma bobFlag_tensorPower (hj : Function.Injective j) {τ : Matrix (α × β) (α × β) ℂ}
    (hτ : IsMean τ 1) (n : ℕ) :
    bobFlag (piInj j n) (tensorPower τ n) = tensorPower (bobFlag j τ) n := by
  obtain ⟨X, v, rfl, hv⟩ := hτ
  ext p q
  have h1 := hasSum_pi_prod (f := fun (i : Fin n) (e : E) => extendMat j
    (fun b c => meanState v (p.1 i, b) (q.1 i, c)) (p.2 i, e) (q.2 i, e)) fun i =>
      summable_bobFlag hj (mass_ne_top hv) (p.1 i, p.2 i) (q.1 i, q.2 i)
  refine Eq.trans (tsum_congr fun e => ?_) h1.tsum_eq
  exact extendMat_pi hj (fun i b c => meanState v (p.1 i, b) (q.1 i, c)) (p.2, e) (q.2, e)

/-- `j` on the first of two systems of Bob. -/
def sideInj (j : β → γ × E) : β × β' → (γ × β') × E :=
  fun b => (((j b.1).1, b.2), (j b.1).2)

lemma sideInj_injective (hj : Function.Injective j) :
    Function.Injective (sideInj (β' := β') j) := by
  intro b c h
  simp only [sideInj, Prod.mk.injEq] at h
  exact Prod.ext (hj (Prod.ext h.1.1 h.2)) h.1.2

lemma sideInj_mem_iff {x : (γ × β') × E} :
    x ∈ Set.range (sideInj (β' := β') j) ↔ (x.1.1, x.2) ∈ Set.range j := by
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨b.1, rfl⟩
  · rintro ⟨b, hb⟩
    have h1 := Prod.ext_iff.mp hb
    exact ⟨(b, x.1.2), Prod.ext (Prod.ext h1.1 rfl) h1.2⟩

lemma bobFlag_tensor (hj : Function.Injective j) (ρ : Matrix (α × β) (α × β) ℂ)
    (σ : Matrix (α' × β') (α' × β') ℂ) :
    bobFlag (sideInj j) (bipartiteTensor ρ σ) = bipartiteTensor (bobFlag j ρ) σ := by
  ext p q
  refine Eq.trans (tsum_congr fun e => ?_) tsum_mul_right
  have hs := sideInj_injective (β' := β') hj
  by_cases hx : (p.2.1, e) ∈ Set.range j
  · by_cases hy : (q.2.1, e) ∈ Set.range j
    · obtain ⟨b, hb⟩ := hx
      obtain ⟨c, hc⟩ := hy
      have hb' : (p.2, e) = sideInj j (b, p.2.2) := by simp [sideInj, hb]
      have hc' : (q.2, e) = sideInj j (c, q.2.2) := by simp [sideInj, hc]
      rw [hb', hc', extendMat_apply hs, ← hb, ← hc, extendMat_apply hj]
      rfl
    · rw [extendMat_right hj _ _ hy, extendMat_right hs _ _ (sideInj_mem_iff.not.mpr hy), zero_mul]
  · rw [extendMat_left _ _ hx, extendMat_left _ _ (sideInj_mem_iff.not.mpr hx), zero_mul]

end Powers

/-! ### Protocols with more entanglement than they need -/

section Trivial

variable {α β : Type}

lemma isInstrument_measure (l : ℕ) :
    IsInstrument fun (y : Fin l) => (Matrix.of fun (_ : Unit) (i : Fin l) =>
      if i = y then (1 : ℂ) else 0) := by
  refine isInstrument_of_hasSum fun i j => ?_
  have h1 : (fun p : Fin l × Unit => (Matrix.of fun (_ : Unit) (i : Fin l) =>
      if i = p.1 then (1 : ℂ) else 0) p.2 i * star ((Matrix.of fun (_ : Unit) (i : Fin l) =>
      if i = p.1 then (1 : ℂ) else 0) p.2 j)) =
      fun p => if p = (i, ()) then (if i = j then 1 else 0) else 0 := by
    funext p
    obtain ⟨a, _⟩ := p
    simp only [Matrix.of_apply, Prod.mk.injEq, and_true]
    by_cases h : i = a
    · subst h
      by_cases hij : i = j
      · simp [hij]
      · simp [hij, Ne.symm hij]
    · simp [h, Ne.symm h]
  rw [h1]
  exact hasSum_ite_eq _ _

lemma meanState_measure {l : ℕ} (hl : 0 < l) :
    meanState (fun (z : Fin l × Fin l) (_ : Unit × Unit) => maxEntangled l z) = fun _ _ => 1 := by
  ext p q
  have h1 : ∀ z : Fin l × Fin l, maxEntangled l z * star (maxEntangled l z) =
      ((if z.1 = z.2 then (l : ℝ)⁻¹ else 0 : ℝ) : ℂ) := by
    intro z
    rw [mul_star_re]
    congr 1
    by_cases h : z.1 = z.2
    · simp only [maxEntangled, if_pos h]
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
        Real.sq_sqrt (Nat.cast_nonneg l)]
    · simp [maxEntangled, h]
  simp only [meanState, h1]
  rw [tsum_fintype, ← Complex.ofReal_sum, Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [mul_inv_cancel₀ (by exact_mod_cast hl.ne'), Complex.ofReal_one]

/-- Both parties measure their halves of `Φ_l`. -/
lemma prepares_trivial {l : ℕ} (hl : 0 < l) (c : Communication) :
    Prepares l (fun _ _ : Unit × Unit => 1) c := by
  let M : Fin l → Matrix Unit (Fin l) ℂ := fun y => Matrix.of fun _ i => if i = y then 1 else 0
  have hv : ∀ y z : Fin l, actSecond (M z) (actFirst (M y) (maxEntangled l)) =
      fun _ => maxEntangled l (y, z) := by
    intro y z
    funext p
    rw [oneWay_apply]
    by_cases h : y = z
    · simp [M, maxEntangled, h]
    · simp [M, maxEntangled, h, Ne.symm h]
  have hv' : ∀ y z : Fin l, actFirst (M z) (actSecond (M y) (maxEntangled l)) =
      fun _ => maxEntangled l (z, y) := by
    intro y z
    funext p
    rw [oneWay_apply']
    by_cases h : y = z
    · simp [M, maxEntangled, h]
    · simp [M, maxEntangled, h, Ne.symm h]
  cases c with
  | aliceToBob =>
    refine ⟨Fin l, Fin l, inferInstance, inferInstance, M, fun _ => M, isInstrument_measure l,
      fun _ => isInstrument_measure l, ?_⟩
    simp only [hv]
    exact (meanState_measure hl).symm
  | bobToAlice =>
    refine ⟨Fin l, Fin l, inferInstance, inferInstance, M, fun _ => M, isInstrument_measure l,
      fun _ => isInstrument_measure l, ?_⟩
    simp only [hv']
    rw [← meanState_rename _ (Equiv.prodComm (Fin l) (Fin l))]
    exact (meanState_measure hl).symm
  | twoWay =>
    have h1 := (((Reachable.start (ψ := maxEntangled l)).alice (fun _ => M) fun _ =>
      isInstrument_measure l).bob (fun _ => M) fun _ => isInstrument_measure l).rename
        ((Equiv.punitProd (Fin l)).symm.prodCongr (Equiv.refl (Fin l)))
    simp only [hv] at h1
    exact ⟨_, _, h1, (meanState_measure hl).symm⟩

lemma Prepares.more [Countable α] [Countable β] {k l : ℕ} {ω : Matrix (α × β) (α × β) ℂ}
    {c : Communication} (h : Prepares k ω c) (hl : 0 < l) : Prepares (k * l) ω c := by
  have h1 := (h.tensor (prepares_trivial hl c)).relabel (Equiv.prodPUnit α).symm
    (Equiv.prodPUnit β).symm
  have h2 : QubitAdditivity.relabel (Equiv.prodPUnit α).symm (Equiv.prodPUnit β).symm
      (bipartiteTensor ω fun _ _ : Unit × Unit => 1) = ω := by
    ext p q
    simp [QubitAdditivity.relabel, bipartiteTensor]
  rwa [h2] at h1

end Trivial

/-! ### Achievable rates -/

section Rates

variable {α α' β β' γ E : Type} [Countable α] [Countable α'] [Countable β] [Countable β']
  {c : Communication}

omit [Countable α] [Countable β] in
/-- The rate `r` prepares `ρ` with an error that tends to zero. -/
def Achievable (c : Communication) (ρ : Matrix (α × β) (α × β) ℂ) (r : ℝ) : Prop :=
  Tendsto (fun n : ℕ => ⨅ (ω) (_ : Prepares (2 ^ ⌊r * n⌋₊) ω c),
    traceNorm (ω - tensorPower ρ n)) atTop (𝓝 0)

omit [Countable α] [Countable β] in
lemma Prepares.isMean {k : ℕ} {ω : Matrix (α × β) (α × β) ℂ} (h : Prepares k ω c) :
    IsMean ω 1 := by
  obtain ⟨X, v, hv, rfl⟩ := h.exists_family
  exact ⟨X, v, rfl, hv⟩

lemma achievable_iff {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsState ρ) (r : ℝ) :
    Achievable c ρ r ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∃ ω, Prepares (2 ^ ⌊r * n⌋₊) ω c ∧
      IsClose (ω - tensorPower ρ n) (ENNReal.ofReal ε) := by
  rw [Achievable, ENNReal.tendsto_nhds_zero]
  constructor
  · intro h ε hε
    filter_upwards [h (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.mpr (by positivity))] with n hn
    have h1 := hn.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε))
    simp only [iInf_lt_iff] at h1
    obtain ⟨ω, hω, h2⟩ := h1
    exact ⟨ω, hω, isClose_of_traceNorm_le hω.isMean (hρ.tensorPower n) hε.le h2.le⟩
  · intro h ε hε
    by_cases htop : ε = ⊤
    · exact Eventually.of_forall fun n => htop ▸ le_top
    filter_upwards [h ε.toReal (ENNReal.toReal_pos hε.ne' htop)] with n ⟨ω, hω, h1⟩
    rw [ENNReal.ofReal_toReal htop] at h1
    exact iInf₂_le_of_le ω hω (h1.traceNorm_le htop)

/-- **Dilution of two states in parallel.** -/
lemma Achievable.tensor {ρ : Matrix (α × β) (α × β) ℂ} {σ : Matrix (α' × β') (α' × β') ℂ}
    (hρ : IsState ρ) (hσ : IsState σ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (h : Achievable c ρ r) (h' : Achievable c σ s) :
    Achievable c (bipartiteTensor ρ σ) (r + s) := by
  rw [achievable_iff (hρ.tensor hσ)]
  rw [achievable_iff hρ] at h
  rw [achievable_iff hσ] at h'
  intro ε hε
  filter_upwards [h (ε / 2) (by positivity), h' (ε / 2) (by positivity)] with n ⟨ω, hω, h1⟩
    ⟨ω', hω', h2⟩
  let eA := (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => α) fun _ => α')
  let eB := (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => β) fun _ => β')
  have hle : ⌊r * n⌋₊ + ⌊s * n⌋₊ ≤ ⌊(r + s) * n⌋₊ := by
    refine Nat.le_floor ?_
    push_cast
    rw [add_mul]
    exact add_le_add (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
  have h3 := ((hω.tensor hω').more (l := 2 ^ (⌊(r + s) * n⌋₊ - (⌊r * n⌋₊ + ⌊s * n⌋₊)))
    (by positivity)).relabel eA eB
  rw [← pow_add, ← pow_add, Nat.add_sub_cancel' hle] at h3
  refine ⟨_, h3, ?_⟩
  have h4 : tensorPower (bipartiteTensor ρ σ) n =
      QubitAdditivity.relabel eA eB (bipartiteTensor (tensorPower ρ n) (tensorPower σ n)) := by
    rw [← tensorPower_tensor]
    exact (relabel_symm eA.symm eB.symm _).symm
  have h5 := (h1.tensor h2 ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top hω'.isMean
    (hρ.tensorPower n).isMean).relabel eA eB
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves] at h5
  rw [h4]
  exact h5

theorem dilutionCost_tensor_le {ρ : Matrix (α × β) (α × β) ℂ} {σ : Matrix (α' × β') (α' × β') ℂ}
    (hρ : IsState ρ) (hσ : IsState σ) :
    dilutionCost c (bipartiteTensor ρ σ) ≤ dilutionCost c ρ + dilutionCost c σ := by
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  conv_rhs => rw [dilutionCost, dilutionCost]
  rw [ENNReal.iInf_add]
  refine le_iInf fun r => ?_
  rw [ENNReal.iInf_add]
  refine le_iInf fun hr => ?_
  rw [ENNReal.iInf_add]
  refine le_iInf fun h => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun s => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun hs => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun h' => ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]
  exact iInf_le_of_le (r + s) (iInf_le_of_le (add_pos hr hs)
    (iInf_le _ (Achievable.tensor hρ hσ hr hs h h')))

/-- **A channel of Bob does not increase the cost.** -/
theorem dilutionCost_bobFlag_le [Countable γ] [Countable E] {τ : Matrix (α × β) (α × β) ℂ}
    (hτ : IsState τ) {j : β → γ × E} (hj : Function.Injective j) :
    dilutionCost c (bobFlag j τ) ≤ dilutionCost c τ := by
  refine le_iInf fun r => le_iInf fun hr => le_iInf fun h => ?_
  refine iInf_le_of_le r (iInf_le_of_le hr (iInf_le _ ?_))
  change Achievable c (bobFlag j τ) r
  change Achievable c τ r at h
  rw [achievable_iff (hτ.bobFlag hj)]
  rw [achievable_iff hτ] at h
  intro ε hε
  filter_upwards [h ε hε] with n ⟨ω, hω, h1⟩
  refine ⟨_, hω.bobFlag (piInj_injective hj n), ?_⟩
  rw [← bobFlag_tensorPower hj hτ.isMean]
  exact h1.bobFlag ENNReal.ofReal_ne_top hω.isMean (hτ.tensorPower n).isMean (piInj_injective hj n)

end Rates

end QubitAdditivity
