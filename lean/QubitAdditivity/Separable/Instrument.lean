/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import QubitAdditivity.Separable.TraceNorm

/-!
# Local measurements on separable spaces

A local measurement does not increase the total mass of a family of vectors, so the mean state of
the outcomes of a protocol is a positive matrix with trace at most one.
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder ENNReal Topology
open Filter

/-! ### Instruments -/

section Instruments

variable {Y Y' α α' γ γ' : Type}

lemma IsInstrument.hasSum_mul [DecidableEq α] {K : Y → Matrix α' α ℂ} (hK : IsInstrument K)
    (i j : α) : HasSum (fun p : Y × α' => K p.1 p.2 i * star (K p.1 p.2 j))
      (if i = j then 1 else 0) := by
  by_cases h : i = j
  · subst h
    rw [if_pos rfl]
    have h1 := Complex.hasSum_ofReal.mpr (hK.1 i)
    rw [Complex.ofReal_one] at h1
    exact h1.congr_fun fun p => mul_star_re _
  · rw [if_neg h]
    exact hK.2 i j h

lemma isInstrument_of_hasSum [DecidableEq α] {K : Y → Matrix α' α ℂ}
    (h : ∀ i j, HasSum (fun p : Y × α' => K p.1 p.2 i * star (K p.1 p.2 j))
      (if i = j then 1 else 0)) : IsInstrument K := by
  refine ⟨fun i => ?_, fun i j hij => by simpa [hij] using h i j⟩
  have h1 := h i i
  rw [if_pos rfl] at h1
  have h2 := Complex.hasSum_re h1
  rw [Complex.one_re] at h2
  exact h2.congr_fun fun p => by rw [mul_star_re, Complex.ofReal_re]

/-- The measurement of two instruments side by side. -/
def prodKraus (K : Y → Matrix α' α ℂ) (K' : Y' → Matrix γ' γ ℂ) :
    Y × Y' → Matrix (α' × γ') (α × γ) ℂ := fun y p q => K y.1 p.1 q.1 * K' y.2 p.2 q.2

lemma IsInstrument.prod {K : Y → Matrix α' α ℂ} {K' : Y' → Matrix γ' γ ℂ} (hK : IsInstrument K)
    (hK' : IsInstrument K') : IsInstrument (prodKraus K K') := by
  classical
  refine isInstrument_of_hasSum fun i j => ?_
  have h1 := hK.hasSum_mul i.1 j.1
  have h2 := hK'.hasSum_mul i.2 j.2
  have h3 := h1.mul h2 (summable_mul_of_summable_norm h1.summable.norm h2.summable.norm)
  rw [← (Equiv.prodProdProdComm Y Y' α' γ').symm.hasSum_iff] 
  have h4 : (if i = j then (1 : ℂ) else 0) =
      (if i.1 = j.1 then 1 else 0) * (if i.2 = j.2 then 1 else 0) := by
    by_cases a : i.1 = j.1 <;> by_cases b : i.2 = j.2 <;> simp [Prod.ext_iff, a, b]
  rw [h4]
  refine h3.congr_fun fun p => ?_
  simp only [Function.comp_apply, Equiv.prodProdProdComm_symm, Equiv.prodProdProdComm_apply,
    prodKraus, star_mul']
  ring

lemma IsInstrument.submatrix {K : Y → Matrix α' α ℂ} (hK : IsInstrument K) (e : γ' ≃ α')
    {f : γ → α} (hf : Function.Injective f) : IsInstrument fun y => (K y).submatrix e f := by
  have h := (Equiv.refl Y).prodCongr e
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · exact ((Equiv.refl Y).prodCongr e).hasSum_iff.mpr (hK.1 (f i))
  · exact ((Equiv.refl Y).prodCongr e).hasSum_iff.mpr (hK.2 (f i) (f j) fun h => hij (hf h))

open scoped Classical in
/-- The renaming of a local basis as a measurement with one outcome. -/
noncomputable def renameKraus (e : α' ≃ α) : Unit → Matrix α' α ℂ :=
  fun _ a b => if b = e a then 1 else 0

lemma isInstrument_rename (e : α' ≃ α) : IsInstrument (renameKraus e) := by
  classical
  refine isInstrument_of_hasSum fun i j => ?_
  have h1 : (fun p : Unit × α' => renameKraus e p.1 p.2 i * star (renameKraus e p.1 p.2 j)) =
      fun p => if p = ((), e.symm i) then (if i = j then 1 else 0) else 0 := by
    funext p
    simp only [renameKraus, Prod.ext_iff, true_and]
    by_cases h : p.2 = e.symm i
    · have h2 : e p.2 = i := by rw [h, e.apply_symm_apply]
      by_cases hij : i = j
      · simp [h, hij]
      · simp [h, hij, Ne.symm hij]
    · have h2 : ¬ i = e p.2 := fun h3 => h (by rw [h3, e.symm_apply_apply])
      simp [h, h2]
  rw [h1]
  exact hasSum_ite_eq _ _

/-! ### Mass -/

lemma sum_apply_sq {K : Y → Matrix α' α ℂ} (hK : IsInstrument K) (S : Finset α) (w : α → ℂ) :
    HasSum (fun p : Y × α' => ‖∑ a ∈ S, K p.1 p.2 a * w a‖ ^ 2) (∑ a ∈ S, ‖w a‖ ^ 2) := by
  classical
  have h1 : HasSum (fun p : Y × α' => ∑ a ∈ S, ∑ c ∈ S,
      (w a * star (w c)) * (K p.1 p.2 a * star (K p.1 p.2 c)))
      (∑ a ∈ S, ∑ c ∈ S, (w a * star (w c)) * (if a = c then 1 else 0)) :=
    hasSum_sum fun a _ => hasSum_sum fun c _ => (hK.hasSum_mul a c).mul_left _
  have h2 : (∑ a ∈ S, ∑ c ∈ S, (w a * star (w c)) * (if a = c then (1 : ℂ) else 0)) =
      ((∑ a ∈ S, ‖w a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_eq_single a]
    · rw [if_pos rfl, mul_one, mul_star_re]
    · intro c _ hc; rw [if_neg (Ne.symm hc), mul_zero]
    · intro h; exact absurd ha h
  rw [h2] at h1
  have h3 := Complex.hasSum_re h1
  rw [Complex.ofReal_re] at h3
  refine h3.congr_fun fun p => ?_
  have h4 : ∑ a ∈ S, ∑ c ∈ S, (w a * star (w c)) * (K p.1 p.2 a * star (K p.1 p.2 c)) =
      (∑ a ∈ S, K p.1 p.2 a * w a) * star (∑ a ∈ S, K p.1 p.2 a * w a) := by
    rw [star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    rw [star_mul']; ring
  rw [h4, mul_star_re, Complex.ofReal_re]

lemma row_sum_le {K : Y → Matrix α' α ℂ} (hK : IsInstrument K) (p : Y × α') (S : Finset α) :
    ∑ a ∈ S, ‖K p.1 p.2 a‖ ^ 2 ≤ 1 := by
  set t := ∑ a ∈ S, ‖K p.1 p.2 a‖ ^ 2
  have ht : 0 ≤ t := Finset.sum_nonneg fun a _ => by positivity
  have h1 := sum_apply_sq hK S fun a => star (K p.1 p.2 a)
  have h2 := le_hasSum h1 p fun q _ => by positivity
  have h3 : ∑ a ∈ S, K p.1 p.2 a * star (K p.1 p.2 a) = ((t : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun a _ => mul_star_re _
  rw [h3, Complex.norm_real, Real.norm_of_nonneg ht] at h2
  simp only [norm_star] at h2
  change t ^ 2 ≤ t at h2
  nlinarith

lemma summable_apply {K : Y → Matrix α' α ℂ} (hK : IsInstrument K) (p : Y × α') {w : α → ℂ}
    (hw : Summable fun a => ‖w a‖ ^ 2) : Summable fun a => K p.1 p.2 a * w a := by
  have h1 : Summable fun a => ‖K p.1 p.2 a‖ ^ 2 :=
    summable_of_sum_le (fun a => by positivity) (row_sum_le hK p)
  refine Summable.of_norm_bounded (h1.add hw) fun a => ?_
  rw [norm_mul]
  nlinarith [sq_nonneg (‖K p.1 p.2 a‖ - ‖w a‖), sq_nonneg ‖K p.1 p.2 a‖, sq_nonneg ‖w a‖]

/-- **A measurement does not increase the mass.** -/
lemma tsum_apply_le {K : Y → Matrix α' α ℂ} (hK : IsInstrument K) (w : α → ℂ) :
    ∑' p : Y × α', ENNReal.ofReal (‖∑' a, K p.1 p.2 a * w a‖ ^ 2) ≤
      ∑' a, ENNReal.ofReal (‖w a‖ ^ 2) := by
  by_cases htop : ∑' a, ENNReal.ofReal (‖w a‖ ^ 2) = ⊤
  · rw [htop]; exact le_top
  have hw : Summable fun a => ‖w a‖ ^ 2 := by
    have h1 := ENNReal.summable_toReal htop
    simpa [ENNReal.toReal_ofReal (sq_nonneg _)] using h1
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun a => by positivity) hw, ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => by positivity]
  refine ENNReal.ofReal_le_ofReal ?_
  have ht : Tendsto (fun S : Finset α => ∑ p ∈ F, ‖∑ a ∈ S, K p.1 p.2 a * w a‖ ^ 2) atTop
      (𝓝 (∑ p ∈ F, ‖∑' a, K p.1 p.2 a * w a‖ ^ 2)) :=
    tendsto_finset_sum _ fun p _ => ((summable_apply hK p hw).hasSum.norm).pow 2
  refine le_of_tendsto ht (Eventually.of_forall fun S => ?_)
  exact (sum_le_hasSum F (fun p _ => by positivity) (sum_apply_sq hK S w)).trans
    (hw.sum_le_tsum S fun a _ => by positivity)

end Instruments

section Mass

variable {X X' Y α β α' β' : Type}

/-- The total mass of a family of vectors. -/
noncomputable def mass {ι : Type} (v : X → ι → ℂ) : ℝ≥0∞ :=
  ∑' x, ∑' p, ENNReal.ofReal (‖v x p‖ ^ 2)

lemma mass_rename {ι : Type} (v : X → ι → ℂ) (e : X' ≃ X) : mass (fun x => v (e x)) = mass v :=
  e.tsum_eq fun x => ∑' p, ENNReal.ofReal (‖v x p‖ ^ 2)

lemma mass_actFirst_le {v : X → α × β → ℂ} {K : X → Y → Matrix α' α ℂ}
    (hK : ∀ x, IsInstrument (K x)) :
    mass (fun z : X × Y => actFirst (K z.1 z.2) (v z.1)) ≤ mass v := by
  unfold mass
  rw [ENNReal.tsum_prod']
  refine ENNReal.tsum_le_tsum fun x => ?_
  have h1 : ∑' y, ∑' p : α' × β, ENNReal.ofReal (‖actFirst (K x y) (v x) p‖ ^ 2) =
      ∑' b, ∑' q : Y × α', ENNReal.ofReal (‖∑' a, K x q.1 q.2 a * v x (a, b)‖ ^ 2) := by
    simp only [ENNReal.tsum_prod', actFirst]
    calc ∑' y, ∑' a', ∑' b, ENNReal.ofReal (‖∑' a, K x y a' a * v x (a, b)‖ ^ 2)
        = ∑' y, ∑' b, ∑' a', ENNReal.ofReal (‖∑' a, K x y a' a * v x (a, b)‖ ^ 2) :=
          tsum_congr fun y => ENNReal.tsum_comm
      _ = _ := ENNReal.tsum_comm
  have h2 : ∑' p : α × β, ENNReal.ofReal (‖v x p‖ ^ 2) =
      ∑' b, ∑' a, ENNReal.ofReal (‖v x (a, b)‖ ^ 2) := by
    rw [ENNReal.tsum_prod']
    exact ENNReal.tsum_comm
  change ∑' y, ∑' p : α' × β, ENNReal.ofReal (‖actFirst (K x y) (v x) p‖ ^ 2) ≤ _
  rw [h1, h2]
  exact ENNReal.tsum_le_tsum fun b => tsum_apply_le (hK x) fun a => v x (a, b)

lemma mass_actSecond_le {v : X → α × β → ℂ} {L : X → Y → Matrix β' β ℂ}
    (hL : ∀ x, IsInstrument (L x)) :
    mass (fun z : X × Y => actSecond (L z.1 z.2) (v z.1)) ≤ mass v := by
  unfold mass
  rw [ENNReal.tsum_prod']
  refine ENNReal.tsum_le_tsum fun x => ?_
  have h1 : ∑' y, ∑' p : α × β', ENNReal.ofReal (‖actSecond (L x y) (v x) p‖ ^ 2) =
      ∑' a, ∑' q : Y × β', ENNReal.ofReal (‖∑' b, L x q.1 q.2 b * v x (a, b)‖ ^ 2) := by
    simp only [ENNReal.tsum_prod', actSecond]
    exact ENNReal.tsum_comm
  change ∑' y, ∑' p : α × β', ENNReal.ofReal (‖actSecond (L x y) (v x) p‖ ^ 2) ≤ _
  rw [h1, ENNReal.tsum_prod']
  exact ENNReal.tsum_le_tsum fun a => tsum_apply_le (hL x) fun b => v x (a, b)

lemma Reachable.mass_le {α₀ β₀ : Type} {ψ : α₀ × β₀ → ℂ} {v : X → α × β → ℂ}
    (h : Reachable ψ v) : mass v ≤ ∑' p, ENNReal.ofReal (‖ψ p‖ ^ 2) := by
  induction h with
  | start => rw [mass, tsum_fintype]; simp
  | rename h e ih => exact (mass_rename _ e).le.trans ih
  | alice h K hK ih => exact (mass_actFirst_le hK).trans ih
  | bob h L hL ih => exact (mass_actSecond_le hL).trans ih

/-! ### The mean state -/

variable {ι : Type}

lemma mass_column_le (v : X → ι → ℂ) (p : ι) :
    ∑' x, ENNReal.ofReal (‖v x p‖ ^ 2) ≤ mass v :=
  ENNReal.tsum_le_tsum fun x => ENNReal.le_tsum (f := fun p => ENNReal.ofReal (‖v x p‖ ^ 2)) p

lemma summable_outcomes {v : X → ι → ℂ} (hv : mass v ≠ ⊤) (p : ι) :
    Summable fun x => ‖v x p‖ ^ 2 := by
  have h1 := ENNReal.summable_toReal (ne_top_of_le_ne_top hv (mass_column_le v p))
  simpa [ENNReal.toReal_ofReal (sq_nonneg _)] using h1

lemma summable_entry {v : X → ι → ℂ} (hv : mass v ≠ ⊤) (p q : ι) :
    Summable fun x => v x p * star (v x q) := by
  refine Summable.of_norm_bounded ((summable_outcomes hv p).add (summable_outcomes hv q)) fun x => ?_
  rw [norm_mul, norm_star]
  nlinarith [sq_nonneg (‖v x p‖ - ‖v x q‖), sq_nonneg ‖v x p‖, sq_nonneg ‖v x q‖]

lemma pureProj_posSemidef_infinite (w : ι → ℂ) : (pureProj w).PosSemidef :=
  posSemidef_of_finite fun S => pureProj_posSemidef fun i : S => w i

variable {v : X → α × β → ℂ}

lemma meanState_posSemidef (hv : mass v ≠ ⊤) : (meanState v).PosSemidef := by
  refine posSemidef_of_tendsto (l := (atTop : Filter (Finset X)))
    (A := fun F => ∑ x ∈ F, pureProj (v x)) (fun p q => ?_) fun S => Eventually.of_forall fun F => ?_
  · simp only [Matrix.sum_apply]
    exact (summable_entry hv p q).hasSum
  · exact (Matrix.posSemidef_sum F fun x _ => pureProj_posSemidef_infinite (v x)).submatrix _

lemma ofReal_trace_meanState (hv : mass v ≠ ⊤) :
    ∑' p, ENNReal.ofReal (meanState v p p).re = mass v := by
  rw [mass, ENNReal.tsum_comm]
  refine tsum_congr fun p => ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun x => by positivity) (summable_outcomes hv p)]
  congr 1
  have h1 := Complex.hasSum_re (summable_entry hv p p).hasSum
  refine (h1.congr_fun fun x => ?_).tsum_eq.symm
  rw [mul_star_re, Complex.ofReal_re]

lemma sum_meanState_le (hv : mass v ≠ ⊤) (s : Finset (α × β)) :
    ∑ p ∈ s, (meanState v p p).re ≤ (mass v).toReal := by
  have hnn : ∀ p, 0 ≤ (meanState v p p).re := fun p =>
    (Complex.le_def.mp ((meanState_posSemidef hv).diag_nonneg (i := p))).1
  rw [← ENNReal.ofReal_le_iff_le_toReal hv, ← ofReal_trace_meanState hv,
    ENNReal.ofReal_sum_of_nonneg fun p _ => hnn p]
  exact ENNReal.sum_le_tsum s

lemma meanState_rename (v : X → α × β → ℂ) (e : X' ≃ X) :
    meanState (fun x => v (e x)) = meanState v := by
  ext p q
  exact e.tsum_eq fun x => v x p * star (v x q)

lemma meanState_tensor {w : X' → α' × β' → ℂ} (hv : mass v ≠ ⊤) (hw : mass w ≠ ⊤) :
    meanState (fun z : X × X' => tensorVec (v z.1) (w z.2)) =
      bipartiteTensor (meanState v) (meanState w) := by
  ext p q
  have h1 := summable_entry hv (p.1.1, p.2.1) (q.1.1, q.2.1)
  have h2 := summable_entry hw (p.1.2, p.2.2) (q.1.2, q.2.2)
  have h3 := h1.hasSum.mul h2.hasSum (summable_mul_of_summable_norm h1.norm h2.norm)
  refine (h3.congr_fun fun z => ?_).tsum_eq
  simp only [tensorVec, star_mul']
  ring

end Mass

end QubitAdditivity
