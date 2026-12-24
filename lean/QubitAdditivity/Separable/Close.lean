/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import QubitAdditivity.Separable.Flag

/-!
# Errors in trace norm

`IsClose M ε` says that `M` is a difference of two mean states with total mass at most `ε`. For a
Hermitian matrix this is `‖M‖₁ ≤ ε`. Such errors behave well under products, renaming and a channel
of Bob.
-/

@[expose] public section

namespace QubitAdditivity

open scoped BigOperators Matrix ComplexOrder ENNReal Topology
open Filter

section Mean

variable {α α' β β' E : Type}

/-- `P` is the mean state of a family of vectors with mass at most `d`. -/
def IsMean (P : Matrix (α × β) (α × β) ℂ) (d : ℝ≥0∞) : Prop :=
  ∃ (X : Type) (v : X → α × β → ℂ), P = meanState v ∧ mass v ≤ d

lemma IsMean.mono {P : Matrix (α × β) (α × β) ℂ} {d d' : ℝ≥0∞} (h : IsMean P d) (hd : d ≤ d') :
    IsMean P d' := by
  obtain ⟨X, v, h1, h2⟩ := h
  exact ⟨X, v, h1, h2.trans hd⟩

lemma IsMean.add {P Q : Matrix (α × β) (α × β) ℂ} {d d' : ℝ≥0∞} (hP : IsMean P d)
    (hQ : IsMean Q d') (hd : d ≠ ⊤) (hd' : d' ≠ ⊤) : IsMean (P + Q) (d + d') := by
  obtain ⟨X, v, rfl, hv⟩ := hP
  obtain ⟨X', w, rfl, hw⟩ := hQ
  refine ⟨X ⊕ X', Sum.elim v w, ?_, ?_⟩
  · ext p q
    exact (Summable.tsum_sum (f := fun x : X ⊕ X' => Sum.elim v w x p * star (Sum.elim v w x q))
      (summable_entry (ne_top_of_le_ne_top hd hv) p q)
      (summable_entry (ne_top_of_le_ne_top hd' hw) p q)).symm
  · refine le_trans (le_of_eq ?_) (add_le_add hv hw)
    exact Summable.tsum_sum (f := fun x : X ⊕ X' => ∑' p, ENNReal.ofReal (‖Sum.elim v w x p‖ ^ 2))
      ENNReal.summable ENNReal.summable

lemma mass_tensor {X X' : Type} (v : X → α × β → ℂ) (w : X' → α' × β' → ℂ) :
    mass (fun z : X × X' => tensorVec (v z.1) (w z.2)) = mass v * mass w := by
  unfold mass
  rw [ENNReal.tsum_prod', ← ENNReal.tsum_mul_right]
  refine tsum_congr fun x => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun x' => ?_
  rw [← ENNReal.tsum_mul_right]
  have h1 : ∀ p : (α × β) × (α' × β'),
      ENNReal.ofReal (‖tensorVec (v x) (w x') (Equiv.prodProdProdComm α β α' β' p)‖ ^ 2) =
        ENNReal.ofReal (‖v x p.1‖ ^ 2) * ENNReal.ofReal (‖w x' p.2‖ ^ 2) := by
    intro p
    rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow, ← norm_mul]
    rfl
  rw [← (Equiv.prodProdProdComm α β α' β').tsum_eq fun p =>
    ENNReal.ofReal (‖tensorVec (v x) (w x') p‖ ^ 2)]
  simp only [h1]
  rw [ENNReal.tsum_prod']
  refine tsum_congr fun p => ?_
  dsimp only
  exact ENNReal.tsum_mul_left

lemma IsMean.tensor {P : Matrix (α × β) (α × β) ℂ} {Q : Matrix (α' × β') (α' × β') ℂ}
    {d d' : ℝ≥0∞} (hP : IsMean P d) (hQ : IsMean Q d') (hd : d ≠ ⊤) (hd' : d' ≠ ⊤) :
    IsMean (bipartiteTensor P Q) (d * d') := by
  obtain ⟨X, v, rfl, hv⟩ := hP
  obtain ⟨X', w, rfl, hw⟩ := hQ
  exact ⟨X × X', _, (meanState_tensor (ne_top_of_le_ne_top hd hv) (ne_top_of_le_ne_top hd' hw)).symm,
    (mass_tensor v w).le.trans (mul_le_mul' hv hw)⟩

lemma IsMean.relabel {P : Matrix (α × β) (α × β) ℂ} {d : ℝ≥0∞} (hP : IsMean P d) (eA : α' ≃ α)
    (eB : β' ≃ β) : IsMean (relabel eA eB P) d := by
  obtain ⟨X, v, rfl, hv⟩ := hP
  refine ⟨X, _, meanState_relabel eA eB v, le_trans (le_of_eq ?_) hv⟩
  exact tsum_congr fun x => (eA.prodCongr eB).tsum_eq fun p => ENNReal.ofReal (‖v x p‖ ^ 2)

lemma IsMean.bobFlag {P : Matrix (α × β) (α × β) ℂ} {d : ℝ≥0∞} (hP : IsMean P d) (hd : d ≠ ⊤)
    {j : β → β' × E} (hj : Function.Injective j) : IsMean (bobFlag j P) d := by
  obtain ⟨X, v, rfl, hv⟩ := hP
  exact ⟨X × E, _, bobFlag_meanState hj (ne_top_of_le_ne_top hd hv), (mass_flag hj v).le.trans hv⟩

lemma bobFlag_sub {P Q : Matrix (α × β) (α × β) ℂ} {d d' : ℝ≥0∞} (hP : IsMean P d)
    (hQ : IsMean Q d') (hd : d ≠ ⊤) (hd' : d' ≠ ⊤) {j : β → β' × E} (hj : Function.Injective j) :
    QubitAdditivity.bobFlag j (P - Q) =
      QubitAdditivity.bobFlag j P - QubitAdditivity.bobFlag j Q := by
  obtain ⟨X, v, rfl, hv⟩ := hP
  obtain ⟨X', w, rfl, hw⟩ := hQ
  ext p q
  refine Eq.trans (tsum_congr fun e => ?_)
    ((summable_bobFlag hj (ne_top_of_le_ne_top hd hv) p q).tsum_sub
      (summable_bobFlag hj (ne_top_of_le_ne_top hd' hw) p q))
  exact extendMat_sub hj _ _ _ _

variable [Countable α] [Countable β]

/-- A state is a mean state with mass one. -/
lemma IsState.exists_mean {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsState ρ) :
    ∃ v : ℕ → α × β → ℂ, ρ = meanState v ∧ mass v = 1 := by
  obtain ⟨ψ, hψ, hψρ⟩ := exists_purification hρ
  have h0 : ∑' p : (α × β) × ℕ, ENNReal.ofReal (‖ψ p‖ ^ 2) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun p => by positivity) hψ.summable, hψ.tsum_eq,
      ENNReal.ofReal_one]
  have h1 : mass (fun (n : ℕ) p => ψ (p, n)) = 1 := by
    rw [mass, ENNReal.tsum_comm]
    rwa [ENNReal.tsum_prod'] at h0
  exact ⟨fun n p => ψ (p, n), by ext p q; exact (hψρ p q).tsum_eq.symm, h1⟩

lemma IsState.isMean {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsState ρ) : IsMean ρ 1 := by
  obtain ⟨v, h1, h2⟩ := hρ.exists_mean
  exact ⟨ℕ, v, h1, h2.le⟩

/-- A mean state with mass exactly one is a state. -/
lemma isState_meanState {X : Type} {v : X → α × β → ℂ} (hv : mass v = 1) :
    IsState (meanState v) := by
  have hne : mass v ≠ ⊤ := by rw [hv]; exact ENNReal.one_ne_top
  have hpos := meanState_posSemidef hne
  have hnn : ∀ p, 0 ≤ (meanState v p p).re := fun p =>
    (Complex.le_def.mp (hpos.diag_nonneg (i := p))).1
  have h1 := ofReal_trace_meanState hne
  have hs : Summable fun p => (meanState v p p).re := by
    have h2 := ENNReal.summable_toReal (h1.trans_ne hne)
    simpa [ENNReal.toReal_ofReal (hnn _)] using h2
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hs, hv, ENNReal.ofReal_eq_one] at h1
  refine ⟨hpos, ?_⟩
  have h3 := Complex.hasSum_ofReal.mpr (h1 ▸ hs.hasSum)
  rw [Complex.ofReal_one] at h3
  exact h3.congr_fun fun p => Complex.ext (by simp)
    (by simpa using (Complex.le_def.mp (hpos.diag_nonneg (i := p))).2.symm)

lemma IsState.bobFlag [Countable β'] {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsState ρ)
    {j : β → β' × E} (hj : Function.Injective j) : IsState (bobFlag j ρ) := by
  obtain ⟨v, rfl, h2⟩ := hρ.exists_mean
  rw [bobFlag_meanState hj (by rw [h2]; exact ENNReal.one_ne_top)]
  exact isState_meanState ((mass_flag hj v).trans h2)

/-- A positive matrix with trace `d` is a mean state with mass `d`. -/
lemma isMean_of_posSemidef {ρ P : Matrix (α × β) (α × β) ℂ} (hρ : IsState ρ) (hP : P.PosSemidef)
    {d : ℝ} (hd : HasSum (fun p => (P p p).re) d) : IsMean P (ENNReal.ofReal d) := by
  obtain ⟨hd0, σ, hσ, hPσ⟩ := exists_state_smul hρ hP hd
  obtain ⟨v, h1, h2⟩ := hσ.exists_mean
  refine ⟨ℕ, fun n => ((Real.sqrt d : ℝ) : ℂ) • v n, ?_, le_of_eq ?_⟩
  · ext p q
    rw [hPσ, h1, meanState, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    have h3 : ((Real.sqrt d : ℝ) : ℂ) * ((Real.sqrt d : ℝ) : ℂ) = (d : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hd0]
    simp only [Pi.smul_apply, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal]
    rw [← h3]; ring
  · rw [← mul_one (ENNReal.ofReal d), ← h2, mass, mass, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun p => ?_
    rw [← ENNReal.ofReal_mul hd0, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hd0]

end Mean

section Close

variable {α α' β β' E : Type}

/-- `M` is a difference of two mean states with total mass at most `ε`. -/
def IsClose (M : Matrix (α × β) (α × β) ℂ) (ε : ℝ≥0∞) : Prop :=
  ∃ (P N : Matrix (α × β) (α × β) ℂ) (d d' : ℝ≥0∞), IsMean P d ∧ IsMean N d' ∧ M = P - N ∧
    d + d' ≤ ε

lemma IsClose.relabel {M : Matrix (α × β) (α × β) ℂ} {ε : ℝ≥0∞} (h : IsClose M ε) (eA : α' ≃ α)
    (eB : β' ≃ β) : IsClose (relabel eA eB M) ε := by
  obtain ⟨P, N, d, d', hP, hN, rfl, hd⟩ := h
  exact ⟨_, _, d, d', hP.relabel eA eB, hN.relabel eA eB, rfl, hd⟩

lemma IsClose.bobFlag {ω ρ : Matrix (α × β) (α × β) ℂ} {ε : ℝ≥0∞} (h : IsClose (ω - ρ) ε)
    (hε : ε ≠ ⊤) (hω : IsMean ω 1) (hρ : IsMean ρ 1) {j : β → β' × E}
    (hj : Function.Injective j) : IsClose (bobFlag j ω - bobFlag j ρ) ε := by
  obtain ⟨P, N, d, d', hP, hN, h1, hd⟩ := h
  have hd1 : d ≠ ⊤ := ne_top_of_le_ne_top hε (le_self_add.trans hd)
  have hd2 : d' ≠ ⊤ := ne_top_of_le_ne_top hε (le_add_self.trans hd)
  refine ⟨_, _, d, d', hP.bobFlag hd1 hj, hN.bobFlag hd2 hj, ?_, hd⟩
  rw [← bobFlag_sub hω hρ ENNReal.one_ne_top ENNReal.one_ne_top hj, h1, bobFlag_sub hP hN hd1 hd2 hj]

lemma IsClose.tensor {ω ρ : Matrix (α × β) (α × β) ℂ} {ω' ρ' : Matrix (α' × β') (α' × β') ℂ}
    {ε ε' : ℝ≥0∞} (h : IsClose (ω - ρ) ε) (h' : IsClose (ω' - ρ') ε') (hε : ε ≠ ⊤) (hε' : ε' ≠ ⊤)
    (hω' : IsMean ω' 1) (hρ : IsMean ρ 1) :
    IsClose (bipartiteTensor ω ω' - bipartiteTensor ρ ρ') (ε + ε') := by
  obtain ⟨P, N, d, e, hP, hN, h1, hd⟩ := h
  obtain ⟨P', N', d', e', hP', hN', h1', hd'⟩ := h'
  have f1 : d ≠ ⊤ := ne_top_of_le_ne_top hε (le_self_add.trans hd)
  have f2 : e ≠ ⊤ := ne_top_of_le_ne_top hε (le_add_self.trans hd)
  have f3 : d' ≠ ⊤ := ne_top_of_le_ne_top hε' (le_self_add.trans hd')
  have f4 : e' ≠ ⊤ := ne_top_of_le_ne_top hε' (le_add_self.trans hd')
  have one := ENNReal.one_ne_top
  refine ⟨_, _, _, _, (hP.tensor hω' f1 one).add (hρ.tensor hP' one f3) (by simpa using f1)
    (by simpa using f3), (hN.tensor hω' f2 one).add (hρ.tensor hN' one f4) (by simpa using f2)
    (by simpa using f4), ?_, ?_⟩
  · ext p q
    have e1 := congrFun (congrFun h1 (p.1.1, p.2.1)) (q.1.1, q.2.1)
    have e2 := congrFun (congrFun h1' (p.1.2, p.2.2)) (q.1.2, q.2.2)
    simp only [Matrix.sub_apply] at e1 e2
    simp only [Matrix.sub_apply, Matrix.add_apply, bipartiteTensor]
    linear_combination ω' (p.1.2, p.2.2) (q.1.2, q.2.2) * e1 + ρ (p.1.1, p.2.1) (q.1.1, q.2.1) * e2
  · simp only [one_mul, mul_one]
    calc d + d' + (e + e') = (d + e) + (d' + e') := by ring
      _ ≤ ε + ε' := add_le_add hd hd'

/-- Two mean states at a small distance are close in trace norm. -/
lemma IsClose.traceNorm_le {M : Matrix (α × β) (α × β) ℂ} {ε : ℝ≥0∞} (h : IsClose M ε)
    (hε : ε ≠ ⊤) : traceNorm M ≤ ε := by
  obtain ⟨P, N, d, d', ⟨X, v, rfl, hv⟩, ⟨X', w, rfl, hw⟩, rfl, hd⟩ := h
  have hd1 : d ≠ ⊤ := ne_top_of_le_ne_top hε (le_self_add.trans hd)
  have hd2 : d' ≠ ⊤ := ne_top_of_le_ne_top hε (le_add_self.trans hd)
  have hv1 := ne_top_of_le_ne_top hd1 hv
  have hw1 := ne_top_of_le_ne_top hd2 hw
  rw [← ENNReal.ofReal_toReal hε]
  refine traceNorm_le_of_jordan ⟨_, _, meanState_posSemidef hv1, meanState_posSemidef hw1, rfl,
    fun s => ?_⟩
  rw [Finset.sum_add_distrib]
  refine (add_le_add (sum_meanState_le hv1 s) (sum_meanState_le hw1 s)).trans ?_
  rw [← ENNReal.toReal_add hv1 hw1]
  exact ENNReal.toReal_mono hε ((add_le_add hv hw).trans hd)

/-- A small trace norm gives a small decomposition. -/
lemma isClose_of_traceNorm_le [Countable α] [Countable β] {ω ρ : Matrix (α × β) (α × β) ℂ}
    (hω : IsMean ω 1) (hρ : IsState ρ) {ε : ℝ} (hε : 0 ≤ ε)
    (h : traceNorm (ω - ρ) ≤ ENNReal.ofReal ε) : IsClose (ω - ρ) (ENNReal.ofReal ε) := by
  have hωh : ω.IsHermitian := by
    obtain ⟨X, v, rfl, hv⟩ := hω
    exact (meanState_posSemidef (mass_ne_top hv)).isHermitian
  obtain ⟨P, N, hP, hN, h1, hsum⟩ :=
    jordan_of_traceNorm_le (hωh.sub hρ.1.isHermitian) hε h
  have hnnP : ∀ p, 0 ≤ (P p p).re := fun p => (Complex.le_def.mp (hP.diag_nonneg (i := p))).1
  have hnnN : ∀ p, 0 ≤ (N p p).re := fun p => (Complex.le_def.mp (hN.diag_nonneg (i := p))).1
  have hs : Summable fun p => (P p p).re + (N p p).re :=
    summable_of_sum_le (fun p => add_nonneg (hnnP p) (hnnN p)) hsum
  have hsP : Summable fun p => (P p p).re :=
    Summable.of_nonneg_of_le hnnP (fun p => le_add_of_nonneg_right (hnnN p)) hs
  have hsN : Summable fun p => (N p p).re :=
    Summable.of_nonneg_of_le hnnN (fun p => le_add_of_nonneg_left (hnnP p)) hs
  refine ⟨P, N, _, _, isMean_of_posSemidef hρ hP hsP.hasSum, isMean_of_posSemidef hρ hN hsN.hasSum,
    h1, ?_⟩
  rw [← ENNReal.ofReal_add (tsum_nonneg hnnP) (tsum_nonneg hnnN), ← hsP.tsum_add hsN]
  exact ENNReal.ofReal_le_ofReal (hs.tsum_le_of_sum_le hsum)

end Close

end QubitAdditivity
