# Audit Notes & Scope Boundaries

## 1. Statement-Lock Manifest (`lean/FROZEN_STATEMENTS_SHA256SUMS`)

Before proof development, the six files defining all concrete objects, typed interfaces, theorem statements, build pins, and comparator configuration were frozen under a single SHA-256 manifest (`lean/FROZEN_STATEMENTS_SHA256SUMS`, manifest SHA-256 `317f1edcd432e25ba400cc23b3137d00ecc23bdb0bfbfa8b59cd6d590df2ee8e`):

| File | Frozen SHA-256 |
|---|---|
| `lean/QubitAdditivity/Core.lean` | `b7723cfffda2d7048f5bcfe08a227ac5da0752dec8111dcbee3f00f8428b119c` |
| `comparator/Challenge.lean` | `44f05b98baa82c790edbd25ff7c59baa7b62e5d8150cfeafeb84ef0b0b81fd51` |
| `comparator/comparator.json` | `2fb56cdd4e2ceed71e77c4092177ab95213e6de6f4f04dcdff0e80877ae1e098` |
| `lean/CLAIM_MAP.tsv` | `b0d91b2500e52550b97ba524706315a26c23c94f10d57bd9d0c1e8068c6c2766` |
| `lean/lakefile.toml` | `6d88647bc0cfb71b6007a57a2fd8aa9282c339722c36e0ca7b9c9c58703fb818` |
| `comparator/lakefile.toml` | `1b64e6d3195a6188fa947beb82f64dcb503f463366ab6008a6eb6ac51e4b2390` |

Verify integrity from the repository root with:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
```

None of these six files were altered during proof development.

---

## 2. Verification Stack

Every headline declaration is checked through four independent layers:

1. **Full Lean 4.35.0 compilation:** `lake build QubitAdditivity` with `autoImplicit = false`, `relaxedAutoImplicit = false`, zero errors, zero warnings, and zero `sorry`s in `QubitAdditivity`.
2. **Axiom audit (`lean/PrintAxioms.lean`):** `lake env lean PrintAxioms.lean` confirms that all 10 headline declarations depend solely on `[propext, Classical.choice, Quot.sound]` (no `sorryAx`, no `Lean.ofReduceBool`, no custom axioms).
3. **External kernel replay (`leanchecker`):** `lake env leanchecker --verbose QubitAdditivity` independently replays every `.olean` module in `QubitAdditivity` through Lean's standalone kernel verifier (`12/12` modules).
4. **Lake Comparator (`comparator/comparator.json`):** Stages `Challenge.lean` alongside the compiled `QubitAdditivity` library and verifies that all 10 declarations in `QubitAdditivity` have types **definitionally equal** to the frozen statements in `Challenge.lean`, contain zero `sorry`, and use only permitted standard axioms. See `comparator/README.md` for exact commands.

Exact recorded outputs of all four layers are kept in `lean/AUDIT.md`.

---

## 3. Explicit Scope Boundaries (Paper Remark 1.9)

Consistent with Remark 1.9 of *One Qubit Breaks the Infinite-Copy Bottleneck in Quantum Information*, the formalization makes the following scope boundaries explicit:

1. **Attribution to Vuong `[Vuo26]` and two-qubit precedents (`[DSYAW26]`, `[Fan26b]`, `[Wu26]`, `[Fan26a]`):**
   `VuongTwoRowCompression` captures the upper branch (`p = 2r ≥ 2`, `1 ≤ r ≤ ∞`) of Vuong's two-row Schatten norm compression theorem (`[Vuo26, Thm. 1.1, (1.2), §9.8]`). The formalization verifies the full deduction from `VuongTwoRowCompression` via the singular-marginal Fuchs–Caves basis (Lemma 3.2), matched polar-unitary purifier ensemble (Lemma 3.3), weighted branch-entropy derivative at `p = 2` (Section 4), and all-order non-TP CP bounds (Section 5).
2. **No Wootters-type formula, unassisted classical capacity only, and parallel vs. adaptive simulation:**
   - Theorem 1.1 establishes `E_C = E_F` for `dim A ≤ 2` without asserting a closed-form analytic concurrence formula in dimension `2 × d` (`d ≥ 3`).
   - Theorems 1.3–1.4 address **unassisted** classical capacity (no claim for entanglement-assisted, quantum, or feedback-assisted capacities).
   - Theorem 1.6 addresses **parallel** LOCC channel simulation cost (`[BBCW13]`) strictly for channels with qubit input (`dA ≤ 2`) or qubit output (`dB ≤ 2`), not adaptive sequential simulation. As unconditionally witnessed by `remark72QutritV` (Remark 7.2), Kraus rank `≤ 2` alone does not constrain either local dimension in the reference-versus-output cut (`choi.rank = 2` with both marginals `(1/3) I_3` of rank `3`).
3. **No energy-constrained strong converse, conditional Rényi roof `L_r` vs. convex roof of Rényi entropy, and no `r = 1` implication in Theorem 1.8:**
   - Theorem 1.3(3) proves the energy-constrained classical capacity formula `C(N; H, E) = χ(N; H, E)` without claiming an energy-constrained strong converse.
   - Theorem 1.5 proves multiplicativity of the concave-roof Schatten functional `L_r` (`[GA26]`) and additivity of `E_G^{log} = -log L_∞`, not strong superadditivity of the ordinary convex roof of Rényi entropy for `r > 1` or of the convex roof of `-log ‖ψ_A‖_∞`.
   - Theorem 1.8 (`thm8_werner_holevo_sharpness`) proves strict non-multiplicativity in dimension `3` for all `5 ≤ r ≤ ∞` (certifying sharpness of dimension `2` for uniform all-order `1 ≤ r ≤ ∞` multiplicativity); it makes no claim at the von Neumann order `r = 1`.
4. **Operational interfaces and separable Hilbert-space abstraction:**
   - As detailed in `lean/WHAT_TO_READ.md` §4, the five finite-dimensional operational structures (`EntanglementCostRegularization`, `HolevoCodingInterface`, `SandwichedRenyiInterface`, `DilutionExponentInterface`, `ParallelSimCostInterface`) represent cited external coding/regularization theorems (`[HHT01]`, `[Hol98]`, `[Bei13]`, `[MO17]`, `[CT26]`, `[GA26]`, `[BBCW13]`) rather than proofs from scratch.
   - `SeparableHilbertSystem` (Theorem 1.7) is one abstract record packaging the finite-rank truncation inequalities, truncation-sequence convergence/semicontinuity, binary-simplex Jensen/derivative bounds, and `[Shi10]`/`[YKHL25]`/`[GA26]` inputs, paired with an explicit `Nonempty SeparableHilbertSystem` consistency witness; full trace-norm continuity and concrete infinite-dimensional trace-class operator spaces are explicitly outside this result.
