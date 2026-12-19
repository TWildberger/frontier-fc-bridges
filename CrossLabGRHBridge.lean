module

public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Topology.Sequences

/-!
# Cross-Lab GRH & Rational-ERH Specification Equivalence and Non-Vacuity Bridge

Unifies the four non-identical November–December 2026 Lean 4 specifications of the
**Generalized Riemann Hypothesis (GRH)** and **Extended Riemann Hypothesis (ERH)** in stock
`Mathlib` (`v4.36.0`, `< 600 MB` RAM, `0` `sorry`, `0` `native_decide`, standard axioms
`[propext, Classical.choice, Quot.sound]`):

1. **`lsernau/grh-lean` (`src/Main.lean`, Theorems 3–5):**
   - `SernauHalfPlaneGRH` (`LFunction_ne_zero_of_half_lt_re`): open half-plane `1 / 2 < s.re`
     non-vanishing across all moduli `N` and characters `χ` (away from the principal pole `s = 1`).
   - `SernauPaperLibStripAllGRH` (`LFunction_eq_zero_re`, identical to Google DeepMind
     `formal-papers` `PaperLib.DirichletCharacter.re_eq_half_of_LFunction_eq_zero`): critical-strip
     zero localization `0 < s.re < 1` across all moduli `N` and all characters `χ` (primitive or
     imprimitive).
   - `SernauStripPrimitiveGRH` (`LFunction_eq_zero_re_of_isPrimitive`): critical-strip zero
     localization `0 < s.re < 1` restricted to primitive Dirichlet characters `χ.IsPrimitive`.
2. **`google-deepmind/formal-conjectures` & `openai/math` (`Family 384`,
   `ComparatorChallenges/ExtendedRiemannHypothesis.lean`):**
   - `FormalConjecturesFullPlaneGRH` (`GRH.generalized_riemann_hypothesis`): full-plane zero
     localization across all `s : ℂ` for primitive characters `χ.IsPrimitive` excluding
     `Int.cast '' FCTrivialZeros χ` (without an explicit `s ≠ 1` hypothesis).
   - `CompletedLFunctionGRH`: archimedean-completed functional-equation formulation
     `χ.completedLFunction s = 0 → s.re = 1 / 2` across all `s : ℂ` (guarding only the two poles
     `s ∈ {0, 1}` of `completedRiemannZeta` at `q = 1`).
   - `FCExtendedRiemannHypothesis K` (`ERH.ExtendedRiemannHypothesis`): universal quantification
     over punctured analytic continuations `FCIsDedekindZeta K Z` on `{1}ᶜ`.
3. **`AndrewVSutherland/alpoge-anon-claude` (Project 14, `statements/ExtendedRiemannHypothesis.lean`)
   & `openai/math` (`OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean`):**
   - `AlpogeNumberFieldERH F` and `OpenAINumberFieldERH K`: existential entire pole-removed
     witnesses `Z(s) = (s - 1) ζ_K(s)` on `1 < s.re`.

## Main verified results

* **Five-way Dirichlet GRH equivalence cycle:**
  `SernauHalfPlaneGRH ↔ SernauPaperLibStripAllGRH ↔ SernauStripPrimitiveGRH ↔
   FormalConjecturesFullPlaneGRH ↔ CompletedLFunctionGRH`, including exact non-vanishing of
  imprimitive Euler factors `(1 - χ_prim(p) p^{-s})` on `0 < s.re` and exact parity-split
  characterization of `FCTrivialZeros χ` on `s.re ≤ 0`.
* **Pole-totalization specification audit witness
  (`fc_grh_omitted_pole_guard_refuted_under_zero_pole_update`):**
  Demonstrates why `FormalConjecturesFullPlaneGRH` (which omits `s ≠ 1`, unlike
  `_root_.RiemannHypothesis`) depends specifically on Mathlib's nonzero pole totalization
  `riemannZeta 1 ≠ 0`: modifying `(1 : DirichletCharacter ℂ 1).LFunction` only at the pole `s = 1`
  to `0` preserves `FCIsDedekindZeta ℚ` on `{1}ᶜ` and `_root_.RiemannHypothesis`, yet refutes the
  unguarded `GRH` predicate at `(q = 1, s = 1)`.
* **Rational Dedekind-zeta identification & four-way `ERH(ℚ) ↔ RH` equivalence:**
  Proves `NumberField.dedekindZeta ℚ s = LSeries 1 s` for all `s : ℂ`, constructs
  `FCIsDedekindZeta ℚ riemannZeta` (discharging `TCC-FORALL-CONTINUATION-VACUITY` at `K = ℚ`),
  proves across **every** number field `K` (`not_exists_entire_dedekindZeta_continuation`) via
  Dirichlet's class number formula that omitting `{1}ᶜ` makes universal continuation premises
  vacuously empty, and proves
  `AlpogeNumberFieldERH ℚ ↔ OpenAINumberFieldERH ℚ ↔ FCExtendedRiemannHypothesis ℚ ↔
   _root_.RiemannHypothesis`.
-/

@[expose] public section

namespace CrossLabGRHBridge

open Complex Filter
open scoped Topology BigOperators NumberField

/-! ### 1. Verbatim Cross-Lab GRH and ERH Specifications -/

open scoped Classical in
/-- Verbatim copy of `GRH.trivialZeros` from `FormalConjectures/Millennium/RiemannHypothesis.lean`
and `openai/math/lean/ComparatorChallenges/ExtendedRiemannHypothesis.lean`. -/
noncomputable def FCTrivialZeros {q : ℕ} (χ : DirichletCharacter ℂ q) : Set ℤ :=
  if q = 1 then {-2 * (n + 1) | (n : ℕ)} else
    if χ.Odd then {-2 * n - 1 | (n : ℕ)} else
      {-2 * n | (n : ℕ)}

/-- `lsernau/grh-lean` Theorem 3 (`LFunction_ne_zero_of_half_lt_re`): non-vanishing of `L(s, χ)`
in the open half-plane `1 / 2 < s.re` across all moduli and characters (away from the simple pole
at `s = 1` for principal characters `χ = 1`). -/
def SernauHalfPlaneGRH : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → χ.LFunction s ≠ 0

/-- `lsernau/grh-lean` Theorem 4 (`LFunction_eq_zero_re`) and Google DeepMind `formal-papers`
`PaperLib.DirichletCharacter.re_eq_half_of_LFunction_eq_zero` (`_root_.GeneralizedRiemannHypothesis`
in `PaperLib`): critical-strip zero localization across all moduli `N` and all characters `χ`
(primitive or imprimitive). -/
def SernauPaperLibStripAllGRH : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2

/-- `lsernau/grh-lean` Theorem 5 (`LFunction_eq_zero_re_of_isPrimitive`): critical-strip zero
localization restricted to primitive Dirichlet characters `χ.IsPrimitive`. -/
def SernauStripPrimitiveGRH : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.IsPrimitive → ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2

/-- `google-deepmind/formal-conjectures` & `openai/math` (`Family 384`,
`ComparatorChallenges/ExtendedRiemannHypothesis.lean`, `GRH.generalized_riemann_hypothesis`):
full-plane primitive-character GRH excluding `Int.cast '' FCTrivialZeros χ`. -/
def FormalConjecturesFullPlaneGRH : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.IsPrimitive → ∀ s : ℂ, χ.LFunction s = 0 →
      s ∉ Int.cast '' FCTrivialZeros χ → s.re = 1 / 2

/-- Archimedean-completed functional-equation formulation of primitive Dirichlet GRH across all of
`ℂ` (guarding only the poles `s ∈ {0, 1}` of `completedRiemannZeta` at `q = 1`). -/
def CompletedLFunctionGRH : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.IsPrimitive → ∀ s : ℂ, (q ≠ 1 ∨ (s ≠ 0 ∧ s ≠ 1)) →
      χ.completedLFunction s = 0 → s.re = 1 / 2

/-- Verbatim copy of `ERH.IsDedekindZeta` (`FormalConjectures/Millennium/RiemannHypothesis.lean` &
`openai/math/lean/ComparatorChallenges/ExtendedRiemannHypothesis.lean`). -/
def FCIsDedekindZeta (K : Type*) [Field K] [NumberField K] (Z : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ Z {1}ᶜ ∧ ∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta K s

/-- Verbatim copy of `ERH.ExtendedRiemannHypothesis` (`FormalConjectures` & `openai/math`). -/
def FCExtendedRiemannHypothesis (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ Z : ℂ → ℂ, FCIsDedekindZeta K Z → ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re = 1 / 2

/-- Per-field predicate of Levent Alpöge's `ExtendedRiemannHypothesis.Statement`
(`AndrewVSutherland/alpoge-anon-claude`, `statements/ExtendedRiemannHypothesis.lean`). -/
def AlpogeNumberFieldERH (F : Type*) [Field F] [NumberField F] : Prop :=
  ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
    (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * NumberField.dedekindZeta F s) ∧
    (∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2)

/-- Per-field predicate of OpenAI's `OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine`
(`OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean`). -/
def OpenAINumberFieldERH (K : Type*) [Field K] [NumberField K] : Prop :=
  ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 1 ≠ 0 ∧
    (∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s) ∧
    (∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2)

/-! ### 2. Imprimitive Euler Factors, Conductor Reduction, and Archimedean Gamma Factors -/

/-- Every value of a complex Dirichlet character mod `M` (`[NeZero M]`) has norm at most `1`
(either `0` on non-units or a root of unity of norm `1` on `(ZMod M)ˣ`). -/
theorem norm_dirichletCharacter_le_one {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M)
    (x : ZMod M) : ‖χ x‖ ≤ 1 := by
  by_cases hx : IsUnit x
  · rcases hx with ⟨u, rfl⟩
    have hpow : (χ (u : ZMod M)) ^ Fintype.card (ZMod M)ˣ = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, MulChar.map_one]
    have hnorm_pow : ‖χ (u : ZMod M)‖ ^ Fintype.card (ZMod M)ˣ = 1 := by
      rw [← norm_pow, hpow, norm_one]
    have hcard_ne : Fintype.card (ZMod M)ˣ ≠ 0 := Fintype.card_ne_zero
    have hnorm_eq : ‖χ (u : ZMod M)‖ = 1 :=
      (pow_eq_one_iff_of_nonneg (norm_nonneg _) hcard_ne).mp hnorm_pow
    exact hnorm_eq.le
  · rw [MulChar.map_nonunit χ hx, norm_zero]
    exact zero_le_one

/-- For every prime `p`, every Dirichlet character `χ`, and every `s : ℂ` in the open right
half-plane `0 < s.re`, the local Euler factor `1 - χ(p) p^{-s}` is strictly nonzero because
`‖χ(p) p^{-s}‖ ≤ p^{-s.re} < 1`. Thus imprimitive level-change Euler factors only vanish on the
imaginary axis `s.re = 0`, never inside the critical strip `0 < s.re < 1`. -/
theorem imprimitive_eulerFactor_ne_zero_of_re_pos {M : ℕ} [NeZero M]
    (χ : DirichletCharacter ℂ M) {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    1 - χ p * (p : ℂ) ^ (-s) ≠ 0 := by
  have hp_norm : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
    simpa only [neg_re] using Complex.norm_natCast_cpow_of_pos hp.pos (-s)
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hrpow_lt1 : (p : ℝ) ^ (-s.re) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hp_gt1 (neg_lt_zero.mpr hs)
  have hprod_lt1 : ‖χ p * (p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul, hp_norm]
    have hχ_le : ‖χ p‖ ≤ 1 := norm_dirichletCharacter_le_one χ p
    have hp_pos : 0 < (p : ℝ) ^ (-s.re) := Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _
    calc
      ‖χ p‖ * (p : ℝ) ^ (-s.re) ≤ 1 * (p : ℝ) ^ (-s.re) :=
        mul_le_mul_of_nonneg_right hχ_le hp_pos.le
      _ = (p : ℝ) ^ (-s.re) := one_mul _
      _ < 1 := hrpow_lt1
  intro hsub
  have heq : χ p * (p : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp hsub).symm
  rw [heq, norm_one] at hprod_lt1
  exact lt_irrefl 1 hprod_lt1

/-- Conductor reduction of Dirichlet `L`-function zeros on `0 < s.re`: away from a principal pole
at `s = 1`, `χ.LFunction s = 0` if and only if `χ.primitiveCharacter.LFunction s = 0`. -/
theorem LFunction_eq_zero_iff_primitiveCharacter {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 0 < s.re) (hχs : χ ≠ 1 ∨ s ≠ 1) :
    χ.LFunction s = 0 ↔
      @DirichletCharacter.LFunction χ.conductor ⟨χ.conductor_ne_zero⟩ χ.primitiveCharacter s = 0 := by
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hprim_ne : χ.primitiveCharacter ≠ 1 ∨ s ≠ 1 := by
    rcases hχs with hχ | hs1
    · refine Or.inl (fun hprim => hχ ?_)
      rw [← χ.changeLevel_primitiveCharacter, hprim, map_one]
    · exact Or.inr hs1
  have hchange :
      χ.LFunction s =
        χ.primitiveCharacter.LFunction s *
          ∏ p ∈ N.primeFactors, (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s)) := by
    conv_lhs => rw [← χ.changeLevel_primitiveCharacter]
    exact DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level χ.primitiveCharacter hprim_ne
  have hprod_ne : ∏ p ∈ N.primeFactors, (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp =>
      imprimitive_eulerFactor_ne_zero_of_re_pos χ.primitiveCharacter
        (Nat.prime_of_mem_primeFactors hp) hs
  rw [hchange, mul_eq_zero]
  exact ⟨fun h => h.resolve_right hprod_ne, fun h => Or.inl h⟩

/-- The archimedean Gamma factor `χ.gammaFactor s` never vanishes in the open right half-plane
`0 < s.re`. -/
theorem gammaFactor_ne_zero_of_re_pos {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 0 < s.re) :
    χ.gammaFactor s ≠ 0 := by
  rcases χ.even_or_odd with hE | hO
  · rw [hE.gammaFactor_def]
    exact Gammaℝ_ne_zero_of_re_pos hs
  · rw [hO.gammaFactor_def]
    refine Gammaℝ_ne_zero_of_re_pos ?_
    simp only [add_re, one_re]
    linarith

/-- Every primitive Dirichlet character of modulus `q` does not vanish anywhere in the closed
half-plane `1 ≤ s.re` (including at `s = 1`, where `q ≠ 1` gives `χ ≠ 1` and `q = 1` reduces to
Mathlib's nonzero pole totalization `riemannZeta_one_ne_zero`). -/
theorem primitive_LFunction_ne_zero_of_one_le_re {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {s : ℂ} (hs : 1 ≤ s.re) :
    χ.LFunction s ≠ 0 := by
  rcases eq_or_ne q 1 with rfl | hq
  · rw [DirichletCharacter.LFunction_modOne_eq]
    exact _root_.riemannZeta_ne_zero_of_one_le_re hs
  · have hχ_ne : χ ≠ 1 := by
      intro h1
      have hcond : χ.conductor = 1 := by
        rw [h1]
        exact DirichletCharacter.conductor_one
      rw [DirichletCharacter.IsPrimitive] at hχ
      exact hq (hχ.symm.trans hcond)
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ_ne) hs

/-- Exact parity-aware bijection between zeros of a primitive Dirichlet `L`-function in the closed
left half-plane `s.re ≤ 0` and `FormalConjectures`'s `Int.cast '' FCTrivialZeros χ`. -/
theorem trivialZeros_iff_LFunction_eq_zero_of_re_nonpos {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {s : ℂ} (hs : s.re ≤ 0) :
    χ.LFunction s = 0 ↔ s ∈ Int.cast '' FCTrivialZeros χ := by
  rw [DirichletCharacter.LFunction_eq_zero_iff_of_re_nonpos hχ hs]
  rcases eq_or_ne q 1 with rfl | hq
  · have hEven : χ.Even := by
      have h1 : χ = 1 := DirichletCharacter.level_one' χ rfl
      subst h1
      exact MulChar.one_apply isUnit_one.neg
    rw [DirichletCharacter.gammaFactor_eq_zero_iff_of_even hEven]
    simp only [FCTrivialZeros, ↓reduceIte, ne_eq, not_true_eq_false, false_or, Set.mem_image,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨n, rfl⟩, hs0⟩
      rcases eq_or_ne n 0 with rfl | hn0
      · simp at hs0
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
        refine ⟨-2 * ((m : ℤ) + 1), ⟨m, rfl⟩, ?_⟩
        push_cast
        ring
    · rintro ⟨z, ⟨m, rfl⟩, rfl⟩
      refine ⟨⟨m + 1, ?_⟩, ?_⟩
      · push_cast
        ring
      · have hre : (((-2 * ((m : ℤ) + 1) : ℤ) : ℂ)).re ≠ 0 := by
          norm_cast
          omega
        intro h0
        rw [h0, zero_re] at hre
        exact hre rfl
  · simp only [FCTrivialZeros, hq, ↓reduceIte, ne_eq, not_false_eq_true, true_or, and_true]
    by_cases hOdd : χ.Odd
    · simp only [hOdd, ↓reduceIte, Set.mem_image, Set.mem_ofPred_eq]
      rw [DirichletCharacter.gammaFactor_eq_zero_iff_of_odd hOdd]
      constructor
      · rintro ⟨n, hn⟩
        refine ⟨-2 * (n : ℤ) - 1, ⟨n, rfl⟩, ?_⟩
        have hs_eq : s = -(2 * (n : ℂ)) - 1 := eq_sub_iff_add_eq.mpr hn
        rw [hs_eq]
        push_cast
        ring
      · rintro ⟨z, ⟨n, rfl⟩, rfl⟩
        refine ⟨n, ?_⟩
        push_cast
        ring
    · have hEven : χ.Even := χ.even_or_odd.resolve_right hOdd
      simp only [hOdd, ↓reduceIte, Set.mem_image, Set.mem_ofPred_eq]
      rw [DirichletCharacter.gammaFactor_eq_zero_iff_of_even hEven]
      constructor
      · rintro ⟨n, rfl⟩
        refine ⟨-2 * (n : ℤ), ⟨n, rfl⟩, ?_⟩
        push_cast
        ring
      · rintro ⟨z, ⟨n, rfl⟩, rfl⟩
        refine ⟨n, ?_⟩
        push_cast
        ring

/-- Every element of `Int.cast '' FCTrivialZeros χ` lies in the closed left half-plane `s.re ≤ 0`. -/
theorem re_nonpos_of_mem_fcTrivialZeros {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : s ∈ Int.cast '' FCTrivialZeros χ) : s.re ≤ 0 := by
  rcases hs with ⟨z, hz, rfl⟩
  have hz_le : z ≤ 0 := by
    dsimp [FCTrivialZeros] at hz
    split_ifs at hz with hq1 hOdd
    · rcases hz with ⟨n, rfl⟩
      omega
    · rcases hz with ⟨n, rfl⟩
      omega
    · rcases hz with ⟨n, rfl⟩
      omega
  simpa only [intCast_re] using (Int.cast_nonpos.mpr hz_le : (z : ℝ) ≤ 0)

/-! ### 3. Five-Way Mutual Equivalence of Cross-Lab Dirichlet GRH Specifications -/

/-- **Equivalence 1 (`SernauStripPrimitiveGRH ↔ SernauPaperLibStripAllGRH`):**
Critical-strip GRH for primitive Dirichlet characters (`lsernau/grh-lean` Theorem 5) is equivalent
to critical-strip GRH across all moduli and imprimitive characters (`lsernau/grh-lean` Theorem 4
and DeepMind `PaperLib` `GeneralizedRiemannHypothesis`). -/
theorem sernauStripPrimitive_iff_sernauPaperLibStripAll :
    SernauStripPrimitiveGRH ↔ SernauPaperLibStripAllGRH := by
  constructor
  · intro hPrim N _ χ s hs0 hs1 hLs
    let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    have hs_ne1 : s ≠ 1 := by
      intro h1
      subst h1
      norm_num at hs1
    have hLprim : χ.primitiveCharacter.LFunction s = 0 :=
      (LFunction_eq_zero_iff_primitiveCharacter χ hs0 (Or.inr hs_ne1)).mp hLs
    exact hPrim χ.conductor χ.primitiveCharacter χ.primitiveCharacter_isPrimitive s hs0 hs1 hLprim
  · intro hAll q _ χ _ s hs0 hs1 hLs
    exact hAll q χ s hs0 hs1 hLs

/-- **Equivalence 2 (`SernauHalfPlaneGRH ↔ SernauStripPrimitiveGRH`):**
Zero-free open right half-plane `1 / 2 < s.re` (`lsernau/grh-lean` Theorem 3) is equivalent to
critical-strip zero localization `s.re = 1 / 2` via functional-equation reflection `s ↔ 1 - s`. -/
theorem sernauHalfPlane_iff_sernauStripPrimitive :
    SernauHalfPlaneGRH ↔ SernauStripPrimitiveGRH := by
  constructor
  · intro hHalf q _ χ hχ s hs0 hs1 hLs
    rcases lt_trichotomy s.re (1 / 2 : ℝ) with hlt | heq | hgt
    · -- Reflection across `s ↦ 1 - s` via the completed primitive functional equation
      have hs_ne0 : s ≠ 0 := by
        intro h0
        subst h0
        norm_num at hs0
      have hγ_ne : χ.gammaFactor s ≠ 0 := gammaFactor_ne_zero_of_re_pos χ hs0
      have hcomp_s : χ.completedLFunction s = 0 := by
        have hdiv := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inl hs_ne0)
        rw [hLs] at hdiv
        exact (div_eq_zero_iff.mp hdiv.symm).resolve_right hγ_ne
      have hfeq := hχ.completedLFunction_one_sub (1 - s)
      rw [sub_sub_cancel, hcomp_s] at hfeq
      have hq_ne : (q : ℂ) ^ (1 - s - 1 / 2) ≠ 0 := by
        rw [cpow_ne_zero_iff]
        exact Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne q))
      have hroot_ne : χ.rootNumber ≠ 0 := DirichletCharacter.rootNumber_ne_zero hχ
      have hcoeff_ne : (q : ℂ) ^ (1 - s - 1 / 2) * χ.rootNumber ≠ 0 := mul_ne_zero hq_ne hroot_ne
      have hcomp_inv : χ⁻¹.completedLFunction (1 - s) = 0 :=
        (mul_eq_zero.mp hfeq.symm).resolve_left hcoeff_ne
      have h1s_pos : 0 < (1 - s).re := by
        simp only [sub_re, one_re]
        linarith
      have h1s_ne0 : 1 - s ≠ 0 := by
        intro h0
        rw [h0, zero_re] at h1s_pos
        exact lt_irrefl 0 h1s_pos
      have hLinv : χ⁻¹.LFunction (1 - s) = 0 := by
        rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ (1 - s) (Or.inl h1s_ne0),
          hcomp_inv, zero_div]
      have h1s_gt : 1 / 2 < (1 - s).re := by
        simp only [sub_re, one_re]
        linarith
      have h1s_ne1 : 1 - s ≠ 1 := by
        intro h1
        have : s = 0 := sub_eq_self.mp h1
        exact hs_ne0 this
      exact False.elim (hHalf q χ⁻¹ (1 - s) h1s_gt (Or.inr h1s_ne1) hLinv)
    · exact heq
    · have hs_ne1 : s ≠ 1 := by
        intro h1
        subst h1
        norm_num at hs1
      exact False.elim (hHalf q χ s hgt (Or.inr hs_ne1) hLs)
  · intro hPrim N _ χ s hgt hχs hLs
    have hAll : SernauPaperLibStripAllGRH :=
      sernauStripPrimitive_iff_sernauPaperLibStripAll.mp hPrim
    have hs_lt1 : s.re < 1 := by
      by_contra hge
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ hχs (not_lt.mp hge) hLs
    have hs_pos : 0 < s.re := by linarith
    have heq : s.re = 1 / 2 := hAll N χ s hs_pos hs_lt1 hLs
    linarith

/-- **Equivalence 3 (`SernauHalfPlaneGRH ↔ SernauPaperLibStripAllGRH`):**
Direct composition equivalence between `lsernau/grh-lean` Theorem 3 and `PaperLib`'s `GRH` hub. -/
theorem sernauHalfPlane_iff_sernauPaperLibStripAll :
    SernauHalfPlaneGRH ↔ SernauPaperLibStripAllGRH :=
  sernauHalfPlane_iff_sernauStripPrimitive.trans sernauStripPrimitive_iff_sernauPaperLibStripAll

/-- **Equivalence 4 (`FormalConjecturesFullPlaneGRH ↔ SernauStripPrimitiveGRH`):**
Full-plane `FormalConjectures` / `openai/math` primitive-character GRH (with `FCTrivialZeros χ`) is
equivalent to critical-strip primitive-character GRH. -/
theorem formalConjecturesFullPlane_iff_sernauStripPrimitive :
    FormalConjecturesFullPlaneGRH ↔ SernauStripPrimitiveGRH := by
  constructor
  · intro hFC q _ χ hχ s hs0 hs1 hLs
    have hnot_triv : s ∉ Int.cast '' FCTrivialZeros χ := by
      intro hmem
      have hle : s.re ≤ 0 := re_nonpos_of_mem_fcTrivialZeros χ hmem
      linarith
    exact hFC q χ hχ s hLs hnot_triv
  · intro hStrip q _ χ hχ s hLs hnot_triv
    have hs_gt0 : 0 < s.re := by
      by_contra hle
      have hmem : s ∈ Int.cast '' FCTrivialZeros χ :=
        (trivialZeros_iff_LFunction_eq_zero_of_re_nonpos hχ (not_lt.mp hle)).mp hLs
      exact hnot_triv hmem
    have hs_lt1 : s.re < 1 := by
      by_contra hge
      exact primitive_LFunction_ne_zero_of_one_le_re hχ (not_lt.mp hge) hLs
    exact hStrip q χ hχ s hs_gt0 hs_lt1 hLs

/-- **Equivalence 5 (`FormalConjecturesFullPlaneGRH ↔ SernauPaperLibStripAllGRH`):**
`FormalConjectures` / `openai/math` full-plane `GRH.generalized_riemann_hypothesis` is equivalent
to `PaperLib`'s all-modulus, all-character critical-strip `GeneralizedRiemannHypothesis`. -/
theorem formalConjecturesFullPlane_iff_sernauPaperLibStripAll :
    FormalConjecturesFullPlaneGRH ↔ SernauPaperLibStripAllGRH :=
  formalConjecturesFullPlane_iff_sernauStripPrimitive.trans
    sernauStripPrimitive_iff_sernauPaperLibStripAll

/-- **Equivalence 6 (`CompletedLFunctionGRH ↔ SernauStripPrimitiveGRH`):**
The archimedean-completed functional-equation formulation `χ.completedLFunction s = 0 → s.re = 1 / 2`
(across all of `ℂ` away from the two `completedRiemannZeta` poles `{0, 1}` at `q = 1`) is
equivalent to critical-strip primitive-character GRH. -/
theorem completedLFunctionGRH_iff_sernauStripPrimitive :
    CompletedLFunctionGRH ↔ SernauStripPrimitiveGRH := by
  constructor
  · intro hComp q _ χ hχ s hs0 hs1 hLs
    have hs_ne0 : s ≠ 0 := by
      intro h0
      subst h0
      norm_num at hs0
    have hs_ne1 : s ≠ 1 := by
      intro h1
      subst h1
      norm_num at hs1
    have hγ_ne : χ.gammaFactor s ≠ 0 := gammaFactor_ne_zero_of_re_pos χ hs0
    have hdiv := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inl hs_ne0)
    rw [hLs] at hdiv
    have hcomp_s : χ.completedLFunction s = 0 := (div_eq_zero_iff.mp hdiv.symm).resolve_right hγ_ne
    exact hComp q χ hχ s (Or.inr ⟨hs_ne0, hs_ne1⟩) hcomp_s
  · intro hStrip q _ χ hχ s hpoles hcomp_s
    have hHalf : SernauHalfPlaneGRH := sernauHalfPlane_iff_sernauStripPrimitive.mpr hStrip
    have hnot_ge1 : ¬ (1 ≤ s.re) := by
      intro hge1
      have hχs : χ ≠ 1 ∨ s ≠ 1 := by
        rcases eq_or_ne q 1 with rfl | hq
        · exact Or.inr (hpoles.resolve_left (by decide)).2
        · refine Or.inl (fun h1 => hq ?_)
          have hcond : χ.conductor = 1 := by
            rw [h1]
            exact DirichletCharacter.conductor_one
          rw [DirichletCharacter.IsPrimitive] at hχ
          exact hχ.symm.trans hcond
      exact DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ hχs hge1 hcomp_s
    have hs_lt1 : s.re < 1 := not_le.mp hnot_ge1
    have hnot_le0 : ¬ (s.re ≤ 0) := by
      intro hle0
      have hfeq := hχ.completedLFunction_one_sub (1 - s)
      rw [sub_sub_cancel, hcomp_s] at hfeq
      have hq_ne : (q : ℂ) ^ (1 - s - 1 / 2) ≠ 0 := by
        rw [cpow_ne_zero_iff]
        exact Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne q))
      have hcoeff_ne : (q : ℂ) ^ (1 - s - 1 / 2) * χ.rootNumber ≠ 0 :=
        mul_ne_zero hq_ne (DirichletCharacter.rootNumber_ne_zero hχ)
      have hcomp_inv : χ⁻¹.completedLFunction (1 - s) = 0 :=
        (mul_eq_zero.mp hfeq.symm).resolve_left hcoeff_ne
      have h1s_ge1 : 1 ≤ (1 - s).re := by
        simp only [sub_re, one_re]
        linarith
      have hχinv_s : χ⁻¹ ≠ 1 ∨ 1 - s ≠ 1 := by
        rcases eq_or_ne q 1 with rfl | hq
        · refine Or.inr (fun h1 => (hpoles.resolve_left (by decide)).1 ?_)
          exact sub_eq_self.mp h1
        · refine Or.inl (fun h1 => hq ?_)
          have hχ1 : χ = 1 := inv_eq_one.mp h1
          have hcond : χ.conductor = 1 := by
            rw [hχ1]
            exact DirichletCharacter.conductor_one
          rw [DirichletCharacter.IsPrimitive] at hχ
          exact hχ.symm.trans hcond
      exact DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ⁻¹ hχinv_s h1s_ge1 hcomp_inv
    have hs_gt0 : 0 < s.re := not_le.mp hnot_le0
    have hs_ne0 : s ≠ 0 := by
      intro h0
      subst h0
      norm_num at hs_gt0
    have hLs : χ.LFunction s = 0 := by
      rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inl hs_ne0),
        hcomp_s, zero_div]
    exact hStrip q χ hχ s hs_gt0 hs_lt1 hLs

/-! ### 4. Pole-Totalization Specification Audit Witness (`TCC-POLE-JUNK-DEPENDENCE`) -/

/-- **Pole-totalization sensitivity of `FormalConjecturesFullPlaneGRH` (`q = 1, s = 1`):**
Unlike `_root_.RiemannHypothesis` (which explicitly guards `s ≠ 1`),
`GRH.generalized_riemann_hypothesis` omits `s ≠ 1` and relies on Mathlib's nonzero junk value
`riemannZeta 1 ≠ 0` at the simple pole `s = 1`. Updating `(1 : DirichletCharacter ℂ 1).LFunction`
solely at the pole `s = 1` to `0` (`Function.update riemannZeta 1 0`) leaves every non-pole value
on `{1}ᶜ` identical (preserving `_root_.RiemannHypothesis` and `FCIsDedekindZeta ℚ` after rational
identification), yet **refutes** the unguarded `GRH` predicate at `s = 1`. -/
theorem fc_grh_omitted_pole_guard_refuted_under_zero_pole_update :
    let L_zeroPole : ℂ → ℂ := Function.update (1 : DirichletCharacter ℂ 1).LFunction 1 0
    (∀ s ∈ ({1}ᶜ : Set ℂ), L_zeroPole s = riemannZeta s) ∧
      ¬ (∀ s : ℂ, L_zeroPole s = 0 →
          s ∉ Int.cast '' FCTrivialZeros (1 : DirichletCharacter ℂ 1) → s.re = 1 / 2) := by
  intro L_zeroPole
  refine ⟨?_, ?_⟩
  · intro s hs
    have hne : s ≠ 1 := Set.mem_compl_singleton_iff.mp hs
    simp [L_zeroPole, Function.update_of_ne hne, DirichletCharacter.LFunction_modOne_eq]
  · intro hUnguarded
    have hL1 : L_zeroPole 1 = 0 := by simp [L_zeroPole]
    have hnot_triv : (1 : ℂ) ∉ Int.cast '' FCTrivialZeros (1 : DirichletCharacter ℂ 1) := by
      intro hmem
      have hle : (1 : ℂ).re ≤ 0 :=
        re_nonpos_of_mem_fcTrivialZeros (1 : DirichletCharacter ℂ 1) hmem
      norm_num at hle
    have hhalf : (1 : ℂ).re = 1 / 2 := hUnguarded 1 hL1 hnot_triv
    norm_num at hhalf

/-! ### 5. Rational Dedekind Zeta, Pole-Vacuity Witnesses, and Four-Way `ERH(ℚ) ↔ RH` Equivalence -/

/-- Ring-isomorphism invariance of `Ideal.absNorm` between `Ideal (𝓞 ℚ)` and `Ideal ℤ` via
`Rat.ringOfIntegersEquiv : 𝓞 ℚ ≃+* ℤ`. -/
private theorem absNorm_map_ratRingOfIntegersEquiv (I : Ideal (𝓞 ℚ)) :
    Ideal.absNorm (I.map (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ)) = Ideal.absNorm I := by
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply]
  have eQuot : (𝓞 ℚ ⧸ I) ≃+* (ℤ ⧸ I.map (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ)) :=
    Ideal.quotientEquiv I (I.map (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ))
      Rat.ringOfIntegersEquiv rfl
  exact (Nat.card_congr eQuot.toEquiv).symm

/-- Order-isomorphism between `Ideal (𝓞 ℚ)` and `Ideal ℤ` induced by `Rat.ringOfIntegersEquiv`. -/
private noncomputable def idealRingOfIntegersRatEquiv : Ideal (𝓞 ℚ) ≃ Ideal ℤ where
  toFun I := I.map (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ)
  invFun J := J.map (Rat.ringOfIntegersEquiv.symm : ℤ →+* 𝓞 ℚ)
  left_inv I := by
    dsimp only
    rw [Ideal.map_map]
    have hcomp :
        (Rat.ringOfIntegersEquiv.symm : ℤ →+* 𝓞 ℚ).comp
          (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ) = RingHom.id (𝓞 ℚ) :=
      RingHom.ext fun x => Rat.ringOfIntegersEquiv.symm_apply_apply x
    rw [hcomp, Ideal.map_id]
  right_inv J := by
    dsimp only
    rw [Ideal.map_map]
    have hcomp :
        (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ).comp
          (Rat.ringOfIntegersEquiv.symm : ℤ →+* 𝓞 ℚ) = RingHom.id ℤ :=
      RingHom.ext fun x => Rat.ringOfIntegersEquiv.apply_symm_apply x
    rw [hcomp, Ideal.map_id]

/-- For every natural number `n : ℕ` (including `n = 0`), `𝓞 ℚ` has **exactly one** integral ideal
of absolute norm `n`, corresponding under `Rat.ringOfIntegersEquiv` to `Ideal.span {(n : ℤ)}`. -/
theorem natCard_ideal_ringOfIntegers_rat_absNorm_eq_one (n : ℕ) :
    Nat.card {I : Ideal (𝓞 ℚ) // Ideal.absNorm I = n} = 1 := by
  have eSub : {I : Ideal (𝓞 ℚ) // Ideal.absNorm I = n} ≃ {J : Ideal ℤ // Ideal.absNorm J = n} :=
    { toFun := fun ⟨I, hI⟩ => ⟨idealRingOfIntegersRatEquiv I, by
        simpa only [idealRingOfIntegersRatEquiv, Equiv.coe_fn_mk,
          absNorm_map_ratRingOfIntegersEquiv] using hI⟩
      invFun := fun ⟨J, hJ⟩ => ⟨idealRingOfIntegersRatEquiv.symm J, by
        have hmap : idealRingOfIntegersRatEquiv (idealRingOfIntegersRatEquiv.symm J) = J :=
          idealRingOfIntegersRatEquiv.apply_symm_apply J
        have hnorm :
            Ideal.absNorm (idealRingOfIntegersRatEquiv (idealRingOfIntegersRatEquiv.symm J)) =
              Ideal.absNorm (idealRingOfIntegersRatEquiv.symm J) :=
          absNorm_map_ratRingOfIntegersEquiv _
        rw [← hnorm, hmap, hJ]⟩
      left_inv := fun ⟨I, _⟩ => Subtype.ext (idealRingOfIntegersRatEquiv.left_inv I)
      right_inv := fun ⟨J, _⟩ => Subtype.ext (idealRingOfIntegersRatEquiv.right_inv J) }
  rw [Nat.card_congr eSub]
  have hnorm_span : Ideal.absNorm (Ideal.span ({(n : ℤ)} : Set ℤ)) = n := by
    have h := Ideal.absNorm_span_natCast (S := ℤ) n
    simpa only [Module.finrank_self, pow_one] using h
  let _ : Unique {J : Ideal ℤ // Ideal.absNorm J = n} :=
    { default := ⟨Ideal.span ({(n : ℤ)} : Set ℤ), hnorm_span⟩
      uniq := fun ⟨J, hJ⟩ => Subtype.ext <| by
        calc
          J = Ideal.span ({(Ideal.absNorm J : ℤ)} : Set ℤ) :=
            (Int.ideal_span_absNorm_eq_self J).symm
          _ = Ideal.span ({(n : ℤ)} : Set ℤ) := by rw [hJ] }
  exact Nat.card_unique

/-- Exact point-by-point identity `NumberField.dedekindZeta ℚ s = LSeries 1 s` for all `s : ℂ`. -/
theorem dedekindZeta_rat_eq_LSeries_one (s : ℂ) :
    NumberField.dedekindZeta ℚ s = LSeries 1 s := by
  unfold NumberField.dedekindZeta
  congr 1
  ext n
  rw [natCard_ideal_ringOfIntegers_rat_absNorm_eq_one n, Nat.cast_one, Pi.one_apply]

/-- On the half-plane of convergence `1 < s.re`, Mathlib's `NumberField.dedekindZeta ℚ s` agrees
with `riemannZeta s`. -/
theorem dedekindZeta_rat_eq_riemannZeta_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta ℚ s = riemannZeta s := by
  rw [dedekindZeta_rat_eq_LSeries_one s, LSeries_one_eq_riemannZeta hs]

/-- **Non-vacuity certificate (`TCC-FORALL-CONTINUATION-VACUITY` discharge at `K = ℚ`):**
`riemannZeta` satisfies `FCIsDedekindZeta ℚ riemannZeta`, certifying that the universal premise
`∀ Z, FCIsDedekindZeta ℚ Z → ...` in `FormalConjectures` / `openai/math` is inhabited. -/
theorem fcIsDedekindZeta_rat_riemannZeta : FCIsDedekindZeta ℚ riemannZeta :=
  ⟨differentiableOn_riemannZeta, fun _ hs => (dedekindZeta_rat_eq_riemannZeta_of_one_lt_re hs).symm⟩

/-- Existential non-vacuity form `∃ Z, FCIsDedekindZeta ℚ Z`. -/
theorem exists_fcIsDedekindZeta_rat : ∃ Z : ℂ → ℂ, FCIsDedekindZeta ℚ Z :=
  ⟨riemannZeta, fcIsDedekindZeta_rat_riemannZeta⟩

/-- **General number-field pole-vacuity theorem (`not_exists_entire_dedekindZeta_continuation`):**
For **every** number field `K` (in any universe `Type*`), there is **no** entire function `Z : ℂ → ℂ`
agreeing with `NumberField.dedekindZeta K` on `1 < s.re`. Formally certifies via Dirichlet's class
number formula (`NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT` and
`NumberField.dedekindZeta_residue_ne_zero`) that omitting the `{1}ᶜ` puncture in a universal
`∀ Z` continuation specification would discharge ERH vacuously for every number field `K`. -/
theorem not_exists_entire_dedekindZeta_continuation (K : Type*) [Field K] [NumberField K] :
    ¬ ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
        ∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta K s := by
  rintro ⟨Z, hZ_diff, hZ_gt1⟩
  have hcont_real : Continuous (fun x : ℝ => ((x : ℂ) - 1) * Z (x : ℂ)) :=
    (Complex.continuous_ofReal.sub continuous_const).mul
      (hZ_diff.continuous.comp Complex.continuous_ofReal)
  have htend_zero :
      Tendsto (fun x : ℝ => ((x : ℂ) - 1) * Z (x : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (0 : ℂ)) := by
    have h1 : (((1 : ℝ) : ℂ) - 1) * Z ((1 : ℝ) : ℂ) = 0 := by simp
    rw [← h1]
    exact tendsto_nhdsWithin_of_tendsto_nhds (hcont_real.tendsto 1)
  have heq_on :
      (fun x : ℝ => ((x : ℂ) - 1) * Z (x : ℂ)) =ᶠ[𝓝[>] (1 : ℝ)]
        (fun x : ℝ => ((x : ℂ) - 1) * NumberField.dedekindZeta K (x : ℂ)) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx_re : 1 < (x : ℂ).re := by simpa only [ofReal_re] using Set.mem_Ioi.mp hx
    rw [hZ_gt1 (x : ℂ) hx_re]
  have htend_zero' :
      Tendsto (fun x : ℝ => ((x : ℂ) - 1) * NumberField.dedekindZeta K (x : ℂ))
        (𝓝[>] (1 : ℝ)) (𝓝 (0 : ℂ)) :=
    htend_zero.congr' heq_on
  have htend_res :
      Tendsto (fun x : ℝ => ((x : ℂ) - 1) * NumberField.dedekindZeta K (x : ℂ))
        (𝓝[>] (1 : ℝ)) (𝓝 (NumberField.dedekindZeta_residue K : ℂ)) :=
    NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K
  have hres_zero_c : (NumberField.dedekindZeta_residue K : ℂ) = 0 :=
    tendsto_nhds_unique htend_res htend_zero'
  have hres_zero : NumberField.dedekindZeta_residue K = 0 := by
    exact_mod_cast hres_zero_c
  exact NumberField.dedekindZeta_residue_ne_zero K hres_zero

private lemma convex_upperHalfPlane : Convex ℝ {z : ℂ | 0 < z.im} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, add_im, real_smul, mul_im, ofReal_re, ofReal_im, zero_mul,
    add_zero] at hx hy ⊢
  rcases ha.eq_or_lt with rfl | ha'
  · simp only [zero_mul, zero_add] at hab ⊢
    rw [hab, one_mul]
    exact hy
  · linarith [mul_pos ha' hx, mul_nonneg hb hy.le]

private lemma convex_reLtOne : Convex ℝ {z : ℂ | z.re < 1} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul,
    sub_zero] at hx hy ⊢
  rcases ha.eq_or_lt with rfl | ha'
  · simp only [zero_mul, zero_add] at hab ⊢
    rw [hab, one_mul]
    exact hy
  · linarith [mul_lt_mul_of_pos_left hx ha', mul_le_mul_of_nonneg_left hy.le hb]

/-- Shared two-half-plane analytic identity bridge: if `Za` is entire, `Zfc` is holomorphic on
`{1}ᶜ`, and `(z - 1) * Zfc z = Za z` for `1 < z.re`, then `(s - 1) * Zfc s = Za s` throughout the
left half-plane `s.re < 1`. -/
private theorem sub_one_mul_eq_entire_on_re_lt_one {Zfc Za : ℂ → ℂ}
    (hZfc_diff : DifferentiableOn ℂ Zfc {1}ᶜ) (hZa_diff : Differentiable ℂ Za)
    (hagree_gt1 : ∀ z : ℂ, 1 < z.re → (z - 1) * Zfc z = Za z)
    {s : ℂ} (hs1 : s.re < 1) :
    (s - 1) * Zfc s = Za s := by
  let g : ℂ → ℂ := fun z => (z - 1) * Zfc z - Za z
  have hg_diff : DifferentiableOn ℂ g {1}ᶜ :=
    ((differentiableOn_id.sub (differentiableOn_const (1 : ℂ))).mul hZfc_diff).sub
      hZa_diff.differentiableOn
  have hg_gt1 : ∀ z : ℂ, 1 < z.re → g z = 0 := fun z hz => sub_eq_zero.mpr (hagree_gt1 z hz)
  let U₁ : Set ℂ := {z : ℂ | 0 < z.im}
  have hU₁_open : IsOpen U₁ := isOpen_lt continuous_const Complex.continuous_im
  have hU₁_sub : U₁ ⊆ {1}ᶜ := by
    intro z hz h1
    rw [Set.mem_singleton_iff] at h1
    subst h1
    simp [U₁] at hz
  have hg_an₁ : AnalyticOnNhd ℂ g U₁ := (hg_diff.mono hU₁_sub).analyticOnNhd hU₁_open
  have hz₀_U₁ : (2 + Complex.I) ∈ U₁ := by simp [U₁]
  have hW_open : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hz₀_W : (2 + Complex.I) ∈ {z : ℂ | 1 < z.re} := by simp
  have hg_ev₀ : g =ᶠ[𝓝 (2 + Complex.I)] 0 :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨{z : ℂ | 1 < z.re}, hW_open.mem_nhds hz₀_W, fun z hz => hg_gt1 z hz⟩
  have hg_U₁ : Set.EqOn g 0 U₁ :=
    hg_an₁.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      convex_upperHalfPlane.isPreconnected hz₀_U₁ hg_ev₀
  let U₂ : Set ℂ := {z : ℂ | z.re < 1}
  have hU₂_open : IsOpen U₂ := isOpen_lt Complex.continuous_re continuous_const
  have hU₂_sub : U₂ ⊆ {1}ᶜ := by
    intro z hz h1
    rw [Set.mem_singleton_iff] at h1
    subst h1
    simp [U₂] at hz
  have hg_an₂ : AnalyticOnNhd ℂ g U₂ := (hg_diff.mono hU₂_sub).analyticOnNhd hU₂_open
  have hw₀_U₂ : Complex.I ∈ U₂ := by simp [U₂]
  have hw₀_U₁ : Complex.I ∈ U₁ := by simp [U₁]
  have hg_ev₁ : g =ᶠ[𝓝 Complex.I] 0 :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨U₁, hU₁_open.mem_nhds hw₀_U₁, fun z hz => hg_U₁ hz⟩
  have hg_U₂ : Set.EqOn g 0 U₂ :=
    hg_an₂.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      convex_reLtOne.isPreconnected hw₀_U₂ hg_ev₁
  exact sub_eq_zero.mp (hg_U₂ hs1)

/-- Universe-polymorphic bridge: OpenAI's pole-removed `OpenAINumberFieldERH K` implies
`FormalConjectures`'s universal `FCExtendedRiemannHypothesis K` for every number field `K`. -/
theorem openai_erh_imp_fc_erh {K : Type*} [Field K] [NumberField K]
    (hOAI : OpenAINumberFieldERH K) : FCExtendedRiemannHypothesis K := by
  intro Zfc ⟨hZfc_diff, hZfc_gt1⟩ s hs0 hs1 hZfc_s
  rcases hOAI with ⟨g, hg_diff, _, hg_gt1, hg_zero⟩
  have heq : (s - 1) * Zfc s = g s :=
    sub_one_mul_eq_entire_on_re_lt_one hZfc_diff hg_diff
      (fun z hz => by rw [hZfc_gt1 z hz, hg_gt1 z hz]) hs1
  rw [hZfc_s, mul_zero] at heq
  exact hg_zero s hs0 hs1 heq.symm

/-- Universe-polymorphic bridge: Alpöge's pole-removed `AlpogeNumberFieldERH K` implies
`FormalConjectures`'s universal `FCExtendedRiemannHypothesis K` for every number field `K`. -/
theorem alpoge_erh_imp_fc_erh {K : Type*} [Field K] [NumberField K]
    (hAlp : AlpogeNumberFieldERH K) : FCExtendedRiemannHypothesis K := by
  intro Zfc ⟨hZfc_diff, hZfc_gt1⟩ s hs0 hs1 hZfc_s
  rcases hAlp with ⟨Za, hZa_diff, hZa_gt1, hZa_zero⟩
  have heq : (s - 1) * Zfc s = Za s :=
    sub_one_mul_eq_entire_on_re_lt_one hZfc_diff hZa_diff
      (fun z hz => by rw [hZfc_gt1 z hz, hZa_gt1 z hz]) hs1
  rw [hZfc_s, mul_zero] at heq
  exact hZa_zero s hs0 heq.symm

/-- **Rational Equivalence 1 (`FCExtendedRiemannHypothesis ℚ ↔ _root_.RiemannHypothesis`):**
`FormalConjectures` / `openai/math`'s Dedekind-zeta ERH specialized to `K = ℚ` is equivalent to
Mathlib's official Clay Millennium `_root_.RiemannHypothesis`. -/
theorem fcExtendedRiemannHypothesis_rat_iff_riemannHypothesis :
    FCExtendedRiemannHypothesis ℚ ↔ _root_.RiemannHypothesis := by
  constructor
  · intro hERH s hζ htriv _
    have hs_gt0 : 0 < s.re := by
      by_contra hle
      exact htriv ((_root_.riemannZeta_eq_zero_iff_of_re_nonpos (not_lt.mp hle)).mp hζ)
    have hs_lt1 : s.re < 1 := by
      by_contra hge
      exact _root_.riemannZeta_ne_zero_of_one_le_re (not_lt.mp hge) hζ
    exact hERH riemannZeta fcIsDedekindZeta_rat_riemannZeta s hs_gt0 hs_lt1 hζ
  · intro hRH Z hZ s hs0 hs1 hZs
    have hZa_diff : Differentiable ℂ (DirichletCharacter.LFunctionTrivChar₁ 1) :=
      DirichletCharacter.differentiable_LFunctionTrivChar₁ 1
    have heq : (s - 1) * Z s = DirichletCharacter.LFunctionTrivChar₁ 1 s := by
      refine sub_one_mul_eq_entire_on_re_lt_one hZ.1 hZa_diff (fun z hz => ?_) hs1
      have hz_ne1 : z ≠ 1 := by
        intro h1
        subst h1
        norm_num at hz
      rw [hZ.2 z hz, dedekindZeta_rat_eq_riemannZeta_of_one_lt_re hz,
        DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hz_ne1,
        DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq]
    have hs_ne1 : s ≠ 1 := by
      intro h1
      subst h1
      norm_num at hs1
    rw [hZs, mul_zero, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs_ne1,
      DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq] at heq
    have hsub_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs_ne1
    have hζ_zero : riemannZeta s = 0 := (mul_eq_zero.mp heq.symm).resolve_left hsub_ne
    have hnot_triv : ¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
      rintro ⟨n, rfl⟩
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hle : (-2 * ((n : ℝ) + 1)) ≤ 0 := by linarith
      have hre : (-2 * ((n : ℂ) + 1)).re ≤ 0 := by simpa using hle
      linarith
    exact hRH s hζ_zero hnot_triv hs_ne1

/-- **Rational Equivalence 2 (`AlpogeNumberFieldERH ℚ ↔ _root_.RiemannHypothesis`):**
Alpöge's entire pole-removed `ExtendedRiemannHypothesis` specialized to `F = ℚ` is equivalent to
`_root_.RiemannHypothesis` (witnessed in the reverse direction by
`DirichletCharacter.LFunctionTrivChar₁ 1`). -/
theorem alpogeNumberFieldERH_rat_iff_riemannHypothesis :
    AlpogeNumberFieldERH ℚ ↔ _root_.RiemannHypothesis := by
  constructor
  · intro hAlp
    exact fcExtendedRiemannHypothesis_rat_iff_riemannHypothesis.mp (alpoge_erh_imp_fc_erh hAlp)
  · intro hRH
    refine ⟨DirichletCharacter.LFunctionTrivChar₁ 1,
      DirichletCharacter.differentiable_LFunctionTrivChar₁ 1, ?_, ?_⟩
    · intro s hs
      have hs_ne1 : s ≠ 1 := by
        intro h1
        subst h1
        norm_num at hs
      rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs_ne1,
        DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq,
        dedekindZeta_rat_eq_riemannZeta_of_one_lt_re hs]
    · intro s hs0 hZ0
      rcases eq_or_ne s 1 with rfl | hs_ne1
      · exact False.elim (DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero 1 hZ0)
      · rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs_ne1,
          DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq] at hZ0
        have hζ0 : riemannZeta s = 0 :=
          (mul_eq_zero.mp hZ0).resolve_left (sub_ne_zero.mpr hs_ne1)
        have hnot_triv : ¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
          rintro ⟨n, rfl⟩
          have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          have hle : (-2 * ((n : ℝ) + 1)) ≤ 0 := by linarith
          have hre : (-2 * ((n : ℂ) + 1)).re ≤ 0 := by simpa using hle
          linarith
        exact hRH s hζ0 hnot_triv hs_ne1

/-- **Rational Equivalence 3 (`OpenAINumberFieldERH ℚ ↔ _root_.RiemannHypothesis`):**
OpenAI's `dedekindZeta_criticalLine` specialized to `K = ℚ` is equivalent to
`_root_.RiemannHypothesis`. -/
theorem openaiNumberFieldERH_rat_iff_riemannHypothesis :
    OpenAINumberFieldERH ℚ ↔ _root_.RiemannHypothesis := by
  constructor
  · intro hOAI
    exact fcExtendedRiemannHypothesis_rat_iff_riemannHypothesis.mp (openai_erh_imp_fc_erh hOAI)
  · intro hRH
    refine ⟨DirichletCharacter.LFunctionTrivChar₁ 1,
      DirichletCharacter.differentiable_LFunctionTrivChar₁ 1,
      DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero 1, ?_, ?_⟩
    · intro s hs
      have hs_ne1 : s ≠ 1 := by
        intro h1
        subst h1
        norm_num at hs
      rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs_ne1,
        DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq,
        dedekindZeta_rat_eq_riemannZeta_of_one_lt_re hs]
    · intro s hs0 hs1 hZ0
      have hs_ne1 : s ≠ 1 := by
        intro h1
        subst h1
        norm_num at hs1
      rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs_ne1,
        DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq] at hZ0
      have hζ0 : riemannZeta s = 0 :=
        (mul_eq_zero.mp hZ0).resolve_left (sub_ne_zero.mpr hs_ne1)
      have hnot_triv : ¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
        rintro ⟨n, rfl⟩
        have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have hle : (-2 * ((n : ℝ) + 1)) ≤ 0 := by linarith
        have hre : (-2 * ((n : ℂ) + 1)).re ≤ 0 := by simpa using hle
        linarith
      exact hRH s hζ0 hnot_triv hs_ne1

/-- Every one of the five equivalent Dirichlet GRH specifications unconditionally discharges
Mathlib's `_root_.RiemannHypothesis` (and hence all three rational Dedekind-zeta ERH
specifications) at modulus `q = 1`. -/
theorem formalConjecturesFullPlaneGRH_imp_riemannHypothesis
    (hGRH : FormalConjecturesFullPlaneGRH) : _root_.RiemannHypothesis := by
  have hStrip : SernauPaperLibStripAllGRH :=
    formalConjecturesFullPlane_iff_sernauPaperLibStripAll.mp hGRH
  intro s hζ htriv _
  have hs_gt0 : 0 < s.re := by
    by_contra hle
    exact htriv ((_root_.riemannZeta_eq_zero_iff_of_re_nonpos (not_lt.mp hle)).mp hζ)
  have hs_lt1 : s.re < 1 := by
    by_contra hge
    exact _root_.riemannZeta_ne_zero_of_one_le_re (not_lt.mp hge) hζ
  have hL : (1 : DirichletCharacter ℂ 1).LFunction s = 0 := by
    simpa only [DirichletCharacter.LFunction_modOne_eq] using hζ
  exact hStrip 1 (1 : DirichletCharacter ℂ 1) s hs_gt0 hs_lt1 hL

/-! ### 6. Schwarz Reflection, Single-Character `ρ ↔ 1 - conj ρ` Symmetry, and Li–Cayley Unit-Disk Equivalence -/

/-- Complex conjugation of `χ⁻¹ x` equals `χ x` for every `x : ZMod N` (`[NeZero N]`), because
values of `χ` are either `0` (on non-units) or complex roots of unity of norm `1`. -/
theorem star_inv_dirichletCharacter_apply {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (x : ZMod N) : (starRingEnd ℂ) (χ⁻¹ x) = χ x := by
  by_cases hx : IsUnit x
  · rcases hx with ⟨u, rfl⟩
    have hpow : (χ (u : ZMod N)) ^ Fintype.card (ZMod N)ˣ = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, MulChar.map_one]
    have hnorm_pow : ‖χ (u : ZMod N)‖ ^ Fintype.card (ZMod N)ˣ = 1 := by
      rw [← norm_pow, hpow, norm_one]
    have hnorm_eq : ‖χ (u : ZMod N)‖ = 1 :=
      (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp hnorm_pow
    have hmul_inv : χ (u : ZMod N) * χ⁻¹ (u : ZMod N) = 1 := by
      rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply u.isUnit]
    have hmul_conj : χ (u : ZMod N) * (starRingEnd ℂ) (χ (u : ZMod N)) = 1 := by
      rw [Complex.mul_conj', hnorm_eq]
      norm_num
    have hχ_ne0 : χ (u : ZMod N) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hnorm_eq
      norm_num at hnorm_eq
    have hinv_eq_conj : χ⁻¹ (u : ZMod N) = (starRingEnd ℂ) (χ (u : ZMod N)) :=
      mul_left_cancel₀ hχ_ne0 (hmul_inv.trans hmul_conj.symm)
    rw [hinv_eq_conj, RingHomCompTriple.comp_apply, RingHom.id_apply]
  · rw [MulChar.map_nonunit χ⁻¹ hx, MulChar.map_nonunit χ hx, map_zero]

/-- Point-by-point Schwarz reflection on Dirichlet `LSeries`:
`conj (LSeries χ⁻¹ (conj s)) = LSeries χ s` for all `s : ℂ`. -/
theorem LSeries_conj_inv_eq {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ) :
    (starRingEnd ℂ) (LSeries (χ⁻¹ ·) ((starRingEnd ℂ) s)) = LSeries (χ ·) s := by
  unfold LSeries
  rw [Complex.conj_tsum]
  refine tsum_congr fun n => ?_
  by_cases hn : n = 0
  · subst hn
    simp
  · simp only [LSeries.term_def, hn, ↓reduceIte, map_div₀, star_inv_dirichletCharacter_apply]
    have harg : (n : ℂ).arg ≠ Real.pi := by
      rw [Complex.natCast_arg]
      exact Real.pi_ne_zero.symm
    have hcpow : (n : ℂ) ^ ((starRingEnd ℂ) s) = (starRingEnd ℂ) ((n : ℂ) ^ s) := by
      simpa only [map_natCast] using Complex.cpow_conj (n : ℂ) s harg
    rw [hcpow, RingHomCompTriple.comp_apply, RingHom.id_apply]

private lemma convex_lowerHalfPlane : Convex ℝ {z : ℂ | z.im < 0} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, add_im, real_smul, mul_im, ofReal_re, ofReal_im, zero_mul,
    add_zero] at hx hy ⊢
  rcases ha.eq_or_lt with rfl | ha'
  · simp only [zero_mul, zero_add] at hab ⊢
    rw [hab, one_mul]
    exact hy
  · linarith [mul_neg_of_pos_of_neg ha' hx, mul_nonpos_of_nonneg_of_nonpos hb hy.le]

/-- **Schwarz reflection for analytically continued Dirichlet `L`-functions (`LFunction_conj_inv_eq`):**
`conj (χ⁻¹.LFunction (conj s)) = χ.LFunction s` for all `s ≠ 1` (and for all `s : ℂ` whenever
`χ ≠ 1`). -/
theorem LFunction_conj_inv_eq {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : s ≠ 1 ∨ χ ≠ 1) :
    (starRingEnd ℂ) (χ⁻¹.LFunction ((starRingEnd ℂ) s)) = χ.LFunction s := by
  let f : ℂ → ℂ := fun z => (starRingEnd ℂ) (χ⁻¹.LFunction ((starRingEnd ℂ) z)) - χ.LFunction z
  have hf_gt1 : ∀ z : ℂ, 1 < z.re → f z = 0 := by
    intro z hz
    have hzc : 1 < ((starRingEnd ℂ) z).re := by simpa only [conj_re] using hz
    dsimp [f]
    rw [DirichletCharacter.LFunction_eq_LSeries χ⁻¹ hzc,
      DirichletCharacter.LFunction_eq_LSeries χ hz, LSeries_conj_inv_eq, sub_self]
  have hW_open : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  rcases hs with hs_ne1 | hχ_ne1
  · have hf_diff : DifferentiableOn ℂ f {1}ᶜ := by
      intro z hz
      have hne : z ≠ 1 := Set.mem_compl_singleton_iff.mp hz
      have hconj_ne1 : (starRingEnd ℂ) z ≠ 1 := by
        intro hc
        apply hne
        have := congrArg (starRingEnd ℂ) hc
        simpa using this
      have h1 : DifferentiableAt ℂ (fun w => (starRingEnd ℂ) (χ⁻¹.LFunction ((starRingEnd ℂ) w))) z :=
        differentiableAt_conj_conj_iff.mpr
          (DirichletCharacter.differentiableAt_LFunction χ⁻¹ ((starRingEnd ℂ) z) (Or.inl hconj_ne1))
      have h2 : DifferentiableAt ℂ χ.LFunction z :=
        DirichletCharacter.differentiableAt_LFunction χ z (Or.inl hne)
      exact (h1.sub h2).differentiableWithinAt
    -- Four-half-plane convex cover of `{1}ᶜ = {1 < re} ∪ {re < 1} ∪ {0 < im} ∪ {im < 0}`
    let U₁ : Set ℂ := {z : ℂ | 0 < z.im}
    have hU₁_open : IsOpen U₁ := isOpen_lt continuous_const Complex.continuous_im
    have hU₁_sub : U₁ ⊆ {1}ᶜ := by
      intro z hz h1
      rw [Set.mem_singleton_iff] at h1
      subst h1
      simp [U₁] at hz
    have hf_U₁ : Set.EqOn f 0 U₁ :=
      ((hf_diff.mono hU₁_sub).analyticOnNhd hU₁_open).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        convex_upperHalfPlane.isPreconnected (by simp [U₁] : (2 + Complex.I) ∈ U₁)
        (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨{z : ℂ | 1 < z.re}, hW_open.mem_nhds (by simp : 1 < (2 + Complex.I).re),
            fun z hz => hf_gt1 z hz⟩)
    let U₂ : Set ℂ := {z : ℂ | z.re < 1}
    have hU₂_open : IsOpen U₂ := isOpen_lt Complex.continuous_re continuous_const
    have hU₂_sub : U₂ ⊆ {1}ᶜ := by
      intro z hz h1
      rw [Set.mem_singleton_iff] at h1
      subst h1
      simp [U₂] at hz
    have hf_U₂ : Set.EqOn f 0 U₂ :=
      ((hf_diff.mono hU₂_sub).analyticOnNhd hU₂_open).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        convex_reLtOne.isPreconnected (by simp [U₂] : Complex.I ∈ U₂)
        (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨U₁, hU₁_open.mem_nhds (by simp [U₁] : Complex.I ∈ U₁), fun z hz => hf_U₁ hz⟩)
    let U₃ : Set ℂ := {z : ℂ | z.im < 0}
    have hU₃_open : IsOpen U₃ := isOpen_lt Complex.continuous_im continuous_const
    have hU₃_sub : U₃ ⊆ {1}ᶜ := by
      intro z hz h1
      rw [Set.mem_singleton_iff] at h1
      subst h1
      simp [U₃] at hz
    have hf_U₃ : Set.EqOn f 0 U₃ :=
      ((hf_diff.mono hU₃_sub).analyticOnNhd hU₃_open).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        convex_lowerHalfPlane.isPreconnected (by simp [U₃] : (2 - Complex.I) ∈ U₃)
        (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨{z : ℂ | 1 < z.re}, hW_open.mem_nhds (by simp : 1 < (2 - Complex.I).re),
            fun z hz => hf_gt1 z hz⟩)
    have hfs : f s = 0 := by
      rcases lt_trichotomy s.re 1 with hlt | heq | hgt
      · exact hf_U₂ hlt
      · rcases lt_trichotomy s.im 0 with him_lt | him_eq | him_gt
        · exact hf_U₃ him_lt
        · exfalso
          apply hs_ne1
          exact Complex.ext heq him_eq
        · exact hf_U₁ him_gt
      · exact hf_gt1 s hgt
    exact sub_eq_zero.mp hfs
  · have hχinv_ne1 : χ⁻¹ ≠ 1 := fun h => hχ_ne1 (inv_eq_one.mp h)
    have hf_entire : Differentiable ℂ f := fun z =>
      (differentiableAt_conj_conj_iff.mpr
        (DirichletCharacter.differentiableAt_LFunction χ⁻¹ ((starRingEnd ℂ) z)
          (Or.inr hχinv_ne1))).sub
        (DirichletCharacter.differentiableAt_LFunction χ z (Or.inr hχ_ne1))
    have hf_univ : Set.EqOn f 0 Set.univ :=
      (hf_entire.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        convex_univ.isPreconnected (Set.mem_univ (2 : ℂ))
        (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨{z : ℂ | 1 < z.re}, hW_open.mem_nhds (by simp : 1 < (2 : ℂ).re),
            fun z hz => hf_gt1 z hz⟩)
    exact sub_eq_zero.mp (hf_univ (Set.mem_univ s))

/-- **Single-character critical-strip zero symmetry (`primitive_LFunction_zero_iff_one_sub_conj`):**
For **every** primitive Dirichlet character `χ` (including complex characters of order `≥ 3` where
`χ ≠ χ⁻¹`, so neither `ρ ↦ 1 - ρ` nor `ρ ↦ conj ρ` preserves `χ.LFunction` zeros individually),
the composed functional-Schwarz involution `ρ ↦ 1 - conj ρ` preserves critical-strip zeros of the
**same** `χ.LFunction`. -/
theorem primitive_LFunction_zero_iff_one_sub_conj {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {ρ : ℂ}
    (hρ0 : 0 < ρ.re) (hρ1 : ρ.re < 1) :
    χ.LFunction ρ = 0 ↔ χ.LFunction (1 - (starRingEnd ℂ) ρ) = 0 := by
  have aux : ∀ {w : ℂ}, 0 < w.re → w.re < 1 → χ.LFunction w = 0 →
      χ.LFunction (1 - (starRingEnd ℂ) w) = 0 := by
    intro w hw0 hw1 hLw
    have hw_ne0 : w ≠ 0 := by
      intro h0
      subst h0
      norm_num at hw0
    have hγ_ne : χ.gammaFactor w ≠ 0 := gammaFactor_ne_zero_of_re_pos χ hw0
    have hdiv := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ w (Or.inl hw_ne0)
    rw [hLw] at hdiv
    have hcomp_w : χ.completedLFunction w = 0 := (div_eq_zero_iff.mp hdiv.symm).resolve_right hγ_ne
    have hfeq := hχ.completedLFunction_one_sub (1 - w)
    rw [sub_sub_cancel, hcomp_w] at hfeq
    have hq_ne : (q : ℂ) ^ (1 - w - 1 / 2) ≠ 0 := by
      rw [cpow_ne_zero_iff]
      exact Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne q))
    have hcoeff_ne : (q : ℂ) ^ (1 - w - 1 / 2) * χ.rootNumber ≠ 0 :=
      mul_ne_zero hq_ne (DirichletCharacter.rootNumber_ne_zero hχ)
    have hcomp_inv : χ⁻¹.completedLFunction (1 - w) = 0 :=
      (mul_eq_zero.mp hfeq.symm).resolve_left hcoeff_ne
    have h1w_pos : 0 < (1 - w).re := by
      simp only [sub_re, one_re]
      linarith
    have h1w_ne0 : 1 - w ≠ 0 := by
      intro h0
      rw [h0, zero_re] at h1w_pos
      exact lt_irrefl 0 h1w_pos
    have hLinv : χ⁻¹.LFunction (1 - w) = 0 := by
      rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ (1 - w) (Or.inl h1w_ne0),
        hcomp_inv, zero_div]
    have hsymm_ne1 : 1 - (starRingEnd ℂ) w ≠ 1 := by
      intro h1
      have hw_re0 : w.re = 0 := by
        have := congrArg Complex.re h1
        simp only [sub_re, one_re, conj_re] at this
        linarith
      linarith
    have hconj_eq := LFunction_conj_inv_eq χ (s := 1 - (starRingEnd ℂ) w) (Or.inl hsymm_ne1)
    have harg_eq : (starRingEnd ℂ) (1 - (starRingEnd ℂ) w) = 1 - w := by
      simp
    rw [← hconj_eq, harg_eq, hLinv, map_zero]
  constructor
  · exact aux hρ0 hρ1
  · intro hsymm
    have h0' : 0 < (1 - (starRingEnd ℂ) ρ).re := by
      simp only [sub_re, one_re, conj_re]
      linarith
    have h1' : (1 - (starRingEnd ℂ) ρ).re < 1 := by
      simp only [sub_re, one_re, conj_re]
      linarith
    have hback := aux h0' h1' hsymm
    have hinv : 1 - (starRingEnd ℂ) (1 - (starRingEnd ℂ) ρ) = ρ := by
      simp
    rwa [hinv] at hback

/-- The Li–Cayley conformal map `z(ρ) = 1 - 1 / ρ`, mapping the critical line `ρ.re = 1 / 2` onto
the unit circle `‖z‖ = 1`, `1 / 2 < ρ.re` into `‖z‖ < 1`, and `ρ.re < 1 / 2` onto `1 < ‖z‖`. -/
noncomputable def liCayley (ρ : ℂ) : ℂ := 1 - 1 / ρ

/-- Under `liCayley`, the single-character functional-Schwarz involution `ρ ↦ 1 - conj ρ` becomes
unit-circle inversion `z ↦ (conj z)⁻¹`. -/
theorem liCayley_one_sub_conj {ρ : ℂ} (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1) :
    liCayley (1 - (starRingEnd ℂ) ρ) = ((starRingEnd ℂ) (liCayley ρ))⁻¹ := by
  have hc0 : (starRingEnd ℂ) ρ ≠ 0 := by
    intro h
    apply hρ0
    simpa using congrArg (starRingEnd ℂ) h
  have h1c : 1 - (starRingEnd ℂ) ρ ≠ 0 := by
    intro h
    apply hρ1
    have hc1 : (starRingEnd ℂ) ρ = 1 := (sub_eq_zero.mp h).symm
    simpa using congrArg (starRingEnd ℂ) hc1
  have hli_ne : (starRingEnd ℂ) (liCayley ρ) ≠ 0 := by
    dsimp [liCayley]
    rw [map_sub, map_one, map_div₀, map_one]
    intro h
    have hdiv1 : 1 / (starRingEnd ℂ) ρ = 1 := (sub_eq_zero.mp h).symm
    have hc1 : (starRingEnd ℂ) ρ = 1 := ((div_eq_one_iff_eq hc0).mp hdiv1).symm
    exact h1c (sub_eq_zero.mpr hc1.symm)
  apply mul_right_cancel₀ hli_ne
  rw [inv_mul_cancel₀ hli_ne]
  dsimp [liCayley]
  rw [map_sub, map_one, map_div₀, map_one]
  field_simp [hc0, h1c]
  ring

private theorem normSq_sub_one_sub_normSq (ρ : ℂ) :
    Complex.normSq (ρ - 1) - Complex.normSq ρ = 1 - 2 * ρ.re := by
  simp only [Complex.normSq_apply, sub_re, one_re, sub_im, one_im, sub_zero]
  ring

/-- Exact critical-line / unit-circle equivalence under the Li–Cayley map: for `ρ ≠ 0`,
`‖1 - 1 / ρ‖ = 1 ↔ ρ.re = 1 / 2`. -/
theorem norm_liCayley_eq_one_iff_re_eq_half {ρ : ℂ} (hρ0 : ρ ≠ 0) :
    ‖liCayley ρ‖ = 1 ↔ ρ.re = 1 / 2 := by
  have hrew : liCayley ρ = (ρ - 1) / ρ := by
    dsimp [liCayley]
    field_simp [hρ0]
  have hρ_norm_pos : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ0
  rw [hrew, norm_div, div_eq_one_iff_eq hρ_norm_pos.ne',
    ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq]
  have hdiff := normSq_sub_one_sub_normSq ρ
  constructor
  · intro heq
    linarith
  · intro hre
    linarith

/-- Supercritical Li–Cayley equivalence: for `ρ ≠ 0`, `1 < ‖1 - 1 / ρ‖ ↔ ρ.re < 1 / 2`. -/
theorem one_lt_norm_liCayley_iff_re_lt_half {ρ : ℂ} (hρ0 : ρ ≠ 0) :
    1 < ‖liCayley ρ‖ ↔ ρ.re < 1 / 2 := by
  have hrew : liCayley ρ = (ρ - 1) / ρ := by
    dsimp [liCayley]
    field_simp [hρ0]
  have hρ_norm_pos : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ0
  rw [hrew, norm_div, one_lt_div hρ_norm_pos,
    ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq]
  have hdiff := normSq_sub_one_sub_normSq ρ
  constructor
  · intro hlt
    linarith
  · intro hre
    linarith

/-- Subcritical Li–Cayley equivalence: for `ρ ≠ 0`, `‖1 - 1 / ρ‖ < 1 ↔ 1 / 2 < ρ.re`. -/
theorem norm_liCayley_lt_one_iff_half_lt_re {ρ : ℂ} (hρ0 : ρ ≠ 0) :
    ‖liCayley ρ‖ < 1 ↔ 1 / 2 < ρ.re := by
  have hrew : liCayley ρ = (ρ - 1) / ρ := by
    dsimp [liCayley]
    field_simp [hρ0]
  have hρ_norm_pos : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ0
  rw [hrew, norm_div, div_lt_one hρ_norm_pos,
    ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq]
  have hdiff := normSq_sub_one_sub_normSq ρ
  constructor
  · intro hlt
    linarith
  · intro hre
    linarith

/-- **Single-character supercritical Li–Cayley witness extraction
(`exists_supercritical_liCayley_zero_of_ne_half`):**
For any primitive Dirichlet character `χ` (real or complex), any off-critical-line zero `ρ` of
`χ.LFunction` in `0 < ρ.re < 1` yields a critical-strip zero `ρ' ∈ {ρ, 1 - conj ρ}` of the **same**
`χ.LFunction` whose Li–Cayley image is strictly supercritical (`1 < ‖1 - 1 / ρ'‖`). -/
theorem exists_supercritical_liCayley_zero_of_ne_half {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {ρ : ℂ}
    (hρ0 : 0 < ρ.re) (hρ1 : ρ.re < 1) (hL : χ.LFunction ρ = 0) (hne : ρ.re ≠ 1 / 2) :
    ∃ ρ' : ℂ, (ρ' = ρ ∨ ρ' = 1 - (starRingEnd ℂ) ρ) ∧
      0 < ρ'.re ∧ ρ'.re < 1 ∧ χ.LFunction ρ' = 0 ∧ 1 < ‖liCayley ρ'‖ := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hρ_ne0 : ρ ≠ 0 := by
      intro h0
      subst h0
      norm_num at hρ0
    exact ⟨ρ, Or.inl rfl, hρ0, hρ1, hL, (one_lt_norm_liCayley_iff_re_lt_half hρ_ne0).mpr hlt⟩
  · let ρ' : ℂ := 1 - (starRingEnd ℂ) ρ
    have h0' : 0 < ρ'.re := by
      simp only [ρ', sub_re, one_re, conj_re]
      linarith
    have h1' : ρ'.re < 1 := by
      simp only [ρ', sub_re, one_re, conj_re]
      linarith
    have hlt' : ρ'.re < 1 / 2 := by
      simp only [ρ', sub_re, one_re, conj_re]
      linarith
    have hρ'_ne0 : ρ' ≠ 0 := by
      intro h0
      rw [h0, zero_re] at h0'
      exact lt_irrefl 0 h0'
    have hL' : χ.LFunction ρ' = 0 :=
      (primitive_LFunction_zero_iff_one_sub_conj hχ hρ0 hρ1).mp hL
    exact ⟨ρ', Or.inr rfl, h0', h1', hL', (one_lt_norm_liCayley_iff_re_lt_half hρ'_ne0).mpr hlt'⟩

/-- **One-sided Li–Cayley unit-disk equivalence (`sernauStripPrimitiveGRH_iff_liCayley_unitDisk`):**
Full Dirichlet GRH is equivalent to the one-sided closed-unit-disk bound `‖1 - 1 / ρ‖ ≤ 1` across
critical-strip zeros of primitive Dirichlet `L`-functions. -/
theorem sernauStripPrimitiveGRH_iff_liCayley_unitDisk :
    SernauStripPrimitiveGRH ↔
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        χ.IsPrimitive → ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → χ.LFunction ρ = 0 →
          ‖liCayley ρ‖ ≤ 1 := by
  constructor
  · intro hGRH q _ χ hχ ρ hρ0 hρ1 hL
    have hρ_ne0 : ρ ≠ 0 := by
      intro h0
      subst h0
      norm_num at hρ0
    have hre : ρ.re = 1 / 2 := hGRH q χ hχ ρ hρ0 hρ1 hL
    exact ((norm_liCayley_eq_one_iff_re_eq_half hρ_ne0).mpr hre).le
  · intro hDisk q _ χ hχ ρ hρ0 hρ1 hL
    by_contra hne
    rcases exists_supercritical_liCayley_zero_of_ne_half hχ hρ0 hρ1 hL hne with
      ⟨ρ', _, h0', h1', hL', hgt1⟩
    have hle1 : ‖liCayley ρ'‖ ≤ 1 := hDisk q χ hχ ρ' h0' h1' hL'
    linarith

/-! ### 7. Abelian & Cyclotomic Dedekind-Zeta Factorization Bridges (`ERH(K) ↔ RH ∧ ∀ i, GRH(χ_i)`) -/

/-- Critical-strip zero localization for an individual Dirichlet character `χ`. -/
def DirichletStripRH {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2

/-- Artin / class-field-theory Dedekind-zeta factorization of an abelian number field `K` on
`1 < s.re` into `riemannZeta` (the trivial character) times a finite product of nontrivial
Dirichlet `L`-functions `(χ i).LFunction` (`χ i ≠ 1`). Captures quadratic fields `ℚ(√d)`,
biquadratic/cyclic extensions, and cyclotomic fields `CyclotomicField q ℚ`. -/
def HasAbelianDirichletFactorization (K : Type*) [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] (M : ι → ℕ) [∀ i, NeZero (M i)]
    (χ : ∀ i, DirichletCharacter ℂ (M i)) : Prop :=
  (∀ i : ι, χ i ≠ 1) ∧
    ∀ s : ℂ, 1 < s.re →
      NumberField.dedekindZeta K s = riemannZeta s * ∏ i : ι, (χ i).LFunction s

/-- Explicit meromorphic Dedekind-zeta continuation on `{1}ᶜ` associated to an abelian Dirichlet
factorization. -/
noncomputable def abelianDedekindContinuation {ι : Type*} [Fintype ι]
    (M : ι → ℕ) [∀ i, NeZero (M i)] (χ : ∀ i, DirichletCharacter ℂ (M i)) (s : ℂ) : ℂ :=
  riemannZeta s * ∏ i : ι, (χ i).LFunction s

/-- Explicit entire pole-removed Dedekind-zeta witness `(s - 1) ζ_K(s)` associated to an abelian
Dirichlet factorization. -/
noncomputable def abelianPoleRemovedZeta {ι : Type*} [Fintype ι]
    (M : ι → ℕ) [∀ i, NeZero (M i)] (χ : ∀ i, DirichletCharacter ℂ (M i)) (s : ℂ) : ℂ :=
  DirichletCharacter.LFunctionTrivChar₁ 1 s * ∏ i : ι, (χ i).LFunction s

private theorem differentiable_finsetProd_nontrivial_LFunction {ι : Type*}
    {M : ι → ℕ} [∀ i, NeZero (M i)] {χ : ∀ i, DirichletCharacter ℂ (M i)}
    (hχ_ne : ∀ i : ι, χ i ≠ 1) (S : Finset ι) :
    Differentiable ℂ (fun s : ℂ => ∏ i ∈ S, (χ i).LFunction s) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simp
  | @insert a s ha ih =>
      have ha_diff : Differentiable ℂ (fun z : ℂ => (χ a).LFunction z) :=
        DirichletCharacter.differentiable_LFunction (hχ_ne a)
      have hmul : Differentiable ℂ (fun z : ℂ => (χ a).LFunction z * ∏ i ∈ s, (χ i).LFunction z) :=
        ha_diff.mul ih
      simpa only [Finset.prod_insert ha] using hmul

private theorem differentiable_prod_nontrivial_LFunction {ι : Type*} [Fintype ι]
    {M : ι → ℕ} [∀ i, NeZero (M i)] {χ : ∀ i, DirichletCharacter ℂ (M i)}
    (hχ_ne : ∀ i : ι, χ i ≠ 1) :
    Differentiable ℂ (fun s : ℂ => ∏ i : ι, (χ i).LFunction s) :=
  differentiable_finsetProd_nontrivial_LFunction hχ_ne Finset.univ

/-- **Abelian continuation non-vacuity (`exists_fcIsDedekindZeta_of_abelianFactorization`):**
Every number field `K` admitting an abelian Dirichlet factorization possesses an explicit analytic
continuation `Z` on `{1}ᶜ` satisfying `FCIsDedekindZeta K Z`, discharging
`TCC-FORALL-CONTINUATION-VACUITY` for `K`. -/
theorem exists_fcIsDedekindZeta_of_abelianFactorization {K : Type*} [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] {M : ι → ℕ} [∀ i, NeZero (M i)]
    {χ : ∀ i, DirichletCharacter ℂ (M i)}
    (hfac : HasAbelianDirichletFactorization K M χ) :
    ∃ Z : ℂ → ℂ, FCIsDedekindZeta K Z := by
  refine ⟨abelianDedekindContinuation M χ, ⟨?_, ?_⟩⟩
  · exact differentiableOn_riemannZeta.mul
      (differentiable_prod_nontrivial_LFunction hfac.1).differentiableOn
  · intro s hs
    exact (hfac.2 s hs).symm

/-- **Abelian Equivalence 1 (`fcExtendedRiemannHypothesis_iff_of_abelianFactorization`):**
For any number field `K` factoring on `1 < s.re` as `ζ_K = ζ * ∏ i, L(·, χ_i)` (`χ_i ≠ 1`),
`FormalConjectures` / `openai/math`'s `FCExtendedRiemannHypothesis K` holds if and only if
classical `_root_.RiemannHypothesis` and `DirichletStripRH (χ i)` hold for every factor `i`. -/
theorem fcExtendedRiemannHypothesis_iff_of_abelianFactorization
    {K : Type*} [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] {M : ι → ℕ} [∀ i, NeZero (M i)]
    {χ : ∀ i, DirichletCharacter ℂ (M i)}
    (hfac : HasAbelianDirichletFactorization K M χ) :
    FCExtendedRiemannHypothesis K ↔
      (_root_.RiemannHypothesis ∧ ∀ i : ι, DirichletStripRH (χ i)) := by
  have hZ_fc : FCIsDedekindZeta K (abelianDedekindContinuation M χ) :=
    ⟨differentiableOn_riemannZeta.mul
        (differentiable_prod_nontrivial_LFunction hfac.1).differentiableOn,
      fun s hs => (hfac.2 s hs).symm⟩
  constructor
  · intro hERH
    refine ⟨?_, ?_⟩
    · intro s hζ htriv _
      have hs_gt0 : 0 < s.re := by
        by_contra hle
        exact htriv ((_root_.riemannZeta_eq_zero_iff_of_re_nonpos (not_lt.mp hle)).mp hζ)
      have hs_lt1 : s.re < 1 := by
        by_contra hge
        exact _root_.riemannZeta_ne_zero_of_one_le_re (not_lt.mp hge) hζ
      have hZ0 : abelianDedekindContinuation M χ s = 0 := by
        simp [abelianDedekindContinuation, hζ]
      exact hERH (abelianDedekindContinuation M χ) hZ_fc s hs_gt0 hs_lt1 hZ0
    · intro i s hs0 hs1 hLi
      have hprod0 : ∏ j : ι, (χ j).LFunction s = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hLi
      have hZ0 : abelianDedekindContinuation M χ s = 0 := by
        simp [abelianDedekindContinuation, hprod0]
      exact hERH (abelianDedekindContinuation M χ) hZ_fc s hs0 hs1 hZ0
  · rintro ⟨hRH, hFactors⟩ Z hZ s hs0 hs1 hZs
    have hZa_diff : Differentiable ℂ (abelianPoleRemovedZeta M χ) :=
      (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).mul
        (differentiable_prod_nontrivial_LFunction hfac.1)
    have heq : (s - 1) * Z s = abelianPoleRemovedZeta M χ s := by
      refine sub_one_mul_eq_entire_on_re_lt_one hZ.1 hZa_diff (fun z hz => ?_) hs1
      have hz_ne1 : z ≠ 1 := by
        intro h1
        subst h1
        norm_num at hz
      rw [hZ.2 z hz, hfac.2 z hz, abelianPoleRemovedZeta,
        DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hz_ne1,
        DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq, mul_assoc]
    have hs_ne1 : s ≠ 1 := by
      intro h1
      subst h1
      norm_num at hs1
    rw [hZs, mul_zero, abelianPoleRemovedZeta, DirichletCharacter.LFunctionTrivChar₁,
      Function.update_of_ne hs_ne1, DirichletCharacter.LFunctionTrivChar,
      DirichletCharacter.LFunction_modOne_eq] at heq
    rcases mul_eq_zero.mp heq.symm with hζ_part | hprod0
    · have hζ0 : riemannZeta s = 0 :=
        (mul_eq_zero.mp hζ_part).resolve_left (sub_ne_zero.mpr hs_ne1)
      have hnot_triv : ¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
        rintro ⟨n, rfl⟩
        have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have hle : (-2 * ((n : ℝ) + 1)) ≤ 0 := by linarith
        have hre : (-2 * ((n : ℂ) + 1)).re ≤ 0 := by simpa using hle
        linarith
      exact hRH s hζ0 hnot_triv hs_ne1
    · obtain ⟨i, _, hLi⟩ := Finset.prod_eq_zero_iff.mp hprod0
      exact hFactors i s hs0 hs1 hLi

/-- **Abelian Equivalence 2 (`alpogeNumberFieldERH_iff_of_abelianFactorization`):**
Alpöge's entire pole-removed `AlpogeNumberFieldERH K` (which tests `Za s = 0` on all of `0 < s.re`,
including `s = 1` and `1 ≤ s.re`) is equivalent to `_root_.RiemannHypothesis ∧ ∀ i, DirichletStripRH (χ i)`
via Dirichlet's non-vanishing theorem `L(1, χ_i) ≠ 0` (`DirichletCharacter.LFunction_apply_one_ne_zero`)
and Euler-product non-vanishing on `1 ≤ s.re`. -/
theorem alpogeNumberFieldERH_iff_of_abelianFactorization
    {K : Type*} [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] {M : ι → ℕ} [∀ i, NeZero (M i)]
    {χ : ∀ i, DirichletCharacter ℂ (M i)}
    (hfac : HasAbelianDirichletFactorization K M χ) :
    AlpogeNumberFieldERH K ↔
      (_root_.RiemannHypothesis ∧ ∀ i : ι, DirichletStripRH (χ i)) := by
  constructor
  · intro hAlp
    exact (fcExtendedRiemannHypothesis_iff_of_abelianFactorization hfac).mp
      (alpoge_erh_imp_fc_erh hAlp)
  · rintro ⟨hRH, hFactors⟩
    refine ⟨abelianPoleRemovedZeta M χ,
      (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).mul
        (differentiable_prod_nontrivial_LFunction hfac.1), ?_, ?_⟩
    · intro s hs
      have hs_ne1 : s ≠ 1 := by
        intro h1
        subst h1
        norm_num at hs
      rw [abelianPoleRemovedZeta, DirichletCharacter.LFunctionTrivChar₁,
        Function.update_of_ne hs_ne1, DirichletCharacter.LFunctionTrivChar,
        DirichletCharacter.LFunction_modOne_eq, hfac.2 s hs, mul_assoc]
    · intro s hs0 hZa0
      rcases eq_or_ne s 1 with rfl | hs_ne1
      · have hZa1_ne : abelianPoleRemovedZeta M χ 1 ≠ 0 :=
          mul_ne_zero (DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero 1)
            (Finset.prod_ne_zero_iff.mpr fun i _ =>
              DirichletCharacter.LFunction_apply_one_ne_zero (hfac.1 i))
        exact False.elim (hZa1_ne hZa0)
      · rw [abelianPoleRemovedZeta, DirichletCharacter.LFunctionTrivChar₁,
          Function.update_of_ne hs_ne1, DirichletCharacter.LFunctionTrivChar,
          DirichletCharacter.LFunction_modOne_eq] at hZa0
        have hs_lt1 : s.re < 1 := by
          by_contra hge
          have hge' : 1 ≤ s.re := not_lt.mp hge
          have hleft_ne : (s - 1) * riemannZeta s ≠ 0 :=
            mul_ne_zero (sub_ne_zero.mpr hs_ne1) (_root_.riemannZeta_ne_zero_of_one_le_re hge')
          have hright_ne : ∏ i : ι, (χ i).LFunction s ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun i _ =>
              DirichletCharacter.LFunction_ne_zero_of_one_le_re (χ i) (Or.inl (hfac.1 i)) hge'
          exact mul_ne_zero hleft_ne hright_ne hZa0
        rcases mul_eq_zero.mp hZa0 with hζ_part | hprod0
        · have hζ0 : riemannZeta s = 0 :=
            (mul_eq_zero.mp hζ_part).resolve_left (sub_ne_zero.mpr hs_ne1)
          have hnot_triv : ¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
            rintro ⟨n, rfl⟩
            have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
            have hle : (-2 * ((n : ℝ) + 1)) ≤ 0 := by linarith
            have hre : (-2 * ((n : ℂ) + 1)).re ≤ 0 := by simpa using hle
            linarith
          exact hRH s hζ0 hnot_triv hs_ne1
        · obtain ⟨i, _, hLi⟩ := Finset.prod_eq_zero_iff.mp hprod0
          exact hFactors i s hs0 hs_lt1 hLi

/-- **Abelian Equivalence 3 (`openaiNumberFieldERH_iff_of_abelianFactorization`):**
OpenAI's `OpenAINumberFieldERH K` (which additionally asserts `g 1 ≠ 0` on the entire pole-removed
witness `g`) is likewise equivalent to `_root_.RiemannHypothesis ∧ ∀ i, DirichletStripRH (χ i)`. -/
theorem openaiNumberFieldERH_iff_of_abelianFactorization
    {K : Type*} [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] {M : ι → ℕ} [∀ i, NeZero (M i)]
    {χ : ∀ i, DirichletCharacter ℂ (M i)}
    (hfac : HasAbelianDirichletFactorization K M χ) :
    OpenAINumberFieldERH K ↔
      (_root_.RiemannHypothesis ∧ ∀ i : ι, DirichletStripRH (χ i)) := by
  constructor
  · intro hOAI
    exact (fcExtendedRiemannHypothesis_iff_of_abelianFactorization hfac).mp
      (openai_erh_imp_fc_erh hOAI)
  · rintro ⟨hRH, hFactors⟩
    refine ⟨abelianPoleRemovedZeta M χ,
      (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).mul
        (differentiable_prod_nontrivial_LFunction hfac.1),
      mul_ne_zero (DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero 1)
        (Finset.prod_ne_zero_iff.mpr fun i _ =>
          DirichletCharacter.LFunction_apply_one_ne_zero (hfac.1 i)), ?_, ?_⟩
    · intro s hs
      have hs_ne1 : s ≠ 1 := by
        intro h1
        subst h1
        norm_num at hs
      rw [abelianPoleRemovedZeta, DirichletCharacter.LFunctionTrivChar₁,
        Function.update_of_ne hs_ne1, DirichletCharacter.LFunctionTrivChar,
        DirichletCharacter.LFunction_modOne_eq, hfac.2 s hs, mul_assoc]
    · intro s hs0 hs1 hZa0
      have hs_ne1 : s ≠ 1 := by
        intro h1
        subst h1
        norm_num at hs1
      rw [abelianPoleRemovedZeta, DirichletCharacter.LFunctionTrivChar₁,
        Function.update_of_ne hs_ne1, DirichletCharacter.LFunctionTrivChar,
        DirichletCharacter.LFunction_modOne_eq] at hZa0
      rcases mul_eq_zero.mp hZa0 with hζ_part | hprod0
      · have hζ0 : riemannZeta s = 0 :=
          (mul_eq_zero.mp hζ_part).resolve_left (sub_ne_zero.mpr hs_ne1)
        have hnot_triv : ¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
          rintro ⟨n, rfl⟩
          have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          have hle : (-2 * ((n : ℝ) + 1)) ≤ 0 := by linarith
          have hre : (-2 * ((n : ℂ) + 1)).re ≤ 0 := by simpa using hle
          linarith
        exact hRH s hζ0 hnot_triv hs_ne1
      · obtain ⟨i, _, hLi⟩ := Finset.prod_eq_zero_iff.mp hprod0
        exact hFactors i s hs0 hs1 hLi

open scoped Classical in
/-- Index type of nontrivial Dirichlet characters modulo `q`. -/
abbrev NontrivialDirichletChar (q : ℕ) : Type := {χ : DirichletCharacter ℂ q // χ ≠ 1}

open scoped Classical in
noncomputable instance instFintypeNontrivialDirichletChar {q : ℕ} [NeZero q] :
    Fintype (NontrivialDirichletChar q) :=
  Fintype.ofFinite (NontrivialDirichletChar q)

/-- Conductor of a nontrivial Dirichlet character modulo `q`. -/
noncomputable def nontrivialConductor {q : ℕ} (i : NontrivialDirichletChar q) : ℕ :=
  i.1.conductor

instance instNeZeroNontrivialConductor {q : ℕ} [NeZero q]
    (i : NontrivialDirichletChar q) : NeZero (nontrivialConductor i) :=
  ⟨i.1.conductor_ne_zero⟩

/-- Primitive Dirichlet character associated to `i : NontrivialDirichletChar q`. -/
noncomputable def nontrivialPrimChar {q : ℕ} (i : NontrivialDirichletChar q) :
    DirichletCharacter ℂ (nontrivialConductor i) :=
  i.1.primitiveCharacter

/-- Textbook Artin factorization of the Dedekind zeta function of `CyclotomicField q ℚ` across all
`q ≥ 1` on `1 < s.re`: `ζ_{ℚ(ζ_q)}(s) = ζ(s) * ∏_{χ mod q, χ ≠ 1} L(s, χ_prim)`. Isolated explicitly
because Mathlib `v4.36.0`'s `DedekindZeta.lean` does not yet formalize cyclotomic Artin
factorization. -/
def CyclotomicArtinFactorizationHypothesis : Prop :=
  ∀ (q : ℕ) [NeZero q],
    HasAbelianDirichletFactorization (CyclotomicField q ℚ)
      (nontrivialConductor (q := q))
      (nontrivialPrimChar (q := q))

open scoped Classical in
/-- **Cyclotomic ERH ↔ Full Dirichlet GRH Equivalence 1
(`cyclotomicFC_ERH_iff_formalConjecturesFullPlaneGRH`):**
Under `CyclotomicArtinFactorizationHypothesis`, `FormalConjectures`'s `ERH` restricted to the
cyclotomic tower `CyclotomicField q ℚ` (`q ≥ 1`) is **equivalent** to full Dirichlet
`FormalConjecturesFullPlaneGRH` (and hence all five cross-lab Dirichlet GRH formulations). -/
theorem cyclotomicFC_ERH_iff_formalConjecturesFullPlaneGRH
    (hCyc : CyclotomicArtinFactorizationHypothesis) :
    (∀ (q : ℕ) [NeZero q], FCExtendedRiemannHypothesis (CyclotomicField q ℚ)) ↔
      FormalConjecturesFullPlaneGRH := by
  rw [formalConjecturesFullPlane_iff_sernauStripPrimitive]
  constructor
  · intro hERH q _ χ hχ s hs0 hs1 hLs
    have hsplit :=
      (fcExtendedRiemannHypothesis_iff_of_abelianFactorization (hCyc q)).mp (hERH q)
    by_cases hχ1 : χ = 1
    · have hq1 : q = 1 := by
        have hcond : χ.conductor = 1 := by
          rw [hχ1]
          exact DirichletCharacter.conductor_one
        rw [DirichletCharacter.IsPrimitive] at hχ
        exact hχ.symm.trans hcond
      subst hq1
      rw [DirichletCharacter.LFunction_modOne_eq] at hLs
      have hs_ne1 : s ≠ 1 := by
        intro h1
        subst h1
        norm_num at hs1
      have hnot_triv : ¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
        rintro ⟨n, rfl⟩
        have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have hle : (-2 * ((n : ℝ) + 1)) ≤ 0 := by linarith
        have hre : (-2 * ((n : ℂ) + 1)).re ≤ 0 := by simpa using hle
        linarith
      exact hsplit.1 s hLs hnot_triv hs_ne1
    · have hLprim :
          @DirichletCharacter.LFunction χ.conductor ⟨χ.conductor_ne_zero⟩
            χ.primitiveCharacter s = 0 :=
        (LFunction_eq_zero_iff_primitiveCharacter χ hs0 (Or.inl hχ1)).mp hLs
      exact hsplit.2 ⟨χ, hχ1⟩ s hs0 hs1 hLprim
  · intro hPrim q _
    rw [fcExtendedRiemannHypothesis_iff_of_abelianFactorization (hCyc q)]
    refine ⟨formalConjecturesFullPlaneGRH_imp_riemannHypothesis
      (formalConjecturesFullPlane_iff_sernauStripPrimitive.mpr hPrim), ?_⟩
    intro i s hs0 hs1 hLi
    exact @hPrim (nontrivialConductor i) (instNeZeroNontrivialConductor i)
      (nontrivialPrimChar i) i.1.primitiveCharacter_isPrimitive s hs0 hs1 hLi

open scoped Classical in
/-- **Cyclotomic ERH ↔ Full Dirichlet GRH Equivalence 2
(`cyclotomicAlpoge_ERH_iff_formalConjecturesFullPlaneGRH`):**
Under `CyclotomicArtinFactorizationHypothesis`, Alpöge's `AlpogeNumberFieldERH` restricted to
`CyclotomicField q ℚ` (`q ≥ 1`) is equivalent to `FormalConjecturesFullPlaneGRH`. -/
theorem cyclotomicAlpoge_ERH_iff_formalConjecturesFullPlaneGRH
    (hCyc : CyclotomicArtinFactorizationHypothesis) :
    (∀ (q : ℕ) [NeZero q], AlpogeNumberFieldERH (CyclotomicField q ℚ)) ↔
      FormalConjecturesFullPlaneGRH := by
  rw [← cyclotomicFC_ERH_iff_formalConjecturesFullPlaneGRH hCyc]
  constructor
  · intro hAlp q _
    exact (fcExtendedRiemannHypothesis_iff_of_abelianFactorization (hCyc q)).mpr
      ((alpogeNumberFieldERH_iff_of_abelianFactorization (hCyc q)).mp (hAlp q))
  · intro hFC q _
    exact (alpogeNumberFieldERH_iff_of_abelianFactorization (hCyc q)).mpr
      ((fcExtendedRiemannHypothesis_iff_of_abelianFactorization (hCyc q)).mp (hFC q))

open scoped Classical in
/-- **Cyclotomic ERH ↔ Full Dirichlet GRH Equivalence 3
(`cyclotomicOpenAI_ERH_iff_formalConjecturesFullPlaneGRH`):**
Under `CyclotomicArtinFactorizationHypothesis`, OpenAI's `OpenAINumberFieldERH` restricted to
`CyclotomicField q ℚ` (`q ≥ 1`) is equivalent to `FormalConjecturesFullPlaneGRH`. -/
theorem cyclotomicOpenAI_ERH_iff_formalConjecturesFullPlaneGRH
    (hCyc : CyclotomicArtinFactorizationHypothesis) :
    (∀ (q : ℕ) [NeZero q], OpenAINumberFieldERH (CyclotomicField q ℚ)) ↔
      FormalConjecturesFullPlaneGRH := by
  rw [← cyclotomicFC_ERH_iff_formalConjecturesFullPlaneGRH hCyc]
  constructor
  · intro hOAI q _
    exact (fcExtendedRiemannHypothesis_iff_of_abelianFactorization (hCyc q)).mpr
      ((openaiNumberFieldERH_iff_of_abelianFactorization (hCyc q)).mp (hOAI q))
  · intro hFC q _
    exact (openaiNumberFieldERH_iff_of_abelianFactorization (hCyc q)).mpr
      ((fcExtendedRiemannHypothesis_iff_of_abelianFactorization (hCyc q)).mp (hFC q))

/-! ### 8. Single-Character Li–Cayley Exponential-Sum Positivity & Six-Way Global `List.TFAE` -/

/-- One-sided Li–Cayley closed-unit-disk formulation of Dirichlet GRH. -/
def LiCayleyUnitDiskGRH : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.IsPrimitive → ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → χ.LFunction ρ = 0 →
      ‖liCayley ρ‖ ≤ 1

/-- **Six-way master equivalence (`crossLabDirichletGRH_tfae`):**
All six global Dirichlet GRH specifications across `lsernau/grh-lean`, DeepMind `PaperLib`,
`FormalConjectures` / `openai/math`, archimedean completion `Λ(χ, s)`, and the Li–Cayley unit disk
are mutually equivalent in stock `Mathlib` (`v4.36.0`). -/
theorem crossLabDirichletGRH_tfae :
    List.TFAE [
      SernauHalfPlaneGRH,
      SernauPaperLibStripAllGRH,
      SernauStripPrimitiveGRH,
      FormalConjecturesFullPlaneGRH,
      CompletedLFunctionGRH,
      LiCayleyUnitDiskGRH
    ] := by
  tfae_have 1 ↔ 3 := sernauHalfPlane_iff_sernauStripPrimitive
  tfae_have 3 ↔ 2 := sernauStripPrimitive_iff_sernauPaperLibStripAll
  tfae_have 4 ↔ 3 := formalConjecturesFullPlane_iff_sernauStripPrimitive
  tfae_have 5 ↔ 3 := completedLFunctionGRH_iff_sernauStripPrimitive
  tfae_have 3 ↔ 6 := sernauStripPrimitiveGRH_iff_liCayley_unitDisk
  tfae_finish

/-- Finite-set Li–Cayley real exponential sum `∑_{ρ ∈ Z} Re(1 - (1 - 1 / ρ)^n)`. -/
noncomputable def finiteLiSum (Z : Finset ℂ) (n : ℕ) : ℝ :=
  ∑ ρ ∈ Z, (1 - (liCayley ρ) ^ n).re

/-- **Simultaneous compact-torus phase alignment (`exists_gt_forall_unitCircle_pow_re_gt_half`):**
For any finite family `u : α → ℂ` on the unit circle (`∀ i, ‖u i‖ = 1`) and any threshold `N₀ : ℕ`,
Tychonoff sequential compactness of `(α → Metric.sphere (0 : ℂ) 1)` yields an exponent `n > N₀`
such that `1 / 2 < ((u i) ^ n).re` simultaneously for every `i : α`. -/
theorem exists_gt_forall_unitCircle_pow_re_gt_half {α : Type*} [Fintype α]
    (u : α → ℂ) (hu : ∀ i : α, ‖u i‖ = 1) (N₀ : ℕ) :
    ∃ n : ℕ, N₀ < n ∧ ∀ i : α, 1 / 2 < ((u i) ^ n).re := by
  let K : Set (α → ℂ) := Set.pi Set.univ (fun _ : α => Metric.sphere (0 : ℂ) 1)
  have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_sphere (0 : ℂ) 1)
  let y : ℕ → (α → ℂ) := fun k i => (u i) ^ ((N₀ + 1) * k)
  have hy : ∀ k : ℕ, y k ∈ K := by
    intro k i _
    simp only [Metric.mem_sphere, dist_zero_right, y, norm_pow, hu i, one_pow]
  obtain ⟨x, _, φ, hφ_mono, hφ_tend⟩ := hK.tendsto_subseq hy
  rcases Metric.tendsto_atTop.mp hφ_tend (1 / 4) (by norm_num) with ⟨K₀, hK₀⟩
  have hd0 : dist (y (φ K₀)) x < 1 / 4 := hK₀ K₀ le_rfl
  have hd1 : dist (y (φ (K₀ + 1))) x < 1 / 4 := hK₀ (K₀ + 1) (Nat.le_succ K₀)
  have hdist_pair : dist (y (φ (K₀ + 1))) (y (φ K₀)) < 1 / 2 := by
    calc
      dist (y (φ (K₀ + 1))) (y (φ K₀)) ≤ dist (y (φ (K₀ + 1))) x + dist (y (φ K₀)) x :=
        dist_triangle_right _ _ x
      _ < 1 / 4 + 1 / 4 := add_lt_add hd1 hd0
      _ = 1 / 2 := by norm_num
  have hφ_lt : φ K₀ < φ (K₀ + 1) := hφ_mono (Nat.lt_succ_self K₀)
  let d : ℕ := φ (K₀ + 1) - φ K₀
  have hd_pos : 1 ≤ d := Nat.le_sub_of_add_le (by omega)
  have hφ_add : φ (K₀ + 1) = φ K₀ + d := (Nat.add_sub_of_le hφ_lt.le).symm
  let n : ℕ := (N₀ + 1) * d
  have hn_gt : N₀ < n := by
    have hle : N₀ + 1 ≤ (N₀ + 1) * d := Nat.le_mul_of_pos_right _ hd_pos
    omega
  refine ⟨n, hn_gt, fun i => ?_⟩
  have hcoord : dist (y (φ (K₀ + 1)) i) (y (φ K₀) i) < 1 / 2 :=
    lt_of_le_of_lt (dist_le_pi_dist (y (φ (K₀ + 1))) (y (φ K₀)) i) hdist_pair
  have hmul_exp : (N₀ + 1) * φ (K₀ + 1) = (N₀ + 1) * φ K₀ + n := by
    dsimp [n]
    rw [hφ_add, Nat.mul_add]
  have hnorm_diff : ‖(u i) ^ n - 1‖ < 1 / 2 := by
    have hbase_norm : ‖(u i) ^ ((N₀ + 1) * φ K₀)‖ = 1 := by
      rw [norm_pow, hu i, one_pow]
    have hfac :
        y (φ (K₀ + 1)) i - y (φ K₀) i =
          (u i) ^ ((N₀ + 1) * φ K₀) * ((u i) ^ n - 1) := by
      dsimp [y]
      rw [hmul_exp, pow_add]
      ring
    have hdist_eq :
        dist (y (φ (K₀ + 1)) i) (y (φ K₀) i) = ‖(u i) ^ n - 1‖ := by
      rw [dist_eq_norm, hfac, norm_mul, hbase_norm, one_mul]
    rwa [← hdist_eq]
  have hre_sub : 1 - ((u i) ^ n).re ≤ ‖(u i) ^ n - 1‖ := by
    have h1 : (1 - (u i) ^ n).re ≤ ‖1 - (u i) ^ n‖ := Complex.re_le_norm (1 - (u i) ^ n)
    rw [norm_sub_rev] at h1
    simpa only [sub_re, one_re] using h1
  linarith

/-- Universal non-negativity of `finiteLiSum Z n` when every `ρ ∈ Z` lies on `ρ.re = 1 / 2`. -/
theorem finiteLiSum_nonneg_of_all_re_eq_half {Z : Finset ℂ}
    (hcrit : ∀ ρ ∈ Z, ρ.re = 1 / 2) (n : ℕ) :
    0 ≤ finiteLiSum Z n := by
  refine Finset.sum_nonneg fun ρ hρ => ?_
  have hre_half : ρ.re = 1 / 2 := hcrit ρ hρ
  have hρ_ne0 : ρ ≠ 0 := by
    intro h0
    rw [h0, zero_re] at hre_half
    norm_num at hre_half
  have hnorm1 : ‖liCayley ρ‖ = 1 := (norm_liCayley_eq_one_iff_re_eq_half hρ_ne0).mpr hre_half
  have hpow1 : ‖(liCayley ρ) ^ n‖ = 1 := by
    rw [norm_pow, hnorm1, one_pow]
  have hre_le : ((liCayley ρ) ^ n).re ≤ 1 :=
    (Complex.re_le_norm ((liCayley ρ) ^ n)).trans hpow1.le
  simp only [sub_re, one_re]
  linarith

/-- **Single-character Li–Cayley Ultimate Positivity Equivalence
(`primitive_LFunction_finite_zeroSet_re_eq_half_iff_liSum_eventually_nonneg`):**
For **any** primitive Dirichlet character `χ` (real or complex) and any finite set `Z` of
critical-strip zeros of `χ.LFunction` closed under the single-character functional-Schwarz
involution `ρ ↦ 1 - conj ρ`, critical-line localization (`∀ ρ ∈ Z, ρ.re = 1 / 2`), universal Li
positivity (`∀ n, 0 ≤ finiteLiSum Z n`), and **Ultimate Positivity**
(`∀ᶠ n in atTop, 0 ≤ finiteLiSum Z n`) are mutually equivalent. If any zero in `Z` lies off
`s.re = 1 / 2`, `finiteLiSum Z n < 0` infinitely often (`∃ᶠ n in atTop, finiteLiSum Z n < 0`). -/
theorem primitive_LFunction_finite_zeroSet_re_eq_half_iff_liSum_eventually_nonneg
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    (Z : Finset ℂ)
    (hstrip : ∀ ρ ∈ Z, 0 < ρ.re ∧ ρ.re < 1 ∧ χ.LFunction ρ = 0)
    (hsymm : ∀ ρ ∈ Z, 1 - (starRingEnd ℂ) ρ ∈ Z) :
    (∀ ρ ∈ Z, ρ.re = 1 / 2) ↔ ∀ᶠ n : ℕ in atTop, 0 ≤ finiteLiSum Z n := by
  classical
  constructor
  · intro hcrit
    exact Filter.Eventually.of_forall (finiteLiSum_nonneg_of_all_re_eq_half hcrit)
  · intro hev
    by_contra hnot_all
    push Not at hnot_all
    rcases hnot_all with ⟨ρ₀, hρ₀_mem, hρ₀_ne⟩
    rcases hstrip ρ₀ hρ₀_mem with ⟨h0, h1, hL0⟩
    rcases exists_supercritical_liCayley_zero_of_ne_half hχ h0 h1 hL0 hρ₀_ne with
      ⟨ρ₁, hρ₁_cases, _, _, _, hρ₁_gt1⟩
    have hρ₁_mem : ρ₁ ∈ Z := by
      rcases hρ₁_cases with rfl | rfl
      · exact hρ₀_mem
      · exact hsymm ρ₀ hρ₀_mem
    have hZ_ne : Z.Nonempty := ⟨ρ₁, hρ₁_mem⟩
    let R : ℝ := Z.sup' hZ_ne (fun ρ => ‖liCayley ρ‖)
    have hR_gt1 : 1 < R := lt_of_lt_of_le hρ₁_gt1 (Finset.le_sup' (fun ρ => ‖liCayley ρ‖) hρ₁_mem)
    have hR_pos : 0 < R := by linarith
    let Z_max : Finset ℂ := Z.filter (fun ρ => ‖liCayley ρ‖ = R)
    let Z_sub : Finset ℂ := Z.filter (fun ρ => ‖liCayley ρ‖ < R)
    have hZmax_ne : Z_max.Nonempty := by
      rcases Finset.exists_mem_eq_sup' hZ_ne (fun ρ => ‖liCayley ρ‖) with ⟨ρm, hρm_mem, hρm_eq⟩
      exact ⟨ρm, Finset.mem_filter.mpr ⟨hρm_mem, hρm_eq.symm⟩⟩
    have hZ_disj : Disjoint Z_max Z_sub := by
      rw [Finset.disjoint_filter]
      intro ρ _ heq hlt
      exact hlt.ne heq
    have hZ_union : Z_max ∪ Z_sub = Z := by
      ext ρ
      simp only [Finset.mem_union, Finset.mem_filter, Z_max, Z_sub]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        have hle : ‖liCayley ρ‖ ≤ R := Finset.le_sup' (fun w => ‖liCayley w‖) h
        rcases hle.lt_or_eq with hlt | heq
        · exact Or.inr ⟨h, hlt⟩
        · exact Or.inl ⟨h, heq⟩
    let r : ℝ :=
      if hsub : Z_sub.Nonempty then max 1 (Z_sub.sup' hsub (fun ρ => ‖liCayley ρ‖)) else 1
    have hr_ge1 : 1 ≤ r := by
      dsimp [r]
      split_ifs with hsub
      · exact le_max_left 1 _
      · exact le_rfl
    have hr_lt_R : r < R := by
      dsimp [r]
      split_ifs with hsub
      · refine max_lt hR_gt1 ?_
        rw [Finset.sup'_lt_iff]
        intro ρ hρ
        exact (Finset.mem_filter.mp hρ).2
      · exact hR_gt1
    have hsub_bound : ∀ ρ ∈ Z_sub, ‖liCayley ρ‖ ≤ r := by
      intro ρ hρ
      have hsub : Z_sub.Nonempty := ⟨ρ, hρ⟩
      simp only [r, hsub, ↓reduceDIte]
      exact le_trans (Finset.le_sup' (fun w => ‖liCayley w‖) hρ) (le_max_right 1 _)
    have hratio_nonneg : 0 ≤ r / R := div_nonneg (by linarith) hR_pos.le
    have hratio_lt1 : r / R < 1 := (div_lt_one hR_pos).mpr hr_lt_R
    let C : ℝ := (Z.card : ℝ) + (Z_sub.card : ℝ)
    have hC_pos : 0 < C := by
      have hcard_pos : 0 < Z.card := Finset.Nonempty.card_pos hZ_ne
      have h1 : (0 : ℝ) < (Z.card : ℝ) := Nat.cast_pos.mpr hcard_pos
      have h2 : (0 : ℝ) ≤ (Z_sub.card : ℝ) := Nat.cast_nonneg _
      dsimp [C]
      linarith
    have htend0 : Tendsto (fun m : ℕ => (r / R) ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nonneg hratio_lt1
    have h4C_pos : 0 < 1 / (4 * C) := div_pos zero_lt_one (by linarith)
    rcases Metric.tendsto_atTop.mp htend0 (1 / (4 * C)) h4C_pos with ⟨N₁, hN₁⟩
    rcases Filter.eventually_atTop.mp hev with ⟨N₂, hN₂⟩
    let N₀ : ℕ := max N₁ N₂
    let u : {ρ : ℂ // ρ ∈ Z_max} → ℂ := fun i => liCayley i.1 / (R : ℂ)
    have hu_unit : ∀ i : {ρ : ℂ // ρ ∈ Z_max}, ‖u i‖ = 1 := by
      intro i
      have hi_R : ‖liCayley i.1‖ = R := (Finset.mem_filter.mp i.2).2
      dsimp [u]
      rw [norm_div, hi_R, Complex.norm_real, Real.norm_of_nonneg hR_pos.le, div_self hR_pos.ne']
    rcases exists_gt_forall_unitCircle_pow_re_gt_half u hu_unit N₀ with ⟨n, hn_gt, hu_half⟩
    have hLi_nonneg : 0 ≤ finiteLiSum Z n := hN₂ n (le_trans (le_max_right N₁ N₂) hn_gt.le)
    have hpow_small : (r / R) ^ n < 1 / (4 * C) := by
      have hdist := hN₁ n (le_trans (le_max_left N₁ N₂) hn_gt.le)
      have hpow_nn : 0 ≤ (r / R) ^ n := pow_nonneg hratio_nonneg n
      rwa [dist_zero_right, Real.norm_of_nonneg hpow_nn] at hdist
    -- Upper-bound `finiteLiSum Z n` strictly below `0`
    have hsplit_sum :
        finiteLiSum Z n =
          (Z.card : ℝ) - (∑ ρ ∈ Z_max, ((liCayley ρ) ^ n).re) -
            (∑ ρ ∈ Z_sub, ((liCayley ρ) ^ n).re) := by
      unfold finiteLiSum
      have h1 :
          ∑ ρ ∈ Z, (1 - (liCayley ρ) ^ n).re =
            (∑ _ρ ∈ Z, (1 : ℝ)) - ∑ ρ ∈ Z, ((liCayley ρ) ^ n).re := by
        simp only [sub_re, one_re, Finset.sum_sub_distrib]
      have h2 : (∑ _ρ ∈ Z, (1 : ℝ)) = (Z.card : ℝ) := by simp
      have h3 :
          ∑ ρ ∈ Z, ((liCayley ρ) ^ n).re =
            (∑ ρ ∈ Z_max, ((liCayley ρ) ^ n).re) + (∑ ρ ∈ Z_sub, ((liCayley ρ) ^ n).re) := by
        rw [← hZ_union, Finset.sum_union hZ_disj]
      linarith
    have hmax_lower : (1 / 2) * R ^ n ≤ ∑ ρ ∈ Z_max, ((liCayley ρ) ^ n).re := by
      have hterm : ∀ ρ ∈ Z_max, (1 / 2) * R ^ n ≤ ((liCayley ρ) ^ n).re := by
        intro ρ hρ
        have hgt : 1 / 2 < ((u ⟨ρ, hρ⟩) ^ n).re := hu_half ⟨ρ, hρ⟩
        have hR_c_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
        have hpow_eq : liCayley ρ = (u ⟨ρ, hρ⟩) * (R : ℂ) := by
          dsimp [u]
          exact (div_mul_cancel₀ _ hR_c_ne).symm
        have hre_eq : ((liCayley ρ) ^ n).re = ((u ⟨ρ, hρ⟩) ^ n).re * R ^ n := by
          rw [hpow_eq, mul_pow, ← Complex.ofReal_pow]
          simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
        rw [hre_eq]
        exact (mul_lt_mul_of_pos_right hgt (pow_pos hR_pos n)).le
      have hsum_le :
          ∑ _ρ ∈ Z_max, ((1 / 2) * R ^ n) ≤ ∑ ρ ∈ Z_max, ((liCayley ρ) ^ n).re :=
        Finset.sum_le_sum hterm
      have hconst_sum : ∑ _ρ ∈ Z_max, ((1 / 2) * R ^ n) = (Z_max.card : ℝ) * ((1 / 2) * R ^ n) := by
        simp
      have hcard_ge1 : (1 : ℝ) ≤ (Z_max.card : ℝ) := by
        exact_mod_cast (Finset.Nonempty.card_pos hZmax_ne)
      have hhalf_pos : 0 ≤ (1 / 2 : ℝ) * R ^ n := by positivity
      calc
        (1 / 2) * R ^ n = 1 * ((1 / 2) * R ^ n) := (one_mul _).symm
        _ ≤ (Z_max.card : ℝ) * ((1 / 2) * R ^ n) := mul_le_mul_of_nonneg_right hcard_ge1 hhalf_pos
        _ = ∑ _ρ ∈ Z_max, ((1 / 2) * R ^ n) := hconst_sum.symm
        _ ≤ ∑ ρ ∈ Z_max, ((liCayley ρ) ^ n).re := hsum_le
    have hsub_upper : -(∑ ρ ∈ Z_sub, ((liCayley ρ) ^ n).re) ≤ (Z_sub.card : ℝ) * r ^ n := by
      have h1 :
          -(∑ ρ ∈ Z_sub, ((liCayley ρ) ^ n).re) = ∑ ρ ∈ Z_sub, (-((liCayley ρ) ^ n).re) := by
        rw [Finset.sum_neg_distrib]
      rw [h1]
      have hterm : ∀ ρ ∈ Z_sub, -((liCayley ρ) ^ n).re ≤ r ^ n := by
        intro ρ hρ
        have hnorm_le : ‖(liCayley ρ) ^ n‖ ≤ r ^ n := by
          rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (hsub_bound ρ hρ) n
        have hneg_re : -((liCayley ρ) ^ n).re ≤ ‖(liCayley ρ) ^ n‖ := by
          have := Complex.re_le_norm (-(liCayley ρ) ^ n)
          simpa using this
        exact hneg_re.trans hnorm_le
      calc
        ∑ ρ ∈ Z_sub, (-((liCayley ρ) ^ n).re) ≤ ∑ _ρ ∈ Z_sub, r ^ n := Finset.sum_le_sum hterm
        _ = (Z_sub.card : ℝ) * r ^ n := by simp
    have h1_le_rn : 1 ≤ r ^ n := one_le_pow₀ hr_ge1
    have hZcard_le : (Z.card : ℝ) ≤ (Z.card : ℝ) * r ^ n := by
      have hnn : (0 : ℝ) ≤ (Z.card : ℝ) := Nat.cast_nonneg _
      calc
        (Z.card : ℝ) = (Z.card : ℝ) * 1 := (mul_one _).symm
        _ ≤ (Z.card : ℝ) * r ^ n := mul_le_mul_of_nonneg_left h1_le_rn hnn
    have hCr_lt : C * r ^ n < (1 / 4) * R ^ n := by
      have hRn_pos : 0 < R ^ n := pow_pos hR_pos n
      have hmul1 : C * (r / R) ^ n < C * (1 / (4 * C)) :=
        mul_lt_mul_of_pos_left hpow_small hC_pos
      have hC_cancel : C * (1 / (4 * C)) = 1 / 4 := by
        field_simp [hC_pos.ne']
      rw [div_pow, hC_cancel] at hmul1
      have hmul2 := mul_lt_mul_of_pos_right hmul1 hRn_pos
      have hleft_cancel : C * (r ^ n / R ^ n) * R ^ n = C * r ^ n := by
        field_simp [hRn_pos.ne']
      rwa [hleft_cancel] at hmul2
    have hLi_neg : finiteLiSum Z n < 0 := by
      have hRn_pos : 0 < R ^ n := pow_pos hR_pos n
      calc
        finiteLiSum Z n
            = (Z.card : ℝ) - (∑ ρ ∈ Z_max, ((liCayley ρ) ^ n).re) +
                (-(∑ ρ ∈ Z_sub, ((liCayley ρ) ^ n).re)) := by linarith [hsplit_sum]
        _ ≤ (Z.card : ℝ) * r ^ n - (1 / 2) * R ^ n + (Z_sub.card : ℝ) * r ^ n := by
              linarith [hZcard_le, hmax_lower, hsub_upper]
        _ = C * r ^ n - (1 / 2) * R ^ n := by
              dsimp [C]
              ring
        _ < (1 / 4) * R ^ n - (1 / 2) * R ^ n := by linarith [hCr_lt]
        _ = -(1 / 4) * R ^ n := by ring
        _ < 0 := by linarith
    linarith

end CrossLabGRHBridge

#print axioms CrossLabGRHBridge.imprimitive_eulerFactor_ne_zero_of_re_pos
#print axioms CrossLabGRHBridge.LFunction_eq_zero_iff_primitiveCharacter
#print axioms CrossLabGRHBridge.trivialZeros_iff_LFunction_eq_zero_of_re_nonpos
#print axioms CrossLabGRHBridge.sernauStripPrimitive_iff_sernauPaperLibStripAll
#print axioms CrossLabGRHBridge.sernauHalfPlane_iff_sernauStripPrimitive
#print axioms CrossLabGRHBridge.sernauHalfPlane_iff_sernauPaperLibStripAll
#print axioms CrossLabGRHBridge.formalConjecturesFullPlane_iff_sernauStripPrimitive
#print axioms CrossLabGRHBridge.formalConjecturesFullPlane_iff_sernauPaperLibStripAll
#print axioms CrossLabGRHBridge.completedLFunctionGRH_iff_sernauStripPrimitive
#print axioms CrossLabGRHBridge.fc_grh_omitted_pole_guard_refuted_under_zero_pole_update
#print axioms CrossLabGRHBridge.natCard_ideal_ringOfIntegers_rat_absNorm_eq_one
#print axioms CrossLabGRHBridge.dedekindZeta_rat_eq_LSeries_one
#print axioms CrossLabGRHBridge.fcIsDedekindZeta_rat_riemannZeta
#print axioms CrossLabGRHBridge.not_exists_entire_dedekindZeta_continuation
#print axioms CrossLabGRHBridge.openai_erh_imp_fc_erh
#print axioms CrossLabGRHBridge.alpoge_erh_imp_fc_erh
#print axioms CrossLabGRHBridge.fcExtendedRiemannHypothesis_rat_iff_riemannHypothesis
#print axioms CrossLabGRHBridge.alpogeNumberFieldERH_rat_iff_riemannHypothesis
#print axioms CrossLabGRHBridge.openaiNumberFieldERH_rat_iff_riemannHypothesis
#print axioms CrossLabGRHBridge.formalConjecturesFullPlaneGRH_imp_riemannHypothesis
#print axioms CrossLabGRHBridge.star_inv_dirichletCharacter_apply
#print axioms CrossLabGRHBridge.LSeries_conj_inv_eq
#print axioms CrossLabGRHBridge.LFunction_conj_inv_eq
#print axioms CrossLabGRHBridge.primitive_LFunction_zero_iff_one_sub_conj
#print axioms CrossLabGRHBridge.liCayley_one_sub_conj
#print axioms CrossLabGRHBridge.norm_liCayley_eq_one_iff_re_eq_half
#print axioms CrossLabGRHBridge.one_lt_norm_liCayley_iff_re_lt_half
#print axioms CrossLabGRHBridge.norm_liCayley_lt_one_iff_half_lt_re
#print axioms CrossLabGRHBridge.exists_supercritical_liCayley_zero_of_ne_half
#print axioms CrossLabGRHBridge.sernauStripPrimitiveGRH_iff_liCayley_unitDisk
#print axioms CrossLabGRHBridge.exists_fcIsDedekindZeta_of_abelianFactorization
#print axioms CrossLabGRHBridge.fcExtendedRiemannHypothesis_iff_of_abelianFactorization
#print axioms CrossLabGRHBridge.alpogeNumberFieldERH_iff_of_abelianFactorization
#print axioms CrossLabGRHBridge.openaiNumberFieldERH_iff_of_abelianFactorization
#print axioms CrossLabGRHBridge.cyclotomicFC_ERH_iff_formalConjecturesFullPlaneGRH
#print axioms CrossLabGRHBridge.cyclotomicAlpoge_ERH_iff_formalConjecturesFullPlaneGRH
#print axioms CrossLabGRHBridge.cyclotomicOpenAI_ERH_iff_formalConjecturesFullPlaneGRH
#print axioms CrossLabGRHBridge.crossLabDirichletGRH_tfae
#print axioms CrossLabGRHBridge.exists_gt_forall_unitCircle_pow_re_gt_half
#print axioms CrossLabGRHBridge.finiteLiSum_nonneg_of_all_re_eq_half
#print axioms CrossLabGRHBridge.primitive_LFunction_finite_zeroSet_re_eq_half_iff_liSum_eventually_nonneg
