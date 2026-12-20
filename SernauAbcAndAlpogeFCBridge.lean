module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.Ring.Pointwise.Finset
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.ModelsWithJ
public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Set.Pairwise.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.NumberTheory.EllipticDivisibilitySequence
public import Mathlib.NumberTheory.FLT.Three
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Cross-Corpus Specification Equivalences & Implication Bridges: `lsernau/abc-lean`,
`AndrewVSutherland/alpoge-anon-claude`, and `google-deepmind/formal-conjectures`
(`SernauAbcAndAlpogeFCBridge.lean`)

Author: Tyler Wildberger
Toolchain: `leanprover/lean4:v4.36.0` · Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

Pinned Upstream Revisions Bridged:
* `lsernau/abc-lean` (`commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16`, `Statements.lean` &
  `src/Definitions/EllipticCurve/GaloisAction.lean`, pinned to the identical `v4.36.0` /
  Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` toolchain)
* `AndrewVSutherland/alpoge-anon-claude` (`statements/AbcInequalityRationals.lean`,
  `statements/ExtendedRiemannHypothesis.lean`, `statements/ErdosSzemeredi.lean`,
  `statements/SerreUniformityQuestion.lean`, and `further/statements/EllipticPrimitiveDivisors.lean`,
  consolidating and upgrading PRs `#1` and `#5` onto `v4.36.0` targeted imports)
* `google-deepmind/formal-conjectures` (`commit 836bc68103eb087a7f5c480da2d3be9f6392c6ff`:
  `Wikipedia/ABC.lean`, `Wikipedia/FermatCatalanConjecture.lean`, `Wikipedia/BealConjecture.lean`,
  `ErdosProblems/52.lean`, `ErdosProblems/936.lean`, `Millennium/RiemannHypothesis.lean`,
  `Wikipedia/ArtinPrimitiveRootsConjecture.lean`, `Paper/SerreUniformity.lean`, and
  `Wikipedia/EllipticDivisibilitySequence.lean`)

Every theorem compiles with targeted `Mathlib` submodule imports (`0` `sorry`, `0` `native_decide`,
`0` custom axioms, strictly within `[propext, Classical.choice, Quot.sound]`).
-/

@[expose] public section

set_option exponentiation.threshold 1024

open Filter
open scoped Function Pointwise Topology

/-! ## 1. Verbatim `google-deepmind/formal-conjectures` Target Specifications -/

namespace FC

namespace ABC

/-- Product of distinct prime factors (`FormalConjectures/Wikipedia/ABC.lean`). -/
def radical (n : ℕ) : ℕ := n.primeFactors.prod id

/-- Quality `q(a, b, c) = log c / log rad(abc)` (`FormalConjectures/Wikipedia/ABC.lean`). -/
noncomputable def quality (a b c : ℕ) : ℝ :=
  Real.log (c : ℝ) / Real.log (radical (a * b * c) : ℝ)

/-- `ABC.abc` (`FormalConjectures/Wikipedia/ABC.lean`). -/
def abc_statement : Prop := ∀ ε : ℝ, 0 < ε →
  {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
    a + b = c ∧ (radical (a * b * c) : ℝ) ^ (1 + ε) < (c : ℝ)}.Finite

/-- `ABC.abc.variants.lt_constant_mul` (`FormalConjectures/Wikipedia/ABC.lean`). -/
def lt_constant_mul_statement : Prop := ∀ ε : ℝ, 0 < ε → ∃ K : ℝ,
  ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c → ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    (c : ℝ) < K * (radical (a * b * c) : ℝ) ^ (1 + ε)

/-- `ABC.abc.variants.quality` (`FormalConjectures/Wikipedia/ABC.lean`). -/
def quality_statement : Prop := ∀ ε : ℝ, 0 < ε →
  {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
    a + b = c ∧ quality a b c > 1 + ε}.Finite

end ABC

namespace FermatCatalanConjecture

/-- `FermatCatalanSet'` (`FormalConjectures/Wikipedia/FermatCatalanConjecture.lean`). -/
def FermatCatalanSet' : Set (Fin 6 → ℕ) :=
  { f : Fin 6 → ℕ |
      (∀ i, 0 < f i) ∧
      (({0, 1, 2} : Set (Fin 6)).Pairwise (Nat.Coprime on f)) ∧
      (f 0) ^ (f 3) + (f 1) ^ (f 4) = (f 2) ^ (f 5) ∧
      ∑ i ∈ Finset.Icc 3 5, (1 / (f i : ℝ)) < 1 }

/-- `FermatCatalanSet` (`FormalConjectures/Wikipedia/FermatCatalanConjecture.lean`). -/
def FermatCatalanSet : Set (ℕ × ℕ × ℕ) :=
  (fun f => ((f 0) ^ (f 3), (f 1) ^ (f 4), (f 2) ^ (f 5))) '' FermatCatalanSet'

/-- `fermatCatalanConjecture` (`FormalConjectures/Wikipedia/FermatCatalanConjecture.lean`). -/
def fermatCatalanConjecture : Prop := FermatCatalanSet.Finite

/-- `darmon_granville_statement` (`FormalConjectures/Wikipedia/FermatCatalanConjecture.lean`). -/
def darmon_granville_statement : Prop :=
  ∀ (m n k : ℕ), 0 < m → 0 < n → 0 < k →
    (1 / (m : ℝ)) + 1 / (n : ℝ) + 1 / (k : ℝ) < 1 →
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ m + b ^ n = c ^ k ∧
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime}.Finite

end FermatCatalanConjecture

namespace BealConjecture

def bealConjecture : Prop := ∀ {A B C x y z : ℕ},
  A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < x → 2 < y → 2 < z →
  A ^ x + B ^ y = C ^ z → 1 < Finset.gcd {A, B, C} id

end BealConjecture

namespace Erdos52

/-- `Erdos52.erdos_52` (`FormalConjectures/ErdosProblems/52.lean`). -/
def erdos_52_statement : Prop := ∀ (ε : ℝ), 0 < ε → ε < 1 → ∃ (C : ℝ), 0 < C ∧ ∀ (A : Finset ℤ),
  (max (A + A).card (A * A).card : ℝ) ≥ C * (A.card : ℝ) ^ (2 - ε)

end Erdos52

namespace Nat

def Full (k : ℕ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p ^ k ∣ n

abbrev Powerful : ℕ → Prop := Full 2

end Nat

namespace Erdos936

def EventuallyNotPowerful (a : ℕ → ℕ) : Prop :=
  atTop.Eventually (fun n => ¬ FC.Nat.Powerful (a n))

def erdos_936_two_pow_add_one_statement : Prop := EventuallyNotPowerful (2 ^ · + 1)
def erdos_936_two_pow_sub_one_statement : Prop := EventuallyNotPowerful (2 ^ · - 1)
def erdos_936_factorial_add_one_statement : Prop := EventuallyNotPowerful (fun n => n.factorial + 1)
def erdos_936_factorial_sub_one_statement : Prop := EventuallyNotPowerful (fun n => n.factorial - 1)

end Erdos936

namespace Preliminaries

@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Set.Iio b).ncard / (A ∩ Set.Iio b).ncard

def HasDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (α : ℝ) (A : Set β := Set.univ) : Prop :=
  Tendsto (fun (b : β) => partialDensity S A b) atTop (𝓝 α)

def squarefreePart (n : ℕ) : ℕ := n.factorization.prod fun (p e : ℕ) ↦ p ^ (e % 2)

end Preliminaries

namespace ERH

def IsDedekindZeta (K : Type*) [Field K] [NumberField K] (Z : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ Z {1}ᶜ ∧ ∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta K s

def ExtendedRiemannHypothesis (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ Z : ℂ → ℂ, IsDedekindZeta K Z → ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re = 1 / 2

def extended_riemann_hypothesis_statement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ExtendedRiemannHypothesis K

end ERH

namespace ArtinPrimitiveRootsConjecture

open FC.ERH FC.Preliminaries

open Polynomial in
def HooleyHypothesis (a : ℤ) : Prop :=
  ∀ k : ℕ, Squarefree k →
    letI := NumberField.of_module_finite ℚ (X ^ k - C (a : ℚ)).SplittingField
    ExtendedRiemannHypothesis (X ^ k - C (a : ℚ)).SplittingField

abbrev S (a : ℤ) : Set ℕ :=
  {p : ℕ | p.Prime ∧ orderOf (a : ZMod p) = (p - 1 : ℕ)}

noncomputable def ArtinConstant : ℝ :=
  ∏' p : Nat.Primes, (1 - 1 / ((p : ℝ) * ((p : ℝ) - 1)))

noncomputable def powCorrectionFactor (m : ℕ) : ℝ :=
  ∏ p ∈ m.primeFactors, (p : ℝ) * ((p : ℝ) - 2) / ((p : ℝ) ^ 2 - (p : ℝ) - 1)

noncomputable def entanglementFactor (b : ℕ) (m : ℕ) : ℝ :=
  1 - (∏ p ∈ ((squarefreePart b).gcd m).primeFactors, 1 / (2 - (p : ℝ))) *
    (∏ p ∈ (squarefreePart b).primeFactors \ m.primeFactors, 1 / (1 + (p : ℝ) - (p : ℝ) ^ 2))

def parts_i_statement : Prop :=
  ∀ (a : ℤ), ¬IsSquare a → a ≠ -1 → ∃ x > 0, HasDensity (S a) x {p | p.Prime}

def conditional_parts_i_statement : Prop :=
  ∀ (a : ℤ), ¬IsSquare a → a ≠ -1 → HooleyHypothesis a → ∃ x > 0, HasDensity (S a) x {p | p.Prime}

def parts_ii_statement : Prop :=
  ∀ (a a_0 b : ℤ), a = a_0 * b ^ 2 → (∀ n m, m ≠ 1 → a ≠ n ^ m) → Squarefree a_0 →
    ¬a_0 ≡ 1 [ZMOD 4] → HasDensity (S a) ArtinConstant {p | p.Prime}

def conditional_parts_ii_statement : Prop :=
  ∀ (a a_0 b : ℤ), a = a_0 * b ^ 2 → (∀ n m, m ≠ 1 → a ≠ n ^ m) → Squarefree a_0 →
    ¬a_0 ≡ 1 [ZMOD 4] → HooleyHypothesis a → HasDensity (S a) ArtinConstant {p | p.Prime}

def power_not_modeq_one_statement : Prop :=
  ∀ (a m b : ℕ), a = b ^ m → (∀ u v, 1 < u → b ≠ v ^ u) → 1 < m → Odd m →
    ¬ squarefreePart b ≡ 1 [MOD 4] →
    HasDensity (S a) (ArtinConstant * powCorrectionFactor m) {p | p.Prime}

def conditional_power_not_modeq_one_statement : Prop :=
  ∀ (a m b : ℕ), a = b ^ m → (∀ u v, 1 < u → b ≠ v ^ u) → 1 < m → Odd m →
    ¬ squarefreePart b ≡ 1 [MOD 4] → HooleyHypothesis a →
    HasDensity (S a) (ArtinConstant * powCorrectionFactor m) {p | p.Prime}

def power_modeq_one_statement : Prop :=
  ∀ (a m b : ℕ), a = b ^ m → (∀ u v, 1 < u → b ≠ v ^ u) → 1 < m → Odd m →
    squarefreePart b ≡ 1 [MOD 4] →
    HasDensity (S a) (ArtinConstant * powCorrectionFactor m * entanglementFactor b m) {p | p.Prime}

def conditional_power_modeq_one_statement : Prop :=
  ∀ (a m b : ℕ), a = b ^ m → (∀ u v, 1 < u → b ≠ v ^ u) → 1 < m → Odd m →
    squarefreePart b ≡ 1 [MOD 4] → HooleyHypothesis a →
    HasDensity (S a) (ArtinConstant * powCorrectionFactor m * entanglementFactor b m) {p | p.Prime}

end ArtinPrimitiveRootsConjecture

namespace SerreUniformity

def cmJInvariants : Finset ℚ :=
  {0, 1728, -3375, 8000, -32768, 54000, 287496, -884736,
    -12288000, 16581375, -884736000, -147197952000, -262537412640768000}

open scoped Classical in
def HasFullTorsionAction (E : WeierstrassCurve ℚ) (p : ℕ) : Prop :=
  let T := AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ)
  ∀ f : T ≃+ T, ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
    ∀ P : T, WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom P.val = (f P).val

def serre_uniformity_statement : Prop :=
  ∃ C : ℕ, ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ cmJInvariants →
    ∀ p : ℕ, p.Prime → C < p → HasFullTorsionAction E p

end SerreUniformity

def IsPrimitivePrimeDivisor {α β : Type*} [NatCast α] [NatCast β] [Dvd β]
    (W : α → β) (n : ℕ) (p : ℕ) : Prop :=
  p.Prime ∧ (p : β) ∣ W n ∧ ∀ k : ℕ, 1 ≤ k → k < n → ¬ ((p : β) ∣ W k)

def HasPrimitivePrimeDivisor {α β : Type*} [NatCast α] [NatCast β] [Dvd β]
    (W : α → β) (n : ℕ) : Prop :=
  ∃ p : ℕ, IsPrimitivePrimeDivisor W n p

namespace EllipticDivisibilitySequence

def IsNonsingularEDS (W : ℤ → ℤ) : Prop :=
  IsEllipticDvdSequence W ∧
  W 1 = 1 ∧
  ∃ (E : WeierstrassCurve ℚ) (x y : ℚ),
    E.Δ ≠ 0 ∧ E.toAffine.Equation x y ∧
    ∀ n : ℤ, (W n : ℚ) = (E.ψ n).evalEval x y

def silverman_eds_primitive_prime_divisors_statement : Prop :=
  ∀ W : ℤ → ℤ,
    IsNonsingularEDS W →
    (∀ n : ℤ, n ≠ 0 → W n ≠ 0) →
    ∀ᶠ n in Filter.atTop, FC.HasPrimitivePrimeDivisor W n

end EllipticDivisibilitySequence

end FC

/-! ## 2. Verbatim `lsernau/abc-lean` (`Statements.lean` & `GaloisAction.lean`) Specifications -/

namespace SernauAbcLean

open scoped Classical AddSubgroup Finset

abbrev GeometricPoint {F : Type} [Field F] (W : WeierstrassCurve F) : Type :=
  (W.baseChange (AlgebraicClosure F)).toAffine.Point

noncomputable def galoisAction {F : Type} [Field F] (W : WeierstrassCurve F)
    (σ : Gal(AlgebraicClosure F/F)) :
    GeometricPoint W →+ GeometricPoint W :=
  WeierstrassCurve.Affine.Point.map (W' := W) (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F)

def HasComplexMultiplication {F : Type} [Field F] (W : WeierstrassCurve F) : Prop :=
  ∃ (σ : F →+* ℂ) (L : PeriodPair), L.g₂ = σ W.c₄ / 12 ∧ L.g₃ = σ W.c₆ / 216 ∧
    ∃ α : ℂ, (∀ n : ℤ, α ≠ n) ∧ ∀ ω ∈ L.lattice, α * ω ∈ L.lattice

namespace Statements

/-- `Statements.abc` (`lsernau/abc-lean/Statements.lean`, sha `37e5490fa1`). -/
def abc : Prop :=
  ∀ {ε : ℝ} (_hε : 0 < ε),
    ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
      (c : ℝ) ≤ K * ((UniqueFactorizationMonoid.radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε)

/-- `Statements.abc_explicit` (`lsernau/abc-lean/Statements.lean`, sha `37e5490fa1`). -/
def abc_explicit : Prop :=
  ∀ (n : ℕ) {a b c : ℕ} (_ha : 0 < a) (_hb : 0 < b) (_coprime : a.Coprime b)
    (_add_eq : a + b = c),
    (c : ℝ) ≤ Real.exp (2 ^ 2 ^ (12 * n + 89)) *
      ((UniqueFactorizationMonoid.radical (a * b * c) : ℕ) : ℝ) ^ (1 + 1 / ((n : ℝ) + 1))

/-- `Statements.abc_finite` (`lsernau/abc-lean/Statements.lean`, sha `37e5490fa1`). -/
def abc_finite : Prop :=
  ∀ {ε : ℝ} (_hε : 0 < ε),
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ a.Coprime b ∧ a + b = c ∧
      ((UniqueFactorizationMonoid.radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε) < (c : ℝ)}.Finite

/-- `Statements.fermat_catalan` (`lsernau/abc-lean/Statements.lean`, sha `37e5490fa1`). -/
def fermat_catalan : Prop :=
  {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ a.Coprime b ∧ a + b = c ∧
      ∃ x y z p q r : ℕ, 0 < p ∧ 0 < q ∧ 0 < r ∧ (1 / (p : ℚ) + 1 / (q : ℚ) + 1 / (r : ℚ)) < 1 ∧
        a = x ^ p ∧ b = y ^ q ∧ c = z ^ r}.Finite

/-- `Statements.erdos_szemeredi` (`lsernau/abc-lean/Statements.lean`, sha `37e5490fa1`). -/
def erdos_szemeredi : Prop :=
  ∀ {ε : ℝ} (_hε : 0 < ε),
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℤ, A.Nonempty →
      c * (#A : ℝ) ^ (2 - ε) ≤ (max #(A + A) #(A * A) : ℕ)

/-- `Statements.extendedRiemannHypothesis` (`lsernau/abc-lean/Statements.lean`, sha `37e5490fa1`). -/
def extendedRiemannHypothesis : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] {ζ : ℂ → ℂ}
    (_differentiable : DifferentiableOn ℂ ζ {1}ᶜ)
    (_eq : ∀ s : ℂ, 1 < s.re → ζ s = NumberField.dedekindZeta K s) {s : ℂ}
    (_zero : ζ s = 0) (_pos : 0 < s.re) (_lt_one : s.re < 1),
    s.re = 1 / 2

/-- `Statements.extendedRiemannHypothesis_entire` (`lsernau/abc-lean/Statements.lean`, sha `37e5490fa1`). -/
def extendedRiemannHypothesis_entire : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧ (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * NumberField.dedekindZeta K s) ∧
      ∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2

/-- `Statements.serre_uniformity_rat` (`lsernau/abc-lean/Statements.lean`, sha `37e5490fa1`). -/
def serre_uniformity_rat : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (_not_cm : ¬HasComplexMultiplication E) {p : ℕ} (_prime : p.Prime) (_large : 2 ^ 2 ^ 145 < p)
    (φ : AddAut ((GeometricPoint E)[(p : ℤ)])),
    ∃ σ : Gal(AlgebraicClosure ℚ/ℚ), ∀ P, galoisAction E σ P.1 = φ P

end Statements

end SernauAbcLean

/-! ## 3. Verbatim `AndrewVSutherland/alpoge-anon-claude` Headline & Further Statements -/

namespace AlpogeStatements

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

def naturalRadical (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

def NaturalInequalityAt (ε K : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    (c : ℝ) ≤ K * (naturalRadical (a * b * c) : ℝ) ^ (1 + ε)

/-- `statements/AbcInequalityRationals.lean` (`sha256 3272d992...`). -/
def AbcInequalityRationalsStatement : Prop :=
  ∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (tower 3 (12 * n + 90) : ℕ)

/-- `statements/ExtendedRiemannHypothesis.lean` (`sha256 babfb014...`). -/
def ExtendedRiemannHypothesisStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
      (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * NumberField.dedekindZeta F s) ∧
      (∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2)

namespace ErdosSzemeredi

open Finset Module
open scoped Classical

noncomputable def sums {F : Type} [AddCommMonoid F] (h : ℕ) (A : Finset F) : Finset F :=
  (Fintype.piFinset fun _ : Fin h => A).image fun x => ∑ i, x i

noncomputable def prods {F : Type} [CommMonoid F] (h : ℕ) (A : Finset F) : Finset F :=
  (Fintype.piFinset fun _ : Fin h => A).image fun x => ∏ i, x i

def SumProductWith (N₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d n : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ (A B C : Finset F) (N : ℕ), A.Nonempty → B.Nonempty → C.Nonempty →
      (0 : F) ∉ A → (0 : F) ∉ C → #A ≤ N → #B ≤ N → #C ≤ N → N₀ d n ≤ N →
      (#A * #B : ℝ) * (N : ℝ) ^ (-(1 / ((n : ℝ) + 1))) < #(A + B) ∨
        (#A * #C : ℝ) * (N : ℝ) ^ (-(1 / ((n : ℝ) + 1))) < #(A * C)

def ManyFoldWith (c : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ h d n : ℕ, 2 ≤ h → ∀ (F : Type) [Field F] [NumberField F],
    finrank ℚ F ≤ d → ∀ A : Finset F, A.Nonempty →
      (#A : ℝ) ^ ((h : ℝ) - 1 / ((n : ℝ) + 1)) ≤
        (c h d n : ℝ) * max (#(sums h A) : ℝ) (#(prods h A) : ℝ)

def ThreeSets : Prop := SumProductWith fun d n => tower 9 (10 ^ 9 * (n + 1) ^ 2 + d)
def ManyTerms : Prop := ManyFoldWith fun h d n => tower 9 (10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d + 1)

/-- `statements/ErdosSzemeredi.lean` (`sha256 2d5088de...`). -/
def Statement : Prop := ThreeSets ∧ ManyTerms

end ErdosSzemeredi

namespace SerreUniformityQuestion

open WeierstrassCurve Matrix
open scoped Classical MatrixGroups

abbrev Points {F : Type} [Field F] (W : WeierstrassCurve F) :=
  (W.baseChange (AlgebraicClosure F)).toAffine.Point

noncomputable def arithmeticAction {F : Type} [Field F] (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    Points W →+ Points W :=
  Affine.Point.map (W' := W) (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F)

def WithoutComplexMultiplication {F : Type} [Field F] (W : WeierstrassCurve F) : Prop :=
  ∀ (σ : F →+* ℂ) (L : PeriodPair),
    L.g₂ = (W.map σ).c₄ / 12 ∧ L.g₃ = (W.map σ).c₆ / 216 →
    ∀ α : ℂ, (∀ ω ∈ L.lattice, α * ω ∈ L.lattice) → ∃ n : ℤ, α = n

def Full {F : Type} [Field F] (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ e : (Fin 2 → ZMod p) →+ Points W, Function.Injective e ∧ (∀ T, p • T = 0 → T ∈ e.range) ∧
    ∀ g : GL (Fin 2) (ZMod p), ∃ σ, ∀ v, arithmeticAction W σ (e v) = e (g.1 *ᵥ v)

def SerreUniformityRatAbove (B : ℕ) : Prop :=
  ∀ (W : WeierstrassCurve ℚ) (p : ℕ), W.Δ ≠ 0 →
    WithoutComplexMultiplication W →
    p.Prime → B < p → Full W p

end SerreUniformityQuestion

namespace EllipticPrimitiveDivisors

def shortWeierstrass (A B : ℤ) : WeierstrassCurve ℚ := ⟨0, 0, 0, A, B⟩

def negCubicDiscr (A B : ℤ) : ℤ := 4 * A ^ 3 + 27 * B ^ 2

abbrev ShortWeierstrassPoint (A B : ℤ) : Type := (shortWeierstrass A B).toAffine.Point

def IsScalingMinimal (x y : ℤ) : Prop := ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ 4 ∣ x ∧ (p : ℤ) ^ 6 ∣ y)

def xDen {A B : ℤ} : ShortWeierstrassPoint A B → ℕ
  | .zero => 0
  | .some x _ _ => x.den

def EllipticPrimitiveDivisorBound (N : ℕ) : Prop :=
  ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → IsScalingMinimal A B → ∀ P : ShortWeierstrassPoint A B,
    ¬ IsOfFinAddOrder P → ∀ n : ℕ, N ≤ n → ∃ p : ℕ, p.Prime ∧ p ∣ xDen (n • P) ∧
      ∀ m : ℕ, 0 < m → m < n → ¬ p ∣ xDen (m • P)

end EllipticPrimitiveDivisors

end AlpogeStatements

/-! ## 4. Kernel-Verified Cross-Corpus Equivalences & Implication Bridges -/

namespace SernauAbcAndAlpogeFCBridge

open SernauAbcLean AlpogeStatements

/-! ### 4A. `abc` Conjecture Two-Way Equivalences (`lsernau/abc-lean` ↔ `FormalConjectures`) -/

/-- Mathlib's `UniqueFactorizationMonoid.radical` on `ℕ` agrees identically with
`FC.ABC.radical` across all `n : ℕ` (including `n = 0`, where both equal `1`). -/
theorem mathlib_radical_eq_fc_radical (n : ℕ) :
    UniqueFactorizationMonoid.radical n = FC.ABC.radical n := by
  simpa [FC.ABC.radical] using Nat.radical_eq_prod_primeFactors (n := n)

private lemma mathlib_radical_eq_alpoge_radical (n : ℕ) :
    UniqueFactorizationMonoid.radical n = naturalRadical n := by
  simpa [naturalRadical] using Nat.radical_eq_prod_primeFactors (n := n)

/-- Under `0 < a`, `0 < b`, and `a + b = c`, binary coprimality `a.Coprime b` is equivalent to
setwise pairwise coprimality `({a, b, c} : Set ℕ).Pairwise Nat.Coprime` (including the `(1, 1, 2)`
case where `{1, 1, 2} = {1, 2}`). -/
theorem coprime_iff_pairwise_coprime_of_add_eq {a b c : ℕ}
    (ha : 0 < a) (_hb : 0 < b) (hsum : a + b = c) :
    a.Coprime b ↔ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime := by
  subst hsum
  constructor
  · intro h
    have hac : a.Coprime (a + b) := Nat.coprime_self_add_right.mpr h
    have hbc : b.Coprime (a + b) := by
      rw [add_comm]
      exact Nat.coprime_self_add_right.mpr h.symm
    intro x hx y hy hxy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact absurd rfl hxy | exact h | exact h.symm | exact hac | exact hac.symm
            | exact hbc | exact hbc.symm
  · intro hpw
    by_cases hab : a = b
    · subst hab
      have hne : a ≠ a + a := by omega
      have hac : a.Coprime (a + a) := hpw (by simp) (by simp) hne
      have haa : a.Coprime a := Nat.coprime_self_add_right.mp hac
      exact haa
    · exact hpw (by simp) (by simp) hab

/-- **Two-way `abc` finiteness equivalence:** `SernauAbcLean.Statements.abc_finite` is logically
equivalent to `FC.ABC.abc_statement`. -/
theorem sernau_abc_finite_iff_fc_abc :
    SernauAbcLean.Statements.abc_finite ↔ FC.ABC.abc_statement := by
  have hset : ∀ ε : ℝ,
      {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ a.Coprime b ∧ a + b = c ∧
        ((UniqueFactorizationMonoid.radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε) < (c : ℝ)} =
      {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
        a + b = c ∧ (FC.ABC.radical (a * b * c) : ℝ) ^ (1 + ε) < (c : ℝ)} := by
    intro ε
    ext ⟨a, b, c⟩
    simp only [Set.mem_ofPred_eq, mathlib_radical_eq_fc_radical]
    constructor
    · rintro ⟨ha, hb, hcop, hsum, hlt⟩
      exact ⟨ha, hb, by omega, (coprime_iff_pairwise_coprime_of_add_eq ha hb hsum).mp hcop, hsum, hlt⟩
    · rintro ⟨ha, hb, _hc, hpw, hsum, hlt⟩
      exact ⟨ha, hb, (coprime_iff_pairwise_coprime_of_add_eq ha hb hsum).mpr hpw, hsum, hlt⟩
  constructor
  · intro h ε hε
    rw [← hset ε]
    exact h hε
  · intro h ε hε
    rw [hset ε]
    exact h ε hε

/-- **Two-way `abc` constant-multiplier equivalence:** `SernauAbcLean.Statements.abc` (`≤ K`) is
logically equivalent to `FC.ABC.lt_constant_mul_statement` (`< K`). -/
theorem sernau_abc_iff_fc_lt_constant_mul :
    SernauAbcLean.Statements.abc ↔ FC.ABC.lt_constant_mul_statement := by
  constructor
  · intro h ε hε
    obtain ⟨K, hK⟩ := h hε
    refine ⟨max K 0 + 1, ?_⟩
    intro a b c ha hb _hc hpw hsum
    have hcop : a.Coprime b := (coprime_iff_pairwise_coprime_of_add_eq ha hb hsum).mpr hpw
    have hle := hK a b c ha hb hcop hsum
    rw [mathlib_radical_eq_fc_radical] at hle
    have hrad_pos : (0 : ℝ) < (FC.ABC.radical (a * b * c) : ℝ) ^ (1 + ε) := by
      have hpos : 0 < FC.ABC.radical (a * b * c) := by
        rw [← mathlib_radical_eq_fc_radical]
        exact Nat.radical_pos _
      exact Real.rpow_pos_of_pos (by exact_mod_cast hpos) _
    have hK_lt : K < max K 0 + 1 := by linarith [le_max_left K 0]
    calc (c : ℝ) ≤ K * (FC.ABC.radical (a * b * c) : ℝ) ^ (1 + ε) := hle
      _ ≤ max K 0 * (FC.ABC.radical (a * b * c) : ℝ) ^ (1 + ε) :=
          mul_le_mul_of_nonneg_right (le_max_left K 0) hrad_pos.le
      _ < (max K 0 + 1) * (FC.ABC.radical (a * b * c) : ℝ) ^ (1 + ε) :=
          mul_lt_mul_of_pos_right (by linarith) hrad_pos
  · intro h ε hε
    obtain ⟨K, hK⟩ := h ε hε
    refine ⟨K, ?_⟩
    intro a b c ha hb hcop hsum
    have hc : 0 < c := by omega
    have hpw := (coprime_iff_pairwise_coprime_of_add_eq ha hb hsum).mp hcop
    have hlt := hK a b c ha hb hc hpw hsum
    rw [← mathlib_radical_eq_fc_radical] at hlt
    exact hlt.le

/-- **Two-way `FormalConjectures` `abc` vs. `quality` equivalence:** `FC.ABC.abc_statement` is
logically equivalent to `FC.ABC.quality_statement`. -/
theorem fc_abc_iff_fc_quality :
    FC.ABC.abc_statement ↔ FC.ABC.quality_statement := by
  have hset : ∀ ε : ℝ, 0 < ε →
      {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
        a + b = c ∧ (FC.ABC.radical (a * b * c) : ℝ) ^ (1 + ε) < (c : ℝ)} =
      {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
        a + b = c ∧ FC.ABC.quality a b c > 1 + ε} := by
    intro ε _hε
    ext ⟨a, b, c⟩
    simp only [Set.mem_ofPred_eq, FC.ABC.quality, gt_iff_lt]
    constructor
    · rintro ⟨ha, hb, hc, hpw, hsum, hlt⟩
      refine ⟨ha, hb, hc, hpw, hsum, ?_⟩
      have habc_ge2 : 2 ≤ a * b * c := by
        have hc2 : 2 ≤ c := by omega
        have hab1 : 1 ≤ a * b := Nat.mul_pos ha hb
        nlinarith
      have hrad_ge2 : 2 ≤ FC.ABC.radical (a * b * c) := by
        rw [← mathlib_radical_eq_fc_radical]
        exact Nat.two_le_radical_iff.mpr habc_ge2
      have hrad_gt1 : (1 : ℝ) < (FC.ABC.radical (a * b * c) : ℝ) := by
        have : 1 < FC.ABC.radical (a * b * c) := by omega
        exact_mod_cast this
      have hrad_pos : (0 : ℝ) < (FC.ABC.radical (a * b * c) : ℝ) := by linarith
      have hlog_rad_pos : 0 < Real.log (FC.ABC.radical (a * b * c) : ℝ) := Real.log_pos hrad_gt1
      rw [lt_div_iff₀ hlog_rad_pos, ← Real.log_rpow hrad_pos]
      exact Real.log_lt_log (Real.rpow_pos_of_pos hrad_pos _) hlt
    · rintro ⟨ha, hb, hc, hpw, hsum, hq⟩
      refine ⟨ha, hb, hc, hpw, hsum, ?_⟩
      have habc_ge2 : 2 ≤ a * b * c := by
        have hc2 : 2 ≤ c := by omega
        have hab1 : 1 ≤ a * b := Nat.mul_pos ha hb
        nlinarith
      have hrad_ge2 : 2 ≤ FC.ABC.radical (a * b * c) := by
        rw [← mathlib_radical_eq_fc_radical]
        exact Nat.two_le_radical_iff.mpr habc_ge2
      have hrad_gt1 : (1 : ℝ) < (FC.ABC.radical (a * b * c) : ℝ) := by
        have : 1 < FC.ABC.radical (a * b * c) := by omega
        exact_mod_cast this
      have hrad_pos : (0 : ℝ) < (FC.ABC.radical (a * b * c) : ℝ) := by linarith
      have hlog_rad_pos : 0 < Real.log (FC.ABC.radical (a * b * c) : ℝ) := Real.log_pos hrad_gt1
      rw [lt_div_iff₀ hlog_rad_pos, ← Real.log_rpow hrad_pos] at hq
      have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
      exact (Real.log_lt_log_iff (Real.rpow_pos_of_pos hrad_pos _) hc_pos).mp hq
  constructor
  · intro h ε hε
    rw [← hset ε hε]
    exact h ε hε
  · intro h ε hε
    rw [hset ε hε]
    exact h ε hε

/-- `SernauAbcLean.Statements.abc_explicit` implies `SernauAbcLean.Statements.abc`. -/
theorem sernau_abc_explicit_imp_sernau_abc (hExp : SernauAbcLean.Statements.abc_explicit) :
    SernauAbcLean.Statements.abc := by
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨Real.exp (2 ^ 2 ^ (12 * n + 89)), ?_⟩
  intro a b c ha hb hcop hsum
  have h1 := hExp n ha hb hcop hsum
  have hrad_ge1 : (1 : ℝ) ≤ ((UniqueFactorizationMonoid.radical (a * b * c) : ℕ) : ℝ) := by
    exact_mod_cast Nat.radical_pos (a * b * c)
  have hexp_le : (1 : ℝ) + 1 / ((n : ℝ) + 1) ≤ 1 + ε := by linarith
  have hrpow := Real.rpow_le_rpow_of_exponent_le hrad_ge1 hexp_le
  exact h1.trans (mul_le_mul_of_nonneg_left hrpow (Real.exp_pos _).le)

/-- `AlpogeStatements.AbcInequalityRationalsStatement` implies `SernauAbcLean.Statements.abc`. -/
theorem alpoge_abcInequalityRationals_imp_sernau_abc
    (hAlp : AbcInequalityRationalsStatement) :
    SernauAbcLean.Statements.abc := by
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨(tower 3 (12 * n + 90) : ℝ), ?_⟩
  intro a b c ha hb hcop hsum
  have h1 := hAlp n a b c ha hb hcop hsum
  rw [← mathlib_radical_eq_alpoge_radical] at h1
  have hrad_ge1 : (1 : ℝ) ≤ ((UniqueFactorizationMonoid.radical (a * b * c) : ℕ) : ℝ) := by
    exact_mod_cast Nat.radical_pos (a * b * c)
  have hexp_le : (1 : ℝ) + 1 / ((n : ℝ) + 1) ≤ 1 + ε := by linarith
  have hrpow := Real.rpow_le_rpow_of_exponent_le hrad_ge1 hexp_le
  exact h1.trans (mul_le_mul_of_nonneg_left hrpow (Nat.cast_nonneg _))

/-! ### 4B. Fermat–Catalan, Hurwitz `41/42`, Darmon–Granville & Effective Beal -/

def explicitBoundAt (T : ℕ) : ℕ := T ^ 903

abbrev explicitBound : ℕ := explicitBoundAt (tower 3 (12 * 42 + 90))

private lemma inv_nat_le_of_le {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    (1 / (b : ℝ)) ≤ 1 / (a : ℝ) :=
  one_div_le_one_div_of_le (by exact_mod_cast ha) (by exact_mod_cast hab)

private lemma hurwitz_two {x y : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y)
    (h : (1 / 2 : ℝ) + 1 / (x : ℝ) + 1 / (y : ℝ) < 1) :
    (1 / 2 : ℝ) + 1 / (x : ℝ) + 1 / (y : ℝ) ≤ 41 / 42 := by
  have hx3 : 3 ≤ x := by
    by_contra hlt
    have hx2 : x = 2 := by omega
    subst hx2
    have hypos : (0 : ℝ) < (y : ℝ)⁻¹ := by positivity
    norm_num at h
    linarith
  have hy3 : 3 ≤ y := by
    by_contra hlt
    have hy2 : y = 2 := by omega
    subst hy2
    have hxpos : (0 : ℝ) < (x : ℝ)⁻¹ := by positivity
    norm_num at h
    linarith
  by_cases hx_eq : x = 3
  · subst hx_eq
    have hy7 : 7 ≤ y := by
      by_contra hlt
      have hy6 : y ≤ 6 := by omega
      have hle := inv_nat_le_of_le (by omega : 0 < y) hy6
      simp only [one_div] at h hle
      norm_num at h hle
      linarith
    have hle := inv_nat_le_of_le (by decide : 0 < 7) hy7
    simp only [one_div] at hle ⊢
    norm_num at hle ⊢
    linarith
  · by_cases hy_eq : y = 3
    · subst hy_eq
      have hx7 : 7 ≤ x := by
        by_contra hlt
        have hx6 : x ≤ 6 := by omega
        have hle := inv_nat_le_of_le (by omega : 0 < x) hx6
        simp only [one_div] at h hle
        norm_num at h hle
        linarith
      have hle := inv_nat_le_of_le (by decide : 0 < 7) hx7
      simp only [one_div] at hle ⊢
      norm_num at hle ⊢
      linarith
    · have hx4 : 4 ≤ x := by omega
      have hy4 : 4 ≤ y := by omega
      by_cases hboth4 : x = 4 ∧ y = 4
      · rcases hboth4 with ⟨rfl, rfl⟩
        norm_num at h
      · by_cases hx4_eq : x = 4
        · subst hx4_eq
          have hy5 : 5 ≤ y := by omega
          have hle := inv_nat_le_of_le (by decide : 0 < 5) hy5
          simp only [one_div] at hle ⊢
          norm_num at hle ⊢
          linarith
        · have hx5 : 5 ≤ x := by omega
          have hle1 := inv_nat_le_of_le (by decide : 0 < 5) hx5
          have hle2 := inv_nat_le_of_le (by decide : 0 < 4) hy4
          simp only [one_div] at hle1 hle2 ⊢
          norm_num at hle1 hle2 ⊢
          linarith

/-- **Hurwitz's Exponent Gap (`41 / 42`)**: `0 < m, n, k` with `1/m + 1/n + 1/k < 1` forces
`1/m + 1/n + 1/k ≤ 41/42`. -/
theorem hurwitz_reciprocal_sum_le {m n k : ℕ} (hm : 0 < m) (hn : 0 < n) (hk : 0 < k)
    (h : (1 / (m : ℝ)) + 1 / (n : ℝ) + 1 / (k : ℝ) < 1) :
    (1 / (m : ℝ)) + 1 / (n : ℝ) + 1 / (k : ℝ) ≤ 41 / 42 := by
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have hm1 : m = 1 := by omega
    subst hm1
    have hnpos : (0 : ℝ) < (n : ℝ)⁻¹ := by positivity
    have hkpos : (0 : ℝ) < (k : ℝ)⁻¹ := by positivity
    norm_num at h
    linarith
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hn1 : n = 1 := by omega
    subst hn1
    have hmpos : (0 : ℝ) < (m : ℝ)⁻¹ := by positivity
    have hkpos : (0 : ℝ) < (k : ℝ)⁻¹ := by positivity
    norm_num at h
    linarith
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hk1 : k = 1 := by omega
    subst hk1
    have hmpos : (0 : ℝ) < (m : ℝ)⁻¹ := by positivity
    have hnpos : (0 : ℝ) < (n : ℝ)⁻¹ := by positivity
    norm_num at h
    linarith
  by_cases hm_eq : m = 2
  · subst hm_eq
    exact hurwitz_two hn2 hk2 h
  · by_cases hn_eq : n = 2
    · subst hn_eq
      have h' : (1 / 2 : ℝ) + 1 / (m : ℝ) + 1 / (k : ℝ) < 1 := by linarith
      have hle := hurwitz_two hm2 hk2 h'
      linarith
    · by_cases hk_eq : k = 2
      · subst hk_eq
        have h' : (1 / 2 : ℝ) + 1 / (m : ℝ) + 1 / (n : ℝ) < 1 := by linarith
        have hle := hurwitz_two hm2 hn2 h'
        linarith
      · have hm3 : 3 ≤ m := by omega
        have hn3 : 3 ≤ n := by omega
        have hk3 : 3 ≤ k := by omega
        by_cases hall3 : m = 3 ∧ n = 3 ∧ k = 3
        · rcases hall3 with ⟨rfl, rfl, rfl⟩
          norm_num at h
        · by_cases hm3_eq : m = 3
          · subst hm3_eq
            by_cases hn3_eq : n = 3
            · subst hn3_eq
              have hk4 : 4 ≤ k := by omega
              have hle := inv_nat_le_of_le (by decide : 0 < 4) hk4
              simp only [one_div] at hle ⊢
              norm_num at hle ⊢
              linarith
            · have hn4 : 4 ≤ n := by omega
              have hle1 := inv_nat_le_of_le (by decide : 0 < 4) hn4
              have hle2 := inv_nat_le_of_le (by decide : 0 < 3) hk3
              simp only [one_div] at hle1 hle2 ⊢
              norm_num at hle1 hle2 ⊢
              linarith
          · have hm4 : 4 ≤ m := by omega
            have hle1 := inv_nat_le_of_le (by decide : 0 < 4) hm4
            have hle2 := inv_nat_le_of_le (by decide : 0 < 3) hn3
            have hle3 := inv_nat_le_of_le (by decide : 0 < 3) hk3
            simp only [one_div] at hle1 hle2 hle3 ⊢
            norm_num at hle1 hle2 hle3 ⊢
            linarith

private lemma sum_Icc_fin6_eq (f : Fin 6 → ℕ) :
    (∑ i ∈ Finset.Icc (3 : Fin 6) 5, (1 / (f i : ℝ))) =
      (1 / (f 3 : ℝ)) + 1 / (f 4 : ℝ) + 1 / (f 5 : ℝ) := by
  have hIcc : (Finset.Icc (3 : Fin 6) 5) = {3, 4, 5} := by decide
  rw [hIcc]
  simp only [Finset.sum_insert (by decide : (3 : Fin 6) ∉ ({4, 5} : Finset (Fin 6))),
    Finset.sum_insert (by decide : (4 : Fin 6) ∉ ({5} : Finset (Fin 6))),
    Finset.sum_singleton, add_assoc]

private lemma coprime_of_pow_coprime {x y p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (h : Nat.Coprime (x ^ p) (y ^ q)) : Nat.Coprime x y := by
  apply Nat.coprime_iff_gcd_eq_one.mpr
  have hdvd_xp : Nat.gcd x y ∣ x ^ p := dvd_trans (Nat.gcd_dvd_left x y) (dvd_pow_self x hp.ne')
  have hdvd_yq : Nat.gcd x y ∣ y ^ q := dvd_trans (Nat.gcd_dvd_right x y) (dvd_pow_self y hq.ne')
  exact Nat.eq_one_of_dvd_coprimes h hdvd_xp hdvd_yq

/-- **Two-way Fermat–Catalan equivalence:** `SernauAbcLean.Statements.fermat_catalan` (`ℚ`
reciprocal sum, `a.Coprime b`, existential 6-tuple) is logically equivalent to
`FC.FermatCatalanConjecture.fermatCatalanConjecture` (`ℝ` sum over `Finset.Icc 3 5`,
`Fin 6 → ℕ` image, pairwise coprime bases). -/
theorem sernau_fermat_catalan_iff_fc_fermat_catalan :
    SernauAbcLean.Statements.fermat_catalan ↔
      FC.FermatCatalanConjecture.fermatCatalanConjecture := by
  have hset :
      {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ a.Coprime b ∧ a + b = c ∧
        ∃ x y z p q r : ℕ, 0 < p ∧ 0 < q ∧ 0 < r ∧
          (1 / (p : ℚ) + 1 / (q : ℚ) + 1 / (r : ℚ)) < 1 ∧
          a = x ^ p ∧ b = y ^ q ∧ c = z ^ r} =
      FC.FermatCatalanConjecture.FermatCatalanSet := by
    ext ⟨a, b, c⟩
    simp only [Set.mem_ofPred_eq, FC.FermatCatalanConjecture.FermatCatalanSet,
      FC.FermatCatalanConjecture.FermatCatalanSet', Set.mem_image]
    constructor
    · rintro ⟨ha, hb, hcop, hsum, x, y, z, p, q, r, hp, hq, hr, hrat, rfl, rfl, rfl⟩
      have hx : 0 < x := by
        rcases Nat.eq_zero_or_pos x with rfl | hx
        · simp [zero_pow hp.ne'] at ha
        · exact hx
      have hy : 0 < y := by
        rcases Nat.eq_zero_or_pos y with rfl | hy
        · simp [zero_pow hq.ne'] at hb
        · exact hy
      have hz : 0 < z := by
        rcases Nat.eq_zero_or_pos z with rfl | hz
        · simp [zero_pow hr.ne'] at hsum; omega
        · exact hz
      have hxy : Nat.Coprime x y := coprime_of_pow_coprime hp hq hcop
      have hac : Nat.Coprime (x ^ p) (z ^ r) := by
        rw [← hsum]
        exact Nat.coprime_self_add_right.mpr hcop
      have hbc : Nat.Coprime (y ^ q) (z ^ r) := by
        rw [← hsum, add_comm]
        exact Nat.coprime_self_add_right.mpr hcop.symm
      have hxz : Nat.Coprime x z := coprime_of_pow_coprime hp hr hac
      have hyz : Nat.Coprime y z := coprime_of_pow_coprime hq hr hbc
      let f : Fin 6 → ℕ := ![x, y, z, p, q, r]
      refine ⟨f, ⟨?_, ?_, by simpa [f] using hsum, ?_⟩, rfl⟩
      · intro i
        fin_cases i <;> simpa [f]
      · intro i hi j hj hij
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
        rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
        · exact absurd rfl hij
        · simpa [f, Function.onFun] using hxy
        · simpa [f, Function.onFun] using hxz
        · simpa [f, Function.onFun] using hxy.symm
        · exact absurd rfl hij
        · simpa [f, Function.onFun] using hyz
        · simpa [f, Function.onFun] using hxz.symm
        · simpa [f, Function.onFun] using hyz.symm
        · exact absurd rfl hij
      · rw [sum_Icc_fin6_eq]
        have hreal : ((1 / (p : ℚ) + 1 / (q : ℚ) + 1 / (r : ℚ) : ℚ) : ℝ) < (1 : ℝ) := by
          exact_mod_cast hrat
        simpa [f] using hreal
    · rintro ⟨f, ⟨hpos, hpw, heq, hexp⟩, hprod⟩
      rcases Prod.mk.inj hprod with ⟨rfl, hprod2⟩
      rcases Prod.mk.inj hprod2 with ⟨rfl, rfl⟩
      have hxy : Nat.Coprime (f 0) (f 1) := hpw (by simp) (by simp) (by decide)
      refine ⟨pow_pos (hpos 0) _, pow_pos (hpos 1) _, (hxy.pow_left _).pow_right _, heq,
        f 0, f 1, f 2, f 3, f 4, f 5, hpos 3, hpos 4, hpos 5, ?_, rfl, rfl, rfl⟩
      rw [sum_Icc_fin6_eq] at hexp
      have hcast : ((1 / (f 3 : ℚ) + 1 / (f 4 : ℚ) + 1 / (f 5 : ℚ) : ℚ) : ℝ) < ((1 : ℚ) : ℝ) := by
        push_cast
        exact hexp
      exact Rat.cast_lt.mp hcast
  unfold SernauAbcLean.Statements.fermat_catalan FC.FermatCatalanConjecture.fermatCatalanConjecture
  rw [hset]

private lemma naturalRadical_pow_mul_le {a b c m n k : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    naturalRadical (a ^ m * b ^ n * c ^ k) ≤ a * b * c := by
  have hM : 0 < a * b * c := Nat.mul_pos (Nat.mul_pos ha hb) hc
  have hsub : (a ^ m * b ^ n * c ^ k).primeFactors ⊆ (a * b * c).primeFactors := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp ⊢
    refine ⟨hp.1, ?_, hM.ne'⟩
    rcases (Nat.Prime.dvd_mul hp.1).1 hp.2.1 with h1 | h1
    · rcases (Nat.Prime.dvd_mul hp.1).1 h1 with h2 | h2
      · exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (hp.1.dvd_of_dvd_pow h2) b) c
      · exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (hp.1.dvd_of_dvd_pow h2) a) c
    · exact Dvd.dvd.mul_left (hp.1.dvd_of_dvd_pow h1) (a * b)
  unfold naturalRadical
  exact Nat.le_of_dvd hM
    (dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub) (Nat.prod_primeFactors_dvd _))

private lemma base_le_rpow_of_pow_le {a m C : ℕ} (hm : 0 < m) (h : a ^ m ≤ C) :
    (a : ℝ) ≤ (C : ℝ) ^ (1 / (m : ℝ)) := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hpow : (a : ℝ) ^ m ≤ (C : ℝ) := by exact_mod_cast h
  have h1 : ((a : ℝ) ^ m) ^ (1 / (m : ℝ)) ≤ (C : ℝ) ^ (1 / (m : ℝ)) :=
    Real.rpow_le_rpow (by positivity) hpow (by positivity)
  have h2 : ((a : ℝ) ^ m) ^ (1 / (m : ℝ)) = (a : ℝ) := by
    rw [← Real.rpow_natCast (a : ℝ) m, ← Real.rpow_mul (Nat.cast_nonneg a),
      mul_one_div_cancel hmR, Real.rpow_one]
  rwa [h2] at h1

private theorem rpow_le_of_naturalInequality_43 {K : ℝ} (hK0 : 0 ≤ K)
    (habc : NaturalInequalityAt (1 / 43) K)
    {a b c m n k : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hm : 0 < m) (hn : 0 < n) (hk : 0 < k)
    (hcop : Nat.Coprime a b) (heq : a ^ m + b ^ n = c ^ k)
    (hexp : (1 / (m : ℝ)) + 1 / (n : ℝ) + 1 / (k : ℝ) < 1) :
    ((c ^ k : ℕ) : ℝ) ^ (1 / 903 : ℝ) ≤ K := by
  set A := a ^ m
  set B := b ^ n
  set C := c ^ k
  have hA : 0 < A := pow_pos ha m
  have hB : 0 < B := pow_pos hb n
  have hC : 0 < C := pow_pos hc k
  have hCR_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
  have hCR_one : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
  have hcopAB : Nat.Coprime A B := (hcop.pow_left m).pow_right n
  have hhur := hurwitz_reciprocal_sum_le hm hn hk hexp
  have haC : (a : ℝ) ≤ (C : ℝ) ^ (1 / (m : ℝ)) :=
    base_le_rpow_of_pow_le hm (by omega : A ≤ C)
  have hbC : (b : ℝ) ≤ (C : ℝ) ^ (1 / (n : ℝ)) :=
    base_le_rpow_of_pow_le hn (by omega : B ≤ C)
  have hcC : (c : ℝ) ≤ (C : ℝ) ^ (1 / (k : ℝ)) :=
    base_le_rpow_of_pow_le hk (le_rfl : C ≤ C)
  have habc_prod : (a : ℝ) * (b : ℝ) * (c : ℝ) ≤ (C : ℝ) ^ (41 / 42 : ℝ) := by
    have hmul1 : (a : ℝ) * (b : ℝ) ≤ (C : ℝ) ^ (1 / (m : ℝ)) * (C : ℝ) ^ (1 / (n : ℝ)) :=
      mul_le_mul haC hbC (by positivity) (by positivity)
    have hmul2 : (a : ℝ) * (b : ℝ) * (c : ℝ) ≤
        ((C : ℝ) ^ (1 / (m : ℝ)) * (C : ℝ) ^ (1 / (n : ℝ))) * (C : ℝ) ^ (1 / (k : ℝ)) :=
      mul_le_mul hmul1 hcC (by positivity) (by positivity)
    have hadd : ((C : ℝ) ^ (1 / (m : ℝ)) * (C : ℝ) ^ (1 / (n : ℝ))) * (C : ℝ) ^ (1 / (k : ℝ)) =
        (C : ℝ) ^ ((1 / (m : ℝ)) + 1 / (n : ℝ) + 1 / (k : ℝ)) := by
      rw [← Real.rpow_add hCR_pos, ← Real.rpow_add hCR_pos]
    exact hmul2.trans (hadd.trans_le (Real.rpow_le_rpow_of_exponent_le hCR_one hhur))
  have hrad_nat : naturalRadical (A * B * C) ≤ a * b * c := naturalRadical_pow_mul_le ha hb hc
  have hrad_real : (naturalRadical (A * B * C) : ℝ) ≤ (C : ℝ) ^ (41 / 42 : ℝ) := by
    have hcast : (naturalRadical (A * B * C) : ℝ) ≤ (a : ℝ) * (b : ℝ) * (c : ℝ) := by
      exact_mod_cast hrad_nat
    exact hcast.trans habc_prod
  have hineq := habc A B C hA hB hcopAB heq
  have hrpow : (naturalRadical (A * B * C) : ℝ) ^ ((1 : ℝ) + 1 / 43) ≤
      (C : ℝ) ^ (902 / 903 : ℝ) := by
    have h1 : (naturalRadical (A * B * C) : ℝ) ^ ((1 : ℝ) + 1 / 43) ≤
        ((C : ℝ) ^ (41 / 42 : ℝ)) ^ ((1 : ℝ) + 1 / 43) :=
      Real.rpow_le_rpow (by positivity) hrad_real (by positivity)
    have h2 : ((C : ℝ) ^ (41 / 42 : ℝ)) ^ ((1 : ℝ) + 1 / 43) = (C : ℝ) ^ (902 / 903 : ℝ) := by
      rw [← Real.rpow_mul hCR_pos.le]
      norm_num
    exact h1.trans_eq h2
  have hC_bound : (C : ℝ) ≤ K * (C : ℝ) ^ (902 / 903 : ℝ) :=
    hineq.trans (mul_le_mul_of_nonneg_left hrpow hK0)
  have hC_split : (C : ℝ) = (C : ℝ) ^ (1 / 903 : ℝ) * (C : ℝ) ^ (902 / 903 : ℝ) := by
    rw [← Real.rpow_add hCR_pos]
    norm_num
  have hfactor_pos : (0 : ℝ) < (C : ℝ) ^ (902 / 903 : ℝ) := Real.rpow_pos_of_pos hCR_pos _
  conv_lhs at hC_bound => rw [hC_split]
  exact le_of_mul_le_mul_right hC_bound hfactor_pos

private lemma exists_nat_naturalInequalityAt_of_sernau_abc
    (habc : SernauAbcLean.Statements.abc) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, 0 < K ∧ NaturalInequalityAt ε (K : ℝ) := by
  obtain ⟨K₀, hK₀⟩ := habc hε
  let K : ℕ := max ⌈K₀⌉₊ 1
  refine ⟨K, by positivity, ?_⟩
  intro a b c ha hb hcop hsum
  have hle := hK₀ a b c ha hb hcop hsum
  rw [mathlib_radical_eq_alpoge_radical] at hle
  have hK_le : K₀ ≤ (K : ℝ) :=
    (Nat.le_ceil K₀).trans (by exact_mod_cast le_max_left ⌈K₀⌉₊ 1)
  have hrad_nonneg : (0 : ℝ) ≤ (naturalRadical (a * b * c) : ℝ) ^ (1 + ε) := by positivity
  exact hle.trans (mul_le_mul_of_nonneg_right hK_le hrad_nonneg)

/-- `SernauAbcLean.Statements.abc` implies `FC.FermatCatalanConjecture.fermatCatalanConjecture`. -/
theorem fc_fermatCatalan_of_sernau_abc (habc : SernauAbcLean.Statements.abc) :
    FC.FermatCatalanConjecture.fermatCatalanConjecture := by
  obtain ⟨K, _hKpos, hnat43⟩ :=
    exists_nat_naturalInequalityAt_of_sernau_abc habc (by norm_num : (0 : ℝ) < 1 / 43)
  let Bnd : ℕ := K ^ 903
  refine ((Set.finite_Iic Bnd).prod ((Set.finite_Iic Bnd).prod (Set.finite_Iic Bnd))).subset ?_
  rintro _ ⟨f, ⟨hpos, hpw, heq, hexp⟩, rfl⟩
  have hcop : Nat.Coprime (f 0) (f 1) := hpw (by simp) (by simp) (by decide)
  rw [sum_Icc_fin6_eq] at hexp
  have hr := rpow_le_of_naturalInequality_43 (Nat.cast_nonneg K) hnat43
    (hpos 0) (hpos 1) (hpos 2) (hpos 3) (hpos 4) (hpos 5) hcop heq hexp
  have hpow903 : (((f 2 ^ f 5 : ℕ) : ℝ) ^ (1 / 903 : ℝ)) ^ (903 : ℕ) ≤ (K : ℝ) ^ (903 : ℕ) :=
    pow_le_pow_left₀ (by positivity) hr 903
  have hsimp : (((f 2 ^ f 5 : ℕ) : ℝ) ^ (1 / 903 : ℝ)) ^ (903 : ℕ) = ((f 2 ^ f 5 : ℕ) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show (1 / 903 : ℝ) * (903 : ℕ) = 1 by norm_num, Real.rpow_one]
  rw [hsimp] at hpow903
  have hCle : f 2 ^ f 5 ≤ Bnd := by exact_mod_cast hpow903
  simp only [Set.mem_prod, Set.mem_Iic]
  exact ⟨by omega, by omega, hCle⟩

private theorem terms_le_explicitBound (h : AbcInequalityRationalsStatement)
    {a b c m n k : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hm : 0 < m) (hn : 0 < n) (hk : 0 < k)
    (hcop : Nat.Coprime a b) (heq : a ^ m + b ^ n = c ^ k)
    (hexp : (1 / (m : ℝ)) + 1 / (n : ℝ) + 1 / (k : ℝ) < 1) :
    a ^ m ≤ explicitBound ∧ b ^ n ≤ explicitBound ∧ c ^ k ≤ explicitBound := by
  let T : ℕ := tower 3 (12 * 42 + 90)
  have hab : NaturalInequalityAt (1 / 43) (T : ℝ) := by
    have h42 := h 42
    have h43 : (1 : ℝ) / (((42 : ℕ) : ℝ) + 1) = 1 / 43 := by norm_num
    rwa [h43] at h42
  have hr := rpow_le_of_naturalInequality_43 (Nat.cast_nonneg T) hab ha hb hc hm hn hk hcop heq hexp
  have hpow903 : (((c ^ k : ℕ) : ℝ) ^ (1 / 903 : ℝ)) ^ (903 : ℕ) ≤ (T : ℝ) ^ (903 : ℕ) :=
    pow_le_pow_left₀ (by positivity) hr 903
  have hsimp : (((c ^ k : ℕ) : ℝ) ^ (1 / 903 : ℝ)) ^ (903 : ℕ) = ((c ^ k : ℕ) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show (1 / 903 : ℝ) * (903 : ℕ) = 1 by norm_num, Real.rpow_one]
  rw [hsimp] at hpow903
  have hC_nat : c ^ k ≤ T ^ 903 := by exact_mod_cast hpow903
  change a ^ m ≤ T ^ 903 ∧ b ^ n ≤ T ^ 903 ∧ c ^ k ≤ T ^ 903
  exact ⟨by omega, by omega, hC_nat⟩

/-- Explicit uniform Fermat–Catalan coordinate bound `(tower 3 594)^903` across all hyperbolic
exponent triples (closing the `m, n, k ≤ 6` gap of `alpoge-anon-claude` PR `#1`). -/
theorem fc_fermatCatalan_explicit_le_of_alpoge (h : AbcInequalityRationalsStatement) :
    ∀ t ∈ FC.FermatCatalanConjecture.FermatCatalanSet,
      t.1 ≤ explicitBound ∧ t.2.1 ≤ explicitBound ∧ t.2.2 ≤ explicitBound := by
  rintro _ ⟨f, ⟨hpos, hpw, heq, hexp⟩, rfl⟩
  have hcop : Nat.Coprime (f 0) (f 1) := hpw (by simp) (by simp) (by decide)
  rw [sum_Icc_fin6_eq] at hexp
  exact terms_le_explicitBound h (hpos 0) (hpos 1) (hpos 2) (hpos 3) (hpos 4) (hpos 5)
    hcop heq hexp

private lemma le_of_pow_le {a m B : ℕ} (hm : 0 < m) (h : a ^ m ≤ B) : a ≤ B := by
  rcases Nat.eq_zero_or_pos a with rfl | _ha
  · exact Nat.zero_le _
  · exact le_trans (Nat.le_self_pow hm.ne' a) h

private lemma le_two_of_pow_add_pow_eq_pow {a m n k : ℕ} (_ha : 0 < a)
    (h : a ^ m + a ^ n = a ^ k) : a ≤ 2 := by
  by_contra hlt
  push Not at hlt
  wlog hmn : m ≤ n generalizing m n
  · exact this (by rw [add_comm]; exact h) (by omega)
  have hkn : n < k := by
    have : a ^ n < a ^ k := by
      have : 0 < a ^ m := by positivity
      omega
    exact (Nat.pow_lt_pow_iff_right (by omega)).1 this
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hmn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt (lt_of_le_of_lt hmn hkn)
  have hpos : 0 < a ^ m := by positivity
  have h' : 1 + a ^ e = a ^ (d + 1) := by
    have : a ^ m * (1 + a ^ e) = a ^ m * a ^ (d + 1) := by
      rw [mul_add, mul_one, ← pow_add, ← pow_add]
      convert h using 2
    exact Nat.eq_of_mul_eq_mul_left hpos this
  rcases Nat.eq_zero_or_pos e with rfl | _he
  · have : a ≤ a ^ (d + 1) := Nat.le_self_pow (by omega) a
    simp at h'
    omega
  · have h1 : a ∣ a ^ (d + 1) := dvd_pow_self a (by omega)
    have h2 : a ∣ a ^ e := dvd_pow_self a (by omega)
    rw [← h'] at h1
    have : a ∣ 1 := (Nat.dvd_add_right h2).1 (by rwa [add_comm] at h1)
    have := Nat.le_of_dvd one_pos this
    omega

/-- Full `FC.FermatCatalanConjecture.darmon_granville_statement` across all hyperbolic exponent
triples directly from `SernauAbcLean.Statements.abc`. -/
theorem fc_darmon_granville_of_sernau_abc (habc : SernauAbcLean.Statements.abc) :
    FC.FermatCatalanConjecture.darmon_granville_statement := by
  obtain ⟨K, _hKpos, hnat43⟩ :=
    exists_nat_naturalInequalityAt_of_sernau_abc habc (by norm_num : (0 : ℝ) < 1 / 43)
  let Bnd : ℕ := max (K ^ 903) 2
  intro m n k hm hn hk hexp
  refine ((Set.finite_Iic Bnd).prod ((Set.finite_Iic Bnd).prod (Set.finite_Iic Bnd))).subset ?_
  rintro ⟨a, b, c⟩ ⟨ha, hb, hc, heq, hpw⟩
  simp only [Set.mem_prod, Set.mem_Iic]
  by_cases hab : a = b
  · subst hab
    by_cases hac : a = c
    · subst hac
      have ha2 := le_two_of_pow_add_pow_eq_pow ha heq
      exact ⟨le_max_of_le_right ha2, le_max_of_le_right ha2, le_max_of_le_right ha2⟩
    · have hco : Nat.Coprime a c := hpw (by simp) (by simp) hac
      have ha1 : a = 1 := by
        have hdvd_ck : a ∣ c ^ k := by
          rw [← heq]
          exact dvd_add (dvd_pow_self a hm.ne') (dvd_pow_self a hn.ne')
        exact (hco.pow_right k).eq_one_of_dvd hdvd_ck
      subst ha1
      have hc2 : c ≤ 2 := by
        have hck : c ^ k = 2 := by simpa using heq.symm
        exact le_of_pow_le hk (by omega : c ^ k ≤ 2)
      exact ⟨le_max_of_le_right (by decide : 1 ≤ 2), le_max_of_le_right (by decide : 1 ≤ 2),
        le_max_of_le_right hc2⟩
  · have hcop : Nat.Coprime a b := hpw (by simp) (by simp) hab
    have hr := rpow_le_of_naturalInequality_43 (Nat.cast_nonneg K) hnat43 ha hb hc hm hn hk hcop heq hexp
    have hpow903 : (((c ^ k : ℕ) : ℝ) ^ (1 / 903 : ℝ)) ^ (903 : ℕ) ≤ (K : ℝ) ^ (903 : ℕ) :=
      pow_le_pow_left₀ (by positivity) hr 903
    have hsimp : (((c ^ k : ℕ) : ℝ) ^ (1 / 903 : ℝ)) ^ (903 : ℕ) = ((c ^ k : ℕ) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show (1 / 903 : ℝ) * (903 : ℕ) = 1 by norm_num, Real.rpow_one]
    rw [hsimp] at hpow903
    have hC : c ^ k ≤ K ^ 903 := by exact_mod_cast hpow903
    exact ⟨le_max_of_le_left (le_of_pow_le hm (by omega)),
      le_max_of_le_left (le_of_pow_le hn (by omega)),
      le_max_of_le_left (le_of_pow_le hk hC)⟩

/-- Effective Beal conjecture across all exponents `x, y, z > 2` above `explicitBound`
(via `fermatLastTheoremThree` at `(3, 3, 3)`, preserving PR `#1`). -/
theorem fc_beal_above_bound_of_alpoge (h : AbcInequalityRationalsStatement) :
    ∀ {A B C x y z : ℕ}, A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < x → 2 < y → 2 < z →
      A ^ x + B ^ y = C ^ z → explicitBound < C ^ z → 1 < Finset.gcd {A, B, C} id := by
  intro A B C x y z hA hB hC hx hy hz heq hbig
  have hgeq : Finset.gcd {A, B, C} id = Nat.gcd (Nat.gcd A B) C := by
    simp [Finset.gcd_insert, Nat.gcd_assoc]
    rfl
  rw [hgeq]
  by_contra hle
  push Not at hle
  have hne : Nat.gcd (Nat.gcd A B) C ≠ 0 := by
    intro h0; rw [Nat.gcd_eq_zero_iff] at h0; exact hC h0.2
  have hg : Nat.gcd (Nat.gcd A B) C = 1 := by omega
  have hcopAB : Nat.Coprime A B := by
    apply Nat.coprime_iff_gcd_eq_one.mpr
    have hdAB : Nat.gcd A B ∣ A ^ x + B ^ y :=
      dvd_add (dvd_trans (Nat.gcd_dvd_left A B) (dvd_pow_self A (by omega)))
        (dvd_trans (Nat.gcd_dvd_right A B) (dvd_pow_self B (by omega)))
    rw [heq] at hdAB
    by_contra hne1
    obtain ⟨p, hp, hp_dvd⟩ := Nat.exists_prime_and_dvd hne1
    have hpC : p ∣ C := hp.dvd_of_dvd_pow (dvd_trans hp_dvd hdAB)
    have hp1 : p ∣ 1 := hg ▸ Nat.dvd_gcd hp_dvd hpC
    exact hp.not_dvd_one hp1
  by_cases h333 : x = 3 ∧ y = 3 ∧ z = 3
  · rcases h333 with ⟨rfl, rfl, rfl⟩
    exact fermatLastTheoremThree A B C hA hB hC heq
  · have hexp : (1 / (x : ℝ)) + 1 / (y : ℝ) + 1 / (z : ℝ) < 1 := by
      by_cases hx3 : x = 3
      · subst hx3
        by_cases hy3 : y = 3
        · subst hy3
          have hz4 : 4 ≤ z := by omega
          have hle1 := inv_nat_le_of_le (by decide : 0 < 4) hz4
          simp only [one_div] at hle1 ⊢
          norm_num at hle1 ⊢
          linarith
        · have hy4 : 4 ≤ y := by omega
          have hz3 : 3 ≤ z := by omega
          have hle1 := inv_nat_le_of_le (by decide : 0 < 4) hy4
          have hle2 := inv_nat_le_of_le (by decide : 0 < 3) hz3
          simp only [one_div] at hle1 hle2 ⊢
          norm_num at hle1 hle2 ⊢
          linarith
      · have hx4 : 4 ≤ x := by omega
        have hy3 : 3 ≤ y := by omega
        have hz3 : 3 ≤ z := by omega
        have hle1 := inv_nat_le_of_le (by decide : 0 < 4) hx4
        have hle2 := inv_nat_le_of_le (by decide : 0 < 3) hy3
        have hle3 := inv_nat_le_of_le (by decide : 0 < 3) hz3
        simp only [one_div] at hle1 hle2 hle3 ⊢
        norm_num at hle1 hle2 hle3 ⊢
        linarith
    have hleC := (terms_le_explicitBound h (Nat.pos_of_ne_zero hA) (Nat.pos_of_ne_zero hB)
      (Nat.pos_of_ne_zero hC) (by omega) (by omega) (by omega) hcopAB heq hexp).2.2
    exact absurd hleC (not_le.mpr hbig)

/-! ### 4C. Erdős Problem #52 (Sum–Product) Equivalence & `rpow` Totalization Boundary -/

/-- **Two-way Erdős–Szemerédi sum–product equivalence:** `SernauAbcLean.Statements.erdos_szemeredi`
(`A.Nonempty` across all `0 < ε`) is logically equivalent to `FC.Erdos52.erdos_52_statement`
(all `A : Finset ℤ` across `0 < ε < 1`). -/
theorem sernau_erdos_szemeredi_iff_fc_erdos_52 :
    SernauAbcLean.Statements.erdos_szemeredi ↔ FC.Erdos52.erdos_52_statement := by
  constructor
  · intro h ε hε0 hε1
    obtain ⟨c, hc, hbound⟩ := h hε0
    refine ⟨c, hc, ?_⟩
    intro A
    by_cases hA : A.Nonempty
    · have hmax : ((max (A + A).card (A * A).card : ℕ) : ℝ) =
          max ((A + A).card : ℝ) ((A * A).card : ℝ) := by push_cast; rfl
      have hb := hbound A hA
      rw [hmax] at hb
      simpa only [Nat.cast_max, ge_iff_le] using hb
    · rw [Finset.not_nonempty_iff_eq_empty] at hA
      subst hA
      have h2ε : (2 : ℝ) - ε ≠ 0 := by linarith
      simp [Real.zero_rpow h2ε]
  · intro h ε hε0
    let ε' : ℝ := min (ε / 2) (1 / 2)
    have hε'0 : 0 < ε' := lt_min (half_pos hε0) (by norm_num)
    have hε'1 : ε' < 1 := (min_le_right _ _).trans_lt (by norm_num)
    obtain ⟨C, hC, hbound⟩ := h ε' hε'0 hε'1
    refine ⟨C, hC, ?_⟩
    intro A hA
    have hcard_ge1 : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hA.card_pos
    have hε'_le : ε' ≤ ε := (min_le_left _ _).trans (by linarith)
    have hexp_le : (2 : ℝ) - ε ≤ 2 - ε' := by linarith
    have hrpow := Real.rpow_le_rpow_of_exponent_le hcard_ge1 hexp_le
    have hmax : ((max (A + A).card (A * A).card : ℕ) : ℝ) =
        max ((A + A).card : ℝ) ((A * A).card : ℝ) := by push_cast; rfl
    have hbound' : C * (A.card : ℝ) ^ (2 - ε') ≤ max ((A + A).card : ℝ) ((A * A).card : ℝ) :=
      hbound A
    rw [hmax]
    exact (mul_le_mul_of_nonneg_left hrpow hC.le).trans hbound'

/-- **Totalization sharpness at `A = ∅, ε = 2`:** Dropping both `lsernau/abc-lean`'s `A.Nonempty`
guard and `FormalConjectures`'s `ε < 1` guard falsifies the inequality for every `c > 0` because
`(0 : ℝ) ^ (2 - 2) = 1` in Mathlib's totalized `Real.rpow`. -/
theorem erdos_szemeredi_empty_at_eps_two_false {c : ℝ} (hc : 0 < c) :
    ¬ (c * (((∅ : Finset ℤ).card : ℝ) ^ ((2 : ℝ) - 2)) ≤
      (max ((∅ : Finset ℤ) + ∅).card ((∅ : Finset ℤ) * ∅).card : ℝ)) := by
  simp only [Finset.card_empty, Nat.cast_zero, sub_self, Real.rpow_zero, mul_one,
    Finset.add_empty, Finset.mul_empty, max_self]
  linarith

private def intToRatEmb : ℤ ↪ ℚ := ⟨Int.cast, Int.cast_injective⟩

private lemma sums_two_eq_add (B : Finset ℚ) : AlpogeStatements.ErdosSzemeredi.sums 2 B = B + B := by
  ext y
  simp only [AlpogeStatements.ErdosSzemeredi.sums, Finset.mem_image, Fintype.mem_piFinset,
    Fin.sum_univ_two]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact Finset.add_mem_add (hx 0) (hx 1)
  · intro hy
    rcases Finset.mem_add.mp hy with ⟨a, ha, b, hb, rfl⟩
    refine ⟨![a, b], ?_, by simp⟩
    intro i
    fin_cases i <;> simpa

private lemma prods_two_eq_mul (B : Finset ℚ) : AlpogeStatements.ErdosSzemeredi.prods 2 B = B * B := by
  ext y
  simp only [AlpogeStatements.ErdosSzemeredi.prods, Finset.mem_image, Fintype.mem_piFinset,
    Fin.prod_univ_two]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact Finset.mul_mem_mul (hx 0) (hx 1)
  · intro hy
    rcases Finset.mem_mul.mp hy with ⟨a, ha, b, hb, rfl⟩
    refine ⟨![a, b], ?_, by simp⟩
    intro i
    fin_cases i <;> simpa

private lemma map_intToRat_add (A : Finset ℤ) :
    A.map intToRatEmb + A.map intToRatEmb = (A + A).map intToRatEmb := by
  ext y
  simp only [Finset.mem_add, Finset.mem_map, intToRatEmb, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, by push_cast; rfl⟩
  · rintro ⟨c, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨(a : ℚ), ⟨a, ha, rfl⟩, (b : ℚ), ⟨b, hb, rfl⟩, by push_cast; rfl⟩

private lemma map_intToRat_mul (A : Finset ℤ) :
    A.map intToRatEmb * A.map intToRatEmb = (A * A).map intToRatEmb := by
  ext y
  simp only [Finset.mem_mul, Finset.mem_map, intToRatEmb, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a * b, ⟨a, ha, b, hb, rfl⟩, by push_cast; rfl⟩
  · rintro ⟨c, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨(a : ℚ), ⟨a, ha, rfl⟩, (b : ℚ), ⟨b, hb, rfl⟩, by push_cast; rfl⟩

/-- `AlpogeStatements.ErdosSzemeredi.Statement` implies `FC.Erdos52.erdos_52_statement` (PR `#5`). -/
theorem fc_erdos_52_of_alpoge (h : AlpogeStatements.ErdosSzemeredi.Statement) :
    FC.Erdos52.erdos_52_statement := by
  have hMany := h.2
  intro ε hε0 hε1
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε0
  let K : ℕ := tower 9 (10 ^ 9 * 2 ^ 4 * (n + 1) ^ 2 + 1 + 1)
  let C : ℝ := 1 / ((K : ℝ) + 1)
  have hK1_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  refine ⟨C, one_div_pos.mpr hK1_pos, ?_⟩
  intro A
  by_cases hA : A.Nonempty
  · let AQ : Finset ℚ := A.map intToRatEmb
    have hAQ : AQ.Nonempty := hA.map
    have hfin : Module.finrank ℚ ℚ ≤ 1 := by rw [Module.finrank_self]
    have hspec := hMany 2 1 n (by decide) ℚ hfin AQ hAQ
    change (AQ.card : ℝ) ^ ((2 : ℝ) - 1 / ((n : ℝ) + 1)) ≤
        (K : ℝ) * max ((AlpogeStatements.ErdosSzemeredi.sums 2 AQ).card : ℝ)
          ((AlpogeStatements.ErdosSzemeredi.prods 2 AQ).card : ℝ) at hspec
    rw [sums_two_eq_add, prods_two_eq_mul, map_intToRat_add, map_intToRat_mul,
      Finset.card_map, Finset.card_map, Finset.card_map] at hspec
    have hcard_ge_one : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hA.card_pos
    have hexp_le : (2 : ℝ) - ε ≤ (2 : ℝ) - 1 / ((n : ℝ) + 1) := by linarith
    have hrpow_le := Real.rpow_le_rpow_of_exponent_le hcard_ge_one hexp_le
    have hmax_nonneg : (0 : ℝ) ≤ max ((A + A).card : ℝ) ((A * A).card : ℝ) := by positivity
    have hK_le : (K : ℝ) * max ((A + A).card : ℝ) ((A * A).card : ℝ) ≤
        ((K : ℝ) + 1) * max ((A + A).card : ℝ) ((A * A).card : ℝ) := by nlinarith
    have hchain := hrpow_le.trans (hspec.trans hK_le)
    have hdiv : C * (A.card : ℝ) ^ (2 - ε) ≤ max ((A + A).card : ℝ) ((A * A).card : ℝ) := by
      dsimp only [C]
      rw [one_div_mul_eq_div, div_le_iff₀' hK1_pos]
      exact hchain
    have hmax_cast : ((max (A + A).card (A * A).card : ℕ) : ℝ) =
        max ((A + A).card : ℝ) ((A * A).card : ℝ) := by push_cast; rfl
    simpa only [hmax_cast, ge_iff_le] using hdiv
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    subst hA
    have h2ε : (2 : ℝ) - ε ≠ 0 := by linarith
    simp [Real.zero_rpow h2ε]

/-! ### 4D. Erdős Problem #936 (All Four Powerful Variants from `SernauStatements.abc` & PR `#5`) -/

private lemma naturalRadical_mul_le {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    naturalRadical (x * y) ≤ naturalRadical x * naturalRadical y := by
  unfold naturalRadical
  rw [Nat.primeFactors_mul hx hy]
  have hident := Finset.prod_union_inter (s₁ := x.primeFactors) (s₂ := y.primeFactors) (f := fun p => p)
  have hinter_pos : 0 < ∏ p ∈ x.primeFactors ∩ y.primeFactors, p :=
    Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).pos
  calc ∏ p ∈ x.primeFactors ∪ y.primeFactors, p
      ≤ (∏ p ∈ x.primeFactors ∪ y.primeFactors, p) * ∏ p ∈ x.primeFactors ∩ y.primeFactors, p :=
        Nat.le_mul_of_pos_right _ hinter_pos
    _ = (∏ p ∈ x.primeFactors, p) * ∏ p ∈ y.primeFactors, p := hident

private lemma prod_dvd_of_pairwise_coprime {S : Finset ℕ} {f : ℕ → ℕ} {m : ℕ}
    (hcop : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → (f p).Coprime (f q))
    (hdvd : ∀ p ∈ S, f p ∣ m) : (∏ p ∈ S, f p) ∣ m := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons]
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
    · apply Nat.Coprime.prod_right
      intro q hq
      exact hcop a (Finset.mem_cons_self a s) q (Finset.mem_cons.mpr (Or.inr hq))
        (fun h => ha (h ▸ hq))
    · exact hdvd a (Finset.mem_cons_self a s)
    · exact ih (fun p hp q hq => hcop p (Finset.mem_cons.mpr (Or.inr hp)) q
        (Finset.mem_cons.mpr (Or.inr hq)))
        (fun p hp => hdvd p (Finset.mem_cons.mpr (Or.inr hp)))

private lemma naturalRadical_sq_le_of_powerful {m : ℕ} (hm : 0 < m) (hpow : FC.Nat.Powerful m) :
    naturalRadical m ^ 2 ≤ m := by
  have hdvd : (∏ p ∈ m.primeFactors, p ^ 2) ∣ m := by
    apply prod_dvd_of_pairwise_coprime
    · intro p hp q hq hpq
      exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow 2 2
    · intro p hp
      exact hpow p hp
  have hsq : naturalRadical m ^ 2 = ∏ p ∈ m.primeFactors, p ^ 2 := by
    unfold naturalRadical
    rw [Finset.prod_pow]
  rw [hsq]
  exact Nat.le_of_dvd hm hdvd

private lemma fourth_power_abc_elimination_half {c R K : ℕ} (_hc : 0 < c)
    (habc : (c : ℝ) ≤ (K : ℝ) * (R : ℝ) ^ ((1 : ℝ) + 1 / 2)) :
    c ^ 4 ≤ K ^ 4 * R ^ 6 := by
  have hexp : ((1 : ℝ) + 1 / 2) = (3 : ℝ) / 2 := by norm_num
  rw [hexp] at habc
  have hc0 : (0 : ℝ) ≤ (c : ℝ) := by positivity
  have hR0 : (0 : ℝ) ≤ (R : ℝ) := by positivity
  have hsq1 : (c : ℝ) ^ 2 ≤ ((K : ℝ) * (R : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 :=
    pow_le_pow_left₀ hc0 habc 2
  have hrpow2 : ((R : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (R : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast ((R : ℝ) ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul hR0]
    norm_num
  have hsq1' : (c : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 * (R : ℝ) ^ 3 := by
    calc (c : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 * ((R : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 := by
          linarith [mul_pow (K : ℝ) ((R : ℝ) ^ ((3 : ℝ) / 2)) 2]
      _ = (K : ℝ) ^ 2 * (R : ℝ) ^ 3 := by rw [hrpow2]
  have hsq2 : ((c : ℝ) ^ 2) ^ 2 ≤ ((K : ℝ) ^ 2 * (R : ℝ) ^ 3) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsq1' 2
  have hreal : ((c ^ 4 : ℕ) : ℝ) ≤ ((K ^ 4 * R ^ 6 : ℕ) : ℝ) := by
    push_cast
    nlinarith
  exact_mod_cast hreal

private lemma le_of_add_one_powerful_at {K : ℕ} (hAbc : NaturalInequalityAt (1 / 2) (K : ℝ))
    {X : ℕ} (hX : 0 < X) (hpow : FC.Nat.Powerful (X + 1)) :
    X ≤ K ^ 4 * naturalRadical X ^ 6 := by
  let c := X + 1
  have hc_pos : 0 < c := Nat.succ_pos X
  have habc := hAbc 1 X c zero_lt_one hX (Nat.coprime_one_left X) (Nat.add_comm 1 X)
  have h1mul : 1 * X * c = X * c := by ring
  rw [h1mul] at habc
  have hc4 : c ^ 4 ≤ K ^ 4 * naturalRadical (X * c) ^ 6 :=
    fourth_power_abc_elimination_half hc_pos habc
  have hrad_mul := naturalRadical_mul_le (Nat.ne_of_gt hX) (Nat.ne_of_gt hc_pos)
  have hrad6 : naturalRadical (X * c) ^ 6 ≤ naturalRadical X ^ 6 * (naturalRadical c ^ 2) ^ 3 := by
    calc naturalRadical (X * c) ^ 6
        ≤ (naturalRadical X * naturalRadical c) ^ 6 := Nat.pow_le_pow_left hrad_mul 6
      _ = naturalRadical X ^ 6 * (naturalRadical c ^ 2) ^ 3 := by ring
  have hpow_c3 := Nat.pow_le_pow_left (naturalRadical_sq_le_of_powerful hc_pos hpow) 3
  have hchain : c * c ^ 3 ≤ (K ^ 4 * naturalRadical X ^ 6) * c ^ 3 := by
    calc c * c ^ 3 = c ^ 4 := by ring
      _ ≤ K ^ 4 * naturalRadical (X * c) ^ 6 := hc4
      _ ≤ K ^ 4 * (naturalRadical X ^ 6 * (naturalRadical c ^ 2) ^ 3) := Nat.mul_le_mul_left _ hrad6
      _ ≤ K ^ 4 * (naturalRadical X ^ 6 * c ^ 3) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow_c3)
      _ = (K ^ 4 * naturalRadical X ^ 6) * c ^ 3 := by ring
  exact (Nat.le_succ X).trans (Nat.le_of_mul_le_mul_right hchain (Nat.pow_pos hc_pos))

private lemma le_of_sub_one_powerful_at {K : ℕ} (hAbc : NaturalInequalityAt (1 / 2) (K : ℝ))
    {X : ℕ} (hX : 2 ≤ X) (hpow : FC.Nat.Powerful (X - 1)) :
    X ≤ K ^ 4 * naturalRadical X ^ 6 := by
  let M := X - 1
  have hM_pos : 0 < M := by omega
  have hX_pos : 0 < X := by omega
  have habc := hAbc 1 M X zero_lt_one hM_pos (Nat.coprime_one_left M) (by omega)
  have h1mul : 1 * M * X = M * X := by ring
  rw [h1mul] at habc
  have hX4 : X ^ 4 ≤ K ^ 4 * naturalRadical (M * X) ^ 6 :=
    fourth_power_abc_elimination_half hX_pos habc
  have hrad_mul := naturalRadical_mul_le (Nat.ne_of_gt hM_pos) (Nat.ne_of_gt hX_pos)
  have hrad6 : naturalRadical (M * X) ^ 6 ≤ naturalRadical X ^ 6 * (naturalRadical M ^ 2) ^ 3 := by
    calc naturalRadical (M * X) ^ 6
        ≤ (naturalRadical M * naturalRadical X) ^ 6 := Nat.pow_le_pow_left hrad_mul 6
      _ = naturalRadical X ^ 6 * (naturalRadical M ^ 2) ^ 3 := by ring
  have hpow_M3 := Nat.pow_le_pow_left
    ((naturalRadical_sq_le_of_powerful hM_pos hpow).trans (Nat.sub_le X 1)) 3
  have hchain : X * X ^ 3 ≤ (K ^ 4 * naturalRadical X ^ 6) * X ^ 3 := by
    calc X * X ^ 3 = X ^ 4 := by ring
      _ ≤ K ^ 4 * naturalRadical (M * X) ^ 6 := hX4
      _ ≤ K ^ 4 * (naturalRadical X ^ 6 * (naturalRadical M ^ 2) ^ 3) := Nat.mul_le_mul_left _ hrad6
      _ ≤ K ^ 4 * (naturalRadical X ^ 6 * X ^ 3) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow_M3)
      _ = (K ^ 4 * naturalRadical X ^ 6) * X ^ 3 := by ring
  exact Nat.le_of_mul_le_mul_right hchain (Nat.pow_pos hX_pos)

private lemma naturalRadical_two_pow_le (n : ℕ) : naturalRadical (2 ^ n) ≤ 2 := by
  by_cases hn : n = 0
  · subst hn; simp [naturalRadical]
  · unfold naturalRadical
    have hsub : (2 ^ n).primeFactors ⊆ {2} := by
      intro p hp
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      have hp2 := hp_prime.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hp)
      rcases (Nat.dvd_prime Nat.prime_two).mp hp2 with h1 | h2
      · exfalso; exact hp_prime.ne_one h1
      · exact Finset.mem_singleton.mpr h2
    calc ∏ p ∈ (2 ^ n).primeFactors, p
        ≤ ∏ p ∈ ({2} : Finset ℕ), p :=
          Finset.prod_le_prod_of_subset_of_one_le hsub fun p hp _ => by
            rw [Finset.mem_singleton.mp hp]; decide
      _ = 2 := by simp

private def primorialUpTo (n : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p

private lemma naturalRadical_factorial_le_primorial (n : ℕ) :
    naturalRadical n.factorial ≤ primorialUpTo n := by
  unfold naturalRadical primorialUpTo
  apply Finset.prod_le_prod_of_subset_of_one_le
  · intro p hp
    have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hle : p ≤ n := (Nat.Prime.dvd_factorial hp_prime).mp (Nat.dvd_of_mem_primeFactors hp)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), hp_prime⟩
  · intro p hp _
    exact (Finset.mem_filter.mp hp).2.one_le

private lemma choose_odd_half_le_four_pow (m : ℕ) :
    Nat.choose (2 * m + 1) (m + 1) ≤ 4 ^ m := by
  have hsum := Nat.sum_range_choose (2 * m + 1)
  have hsub : ({m, m + 1} : Finset ℕ) ⊆ Finset.range (2 * m + 2) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx2
    · exact Finset.mem_range.mpr (by omega)
    · rw [Finset.mem_singleton.mp hx2]; exact Finset.mem_range.mpr (by omega)
  have hle := Finset.sum_le_sum_of_subset (f := fun k => Nat.choose (2 * m + 1) k) hsub
  rw [Finset.sum_pair (by omega : m ≠ m + 1), hsum] at hle
  have hsymm : Nat.choose (2 * m + 1) m = Nat.choose (2 * m + 1) (m + 1) := by
    have hcs := Nat.choose_symm (by omega : m + 1 ≤ 2 * m + 1)
    have hsub1 : 2 * m + 1 - (m + 1) = m := by omega
    rwa [hsub1] at hcs
  have hpow : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by
    rw [pow_succ, pow_mul]; norm_num; ring
  omega

private lemma primorialUpTo_le_four_pow : ∀ n : ℕ, primorialUpTo n ≤ 4 ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | n'
    · decide
    · decide
    · decide
    · set n := n' + 3
      by_cases heven : Even n
      · rcases heven with ⟨m, hm⟩
        have hnot_prime : ¬ n.Prime := by
          intro hp
          rcases hp.eq_two_or_odd' with h2 | hodd
          · omega
          · rw [Nat.odd_iff] at hodd; omega
        have hfilt : (Finset.range (n + 1)).filter Nat.Prime =
            (Finset.range n).filter Nat.Prime := by
          rw [Finset.range_add_one, Finset.filter_insert,
            ite_eq_right_iff.mpr fun h => (hnot_prime h).elim]
        have heq : primorialUpTo n = primorialUpTo (n - 1) := by
          unfold primorialUpTo
          have hsub1 : n - 1 + 1 = n := by omega
          rw [hsub1, hfilt]
        calc primorialUpTo n = primorialUpTo (n - 1) := heq
          _ ≤ 4 ^ (n - 1) := ih (n - 1) (by omega)
          _ ≤ 4 ^ n := Nat.pow_le_pow_right (by decide) (Nat.sub_le n 1)
      · rw [Nat.not_even_iff_odd] at heven
        rcases heven with ⟨m, hm⟩
        let S := (Finset.range (n + 1)).filter Nat.Prime
        let Slo := (Finset.range (m + 2)).filter Nat.Prime
        let Shi := S \ Slo
        have hsub : Slo ⊆ S := Finset.filter_subset_filter _ (Finset.range_mono (by omega))
        have hprod : primorialUpTo n = primorialUpTo (m + 1) * ∏ p ∈ Shi, p := by
          change ∏ p ∈ S, p = (∏ p ∈ Slo, p) * ∏ p ∈ Shi, p
          rw [← Finset.union_sdiff_of_subset hsub, Finset.prod_union disjoint_sdiff_self_right]
        have hdvd_choose : (∏ p ∈ Shi, p) ∣ Nat.choose (2 * m + 1) (m + 1) := by
          apply prod_dvd_of_pairwise_coprime
          · intro p hp q hq hpq
            exact (Nat.coprime_primes (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
              (Finset.mem_filter.mp (Finset.mem_sdiff.mp hq).1).2).mpr hpq
          · intro p hp
            obtain ⟨hpS, hpNot⟩ := Finset.mem_sdiff.mp hp
            obtain ⟨hpRange, hpPrime⟩ := Finset.mem_filter.mp hpS
            have hp_le : p ≤ 2 * m + 1 := by
              have : p < n + 1 := Finset.mem_range.mp hpRange
              omega
            have hp_gt : m + 1 < p :=
              Nat.lt_of_not_ge fun hle =>
                hpNot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpPrime⟩)
            have hdvd_top : p ∣ (2 * m + 1).factorial := (Nat.Prime.dvd_factorial hpPrime).mpr hp_le
            have hndvd_1 : ¬ p ∣ (m + 1).factorial := mt (Nat.Prime.dvd_factorial hpPrime).mp (by omega)
            have hndvd_2 : ¬ p ∣ m.factorial := mt (Nat.Prime.dvd_factorial hpPrime).mp (by omega)
            have hid : Nat.choose (2 * m + 1) (m + 1) * (m + 1).factorial * m.factorial =
                (2 * m + 1).factorial := by
              have hsub_eq : 2 * m + 1 - (m + 1) = m := by omega
              simpa [hsub_eq] using
                Nat.choose_mul_factorial_mul_factorial (by omega : m + 1 ≤ 2 * m + 1)
            rw [← hid] at hdvd_top
            rcases hpPrime.dvd_mul.mp hdvd_top with hleft | hm_dvd
            · rcases hpPrime.dvd_mul.mp hleft with hch | hm1_dvd
              · exact hch
              · exact (hndvd_1 hm1_dvd).elim
            · exact (hndvd_2 hm_dvd).elim
        have hShi_le : ∏ p ∈ Shi, p ≤ 4 ^ m :=
          (Nat.le_of_dvd (Nat.choose_pos (by omega)) hdvd_choose).trans (choose_odd_half_le_four_pow m)
        calc primorialUpTo n
            = primorialUpTo (m + 1) * ∏ p ∈ Shi, p := hprod
          _ ≤ 4 ^ (m + 1) * 4 ^ m := Nat.mul_le_mul (ih (m + 1) (by omega)) hShi_le
          _ = 4 ^ (2 * m + 1) := by ring
          _ = 4 ^ n := by rw [hm]

private lemma naturalRadical_factorial_le (n : ℕ) : naturalRadical n.factorial ≤ 4 ^ n :=
  (naturalRadical_factorial_le_primorial n).trans (primorialUpTo_le_four_pow n)

private lemma factorial_beats_geometric (A D : ℕ) (hD : 0 < D) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → A * D ^ n < n.factorial := by
  let m : ℕ := 2 * D
  let K₀ : ℕ := A * D ^ m + 1
  refine ⟨m + K₀, ?_⟩
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = m + k := Nat.exists_eq_add_of_le (by omega : m ≤ n)
  have hstep : ∀ j : ℕ, 2 ^ j * D ^ j ≤ (m + j).factorial := by
    intro j
    induction j with
    | zero => exact Nat.factorial_pos m
    | succ j ih =>
      calc 2 ^ (j + 1) * D ^ (j + 1)
          = (2 * D) * (2 ^ j * D ^ j) := by ring
        _ ≤ (m + j + 1) * (m + j).factorial := Nat.mul_le_mul (by omega) ih
        _ = (m + (j + 1)).factorial := by
          have : m + (j + 1) = (m + j) + 1 := by omega
          rw [this, Nat.factorial_succ]
  have h2k : A * D ^ m < 2 ^ k := by
    have hlt := Nat.lt_two_pow_self (n := k)
    omega
  calc A * D ^ (m + k)
      = (A * D ^ m) * D ^ k := by ring
    _ < 2 ^ k * D ^ k := Nat.mul_lt_mul_of_pos_right h2k (Nat.pow_pos hD)
    _ ≤ (m + k).factorial := hstep k

/-- `SernauAbcLean.Statements.abc` discharges all four open powerful-number variants of
`FormalConjectures/ErdosProblems/936.lean` (`2^n + 1`, `2^n - 1`, `n! + 1`, `n! - 1`). -/
theorem fc_erdos_936_all_four_of_sernau_abc (habc : SernauAbcLean.Statements.abc) :
    FC.Erdos936.erdos_936_two_pow_add_one_statement ∧
    FC.Erdos936.erdos_936_two_pow_sub_one_statement ∧
    FC.Erdos936.erdos_936_factorial_add_one_statement ∧
    FC.Erdos936.erdos_936_factorial_sub_one_statement := by
  obtain ⟨K, _hKpos, hnatHalf⟩ :=
    exists_nat_naturalInequalityAt_of_sernau_abc habc (by norm_num : (0 : ℝ) < 1 / 2)
  let B : ℕ := K ^ 4 * 2 ^ 6
  let K4 : ℕ := K ^ 4
  obtain ⟨N, hN⟩ := factorial_beats_geometric K4 4096 (by decide)
  have hrad6_fact : ∀ n : ℕ, naturalRadical n.factorial ^ 6 ≤ 4096 ^ n := by
    intro n
    have h46 : (4 ^ n) ^ 6 = 4096 ^ n := by
      rw [← pow_mul, mul_comm n 6, pow_mul]; norm_num
    rw [← h46]
    exact Nat.pow_le_pow_left (naturalRadical_factorial_le n) 6
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [FC.Erdos936.erdos_936_two_pow_add_one_statement, FC.Erdos936.EventuallyNotPowerful,
      Filter.eventually_atTop]
    refine ⟨B + 1, ?_⟩
    intro n hn hpow
    have hle := le_of_add_one_powerful_at hnatHalf (Nat.pow_pos (by decide : 0 < 2)) hpow
    have h2n_le : 2 ^ n ≤ B :=
      hle.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (naturalRadical_two_pow_le n) 6))
    have hlt := Nat.lt_two_pow_self (n := n)
    omega
  · rw [FC.Erdos936.erdos_936_two_pow_sub_one_statement, FC.Erdos936.EventuallyNotPowerful,
      Filter.eventually_atTop]
    refine ⟨B + 2, ?_⟩
    intro n hn hpow
    have h2n_ge : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ n)
    have hle := le_of_sub_one_powerful_at hnatHalf h2n_ge hpow
    have h2n_le : 2 ^ n ≤ B :=
      hle.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (naturalRadical_two_pow_le n) 6))
    have hlt := Nat.lt_two_pow_self (n := n)
    omega
  · rw [FC.Erdos936.erdos_936_factorial_add_one_statement, FC.Erdos936.EventuallyNotPowerful,
      Filter.eventually_atTop]
    refine ⟨N, ?_⟩
    intro n hn hpow
    have hle := le_of_add_one_powerful_at hnatHalf (Nat.factorial_pos n) hpow
    have hfact_le : n.factorial ≤ K4 * 4096 ^ n := hle.trans (Nat.mul_le_mul_left _ (hrad6_fact n))
    have hfact_gt := hN n hn
    omega
  · rw [FC.Erdos936.erdos_936_factorial_sub_one_statement, FC.Erdos936.EventuallyNotPowerful,
      Filter.eventually_atTop]
    refine ⟨max N 2, ?_⟩
    intro n hn hpow
    have hn2 : 2 ≤ n := le_trans (le_max_right N 2) hn
    have hnN : N ≤ n := le_trans (le_max_left N 2) hn
    have hfact_ge : 2 ≤ n.factorial := by
      calc 2 = (2 : ℕ).factorial := by decide
        _ ≤ n.factorial := Nat.factorial_le hn2
    have hle := le_of_sub_one_powerful_at hnatHalf hfact_ge hpow
    have hfact_le : n.factorial ≤ K4 * 4096 ^ n := hle.trans (Nat.mul_le_mul_left _ (hrad6_fact n))
    have hfact_gt := hN n hnN
    omega

/-- `AlpogeStatements.AbcInequalityRationalsStatement` discharges all four open powerful-number
variants of `FormalConjectures/ErdosProblems/936.lean` (PR `#5`). -/
theorem fc_erdos_936_all_four_of_alpoge (hAlp : AbcInequalityRationalsStatement) :
    FC.Erdos936.erdos_936_two_pow_add_one_statement ∧
    FC.Erdos936.erdos_936_two_pow_sub_one_statement ∧
    FC.Erdos936.erdos_936_factorial_add_one_statement ∧
    FC.Erdos936.erdos_936_factorial_sub_one_statement :=
  fc_erdos_936_all_four_of_sernau_abc (alpoge_abcInequalityRationals_imp_sernau_abc hAlp)

/-! ### 4E. Extended Riemann Hypothesis & Artin's Primitive Root Conjecture (PR `#1` & `abc-lean`) -/

/-- **Two-way `ERH` equivalence:** `SernauAbcLean.Statements.extendedRiemannHypothesis` is
logically equivalent to `FC.ERH.extended_riemann_hypothesis_statement`. -/
theorem sernau_erh_iff_fc_erh :
    SernauAbcLean.Statements.extendedRiemannHypothesis ↔
      FC.ERH.extended_riemann_hypothesis_statement := by
  constructor
  · intro h K _ _ Z ⟨hdiff, heq⟩ s hs0 hs1 hZ
    exact h K hdiff heq hZ hs0 hs1
  · intro h K _ _ ζ hdiff heq s hZ hs0 hs1
    exact h K ζ ⟨hdiff, heq⟩ s hs0 hs1 hZ

private lemma convex_upperHalfPlane : Convex ℝ {z : ℂ | 0 < z.im} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, Complex.add_im, Complex.real_smul, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hx hy ⊢
  rcases ha.eq_or_lt with rfl | ha'
  · simp only [zero_mul, zero_add] at hab ⊢
    rw [hab, one_mul]; exact hy
  · have h1 : 0 < a * x.im := mul_pos ha' hx
    have h2 : 0 ≤ b * y.im := mul_nonneg hb hy.le
    linarith

private lemma convex_reLtOne : Convex ℝ {z : ℂ | z.re < 1} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
  rcases ha.eq_or_lt with rfl | ha'
  · simp only [zero_mul, zero_add] at hab ⊢
    rw [hab, one_mul]; exact hy
  · have h1 : a * x.re < a * 1 := mul_lt_mul_of_pos_left hx ha'
    have h2 : b * y.re ≤ b * 1 := mul_le_mul_of_nonneg_left hy.le hb
    linarith

/-- Two-stage convex half-plane analytic continuation uniqueness bridge from
`SernauAbcLean.Statements.extendedRiemannHypothesis_entire` (definitionally identical to
`AlpogeStatements.ExtendedRiemannHypothesisStatement`) to
`FC.ERH.extended_riemann_hypothesis_statement` (PR `#1`). -/
theorem sernau_erh_entire_imp_fc_erh
    (h : SernauAbcLean.Statements.extendedRiemannHypothesis_entire) :
    FC.ERH.extended_riemann_hypothesis_statement := by
  intro K _ _ Zfc hZfc s hs0 hs1 hZfc_s
  obtain ⟨Za, hZa_diff, hZa_gt1, hZa_zero⟩ := h K
  rcases hZfc with ⟨hZfc_diff, hZfc_gt1⟩
  let g : ℂ → ℂ := fun z => (z - 1) * Zfc z - Za z
  have hg_diff : DifferentiableOn ℂ g {1}ᶜ :=
    ((differentiableOn_id.sub (differentiableOn_const (1 : ℂ))).mul hZfc_diff).sub
      hZa_diff.differentiableOn
  have hg_gt1 : ∀ z : ℂ, 1 < z.re → g z = 0 := by
    intro z hz
    simp only [g, hZfc_gt1 z hz, hZa_gt1 z hz, sub_self]
  let U₁ : Set ℂ := {z : ℂ | 0 < z.im}
  have hU₁_open : IsOpen U₁ := isOpen_lt continuous_const Complex.continuous_im
  have hU₁_sub : U₁ ⊆ {1}ᶜ := by
    intro z hz h1
    rw [Set.mem_singleton_iff] at h1; subst h1; simp [U₁] at hz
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
    rw [Set.mem_singleton_iff] at h1; subst h1; simp [U₂] at hz
  have hg_an₂ : AnalyticOnNhd ℂ g U₂ := (hg_diff.mono hU₂_sub).analyticOnNhd hU₂_open
  have hw₀_U₂ : Complex.I ∈ U₂ := by simp [U₂]
  have hw₀_U₁ : Complex.I ∈ U₁ := by simp [U₁]
  have hg_ev₁ : g =ᶠ[𝓝 Complex.I] 0 :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨U₁, hU₁_open.mem_nhds hw₀_U₁, fun z hz => hg_U₁ hz⟩
  have hg_U₂ : Set.EqOn g 0 U₂ :=
    hg_an₂.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      convex_reLtOne.isPreconnected hw₀_U₂ hg_ev₁
  have hg_s : g s = 0 := hg_U₂ hs1
  have hZa_s : Za s = 0 := by
    dsimp [g] at hg_s
    rw [hZfc_s, mul_zero, zero_sub, neg_eq_zero] at hg_s
    exact hg_s
  exact hZa_zero s hs0 hZa_s

/-- `FC.ERH.extended_riemann_hypothesis_statement` implies `HooleyHypothesis a` for all `a : ℤ`. -/
theorem fc_hooleyHypothesis_of_fc_erh
    (h : FC.ERH.extended_riemann_hypothesis_statement) (a : ℤ) :
    FC.ArtinPrimitiveRootsConjecture.HooleyHypothesis a := by
  have hf : ∀ (K : Type) {instF : Field K} {instNF : @NumberField K instF},
      @FC.ERH.ExtendedRiemannHypothesis K instF instNF :=
    fun K {instF} {instNF} => @h K instF instNF
  intro k _ Z hZ s hs0 hs1 hZs
  exact hf _ Z hZ s hs0 hs1 hZs

/-- Discharges all four open theorems of `FormalConjectures/Wikipedia/ArtinPrimitiveRootsConjecture.lean`
from `SernauAbcLean.Statements.extendedRiemannHypothesis_entire` (or `AlpogeStatements.ExtendedRiemannHypothesisStatement`)
and the four Palomar-registered conditional Hooley theorems (`PALOMAR-2026-12-09-000042`, PR `#1`). -/
theorem fc_artin_all_four_of_sernau_erh_entire
    (h : SernauAbcLean.Statements.extendedRiemannHypothesis_entire)
    (hc1 : FC.ArtinPrimitiveRootsConjecture.conditional_parts_i_statement)
    (hc2 : FC.ArtinPrimitiveRootsConjecture.conditional_parts_ii_statement)
    (hc3 : FC.ArtinPrimitiveRootsConjecture.conditional_power_not_modeq_one_statement)
    (hc4 : FC.ArtinPrimitiveRootsConjecture.conditional_power_modeq_one_statement) :
    FC.ArtinPrimitiveRootsConjecture.parts_i_statement ∧
    FC.ArtinPrimitiveRootsConjecture.parts_ii_statement ∧
    FC.ArtinPrimitiveRootsConjecture.power_not_modeq_one_statement ∧
    FC.ArtinPrimitiveRootsConjecture.power_modeq_one_statement := by
  have hH : ∀ a : ℤ, FC.ArtinPrimitiveRootsConjecture.HooleyHypothesis a :=
    fc_hooleyHypothesis_of_fc_erh (sernau_erh_entire_imp_fc_erh h)
  exact ⟨fun a ha ha' => hc1 a ha ha' (hH a),
    fun a a0 b ha ha' ha0 ha0' => hc2 a a0 b ha ha' ha0 ha0' (hH a),
    fun a m b ha hb hm1 hm2 hb' => hc3 a m b ha hb hm1 hm2 hb' (hH a),
    fun a m b ha hb hm1 hm2 hb' => hc4 a m b ha hb hm1 hm2 hb' (hH a)⟩

/-! ### 4F. Serre's Uniformity Conjecture & Silverman Elliptic Divisibility (PR `#5` & `abc-lean`) -/

/-- **Two-way non-CM equivalence:** `lsernau/abc-lean`'s `¬ HasComplexMultiplication W` is
logically equivalent to `alpoge-anon-claude`'s `WithoutComplexMultiplication W`. -/
theorem sernau_not_cm_iff_alpoge_withoutCM {F : Type} [Field F] (W : WeierstrassCurve F) :
    ¬ SernauAbcLean.HasComplexMultiplication W ↔
      AlpogeStatements.SerreUniformityQuestion.WithoutComplexMultiplication W := by
  unfold SernauAbcLean.HasComplexMultiplication
    AlpogeStatements.SerreUniformityQuestion.WithoutComplexMultiplication
  constructor
  · intro hnot σ L ⟨hg2, hg3⟩ α hlat
    simp only [WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆] at hg2 hg3
    by_contra hno
    apply hnot
    exact ⟨σ, L, hg2, hg3, α, fun n hn => hno ⟨n, hn⟩, hlat⟩
  · intro hwithout ⟨σ, L, hg2, hg3, α, hne, hlat⟩
    have hg2' : L.g₂ = (W.map σ).c₄ / 12 := by simpa [WeierstrassCurve.map_c₄] using hg2
    have hg3' : L.g₃ = (W.map σ).c₆ / 216 := by simpa [WeierstrassCurve.map_c₆] using hg3
    rcases hwithout σ L ⟨hg2', hg3'⟩ α hlat with ⟨n, rfl⟩
    exact hne n rfl

/-- Non-CM specification bridge separating `FormalConjectures` (algebraic exclusion of the 13
rational CM `j`-invariants) from period-lattice non-CM (`¬ HasComplexMultiplication E`). -/
def RationalCMJInvariantClassification : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
    E.j ∉ FC.SerreUniformity.cmJInvariants → ¬ SernauAbcLean.HasComplexMultiplication E

/-- Direct bridge from `lsernau/abc-lean`'s `Statements.serre_uniformity_rat` (`2 ^ 2 ^ 145 < p`)
to `FC.SerreUniformity.HasFullTorsionAction` (whose `AddAut E.GeometricPoint[p]` conclusion is
definitionally aligned with `FormalConjectures`). -/
theorem fc_serre_uniformity_above_of_sernau_rat
    (hSernau : SernauAbcLean.Statements.serre_uniformity_rat)
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hNoCM : ¬ SernauAbcLean.HasComplexMultiplication E)
    (p : ℕ) (hp : p.Prime) (hp_gt : 2 ^ 2 ^ 145 < p) :
    FC.SerreUniformity.HasFullTorsionAction E p := by
  intro f
  obtain ⟨σ, hσ⟩ := hSernau E hNoCM hp hp_gt f
  exact ⟨σ, fun P => hσ P⟩

/-- Full bridge from `SernauAbcLean.Statements.serre_uniformity_rat` and
`RationalCMJInvariantClassification` to `FC.SerreUniformity.serre_uniformity_statement`
(witnessed at `C = 2 ^ 2 ^ 145`). -/
theorem fc_serre_uniformity_of_sernau_rat
    (hSernau : SernauAbcLean.Statements.serre_uniformity_rat)
    (hCM : RationalCMJInvariantClassification) :
    FC.SerreUniformity.serre_uniformity_statement :=
  ⟨2 ^ 2 ^ 145, fun E _ hj p hp hp_gt =>
    fc_serre_uniformity_above_of_sernau_rat hSernau E (hCM E hj) p hp hp_gt⟩

section TorsionBasisBridge

open WeierstrassCurve Matrix
open scoped Classical MatrixGroups

private lemma zmod_vec_nsmul_p (p : ℕ) (v : Fin 2 → ZMod p) : p • v = 0 := by
  ext i
  simp [CharP.cast_eq_zero]

private noncomputable def addEquivToLinearEquivZMod {p : ℕ} [NeZero p]
    (φ : (Fin 2 → ZMod p) ≃+ (Fin 2 → ZMod p)) :
    (Fin 2 → ZMod p) ≃ₗ[ZMod p] (Fin 2 → ZMod p) :=
  { φ with
    map_smul' := fun c v => by
      have hc : (c.val : ZMod p) = c := ZMod.natCast_zmod_val c
      have hsmul : ∀ w : Fin 2 → ZMod p, c • w = c.val • w := by
        intro w; ext i
        simp only [Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, hc]
      simp only [RingHom.id_apply]
      change φ (c • v) = c • φ v
      rw [hsmul v, hsmul (φ v)]
      exact map_nsmul φ c.val v }

/-- Unconditional basis-to-`AddAut` torsion bridge (`alpoge` PR `#5`): `Full E p` implies
`FC.SerreUniformity.HasFullTorsionAction E p` for every `NeZero p`. -/
theorem full_imp_hasFullTorsionAction (E : WeierstrassCurve ℚ) (p : ℕ) [NeZero p]
    (hFull : AlpogeStatements.SerreUniformityQuestion.Full E p) :
    FC.SerreUniformity.HasFullTorsionAction E p := by
  rcases hFull with ⟨e, he_inj, he_surj, hGal⟩
  let T := AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ)
  have he_mem : ∀ v : Fin 2 → ZMod p, e v ∈ T := by
    intro v
    change (p : ℤ) • e v = 0
    rw [natCast_zsmul, ← map_nsmul, zmod_vec_nsmul_p, map_zero]
  let eHom : (Fin 2 → ZMod p) →+ T :=
    { toFun := fun v => ⟨e v, he_mem v⟩
      map_zero' := Subtype.ext (map_zero e)
      map_add' := fun u v => Subtype.ext (map_add e u v) }
  have heHom_bij : Function.Bijective eHom := by
    refine ⟨fun _ _ huv => he_inj (congrArg Subtype.val huv), fun P => ?_⟩
    have hP : p • P.val = 0 := by
      have hz : (p : ℤ) • P.val = 0 := P.property
      rwa [natCast_zsmul] at hz
    rcases he_surj P.val hP with ⟨v, hv⟩
    exact ⟨v, Subtype.ext hv⟩
  let eEquiv : (Fin 2 → ZMod p) ≃+ T := AddEquiv.ofBijective eHom heHom_bij
  intro f
  let φ : (Fin 2 → ZMod p) ≃+ (Fin 2 → ZMod p) := eEquiv.trans (f.trans eEquiv.symm)
  let φGL : LinearMap.GeneralLinearGroup (ZMod p) (Fin 2 → ZMod p) :=
    LinearMap.GeneralLinearGroup.ofLinearEquiv (addEquivToLinearEquivZMod φ)
  let g : GL (Fin 2) (ZMod p) := Matrix.GeneralLinearGroup.toLin.symm φGL
  have hg_apply : ∀ v : Fin 2 → ZMod p, (g.1 *ᵥ v) = φ v := by
    intro v
    have hlin := Matrix.GeneralLinearGroup.toLin_apply g v
    rw [MulEquiv.apply_symm_apply] at hlin
    exact hlin.symm
  rcases hGal g with ⟨σ, hσ⟩
  refine ⟨σ, ?_⟩
  intro P
  obtain ⟨v, rfl⟩ := heHom_bij.2 P
  have h1 : Affine.Point.map (W' := E) σ.toAlgHom (eHom v).val = e (g.1 *ᵥ v) := hσ v
  rw [h1, hg_apply v]
  have h2 : e (φ v) = (eEquiv (eEquiv.symm (f (eEquiv v)))).val := rfl
  rw [h2, AddEquiv.apply_symm_apply]
  rfl

end TorsionBasisBridge

section EllipticDivisibility

open AlpogeStatements.EllipticPrimitiveDivisors
open scoped Classical

def xDenSeq {A B : ℤ} (P : ShortWeierstrassPoint A B) (n : ℤ) : ℤ :=
  (xDen (n.natAbs • P) : ℤ)

/-- Unconditional short-Weierstrass denominator primitive-divisor bridge (`alpoge` PR `#5`). -/
theorem xDen_hasPrimitivePrimeDivisor_atTop_of_bound {N : ℕ}
    (hStmt : EllipticPrimitiveDivisorBound N)
    (A B : ℤ) (hΔ : negCubicDiscr A B ≠ 0) (hMin : IsScalingMinimal A B)
    (P : ShortWeierstrassPoint A B) (hInf : ¬ IsOfFinAddOrder P) :
    ∀ᶠ n in Filter.atTop, FC.HasPrimitivePrimeDivisor (xDenSeq P) n := by
  rw [Filter.eventually_atTop]
  refine ⟨N, ?_⟩
  intro n hn
  rcases hStmt A B hΔ hMin P hInf n hn with ⟨p, hp, hdvd, hmin⟩
  refine ⟨p, hp, ?_, ?_⟩
  · simpa [xDenSeq] using Int.natCast_dvd_natCast.mpr hdvd
  · intro k hk1 hkn
    simpa [xDenSeq] using mt Int.natCast_dvd_natCast.mp (hmin k (by omega) hkn)

private noncomputable def firstApparition {A B : ℤ} (P : ShortWeierstrassPoint A B) (p : ℕ) : ℕ :=
  if h : ∃ m : ℕ, 0 < m ∧ p ∣ xDen (m • P) then Nat.find h else 0

private lemma eq_firstApparition_of_primitive {A B : ℤ} (P : ShortWeierstrassPoint A B)
    {n p : ℕ} (hn : 0 < n) (hdvd : p ∣ xDen (n • P))
    (hnot : ∀ m : ℕ, 0 < m → m < n → ¬ p ∣ xDen (m • P)) :
    n = firstApparition P p := by
  have hex : ∃ m : ℕ, 0 < m ∧ p ∣ xDen (m • P) := ⟨n, hn, hdvd⟩
  have hfa : firstApparition P p = Nat.find hex := dite_eq_left_of_eq_true (eq_true hex)
  rw [hfa]
  have hle : Nat.find hex ≤ n := Nat.find_min' hex ⟨hn, hdvd⟩
  have hge : n ≤ Nat.find hex :=
    Nat.le_of_not_lt fun hlt =>
      let hspec := Nat.find_spec hex
      hnot (Nat.find hex) hspec.1 hlt hspec.2
  omega

/-- **Unconditional Rank-of-Apparition Finite-Bad-Prime Elimination Theorem** (`alpoge` PR `#5`):
any finite set `S` of excluded primes can contribute primitive prime divisors at finitely many
indices (`≤ S.sup (firstApparition P)`), transferring eventual primitive prime divisors to `W`. -/
theorem eventually_hasPrimitivePrimeDivisor_of_goodPrimeSupport {N : ℕ}
    (hStmt : EllipticPrimitiveDivisorBound N)
    (W : ℤ → ℤ)
    (A B : ℤ) (hΔ : negCubicDiscr A B ≠ 0) (hMin : IsScalingMinimal A B)
    (P : ShortWeierstrassPoint A B) (hInf : ¬ IsOfFinAddOrder P)
    (S : Finset ℕ)
    (hGood : ∀ p : ℕ, p.Prime → p ∉ S → ∀ m : ℕ, 0 < m →
      ((p : ℤ) ∣ W m ↔ p ∣ xDen (m • P))) :
    ∀ᶠ n in Filter.atTop, FC.HasPrimitivePrimeDivisor W n := by
  rw [Filter.eventually_atTop]
  let N₀ : ℕ := max N (S.sup (firstApparition P) + 1) + 1
  refine ⟨N₀, ?_⟩
  intro n hn
  have hn_pos : 0 < n := by omega
  have hn_unif : N ≤ n := by
    have : N ≤ max N (S.sup (firstApparition P) + 1) := le_max_left _ _
    omega
  rcases hStmt A B hΔ hMin P hInf n hn_unif with ⟨p, hp, hdvd, hnot⟩
  have hp_not_mem : p ∉ S := by
    intro hpS
    have heq := eq_firstApparition_of_primitive P hn_pos hdvd hnot
    have hsup : firstApparition P p ≤ S.sup (firstApparition P) :=
      Finset.le_sup (f := firstApparition P) hpS
    have hbound : S.sup (firstApparition P) + 1 ≤ max N (S.sup (firstApparition P) + 1) :=
      le_max_right _ _
    omega
  refine ⟨p, hp, (hGood p hp hp_not_mem n hn_pos).mpr hdvd, ?_⟩
  intro k hk1 hkn
  exact mt (hGood p hp hp_not_mem k (by omega)).mp (hnot k (by omega) hkn)

def DivisionPolynomialGoodReductionSupport : Prop :=
  ∀ W : ℤ → ℤ,
    FC.EllipticDivisibilitySequence.IsNonsingularEDS W →
    (∀ n : ℤ, n ≠ 0 → W n ≠ 0) →
    ∃ (A B : ℤ) (P : ShortWeierstrassPoint A B) (S : Finset ℕ),
      negCubicDiscr A B ≠ 0 ∧
      IsScalingMinimal A B ∧
      ¬ IsOfFinAddOrder P ∧
      ∀ p : ℕ, p.Prime → p ∉ S → ∀ m : ℕ, 0 < m →
        ((p : ℤ) ∣ W m ↔ p ∣ xDen (m • P))

/-- Full bridge from `EllipticPrimitiveDivisorBound N` and `DivisionPolynomialGoodReductionSupport`
to `FC.EllipticDivisibilitySequence.silverman_eds_primitive_prime_divisors_statement` (`alpoge` PR `#5`). -/
theorem fc_silverman_eds_primitive_prime_divisors_of_bound {N : ℕ}
    (hStmt : EllipticPrimitiveDivisorBound N)
    (hGoodBridge : DivisionPolynomialGoodReductionSupport) :
    FC.EllipticDivisibilitySequence.silverman_eds_primitive_prime_divisors_statement := by
  intro W hEDS hNonzero
  rcases hGoodBridge W hEDS hNonzero with ⟨A, B, P, S, hΔ, hMin, hInf, hGood⟩
  exact eventually_hasPrimitivePrimeDivisor_of_goodPrimeSupport
    hStmt W A B hΔ hMin P hInf S hGood

end EllipticDivisibility

end SernauAbcAndAlpogeFCBridge

#print axioms SernauAbcAndAlpogeFCBridge.mathlib_radical_eq_fc_radical
#print axioms SernauAbcAndAlpogeFCBridge.coprime_iff_pairwise_coprime_of_add_eq
#print axioms SernauAbcAndAlpogeFCBridge.sernau_abc_finite_iff_fc_abc
#print axioms SernauAbcAndAlpogeFCBridge.sernau_abc_iff_fc_lt_constant_mul
#print axioms SernauAbcAndAlpogeFCBridge.fc_abc_iff_fc_quality
#print axioms SernauAbcAndAlpogeFCBridge.sernau_abc_explicit_imp_sernau_abc
#print axioms SernauAbcAndAlpogeFCBridge.alpoge_abcInequalityRationals_imp_sernau_abc
#print axioms SernauAbcAndAlpogeFCBridge.hurwitz_reciprocal_sum_le
#print axioms SernauAbcAndAlpogeFCBridge.sernau_fermat_catalan_iff_fc_fermat_catalan
#print axioms SernauAbcAndAlpogeFCBridge.fc_fermatCatalan_of_sernau_abc
#print axioms SernauAbcAndAlpogeFCBridge.fc_fermatCatalan_explicit_le_of_alpoge
#print axioms SernauAbcAndAlpogeFCBridge.fc_darmon_granville_of_sernau_abc
#print axioms SernauAbcAndAlpogeFCBridge.fc_beal_above_bound_of_alpoge
#print axioms SernauAbcAndAlpogeFCBridge.sernau_erdos_szemeredi_iff_fc_erdos_52
#print axioms SernauAbcAndAlpogeFCBridge.erdos_szemeredi_empty_at_eps_two_false
#print axioms SernauAbcAndAlpogeFCBridge.fc_erdos_52_of_alpoge
#print axioms SernauAbcAndAlpogeFCBridge.fc_erdos_936_all_four_of_sernau_abc
#print axioms SernauAbcAndAlpogeFCBridge.fc_erdos_936_all_four_of_alpoge
#print axioms SernauAbcAndAlpogeFCBridge.sernau_erh_iff_fc_erh
#print axioms SernauAbcAndAlpogeFCBridge.sernau_erh_entire_imp_fc_erh
#print axioms SernauAbcAndAlpogeFCBridge.fc_hooleyHypothesis_of_fc_erh
#print axioms SernauAbcAndAlpogeFCBridge.fc_artin_all_four_of_sernau_erh_entire
#print axioms SernauAbcAndAlpogeFCBridge.sernau_not_cm_iff_alpoge_withoutCM
#print axioms SernauAbcAndAlpogeFCBridge.fc_serre_uniformity_above_of_sernau_rat
#print axioms SernauAbcAndAlpogeFCBridge.fc_serre_uniformity_of_sernau_rat
#print axioms SernauAbcAndAlpogeFCBridge.full_imp_hasFullTorsionAction
#print axioms SernauAbcAndAlpogeFCBridge.xDen_hasPrimitivePrimeDivisor_atTop_of_bound
#print axioms SernauAbcAndAlpogeFCBridge.eventually_hasPrimitivePrimeDivisor_of_goodPrimeSupport
#print axioms SernauAbcAndAlpogeFCBridge.fc_silverman_eds_primitive_prime_divisors_of_bound
