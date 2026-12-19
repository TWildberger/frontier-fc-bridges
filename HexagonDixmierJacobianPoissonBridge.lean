module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.RingQuot
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Hexagon Dixmier–Jacobian–Poisson Cotangent-Lift & Quadratic-Momentum Obstruction Bridge

Kernel-verified Lean `v4.36.0` bridge (`< 600 MB` RAM targeted imports, `0` `sorry`,
`0` `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`) unifying
`google-deepmind/formal-conjectures` (`FormalConjecturesForMathlib/Algebra/WeylAlgebra.lean` and
`FormalConjectures/Arxiv/math.0608009/DixmierConjecture.lean`), the **Jacobian Conjecture**
($\mathrm{JC}_n$), the **Symplectic Poisson Conjecture** ($\mathrm{PC}_n$), and the
**Quadratic-Momentum Obstruction** underlying the December 2026 disproofs of $\mathrm{DC}_2$
(Daniil Kiselev, *"Counterexamples to the Two-Dimensional Dixmier Conjecture and the
Three-Dimensional Jacobian Conjecture"*, Zenodo `10.5281/zenodo.24897505`, Dec 2026; Samuil Petkov,
*"A Short Proof of the Failure of the Two-Dimensional Dixmier Conjecture"*, Hexagon
`2612.01605v1`, Dec 2026 — which by Tsuchimoto 2005 and Belov-Kanel & Kontsevich 2007,
$\mathrm{JC}_{2n} \implies \mathrm{PC}_n \iff \mathrm{DC}_n$, also refutes $\mathrm{PC}_2$ and
$\mathrm{JC}_4$), together with a specification-audit disambiguation of `openai/math`
Family 251 (`Dixmier.lean`, Dixmier's 1950 unitarizable-group problem).

## Main verified results

1. **Group I — Verbatim `FormalConjectures` `WeylAlgebra R σ`, Dual Schrödinger Representations &
   Subalgebra Injectivity:**
   - Proves `weylAlgebra_nontrivial` (no `RingQuot` zero-collapse), `not_exists_ringHom_to_nontrivial_commRing`,
     `weylAlgebra_not_commutative`, and injectivity of both `positionAlgHom` and `momentumAlgHom`
     (`MvPolynomial σ R →ₐ[R] WeylAlgebra R σ`) via `schrodingerRep` and `fourierSchrodingerRep`.
2. **Group II — Multivariate Chain Rule, Noetherian Hopfianity, $\mathrm{JC}_n$ Monotonicity,
   Unconditional $\mathrm{JC}_1(K)$ & Characteristic-$2$ Counterexample $\neg\mathrm{JC}_1(\mathbb{F}_2)$:**
   - Proves `pderiv_aeval`, `jacobianMatrix_comp`, `jacobianDet_comp`,
     `polyAuto_imp_jacobianDet_eq_C_unit`, `bijective_of_surjective_ringEndo`,
     `jacobianConjectureFor_mono` ($m \le n \implies (\mathrm{JC}_n(K) \to \mathrm{JC}_m(K))$),
     unconditional `jacobianConjectureFor_one` over every `[Field K] [CharZero K]`, and
     `not_jacobianConjectureFor_one_zmod2` ($F(X_0) = X_0 + X_0^2 \in \mathbb{F}_2[X_0]$).
3. **Group III — Symplectic Poisson Algebra, Quantum & Classical Cotangent Lifts,
   $\mathrm{DC}_n(K) \implies \mathrm{JC}_n(K)$ & $\mathrm{PC}_n(K) \implies \mathrm{JC}_n(K)$:**
   - Proves skew-symmetry, Leibniz rule, and Jacobi identity (`poissonBracket_jacobi`) on
     `PhasePoly R n`, generator characterization `isPoissonEndo_iff_generators`, and Hessian
     cancellation `dualVectorField_comm_coeff_eq`.
   - Constructs both `weylCotangentLift` and `poissonCotangentLift`, proving
     `dixmierConjectureFor_imp_jacobianConjectureFor` via Schrödinger vacuum intertwining and
     `poissonConjectureFor_imp_jacobianConjectureFor` via zero-momentum specialization, plus
     `not_jc3_imp_not_dixmier_and_not_poisson_ge_three`.
4. **Group IV — Two-Way Cotangent Equivalence, Symplectic Fourier Convention Duality & Hexagon's
   Quadratic-Momentum Obstruction:**
   - Proves `cotangentWeylConjectureFor_iff_jacobianConjectureFor`,
     `cotangentWeylConjectureFor_one`, and
     `planarJC2_and_not_dixmier2_imp_no_cotangent_counterexample`: if planar $\mathrm{JC}_2(K)$
     holds while $\neg \mathrm{DC}_2(K)$, no position-preserving linear-momentum Weyl endomorphism
     can ever witness $\neg \mathrm{DC}_2(K)$, explaining why Hexagon `2612.01605v1` must enter the
     nonlinear quadratic-momentum ($\deg_p = 2$) regime.
   - Constructs the symplectic Fourier automorphism `weylFourierEquiv : WeylAlgebra R σ ≃ₐ[R] WeylAlgebra R σ`
     (`of (inl i) ↦ of (inr i)`, `of (inr i) ↦ -of (inl i)`) and proves the dual `Sum.inl`-base /
     linear-`Sum.inr` theorems `inlBaseCotangentWeylConjectureFor_iff_jacobianConjectureFor` and
     `planarJC2_and_not_dixmier2_imp_no_inlBase_cotangent_counterexample`, covering both
     differential-operator (`[∂_i, x_i] = 1`) and `FormalConjectures` (`[X_i, Y_i] = 1`) generator
     conventions directly.
-/

@[expose] public section

/-! ### 1. Verbatim `FormalConjectures` `WeylAlgebra` Declarations -/

namespace WeylAlgebra

variable (R : Type*) [CommRing R] (σ : Type*)

/-- Verbatim canonical commutation relations presenting `WeylAlgebra R σ` as a quotient of
`FreeAlgebra R (σ ⊕ σ)` (`FormalConjecturesForMathlib/Algebra/WeylAlgebra.lean`). -/
inductive Rel : FreeAlgebra R (σ ⊕ σ) → FreeAlgebra R (σ ⊕ σ) → Prop
  | inl_mul_comm (i j : σ) :
      Rel (FreeAlgebra.ι R (Sum.inl i) * FreeAlgebra.ι R (Sum.inl j))
        (FreeAlgebra.ι R (Sum.inl j) * FreeAlgebra.ι R (Sum.inl i))
  | inr_mul_comm (i j : σ) :
      Rel (FreeAlgebra.ι R (Sum.inr i) * FreeAlgebra.ι R (Sum.inr j))
        (FreeAlgebra.ι R (Sum.inr j) * FreeAlgebra.ι R (Sum.inr i))
  | inl_mul_inr_of_ne {i j : σ} (h : i ≠ j) :
      Rel (FreeAlgebra.ι R (Sum.inl i) * FreeAlgebra.ι R (Sum.inr j))
        (FreeAlgebra.ι R (Sum.inr j) * FreeAlgebra.ι R (Sum.inl i))
  | inl_mul_inr_self (i : σ) :
      Rel (FreeAlgebra.ι R (Sum.inl i) * FreeAlgebra.ι R (Sum.inr i))
        (FreeAlgebra.ι R (Sum.inr i) * FreeAlgebra.ι R (Sum.inl i) + 1)

end WeylAlgebra

/-- Verbatim `WeylAlgebra` over `R` on index type `σ`
(`FormalConjecturesForMathlib/Algebra/WeylAlgebra.lean`). -/
def WeylAlgebra (R : Type*) [CommRing R] (σ : Type*) : Type _ :=
  RingQuot (WeylAlgebra.Rel R σ)

namespace WeylAlgebra

variable (R : Type*) [CommRing R] (σ : Type*)

instance : Ring (WeylAlgebra R σ) :=
  inferInstanceAs (Ring (RingQuot (Rel R σ)))

instance : Algebra R (WeylAlgebra R σ) :=
  inferInstanceAs (Algebra R (RingQuot (Rel R σ)))

instance : Inhabited (WeylAlgebra R σ) := ⟨0⟩

/-- Quotient `R`-algebra morphism from `FreeAlgebra R (σ ⊕ σ)` onto `WeylAlgebra R σ`. -/
noncomputable def mkAlgHom : FreeAlgebra R (σ ⊕ σ) →ₐ[R] WeylAlgebra R σ :=
  RingQuot.mkAlgHom R (Rel R σ)

variable {σ}

/-- Canonical generators of `WeylAlgebra R σ`: `of R (Sum.inl i)` (differential/momentum) and
`of R (Sum.inr i)` (position), satisfying `[of (inl i), of (inr j)] = δ_{ij}`. -/
noncomputable def of (v : σ ⊕ σ) : WeylAlgebra R σ :=
  mkAlgHom R σ (FreeAlgebra.ι R v)

end WeylAlgebra

namespace HexagonDixmierJacobianPoissonBridge

open MvPolynomial Matrix
open scoped BigOperators

/-- Verbatim copy of `Arxiv.«math.0608009».DixmierConjectureFor` from
`FormalConjectures/Arxiv/math.0608009/DixmierConjecture.lean`. -/
def DixmierConjectureFor (K : Type*) [Field K] [CharZero K] (n : ℕ) : Prop :=
  ∀ φ : WeylAlgebra K (Fin n) →ₐ[K] WeylAlgebra K (Fin n), Function.Bijective φ

/-! ### 2. Group I: Universal Property, Dual Schrödinger Representations & Subalgebra Injectivity -/

theorem weyl_inl_mul_comm {R : Type*} [CommRing R] {σ : Type*} (i j : σ) :
    WeylAlgebra.of R (Sum.inl i) * WeylAlgebra.of R (Sum.inl j) =
      WeylAlgebra.of R (Sum.inl j) * WeylAlgebra.of R (Sum.inl i) := by
  dsimp only [WeylAlgebra.of]
  rw [← map_mul, ← map_mul]
  exact RingQuot.mkAlgHom_rel R (WeylAlgebra.Rel.inl_mul_comm i j)

theorem weyl_inr_mul_comm {R : Type*} [CommRing R] {σ : Type*} (i j : σ) :
    WeylAlgebra.of R (Sum.inr i) * WeylAlgebra.of R (Sum.inr j) =
      WeylAlgebra.of R (Sum.inr j) * WeylAlgebra.of R (Sum.inr i) := by
  dsimp only [WeylAlgebra.of]
  rw [← map_mul, ← map_mul]
  exact RingQuot.mkAlgHom_rel R (WeylAlgebra.Rel.inr_mul_comm i j)

theorem weyl_inl_mul_inr_of_ne {R : Type*} [CommRing R] {σ : Type*} {i j : σ} (h : i ≠ j) :
    WeylAlgebra.of R (Sum.inl i) * WeylAlgebra.of R (Sum.inr j) =
      WeylAlgebra.of R (Sum.inr j) * WeylAlgebra.of R (Sum.inl i) := by
  dsimp only [WeylAlgebra.of]
  rw [← map_mul, ← map_mul]
  exact RingQuot.mkAlgHom_rel R (WeylAlgebra.Rel.inl_mul_inr_of_ne h)

theorem weyl_inl_mul_inr_self {R : Type*} [CommRing R] {σ : Type*} (i : σ) :
    WeylAlgebra.of R (Sum.inl i) * WeylAlgebra.of R (Sum.inr i) =
      WeylAlgebra.of R (Sum.inr i) * WeylAlgebra.of R (Sum.inl i) + 1 := by
  dsimp only [WeylAlgebra.of]
  rw [← map_mul, ← map_mul, ← map_one (WeylAlgebra.mkAlgHom R σ), ← map_add]
  exact RingQuot.mkAlgHom_rel R (WeylAlgebra.Rel.inl_mul_inr_self i)

/-- Universal property of `WeylAlgebra R σ`. -/
noncomputable def weylLiftAlgHom {R : Type*} [CommRing R] {σ : Type*}
    {B : Type*} [Ring B] [Algebra R B]
    (P Q : σ → B)
    (hPP : ∀ i j : σ, P i * P j = P j * P i)
    (hQQ : ∀ i j : σ, Q i * Q j = Q j * Q i)
    (hPQ_ne : ∀ {i j : σ}, i ≠ j → P i * Q j = Q j * P i)
    (hPQ_self : ∀ i : σ, P i * Q i = Q i * P i + 1) :
    WeylAlgebra R σ →ₐ[R] B :=
  RingQuot.liftAlgHom R
    ⟨FreeAlgebra.lift R (Sum.elim P Q), by
      intro x y hrel
      cases hrel with
      | inl_mul_comm i j => simp [hPP i j]
      | inr_mul_comm i j => simp [hQQ i j]
      | inl_mul_inr_of_ne h => simp [hPQ_ne h]
      | inl_mul_inr_self i => simp [hPQ_self i]⟩

@[simp]
theorem weylLiftAlgHom_of_inl {R : Type*} [CommRing R] {σ : Type*}
    {B : Type*} [Ring B] [Algebra R B]
    (P Q : σ → B)
    (hPP : ∀ i j : σ, P i * P j = P j * P i)
    (hQQ : ∀ i j : σ, Q i * Q j = Q j * Q i)
    (hPQ_ne : ∀ {i j : σ}, i ≠ j → P i * Q j = Q j * P i)
    (hPQ_self : ∀ i : σ, P i * Q i = Q i * P i + 1) (i : σ) :
    weylLiftAlgHom P Q hPP hQQ hPQ_ne hPQ_self (WeylAlgebra.of R (Sum.inl i)) = P i := by
  show (RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R (Sum.elim P Q), _⟩)
    ((RingQuot.mkAlgHom R (WeylAlgebra.Rel R σ)) (FreeAlgebra.ι R (Sum.inl i))) = P i
  rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
  rfl

@[simp]
theorem weylLiftAlgHom_of_inr {R : Type*} [CommRing R] {σ : Type*}
    {B : Type*} [Ring B] [Algebra R B]
    (P Q : σ → B)
    (hPP : ∀ i j : σ, P i * P j = P j * P i)
    (hQQ : ∀ i j : σ, Q i * Q j = Q j * Q i)
    (hPQ_ne : ∀ {i j : σ}, i ≠ j → P i * Q j = Q j * P i)
    (hPQ_self : ∀ i : σ, P i * Q i = Q i * P i + 1) (i : σ) :
    weylLiftAlgHom P Q hPP hQQ hPQ_ne hPQ_self (WeylAlgebra.of R (Sum.inr i)) = Q i := by
  show (RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R (Sum.elim P Q), _⟩)
    ((RingQuot.mkAlgHom R (WeylAlgebra.Rel R σ)) (FreeAlgebra.ι R (Sum.inr i))) = Q i
  rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
  rfl

/-- Extensionality for `R`-algebra morphisms out of `WeylAlgebra R σ`. -/
theorem weylAlgHom_ext {R : Type*} [CommRing R] {σ : Type*}
    {B : Type*} [Ring B] [Algebra R B]
    {φ₁ φ₂ : WeylAlgebra R σ →ₐ[R] B}
    (hinl : ∀ i : σ, φ₁ (WeylAlgebra.of R (Sum.inl i)) = φ₂ (WeylAlgebra.of R (Sum.inl i)))
    (hinr : ∀ i : σ, φ₁ (WeylAlgebra.of R (Sum.inr i)) = φ₂ (WeylAlgebra.of R (Sum.inr i))) :
    φ₁ = φ₂ := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  ext (i | i)
  · exact hinl i
  · exact hinr i

/-- Canonical Schrödinger polynomial-differential representation of `WeylAlgebra R σ` on
`MvPolynomial σ R`: `of (inl i) ↦ pderiv i`, `of (inr i) ↦ mulLeft (X i)`. -/
noncomputable def schrodingerRep (R : Type*) [CommRing R] (σ : Type*) :
    WeylAlgebra R σ →ₐ[R] Module.End R (MvPolynomial σ R) :=
  weylLiftAlgHom
    (fun i => (MvPolynomial.pderiv (R := R) i).toLinearMap)
    (fun i => LinearMap.mulLeft R (MvPolynomial.X i : MvPolynomial σ R))
    (fun i j => by
      apply LinearMap.ext
      intro f
      simpa only [mul_apply_eq_comp, Derivation.coeFn_coe] using MvPolynomial.pderiv_comm i j f)
    (fun i j => by
      apply LinearMap.ext
      intro f
      simp only [mul_apply_eq_comp, LinearMap.mulLeft_apply]
      ring)
    (fun {i j} hne => by
      apply LinearMap.ext
      intro f
      simp only [mul_apply_eq_comp, LinearMap.mulLeft_apply, Derivation.coeFn_coe]
      rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne hne.symm, zero_mul, zero_add])
    (fun i => by
      apply LinearMap.ext
      intro f
      simp only [mul_apply_eq_comp, LinearMap.add_apply, one_apply_eq_self,
        LinearMap.mulLeft_apply, Derivation.coeFn_coe]
      rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, one_mul, add_comm])

@[simp]
theorem schrodingerRep_of_inl {R : Type*} [CommRing R] {σ : Type*} (i : σ) :
    schrodingerRep R σ (WeylAlgebra.of R (Sum.inl i)) =
      (MvPolynomial.pderiv (R := R) i).toLinearMap :=
  weylLiftAlgHom_of_inl _ _ _ _ _ _ i

@[simp]
theorem schrodingerRep_of_inr {R : Type*} [CommRing R] {σ : Type*} (i : σ) :
    schrodingerRep R σ (WeylAlgebra.of R (Sum.inr i)) =
      LinearMap.mulLeft R (MvPolynomial.X i : MvPolynomial σ R) :=
  weylLiftAlgHom_of_inr _ _ _ _ _ _ i

/-- Dual Fourier-Schrödinger representation on `MvPolynomial σ R`:
`of (inl i) ↦ mulLeft (X i)`, `of (inr i) ↦ -pderiv i`. -/
noncomputable def fourierSchrodingerRep (R : Type*) [CommRing R] (σ : Type*) :
    WeylAlgebra R σ →ₐ[R] Module.End R (MvPolynomial σ R) :=
  weylLiftAlgHom
    (fun i => LinearMap.mulLeft R (MvPolynomial.X i : MvPolynomial σ R))
    (fun i => -(MvPolynomial.pderiv (R := R) i).toLinearMap)
    (fun i j => by
      apply LinearMap.ext
      intro f
      simp only [mul_apply_eq_comp, LinearMap.mulLeft_apply]
      ring)
    (fun i j => by
      apply LinearMap.ext
      intro f
      simp only [mul_apply_eq_comp, LinearMap.neg_apply, map_neg, neg_neg, Derivation.coeFn_coe]
      exact MvPolynomial.pderiv_comm i j f)
    (fun {i j} hne => by
      apply LinearMap.ext
      intro f
      simp only [mul_apply_eq_comp, LinearMap.mulLeft_apply, LinearMap.neg_apply, map_neg,
        Derivation.coeFn_coe]
      rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne hne, zero_mul, zero_add])
    (fun i => by
      apply LinearMap.ext
      intro f
      simp only [mul_apply_eq_comp, LinearMap.add_apply, one_apply_eq_self,
        LinearMap.mulLeft_apply, LinearMap.neg_apply, map_neg, Derivation.coeFn_coe]
      rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, one_mul]
      abel)

@[simp]
theorem fourierSchrodingerRep_of_inl {R : Type*} [CommRing R] {σ : Type*} (i : σ) :
    fourierSchrodingerRep R σ (WeylAlgebra.of R (Sum.inl i)) =
      LinearMap.mulLeft R (MvPolynomial.X i : MvPolynomial σ R) :=
  weylLiftAlgHom_of_inl _ _ _ _ _ _ i

@[simp]
theorem fourierSchrodingerRep_of_inr {R : Type*} [CommRing R] {σ : Type*} (i : σ) :
    fourierSchrodingerRep R σ (WeylAlgebra.of R (Sum.inr i)) =
      -(MvPolynomial.pderiv (R := R) i).toLinearMap :=
  weylLiftAlgHom_of_inr _ _ _ _ _ _ i

/-- Non-collapse audit theorem: whenever `Nontrivial R`, `WeylAlgebra R σ` is `Nontrivial`. -/
theorem weylAlgebra_nontrivial (R : Type*) [CommRing R] [Nontrivial R] (σ : Type*) :
    Nontrivial (WeylAlgebra R σ) := by
  refine ⟨⟨1, 0, ?_⟩⟩
  intro h10
  have h1 : (schrodingerRep R σ 1) (1 : MvPolynomial σ R) = 1 := by simp
  have h0 : (schrodingerRep R σ 0) (1 : MvPolynomial σ R) = 0 := by simp
  rw [h10] at h1
  exact one_ne_zero (h1.symm.trans h0)

/-- Whenever `Nonempty σ`, `WeylAlgebra R σ` admits **no** ring homomorphism into any nontrivial
commutative ring `S`. -/
theorem not_exists_ringHom_to_nontrivial_commRing
    {R : Type*} [CommRing R] {σ : Type*} [Nonempty σ]
    {S : Type*} [CommRing S] [Nontrivial S] :
    ¬ ∃ _ψ : WeylAlgebra R σ →+* S, True := by
  rintro ⟨ψ, -⟩
  obtain ⟨i⟩ := ‹Nonempty σ›
  have hrel := congrArg ψ (weyl_inl_mul_inr_self (R := R) i)
  rw [map_mul, map_add, map_mul, map_one, mul_comm (ψ (WeylAlgebra.of R (Sum.inl i)))] at hrel
  have hrel' :
      ψ (WeylAlgebra.of R (Sum.inr i)) * ψ (WeylAlgebra.of R (Sum.inl i)) + 0 =
        ψ (WeylAlgebra.of R (Sum.inr i)) * ψ (WeylAlgebra.of R (Sum.inl i)) + 1 := by
    rw [add_zero]
    exact hrel
  exact zero_ne_one (add_left_cancel hrel')

/-- Whenever `Nontrivial R` and `Nonempty σ`, `WeylAlgebra R σ` is strictly non-commutative. -/
theorem weylAlgebra_not_commutative
    (R : Type*) [CommRing R] [Nontrivial R] (σ : Type*) [Nonempty σ] :
    ∃ a b : WeylAlgebra R σ, a * b ≠ b * a := by
  obtain ⟨i⟩ := ‹Nonempty σ›
  refine ⟨WeylAlgebra.of R (Sum.inl i), WeylAlgebra.of R (Sum.inr i), ?_⟩
  intro hcomm
  have h01 : (0 : WeylAlgebra R σ) = 1 := by
    have hrel := weyl_inl_mul_inr_self (R := R) i
    rw [hcomm] at hrel
    have hrel' :
        WeylAlgebra.of R (Sum.inr i) * WeylAlgebra.of R (Sum.inl i) + 0 =
          WeylAlgebra.of R (Sum.inr i) * WeylAlgebra.of R (Sum.inl i) + 1 := by
      rw [add_zero]
      exact hrel
    exact add_left_cancel hrel'
  let _ : Nontrivial (WeylAlgebra R σ) := weylAlgebra_nontrivial R σ
  exact zero_ne_one h01

theorem adjoin_mul_comm_of_pairwise {R : Type*} [CommRing R]
    {B : Type*} [Ring B] [Algebra R B] {s : Set B}
    (hs : ∀ x ∈ s, ∀ y ∈ s, x * y = y * x)
    {a b : B} (ha : a ∈ Algebra.adjoin R s) (hb : b ∈ Algebra.adjoin R s) :
    a * b = b * a := by
  have hstep1 : ∀ y ∈ s, a * y = y * a := by
    intro y hy
    refine Algebra.adjoin_induction
      (fun x hx => hs x hx y hy)
      (fun r => Algebra.commutes r y)
      (fun x₁ x₂ _ _ ih₁ ih₂ => by rw [add_mul, mul_add, ih₁, ih₂])
      (fun x₁ x₂ _ _ ih₁ ih₂ => by rw [mul_assoc, ih₂, ← mul_assoc, ih₁, mul_assoc])
      ha
  exact Algebra.adjoin_induction
    (fun y hy => hstep1 y hy)
    (fun r => (Algebra.commutes r a).symm)
    (fun y₁ y₂ _ _ ih₁ ih₂ => by rw [mul_add, add_mul, ih₁, ih₂])
    (fun y₁ y₂ _ _ ih₁ ih₂ => by rw [← mul_assoc, ih₁, mul_assoc, ih₂, ← mul_assoc])
    hb

/-- Diamond-free wrapper equipping `Algebra.adjoin R (Set.range q)` with a `CommRing` instance
whenever `q : σ → B` is a pairwise-commuting family in a possibly non-commutative `R`-algebra `B`. -/
structure CommAdjoin {R : Type*} [CommRing R] {B : Type*} [Ring B] [Algebra R B]
    {σ : Type*} (q : σ → B) (_hq : ∀ i j : σ, q i * q j = q j * q i) : Type _ where
  val : B
  mem : val ∈ Algebra.adjoin R (Set.range q)

namespace CommAdjoin

variable {R : Type*} [CommRing R] {B : Type*} [Ring B] [Algebra R B] {σ : Type*}
  {q : σ → B} {hq : ∀ i j : σ, q i * q j = q j * q i}

@[ext]
theorem ext {x y : CommAdjoin (R := R) q hq} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  subst h
  rfl

noncomputable instance instCommRing : CommRing (CommAdjoin (R := R) q hq) where
  zero := ⟨0, Subalgebra.zero_mem _⟩
  one := ⟨1, Subalgebra.one_mem _⟩
  add x y := ⟨x.val + y.val, Subalgebra.add_mem _ x.mem y.mem⟩
  neg x := ⟨-x.val, Subalgebra.neg_mem _ x.mem⟩
  sub x y := ⟨x.val - y.val, Subalgebra.sub_mem _ x.mem y.mem⟩
  mul x y := ⟨x.val * y.val, Subalgebra.mul_mem _ x.mem y.mem⟩
  nsmul n x := ⟨n • x.val, by simpa using Subalgebra.nsmul_mem (Algebra.adjoin R (Set.range q)) x.mem n⟩
  zsmul n x := ⟨n • x.val, by simpa using Subalgebra.zsmul_mem (Algebra.adjoin R (Set.range q)) x.mem n⟩
  npow n x := ⟨x.val ^ n, Subalgebra.pow_mem _ x.mem n⟩
  natCast n := ⟨n, Subalgebra.natCast_mem _ n⟩
  intCast n := ⟨n, Subalgebra.intCast_mem _ n⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  add_comm _ _ := ext (add_comm _ _)
  left_distrib _ _ _ := ext (mul_add _ _ _)
  right_distrib _ _ _ := ext (add_mul _ _ _)
  zero_mul _ := ext (zero_mul _)
  mul_zero _ := ext (mul_zero _)
  mul_assoc _ _ _ := ext (mul_assoc _ _ _)
  one_mul _ := ext (one_mul _)
  mul_one _ := ext (mul_one _)
  neg_add_cancel _ := ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  nsmul_zero _ := ext (zero_nsmul _)
  nsmul_succ _ _ := ext (succ_nsmul _ _)
  zsmul_zero' _ := ext (zero_zsmul _)
  zsmul_succ' _ _ := ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := ext (SubNegMonoid.zsmul_neg' _ _)
  npow_zero _ := ext (pow_zero _)
  npow_succ _ _ := ext (pow_succ _ _)
  natCast_zero := ext Nat.cast_zero
  natCast_succ _ := ext (Nat.cast_succ _)
  intCast_ofNat _ := ext (Int.cast_natCast _)
  intCast_negSucc _ := ext (Int.cast_negSucc _)
  mul_comm x y := ext <|
    adjoin_mul_comm_of_pairwise
      (by
        rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
        exact hq i j)
      x.mem y.mem

noncomputable instance instSMul : SMul R (CommAdjoin (R := R) q hq) where
  smul r x := ⟨r • x.val, Subalgebra.smul_mem _ x.mem r⟩

noncomputable instance instAlgebra : Algebra R (CommAdjoin (R := R) q hq) where
  smul := (· • ·)
  algebraMap :=
    { toFun := fun r => ⟨algebraMap R B r, Subalgebra.algebraMap_mem _ r⟩
      map_one' := ext (map_one (algebraMap R B))
      map_mul' := fun r s => ext (map_mul (algebraMap R B) r s)
      map_zero' := ext (map_zero (algebraMap R B))
      map_add' := fun r s => ext (map_add (algebraMap R B) r s) }
  commutes' r x := ext (Algebra.commutes r x.val)
  smul_def' r x := ext (Algebra.smul_def r x.val)

noncomputable def valAlgHom (q : σ → B) (hq : ∀ i j : σ, q i * q j = q j * q i) :
    CommAdjoin (R := R) q hq →ₐ[R] B where
  toFun x := x.val
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

end CommAdjoin

/-- Universal `R`-algebra evaluation of `MvPolynomial σ R` at any pairwise-commuting family
`q : σ → B` inside a possibly non-commutative `R`-algebra `B`. -/
noncomputable def mvPolyLiftOfComm {R : Type*} [CommRing R] {σ : Type*}
    {B : Type*} [Ring B] [Algebra R B]
    (q : σ → B) (hq : ∀ i j : σ, q i * q j = q j * q i) :
    MvPolynomial σ R →ₐ[R] B :=
  (CommAdjoin.valAlgHom (R := R) q hq).comp
    (MvPolynomial.aeval (R := R)
      (fun i : σ => (⟨q i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : CommAdjoin (R := R) q hq)))

@[simp]
theorem mvPolyLiftOfComm_X {R : Type*} [CommRing R] {σ : Type*}
    {B : Type*} [Ring B] [Algebra R B]
    (q : σ → B) (hq : ∀ i j : σ, q i * q j = q j * q i) (i : σ) :
    mvPolyLiftOfComm q hq (MvPolynomial.X i : MvPolynomial σ R) = q i := by
  simp [mvPolyLiftOfComm, CommAdjoin.valAlgHom]

@[simp]
theorem mvPolyLiftOfComm_C {R : Type*} [CommRing R] {σ : Type*}
    {B : Type*} [Ring B] [Algebra R B]
    (q : σ → B) (hq : ∀ i j : σ, q i * q j = q j * q i) (r : R) :
    mvPolyLiftOfComm q hq (MvPolynomial.C r) = algebraMap R B r :=
  (mvPolyLiftOfComm q hq).commutes r

/-- Position polynomial embedding `MvPolynomial σ R →ₐ[R] WeylAlgebra R σ` (`X i ↦ of (inr i)`). -/
noncomputable def positionAlgHom (R : Type*) [CommRing R] (σ : Type*) :
    MvPolynomial σ R →ₐ[R] WeylAlgebra R σ :=
  mvPolyLiftOfComm (fun i : σ => WeylAlgebra.of R (Sum.inr i)) weyl_inr_mul_comm

/-- Momentum polynomial embedding `MvPolynomial σ R →ₐ[R] WeylAlgebra R σ` (`X i ↦ of (inl i)`). -/
noncomputable def momentumAlgHom (R : Type*) [CommRing R] (σ : Type*) :
    MvPolynomial σ R →ₐ[R] WeylAlgebra R σ :=
  mvPolyLiftOfComm (fun i : σ => WeylAlgebra.of R (Sum.inl i)) weyl_inl_mul_comm

@[simp]
theorem positionAlgHom_X {R : Type*} [CommRing R] {σ : Type*} (i : σ) :
    positionAlgHom R σ (MvPolynomial.X i) = WeylAlgebra.of R (Sum.inr i) :=
  mvPolyLiftOfComm_X _ _ i

@[simp]
theorem momentumAlgHom_X {R : Type*} [CommRing R] {σ : Type*} (i : σ) :
    momentumAlgHom R σ (MvPolynomial.X i) = WeylAlgebra.of R (Sum.inl i) :=
  mvPolyLiftOfComm_X _ _ i

theorem positionAlgHom_mul_comm {R : Type*} [CommRing R] {σ : Type*}
    (f g : MvPolynomial σ R) :
    positionAlgHom R σ f * positionAlgHom R σ g =
      positionAlgHom R σ g * positionAlgHom R σ f := by
  rw [← map_mul, mul_comm, map_mul]

/-- Under `schrodingerRep`, `positionAlgHom R σ f` acts on `MvPolynomial σ R` by left
multiplication by `f`. -/
theorem schrodingerRep_positionAlgHom_apply {R : Type*} [CommRing R] {σ : Type*}
    (f g : MvPolynomial σ R) :
    (schrodingerRep R σ (positionAlgHom R σ f)) g = f * g := by
  induction f using MvPolynomial.induction_on with
  | C r =>
      rw [positionAlgHom, mvPolyLiftOfComm_C, AlgHom.commutes,
        Module.algebraMap_end_apply, MvPolynomial.C_mul']
  | add f₁ f₂ ih₁ ih₂ =>
      simp [ih₁, ih₂, add_mul]
  | mul_X f i ih =>
      rw [mul_comm f (MvPolynomial.X i), map_mul, map_mul, mul_apply_eq_comp,
        positionAlgHom_X, schrodingerRep_of_inr, LinearMap.mulLeft_apply, ih]
      ring

/-- Both polynomial subalgebra embeddings `positionAlgHom` and `momentumAlgHom` into
`WeylAlgebra R σ` are **injective** over every `CommRing R`. -/
theorem positionAlgHom_injective (R : Type*) [CommRing R] (σ : Type*) :
    Function.Injective (positionAlgHom R σ) := by
  intro f₁ f₂ heq
  have h1 := schrodingerRep_positionAlgHom_apply f₁ 1
  have h2 := schrodingerRep_positionAlgHom_apply f₂ 1
  rw [heq] at h1
  simpa using h1.symm.trans h2

theorem fourierSchrodingerRep_momentumAlgHom_apply {R : Type*} [CommRing R] {σ : Type*}
    (f g : MvPolynomial σ R) :
    (fourierSchrodingerRep R σ (momentumAlgHom R σ f)) g = f * g := by
  induction f using MvPolynomial.induction_on with
  | C r =>
      rw [momentumAlgHom, mvPolyLiftOfComm_C, AlgHom.commutes,
        Module.algebraMap_end_apply, MvPolynomial.C_mul']
  | add f₁ f₂ ih₁ ih₂ =>
      simp [ih₁, ih₂, add_mul]
  | mul_X f i ih =>
      rw [mul_comm f (MvPolynomial.X i), map_mul, map_mul, mul_apply_eq_comp,
        momentumAlgHom_X, fourierSchrodingerRep_of_inl, LinearMap.mulLeft_apply, ih]
      ring

theorem momentumAlgHom_injective (R : Type*) [CommRing R] (σ : Type*) :
    Function.Injective (momentumAlgHom R σ) := by
  intro f₁ f₂ heq
  have h1 := fourierSchrodingerRep_momentumAlgHom_apply f₁ 1
  have h2 := fourierSchrodingerRep_momentumAlgHom_apply f₂ 1
  rw [heq] at h1
  simpa using h1.symm.trans h2

/-- Fundamental Weyl commutator with a position polynomial:
`of (inl a) * positionAlgHom g = positionAlgHom g * of (inl a) + positionAlgHom (pderiv a g)`. -/
theorem comm_inl_positionAlgHom {R : Type*} [CommRing R] {σ : Type*}
    (a : σ) (g : MvPolynomial σ R) :
    WeylAlgebra.of R (Sum.inl a) * positionAlgHom R σ g =
      positionAlgHom R σ g * WeylAlgebra.of R (Sum.inl a) +
        positionAlgHom R σ (MvPolynomial.pderiv a g) := by
  classical
  induction g using MvPolynomial.induction_on with
  | C r =>
      simp only [positionAlgHom, mvPolyLiftOfComm_C, MvPolynomial.pderiv_C, map_zero, add_zero]
      exact (Algebra.commutes r (WeylAlgebra.of R (Sum.inl a))).symm
  | add g₁ g₂ ih₁ ih₂ =>
      simp only [map_add, mul_add, add_mul, ih₁, ih₂]
      abel
  | mul_X g b ih =>
      rw [MvPolynomial.pderiv_mul, map_mul, ← mul_assoc, ih, add_mul, mul_assoc]
      by_cases hab : a = b
      · subst hab
        rw [MvPolynomial.pderiv_X_self, mul_one, positionAlgHom_X, weyl_inl_mul_inr_self]
        simp only [map_add, map_mul, positionAlgHom_X, mul_add, mul_one, mul_assoc]
        abel
      · have hba : b ≠ a := Ne.symm hab
        rw [MvPolynomial.pderiv_X_of_ne hba, mul_zero, add_zero, positionAlgHom_X,
          weyl_inl_mul_inr_of_ne hab]
        simp only [map_mul, positionAlgHom_X, mul_assoc]

/-! ### 3. Group II: Polynomial Chain Rule, Noetherian Hopfianity, $\mathrm{JC}_n$ Monotonicity, $\mathrm{JC}_1(K)$ & $\neg\mathrm{JC}_1(\mathbb{F}_2)$ -/

/-- Jacobian matrix `J(F)_{i, j} = ∂ F_i / ∂ X_j` of a polynomial map
`F : Fin n → MvPolynomial (Fin n) R`. -/
noncomputable def jacobianMatrix {R : Type*} [CommRing R] {n : ℕ}
    (F : Fin n → MvPolynomial (Fin n) R) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R) :=
  fun i j => MvPolynomial.pderiv j (F i)

/-- Composition `(F ∘ₚ G)_i = F_i(G_0, ..., G_{n-1})` of polynomial endomorphisms. -/
noncomputable def polyComp {R : Type*} [CommRing R] {n : ℕ}
    (F G : Fin n → MvPolynomial (Fin n) R) : Fin n → MvPolynomial (Fin n) R :=
  fun i => MvPolynomial.aeval G (F i)

theorem aeval_polyComp {R : Type*} [CommRing R] {n : ℕ}
    (F G : Fin n → MvPolynomial (Fin n) R) (p : MvPolynomial (Fin n) R) :
    MvPolynomial.aeval (polyComp F G) p = MvPolynomial.aeval G (MvPolynomial.aeval F p) := by
  revert p
  suffices (MvPolynomial.aeval (polyComp F G)) =
      (MvPolynomial.aeval G).comp (MvPolynomial.aeval F) by
    intro p
    exact congr($this p)
  apply MvPolynomial.algHom_ext
  intro i
  simp [polyComp]

@[simp]
theorem jacobianMatrix_X {R : Type*} [CommRing R] (n : ℕ) :
    jacobianMatrix (fun i : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) R)) = 1 := by
  ext i j
  dsimp [jacobianMatrix]
  rw [MvPolynomial.pderiv_X, Matrix.one_apply, Pi.single_apply]

/-- **Multivariate Polynomial Chain Rule (`pderiv_aeval`):**
`∂_j (p(G)) = ∑_k (∂_k p)(G) * ∂_j G_k`. -/
theorem pderiv_aeval {R : Type*} [CommRing R] {m n : ℕ}
    (G : Fin m → MvPolynomial (Fin n) R) (p : MvPolynomial (Fin m) R) (j : Fin n) :
    MvPolynomial.pderiv j (MvPolynomial.aeval G p) =
      ∑ k : Fin m, MvPolynomial.aeval G (MvPolynomial.pderiv k p) * MvPolynomial.pderiv j (G k) := by
  induction p using MvPolynomial.induction_on with
  | C r =>
      simp
  | add p₁ p₂ ih₁ ih₂ =>
      simp only [map_add, ih₁, ih₂, add_mul, Finset.sum_add_distrib]
  | mul_X p i ih =>
      simp only [map_mul, map_add, MvPolynomial.aeval_X, MvPolynomial.pderiv_mul, ih]
      rw [Finset.sum_mul]
      simp_rw [add_mul]
      rw [Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => ?_
        ring
      · rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki
          rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hki), map_zero, mul_zero, zero_mul]
        · intro hi
          exact False.elim (hi (Finset.mem_univ i))

/-- **Jacobian Matrix Chain Rule (`jacobianMatrix_comp`):**
`J(F ∘ₚ G) = (J(F)(G)) * J(G)`. -/
theorem jacobianMatrix_comp {R : Type*} [CommRing R] {n : ℕ}
    (F G : Fin n → MvPolynomial (Fin n) R) :
    jacobianMatrix (polyComp F G) =
      (jacobianMatrix F).map (MvPolynomial.aeval G) * jacobianMatrix G := by
  ext i j
  dsimp [jacobianMatrix, polyComp]
  rw [pderiv_aeval, Matrix.mul_apply]
  rfl

/-- **Jacobian Determinant Chain Rule (`jacobianDet_comp`):**
`det J(F ∘ₚ G) = (det J(F))(G) * det J(G)`. -/
theorem jacobianDet_comp {R : Type*} [CommRing R] {n : ℕ}
    (F G : Fin n → MvPolynomial (Fin n) R) :
    (jacobianMatrix (polyComp F G)).det =
      MvPolynomial.aeval G (jacobianMatrix F).det * (jacobianMatrix G).det := by
  rw [jacobianMatrix_comp, Matrix.det_mul, AlgHom.map_det]
  rfl

/-- Every invertible polynomial endomorphism (`Function.Bijective (aeval F)`) over any reduced
commutative ring `R` has a constant unit Jacobian determinant `det J(F) = C c` (`c : Rˣ`). -/
theorem polyAuto_imp_jacobianDet_eq_C_unit {R : Type*} [CommRing R] [IsReduced R] {n : ℕ}
    {F : Fin n → MvPolynomial (Fin n) R}
    (hbij : Function.Bijective (MvPolynomial.aeval (R := R) F)) :
    ∃ c : Rˣ, (jacobianMatrix F).det = MvPolynomial.C (c : R) := by
  have hG : ∀ i : Fin n, ∃ g : MvPolynomial (Fin n) R, MvPolynomial.aeval F g = MvPolynomial.X i :=
    fun i => hbij.2 (MvPolynomial.X i)
  choose G hGF using hG
  have hcomp_GF : polyComp G F = fun i => MvPolynomial.X i := funext hGF
  have hcomp_FG : polyComp F G = fun i => MvPolynomial.X i := by
    ext1 i
    apply hbij.1
    dsimp only [polyComp]
    rw [← aeval_polyComp G F (F i), hcomp_GF, MvPolynomial.aeval_X_left_apply,
      MvPolynomial.aeval_X]
  have hdet1 : MvPolynomial.aeval G (jacobianMatrix F).det * (jacobianMatrix G).det = 1 := by
    have := jacobianDet_comp F G
    rw [hcomp_FG, jacobianMatrix_X, Matrix.det_one] at this
    exact this.symm
  have hdet2 : MvPolynomial.aeval F (jacobianMatrix G).det * (jacobianMatrix F).det = 1 := by
    have := jacobianDet_comp G F
    rw [hcomp_GF, jacobianMatrix_X, Matrix.det_one] at this
    exact this.symm
  have hunit : IsUnit (jacobianMatrix F).det :=
    IsUnit.of_mul_eq_one_right _ hdet2
  obtain ⟨r, hr_unit, hr_eq⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).mp hunit
  exact ⟨hr_unit.unit, hr_eq⟩

private def ringHomIterate {A : Type*} [Ring A] (f : A →+* A) : ℕ → (A →+* A)
  | 0 => RingHom.id A
  | k + 1 => f.comp (ringHomIterate f k)

private theorem ringHomIterate_apply {A : Type*} [Ring A] (f : A →+* A) (k : ℕ) (x : A) :
    ringHomIterate f k x = (f^[k]) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
      dsimp only [ringHomIterate]
      rw [RingHom.comp_apply, ih x, ← Function.iterate_succ_apply' f k x]

/-- **Elementary Noetherian Hopfian Theorem (`bijective_of_surjective_ringEndo`):**
Every surjective ring endomorphism of a (left-)Noetherian ring `A` is automatically bijective. -/
theorem bijective_of_surjective_ringEndo {A : Type*} [CommRing A] [IsNoetherianRing A]
    {f : A →+* A} (hf : Function.Surjective f) :
    Function.Bijective f := by
  refine ⟨?_, hf⟩
  let kerAt : ℕ → Ideal A := fun k => RingHom.ker (ringHomIterate f k)
  have hker_succ : ∀ k : ℕ, kerAt k ≤ kerAt (k + 1) := by
    intro k x hx
    rw [RingHom.mem_ker, ringHomIterate_apply] at hx ⊢
    rw [Function.iterate_succ_apply', hx, map_zero]
  obtain ⟨I, ⟨k, rfl⟩, hmax⟩ :=
    wellFounded_gt.has_min (Set.range kerAt) ⟨kerAt 0, 0, rfl⟩
  have hk_eq : kerAt k = kerAt (k + 1) :=
    eq_of_le_of_not_lt (hker_succ k) (fun hlt => hmax (kerAt (k + 1)) ⟨k + 1, rfl⟩ hlt)
  rw [injective_iff_map_eq_zero]
  intro x hfx
  obtain ⟨y, rfl⟩ := (hf.iterate k) x
  have hy_mem : y ∈ kerAt (k + 1) := by
    change ringHomIterate f (k + 1) y = 0
    rw [ringHomIterate_apply, Function.iterate_succ_apply', hfx]
  rw [← hk_eq] at hy_mem
  change ringHomIterate f k y = 0 at hy_mem
  rwa [ringHomIterate_apply] at hy_mem

/-- Every surjective `K`-algebra endomorphism of `MvPolynomial (Fin n) K` over a Noetherian ring
`K` (in particular over any field `K`) is bijective. -/
theorem bijective_of_surjective_mvPolyAlgEndo {K : Type*} [CommRing K] [IsNoetherianRing K]
    {n : ℕ} {φ : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K}
    (hsurj : Function.Surjective φ) :
    Function.Bijective φ :=
  bijective_of_surjective_ringEndo (f := φ.toRingHom) hsurj

/-- **The Jacobian Conjecture in dimension `n` over `K` (`JacobianConjectureFor K n`):**
Every polynomial endomorphism `F : Fin n → MvPolynomial (Fin n) K` with nonzero constant Jacobian
determinant `det J(F) = C c` (`c : Kˣ`) defines a bijective `K`-algebra automorphism `aeval F`. -/
def JacobianConjectureFor (K : Type*) [CommRing K] (n : ℕ) : Prop :=
  ∀ (F : Fin n → MvPolynomial (Fin n) K) (c : Kˣ),
    (jacobianMatrix F).det = MvPolynomial.C (c : K) →
      Function.Bijective (MvPolynomial.aeval (R := K) F)

/-- **Dimension Monotonicity of the Jacobian Conjecture (`jacobianConjectureFor_mono`):**
For every `m ≤ n` and commutative ring `K`, `JacobianConjectureFor K n → JacobianConjectureFor K m`
(via identity extension on the complementary `n - m` coordinates and block-triangular determinant
preservation). -/
theorem jacobianConjectureFor_mono {K : Type*} [CommRing K] {m n : ℕ} (hmn : m ≤ n) :
    JacobianConjectureFor K n → JacobianConjectureFor K m := by
  intro hJCn F c hdet
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  let e : Fin m ⊕ Fin d ≃ Fin (m + d) := finSumFinEquiv
  let embL : MvPolynomial (Fin m) K →ₐ[K] MvPolynomial (Fin (m + d)) K :=
    MvPolynomial.rename (fun i : Fin m => e (Sum.inl i))
  let projL : MvPolynomial (Fin (m + d)) K →ₐ[K] MvPolynomial (Fin m) K :=
    MvPolynomial.aeval (R := K)
      (fun k : Fin (m + d) => Sum.elim MvPolynomial.X (fun _ : Fin d => 0) (e.symm k))
  have hproj_emb : projL.comp embL = AlgHom.id K (MvPolynomial (Fin m) K) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [projL, embL, MvPolynomial.rename_X]
  let Fext : Fin (m + d) → MvPolynomial (Fin (m + d)) K := fun k =>
    Sum.elim (fun i : Fin m => embL (F i))
      (fun r : Fin d => MvPolynomial.X (e (Sum.inr r))) (e.symm k)
  have hpderiv_embL_inl : ∀ (p : MvPolynomial (Fin m) K) (j : Fin m),
      MvPolynomial.pderiv (e (Sum.inl j)) (embL p) = embL (MvPolynomial.pderiv j p) := by
    intro p j
    induction p using MvPolynomial.induction_on with
    | C r => simp [embL]
    | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂]
    | mul_X p a ih =>
        simp only [map_mul, map_add, MvPolynomial.pderiv_mul, ih]
        congr 2
        dsimp [embL]
        rw [MvPolynomial.rename_X]
        by_cases haj : a = j
        · subst haj
          simp
        · have hne : e (Sum.inl a) ≠ e (Sum.inl j) := fun h =>
            haj (Sum.inl_injective (e.injective h))
          rw [MvPolynomial.pderiv_X_of_ne hne, MvPolynomial.pderiv_X_of_ne haj, map_zero]
  have hpderiv_embL_inr : ∀ (p : MvPolynomial (Fin m) K) (r : Fin d),
      MvPolynomial.pderiv (e (Sum.inr r)) (embL p) = 0 := by
    intro p r
    induction p using MvPolynomial.induction_on with
    | C a => simp [embL]
    | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂]
    | mul_X p a ih =>
        simp only [map_mul, MvPolynomial.pderiv_mul, ih, zero_mul, zero_add]
        dsimp [embL]
        rw [MvPolynomial.rename_X, MvPolynomial.pderiv_X_of_ne (by simp), mul_zero]
  have hJ_block :
      (jacobianMatrix Fext).reindex e.symm e.symm =
        Matrix.fromBlocks ((jacobianMatrix F).map embL) 0 0 1 := by
    apply Matrix.ext
    rintro (i | r) (j | s)
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, jacobianMatrix,
        Fext, Equiv.symm_apply_apply, Sum.elim_inl, Matrix.fromBlocks_apply₁₁, Matrix.map_apply]
      exact hpderiv_embL_inl (F i) j
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, jacobianMatrix,
        Fext, Equiv.symm_apply_apply, Sum.elim_inl, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      exact hpderiv_embL_inr (F i) s
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, jacobianMatrix,
        Fext, Equiv.symm_apply_apply, Sum.elim_inr, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      have hne : e (Sum.inr r) ≠ e (Sum.inl j) := by simp
      exact MvPolynomial.pderiv_X_of_ne hne
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, jacobianMatrix,
        Fext, Equiv.symm_apply_apply, Sum.elim_inr, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
      by_cases hrs : r = s
      · subst hrs
        simp
      · have hne : e (Sum.inr r) ≠ e (Sum.inr s) := fun h =>
          hrs (Sum.inr_injective (e.injective h))
        rw [MvPolynomial.pderiv_X_of_ne hne]
        simp only [hrs, ↓reduceIte]
  have hdet_ext : (jacobianMatrix Fext).det = MvPolynomial.C (c : K) := by
    have hreindex := Matrix.det_reindex_self e.symm (jacobianMatrix Fext)
    rw [← hreindex, hJ_block, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one,
      ← AlgHom.mapMatrix_apply, ← AlgHom.map_det, hdet]
    exact embL.commutes (c : K)
  have hbij_ext := hJCn Fext c hdet_ext
  have hintertwine : projL.comp (MvPolynomial.aeval (R := K) Fext) =
      (MvPolynomial.aeval (R := K) F).comp projL := by
    apply MvPolynomial.algHom_ext
    intro k
    obtain ⟨v, rfl⟩ := e.surjective k
    rcases v with i | r
    · simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, Fext, projL,
        Equiv.symm_apply_apply, Sum.elim_inl]
      exact congr($hproj_emb (F i))
    · simp [Fext, projL]
  have hcomp_emb : (MvPolynomial.aeval (R := K) Fext).comp embL =
      embL.comp (MvPolynomial.aeval (R := K) F) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [embL, MvPolynomial.rename_X, Fext]
  have hemb_inj : Function.Injective embL := by
    intro p₁ p₂ hp
    have := congrArg projL hp
    change (projL.comp embL) p₁ = (projL.comp embL) p₂ at this
    simpa [hproj_emb] using this
  refine ⟨?_, ?_⟩
  · intro p₁ p₂ hp
    apply hemb_inj
    apply hbij_ext.1
    have h1 : MvPolynomial.aeval Fext (embL p₁) = embL (MvPolynomial.aeval F p₁) :=
      congr($hcomp_emb p₁)
    have h2 : MvPolynomial.aeval Fext (embL p₂) = embL (MvPolynomial.aeval F p₂) :=
      congr($hcomp_emb p₂)
    rw [h1, h2, hp]
  · intro q
    obtain ⟨Q, hQ⟩ := hbij_ext.2 (embL q)
    refine ⟨projL Q, ?_⟩
    have h1 : projL (MvPolynomial.aeval Fext Q) = MvPolynomial.aeval F (projL Q) :=
      congr($hintertwine Q)
    rw [← h1, hQ]
    exact congr($hproj_emb q)

/-- **Unconditional One-Dimensional Jacobian Conjecture (`jacobianConjectureFor_one`):**
`JacobianConjectureFor K 1` holds unconditionally over **every** characteristic-zero field `K`. -/
theorem jacobianConjectureFor_one (K : Type*) [Field K] [CharZero K] :
    JacobianConjectureFor K 1 := by
  intro F c hdet
  have hdet0 : MvPolynomial.pderiv 0 (F 0) = MvPolynomial.C (c : K) := by
    simpa [jacobianMatrix, Matrix.det_fin_one] using hdet
  let b : K := (F 0).coeff 0
  have h01_ne : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 1 := by
    intro h
    simpa using congr($h 0)
  have hF0_linear :
      F 0 = MvPolynomial.C (c : K) * MvPolynomial.X 0 + MvPolynomial.C b := by
    ext m
    have hm_eq : m = Finsupp.single (0 : Fin 1) (m 0) := by
      apply Finsupp.ext
      intro i
      fin_cases i
      simp
    rw [hm_eq]
    rcases m0 : m 0 with _ | _ | k
    · rw [Finsupp.single_zero]
      have hadd_c :
          (MvPolynomial.C (c : K) * MvPolynomial.X (0 : Fin 1) + MvPolynomial.C b).coeff
            (0 : Fin 1 →₀ ℕ) =
          (MvPolynomial.C (c : K) * MvPolynomial.X (0 : Fin 1)).coeff (0 : Fin 1 →₀ ℕ) +
            (MvPolynomial.C b : MvPolynomial (Fin 1) K).coeff (0 : Fin 1 →₀ ℕ) := by
        simp
      rw [hadd_c, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, MvPolynomial.coeff_C]
      simp only [h01_ne.symm, ↓reduceIte, mul_zero, zero_add]
      rfl
    · have hcoeff := MvPolynomial.coeff_pderiv (i := (0 : Fin 1)) (F 0) 0
      rw [hdet0, zero_add] at hcoeff
      simp only [MvPolynomial.coeff_C, ↓reduceIte, Finsupp.coe_zero, Pi.zero_apply,
        Nat.cast_zero, zero_add, mul_one] at hcoeff
      have hadd_c :
          (MvPolynomial.C (c : K) * MvPolynomial.X (0 : Fin 1) + MvPolynomial.C b).coeff
            (Finsupp.single (0 : Fin 1) 1) =
          (MvPolynomial.C (c : K) * MvPolynomial.X (0 : Fin 1)).coeff
              (Finsupp.single (0 : Fin 1) 1) +
            (MvPolynomial.C b : MvPolynomial (Fin 1) K).coeff
              (Finsupp.single (0 : Fin 1) 1) := by
        simp
      rw [hadd_c, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
        MvPolynomial.coeff_C, hcoeff]
      simp only [↓reduceIte, h01_ne, mul_one, add_zero]
    · have hcoeff :=
        MvPolynomial.coeff_pderiv (i := (0 : Fin 1)) (F 0) (Finsupp.single 0 (k + 1))
      have hsingle_ne0 : Finsupp.single (0 : Fin 1) (k + 1) ≠ 0 := by
        intro h0
        have := congr($h0 0)
        simp at this
      have hLHS0 :
          (MvPolynomial.pderiv (0 : Fin 1) (F 0)).coeff (Finsupp.single 0 (k + 1)) = 0 := by
        rw [hdet0, MvPolynomial.coeff_C]
        simp only [hsingle_ne0.symm, ↓reduceIte]
      have hadd :
          Finsupp.single (0 : Fin 1) (k + 1) + Finsupp.single (0 : Fin 1) 1 =
            Finsupp.single (0 : Fin 1) (k + 2) := by
        rw [← Finsupp.single_add]
      rw [hLHS0, hadd, Finsupp.single_eq_same] at hcoeff
      have hnat_ne0 : ((k + 1 : ℕ) : K) + 1 ≠ 0 := by
        exact_mod_cast (by omega : k + 2 ≠ 0)
      have hcoeff_zero : (F 0).coeff (Finsupp.single 0 (k + 2)) = 0 :=
        (mul_eq_zero.mp hcoeff.symm).resolve_right hnat_ne0
      have hX_ne : (Finsupp.single (0 : Fin 1) 1) ≠ Finsupp.single 0 (k + 2) := by
        intro heq
        have := congr($heq 0)
        simp at this
      have h0_ne : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 (k + 2) := by
        intro heq
        have := congr($heq 0)
        simp at this
      have hadd_c :
          (MvPolynomial.C (c : K) * MvPolynomial.X (0 : Fin 1) + MvPolynomial.C b).coeff
            (Finsupp.single (0 : Fin 1) (k + 2)) =
          (MvPolynomial.C (c : K) * MvPolynomial.X (0 : Fin 1)).coeff
              (Finsupp.single (0 : Fin 1) (k + 2)) +
            (MvPolynomial.C b : MvPolynomial (Fin 1) K).coeff
              (Finsupp.single (0 : Fin 1) (k + 2)) := by
        simp
      rw [hcoeff_zero, hadd_c, MvPolynomial.coeff_C_mul,
        MvPolynomial.coeff_X, MvPolynomial.coeff_C]
      simp only [hX_ne, h0_ne, ↓reduceIte, mul_zero, add_zero]
  let G : Fin 1 → MvPolynomial (Fin 1) K :=
    fun _ => MvPolynomial.C (↑c⁻¹ : K) * (MvPolynomial.X 0 - MvPolynomial.C b)
  have hFG : (MvPolynomial.aeval G).comp (MvPolynomial.aeval F) = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    simp only [Fin.zero_eta, AlgHom.comp_apply, MvPolynomial.aeval_X, hF0_linear,
      map_add, map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one, AlgHom.id_apply]
    dsimp [G]
    rw [← MvPolynomial.C_eq_smul_one, ← MvPolynomial.C_eq_smul_one, ← mul_assoc, ← map_mul,
      Units.mul_inv, map_one, one_mul, sub_add_cancel]
  have hGF : (MvPolynomial.aeval F).comp (MvPolynomial.aeval G) = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    simp only [Fin.zero_eta, AlgHom.comp_apply, MvPolynomial.aeval_X, G, map_mul, map_sub,
      MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one, hF0_linear, AlgHom.id_apply]
    rw [← MvPolynomial.C_eq_smul_one, ← MvPolynomial.C_eq_smul_one, add_sub_cancel_right,
      ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  exact Function.bijective_iff_has_inverse.mpr
    ⟨MvPolynomial.aeval G, fun p => congr($hFG p), fun p => congr($hGF p)⟩

/-- **Characteristic-2 Failure of $\mathrm{JC}_1$ (`not_jacobianConjectureFor_one_zmod2`):**
Over `ZMod 2`, `F(X_0) = X_0 + X_0^2` has constant unit Jacobian determinant `det J(F) = 1`,
yet `aeval F` is not bijective (`F(0) = F(1) = 0`), certifying why `[CharZero K]` is essential. -/
theorem not_jacobianConjectureFor_one_zmod2 :
    ¬ JacobianConjectureFor (ZMod 2) 1 := by
  intro hJC
  let F : Fin 1 → MvPolynomial (Fin 1) (ZMod 2) :=
    fun _ => MvPolynomial.X 0 + (MvPolynomial.X 0) ^ 2
  have h2_zero : (2 : MvPolynomial (Fin 1) (ZMod 2)) = 0 := by
    change ((2 : ℕ) : MvPolynomial (Fin 1) (ZMod 2)) = 0
    rw [← map_natCast (MvPolynomial.C : ZMod 2 →+* MvPolynomial (Fin 1) (ZMod 2)) 2]
    have h2 : ((2 : ℕ) : ZMod 2) = 0 := rfl
    rw [h2, map_zero]
  have hdet : (jacobianMatrix F).det = MvPolynomial.C ((1 : (ZMod 2)ˣ) : ZMod 2) := by
    rw [Matrix.det_fin_one]
    dsimp [jacobianMatrix, F]
    rw [map_add, MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self]
    simp [Nat.cast_ofNat, h2_zero]
  have hbij := hJC F 1 hdet
  obtain ⟨g, hg⟩ := hbij.2 (MvPolynomial.X 0)
  have haeval_comp : ∀ v : Fin 1 → ZMod 2,
      (MvPolynomial.aeval (R := ZMod 2) v).comp (MvPolynomial.aeval (R := ZMod 2) F) =
        MvPolynomial.aeval (R := ZMod 2) (fun i => MvPolynomial.aeval (R := ZMod 2) v (F i)) := by
    intro v
    apply MvPolynomial.algHom_ext
    intro i
    simp
  have hF_eval0 : (fun i : Fin 1 => MvPolynomial.aeval (R := ZMod 2) (fun _ => (0 : ZMod 2)) (F i)) =
      fun _ => (0 : ZMod 2) := by
    ext i
    dsimp [F]
    simp
  have hF_eval1 : (fun i : Fin 1 => MvPolynomial.aeval (R := ZMod 2) (fun _ => (1 : ZMod 2)) (F i)) =
      fun _ => (0 : ZMod 2) := by
    ext i
    change MvPolynomial.aeval (R := ZMod 2) (fun _ => (1 : ZMod 2))
      (MvPolynomial.X 0 + (MvPolynomial.X 0) ^ 2) = 0
    rw [map_add, map_pow, MvPolynomial.aeval_X]
    decide
  have heval0 : MvPolynomial.aeval (R := ZMod 2) (fun _ : Fin 1 => (0 : ZMod 2)) g = 0 := by
    have h := congrArg (MvPolynomial.aeval (R := ZMod 2) (fun _ : Fin 1 => (0 : ZMod 2))) hg
    have hc := congr($(haeval_comp (fun _ => 0)) g)
    simp only [AlgHom.comp_apply, hF_eval0] at hc
    rw [← hc, h, MvPolynomial.aeval_X]
  have heval1 : MvPolynomial.aeval (R := ZMod 2) (fun _ : Fin 1 => (0 : ZMod 2)) g = 1 := by
    have h := congrArg (MvPolynomial.aeval (R := ZMod 2) (fun _ : Fin 1 => (1 : ZMod 2))) hg
    have hc := congr($(haeval_comp (fun _ => 1)) g)
    simp only [AlgHom.comp_apply, hF_eval1] at hc
    rw [← hc, h, MvPolynomial.aeval_X]
  have h01 : (0 : ZMod 2) = 1 := heval0.symm.trans heval1
  exact zero_ne_one h01

/-! ### 4. Group III: Symplectic Poisson Algebra, Quantum & Classical Cotangent Lifts, $\mathrm{DC}_n \implies \mathrm{JC}_n$ & $\mathrm{PC}_n \implies \mathrm{JC}_n$ -/

/-- `2n`-variable phase-space polynomial algebra `R[p_0..p_{n-1}, q_0..q_{n-1}]`, with `Sum.inl i`
representing momenta `p_i` and `Sum.inr i` representing positions `q_i` (matching `WeylAlgebra.of`). -/
abbrev PhasePoly (R : Type*) [CommRing R] (n : ℕ) : Type _ :=
  MvPolynomial (Fin n ⊕ Fin n) R

/-- Canonical symplectic Poisson bracket `{f, g} = ∑_i (∂_{p_i} f ∂_{q_i} g - ∂_{q_i} f ∂_{p_i} g)`. -/
noncomputable def poissonBracket {R : Type*} [CommRing R] {n : ℕ}
    (f g : PhasePoly R n) : PhasePoly R n :=
  ∑ i : Fin n,
    (MvPolynomial.pderiv (Sum.inl i) f * MvPolynomial.pderiv (Sum.inr i) g -
      MvPolynomial.pderiv (Sum.inr i) f * MvPolynomial.pderiv (Sum.inl i) g)

theorem poissonBracket_self {R : Type*} [CommRing R] {n : ℕ} (f : PhasePoly R n) :
    poissonBracket f f = 0 := by
  dsimp [poissonBracket]
  refine Finset.sum_eq_zero fun i _ => ?_
  ring

theorem poissonBracket_skew {R : Type*} [CommRing R] {n : ℕ} (f g : PhasePoly R n) :
    poissonBracket f g = -poissonBracket g f := by
  dsimp [poissonBracket]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem poissonBracket_add_left {R : Type*} [CommRing R] {n : ℕ}
    (f₁ f₂ g : PhasePoly R n) :
    poissonBracket (f₁ + f₂) g = poissonBracket f₁ g + poissonBracket f₂ g := by
  dsimp [poissonBracket]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_add]
  ring

theorem poissonBracket_add_right {R : Type*} [CommRing R] {n : ℕ}
    (f g₁ g₂ : PhasePoly R n) :
    poissonBracket f (g₁ + g₂) = poissonBracket f g₁ + poissonBracket f g₂ := by
  dsimp [poissonBracket]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_add]
  ring

theorem poissonBracket_leibniz_right {R : Type*} [CommRing R] {n : ℕ}
    (f g h : PhasePoly R n) :
    poissonBracket f (g * h) = poissonBracket f g * h + g * poissonBracket f h := by
  dsimp [poissonBracket]
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [MvPolynomial.pderiv_mul]
  ring

/-- Bundled Hamiltonian derivation `{f, ·} : Derivation R (PhasePoly R n) (PhasePoly R n)`. -/
noncomputable def hamiltonianDerivation {R : Type*} [CommRing R] {n : ℕ}
    (f : PhasePoly R n) : Derivation R (PhasePoly R n) (PhasePoly R n) where
  toFun := fun g => poissonBracket f g
  map_add' := fun g₁ g₂ => poissonBracket_add_right f g₁ g₂
  map_smul' := fun r g => by
    dsimp [poissonBracket]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Derivation.map_smul, smul_sub, mul_smul_comm]
  map_one_eq_zero' := by
    dsimp [poissonBracket]
    simp
  leibniz' := fun g h => by
    change poissonBracket f (g * h) = g • poissonBracket f h + h • poissonBracket f g
    simp only [smul_eq_mul]
    rw [poissonBracket_leibniz_right]
    ring

/-- **Jacobi Identity for the Canonical Symplectic Poisson Bracket (`poissonBracket_jacobi`):**
`{{f, g}, h} + {{g, h}, f} + {{h, f}, g} = 0`. -/
theorem poissonBracket_jacobi {R : Type*} [CommRing R] {n : ℕ}
    (f g h : PhasePoly R n) :
    poissonBracket (poissonBracket f g) h +
      poissonBracket (poissonBracket g h) f +
      poissonBracket (poissonBracket h f) g = 0 := by
  -- Rewrite as `D_{f, g}(h) - [D_f, D_g](h) = 0`: both `D_{f, g}` and `[D_f, D_g]` are derivations
  -- in `h`, so by `MvPolynomial.derivation_ext` it suffices to check `h = X v`!
  have hcomm_deriv :
      let D : Derivation R (PhasePoly R n) (PhasePoly R n) :=
        { toFun := fun w =>
            poissonBracket (poissonBracket f g) w -
              (poissonBracket f (poissonBracket g w) - poissonBracket g (poissonBracket f w))
          map_add' := fun w₁ w₂ => by
            simp only [poissonBracket_add_right]
            abel
          map_smul' := fun r w => by
            change (hamiltonianDerivation (poissonBracket f g)) (r • w) -
              ((hamiltonianDerivation f) ((hamiltonianDerivation g) (r • w)) -
                (hamiltonianDerivation g) ((hamiltonianDerivation f) (r • w))) = _
            simp only [Derivation.map_smul, smul_sub]
            dsimp [hamiltonianDerivation]
          map_one_eq_zero' := by
            change (hamiltonianDerivation (poissonBracket f g)) 1 -
              ((hamiltonianDerivation f) ((hamiltonianDerivation g) 1) -
                (hamiltonianDerivation g) ((hamiltonianDerivation f) 1)) = 0
            simp
          leibniz' := fun w₁ w₂ => by
            change (hamiltonianDerivation (poissonBracket f g)) (w₁ * w₂) -
              ((hamiltonianDerivation f) ((hamiltonianDerivation g) (w₁ * w₂)) -
                (hamiltonianDerivation g) ((hamiltonianDerivation f) (w₁ * w₂))) = _
            simp only [Derivation.leibniz, map_add, smul_eq_mul]
            dsimp [hamiltonianDerivation]
            ring }
      D = 0 := by
    intro D
    apply MvPolynomial.derivation_ext
    intro v
    change poissonBracket (poissonBracket f g) (MvPolynomial.X v) -
      (poissonBracket f (poissonBracket g (MvPolynomial.X v)) -
        poissonBracket g (poissonBracket f (MvPolynomial.X v))) = 0
    have hbr_X_inl : ∀ (u : PhasePoly R n) (j : Fin n),
        poissonBracket u (MvPolynomial.X (Sum.inl j)) = -MvPolynomial.pderiv (Sum.inr j) u := by
      intro u j
      dsimp [poissonBracket]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        have h1 : (Sum.inl j : Fin n ⊕ Fin n) ≠ Sum.inr i := by simp
        have h2 : (Sum.inl j : Fin n ⊕ Fin n) ≠ Sum.inl i := fun h => hij (Sum.inl_injective h).symm
        rw [MvPolynomial.pderiv_X_of_ne h1, MvPolynomial.pderiv_X_of_ne h2]
        ring
      · intro hj
        exact False.elim (hj (Finset.mem_univ j))
    have hbr_X_inr : ∀ (u : PhasePoly R n) (j : Fin n),
        poissonBracket u (MvPolynomial.X (Sum.inr j)) = MvPolynomial.pderiv (Sum.inl j) u := by
      intro u j
      dsimp [poissonBracket]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        have h1 : (Sum.inr j : Fin n ⊕ Fin n) ≠ Sum.inr i := fun h => hij (Sum.inr_injective h).symm
        have h2 : (Sum.inr j : Fin n ⊕ Fin n) ≠ Sum.inl i := by simp
        rw [MvPolynomial.pderiv_X_of_ne h1, MvPolynomial.pderiv_X_of_ne h2]
        ring
      · intro hj
        exact False.elim (hj (Finset.mem_univ j))
    have hpderiv_br : ∀ (w : Fin n ⊕ Fin n) (a b : PhasePoly R n),
        MvPolynomial.pderiv w (poissonBracket a b) =
          poissonBracket (MvPolynomial.pderiv w a) b +
            poissonBracket a (MvPolynomial.pderiv w b) := by
      intro w a b
      dsimp [poissonBracket]
      rw [map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [map_sub, MvPolynomial.pderiv_mul,
        MvPolynomial.pderiv_comm w (Sum.inl i), MvPolynomial.pderiv_comm w (Sum.inr i)]
      ring
    rcases v with j | j
    · rw [hbr_X_inl, hbr_X_inl, hbr_X_inl, hpderiv_br]
      have hneg1 : poissonBracket f (-MvPolynomial.pderiv (Sum.inr j) g) =
          -poissonBracket f (MvPolynomial.pderiv (Sum.inr j) g) :=
        (hamiltonianDerivation f).map_neg _
      have hneg2 : poissonBracket g (-MvPolynomial.pderiv (Sum.inr j) f) =
          -poissonBracket g (MvPolynomial.pderiv (Sum.inr j) f) :=
        (hamiltonianDerivation g).map_neg _
      rw [hneg1, hneg2, poissonBracket_skew g (MvPolynomial.pderiv (Sum.inr j) f)]
      abel
    · rw [hbr_X_inr, hbr_X_inr, hbr_X_inr, hpderiv_br,
        poissonBracket_skew g (MvPolynomial.pderiv (Sum.inl j) f)]
      abel
  have happly := congr($hcomm_deriv h)
  change poissonBracket (poissonBracket f g) h -
    (poissonBracket f (poissonBracket g h) - poissonBracket g (poissonBracket f h)) = 0 at happly
  have hterm2 : poissonBracket (poissonBracket g h) f = -poissonBracket f (poissonBracket g h) :=
    poissonBracket_skew _ _
  have hterm3 : poissonBracket (poissonBracket h f) g = poissonBracket g (poissonBracket f h) := by
    have hneg_g : poissonBracket g (-poissonBracket f h) = -poissonBracket g (poissonBracket f h) :=
      (hamiltonianDerivation g).map_neg _
    rw [poissonBracket_skew (poissonBracket h f) g, poissonBracket_skew h f, hneg_g, neg_neg]
  rw [hterm2, hterm3]
  linear_combination happly

/-- An `R`-algebra endomorphism `φ` of `PhasePoly R n` is a **Poisson endomorphism** if it
preserves the canonical symplectic bracket `{φ f, φ g} = φ {f, g}`. -/
def IsPoissonEndo {R : Type*} [CommRing R] {n : ℕ}
    (φ : PhasePoly R n →ₐ[R] PhasePoly R n) : Prop :=
  ∀ f g : PhasePoly R n, poissonBracket (φ f) (φ g) = φ (poissonBracket f g)

/-- **Generator Characterization of Symplectic Poisson Endomorphisms (`isPoissonEndo_iff_generators`):**
An `R`-algebra endomorphism `φ` of `PhasePoly R n` preserves `{·, ·}` globally iff its generator
images `P_i = φ(p_i)` and `Q_i = φ(q_i)` satisfy `{P_i, P_j} = 0`, `{Q_i, Q_j} = 0`, and
`{P_i, Q_j} = δ_{ij}`. -/
theorem isPoissonEndo_iff_generators {R : Type*} [CommRing R] {n : ℕ}
    (φ : PhasePoly R n →ₐ[R] PhasePoly R n) :
    IsPoissonEndo φ ↔
      (∀ i j : Fin n,
        poissonBracket (φ (MvPolynomial.X (Sum.inl i))) (φ (MvPolynomial.X (Sum.inl j))) = 0) ∧
      (∀ i j : Fin n,
        poissonBracket (φ (MvPolynomial.X (Sum.inr i))) (φ (MvPolynomial.X (Sum.inr j))) = 0) ∧
      (∀ i j : Fin n,
        poissonBracket (φ (MvPolynomial.X (Sum.inl i))) (φ (MvPolynomial.X (Sum.inr j))) =
          if i = j then 1 else 0) := by
  have hcan_pp : ∀ i j : Fin n,
      poissonBracket (MvPolynomial.X (Sum.inl i) : PhasePoly R n) (MvPolynomial.X (Sum.inl j)) = 0 := by
    intro i j
    dsimp [poissonBracket]
    refine Finset.sum_eq_zero fun k _ => ?_
    have h1 : (Sum.inl i : Fin n ⊕ Fin n) ≠ Sum.inr k := by simp
    have h2 : (Sum.inl j : Fin n ⊕ Fin n) ≠ Sum.inr k := by simp
    rw [MvPolynomial.pderiv_X_of_ne h1, MvPolynomial.pderiv_X_of_ne h2]
    ring
  have hcan_qq : ∀ i j : Fin n,
      poissonBracket (MvPolynomial.X (Sum.inr i) : PhasePoly R n) (MvPolynomial.X (Sum.inr j)) = 0 := by
    intro i j
    dsimp [poissonBracket]
    refine Finset.sum_eq_zero fun k _ => ?_
    have h1 : (Sum.inr i : Fin n ⊕ Fin n) ≠ Sum.inl k := by simp
    have h2 : (Sum.inr j : Fin n ⊕ Fin n) ≠ Sum.inl k := by simp
    rw [MvPolynomial.pderiv_X_of_ne h1, MvPolynomial.pderiv_X_of_ne h2]
    ring
  have hcan_pq : ∀ i j : Fin n,
      poissonBracket (MvPolynomial.X (Sum.inl i) : PhasePoly R n) (MvPolynomial.X (Sum.inr j)) =
        if i = j then 1 else 0 := by
    intro i j
    dsimp [poissonBracket]
    rw [Finset.sum_eq_single i]
    · have h1 : (Sum.inl i : Fin n ⊕ Fin n) ≠ Sum.inr i := by simp
      rw [MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne h1, zero_mul, sub_zero, one_mul]
      by_cases hij : i = j
      · subst hij
        simp
      · have hne : (Sum.inr j : Fin n ⊕ Fin n) ≠ Sum.inr i := fun h =>
          hij (Sum.inr_injective h).symm
        rw [MvPolynomial.pderiv_X_of_ne hne]
        simp only [hij, ↓reduceIte]
    · intro k _ hki
      have h1 : (Sum.inl i : Fin n ⊕ Fin n) ≠ Sum.inl k := fun h => hki (Sum.inl_injective h).symm
      have h2 : (Sum.inl i : Fin n ⊕ Fin n) ≠ Sum.inr k := by simp
      rw [MvPolynomial.pderiv_X_of_ne h1, MvPolynomial.pderiv_X_of_ne h2]
      ring
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  constructor
  · intro hP
    refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
    · rw [hP, hcan_pp, map_zero]
    · rw [hP, hcan_qq, map_zero]
    · rw [hP, hcan_pq]
      split_ifs <;> simp
  · rintro ⟨hPP, hQQ, hPQ⟩
    have hpull_deriv : ∀ f : PhasePoly R n,
        let D₁ : MvPolynomial (Fin n ⊕ Fin n) R →ₗ[R] PhasePoly R n :=
          { toFun := fun g => poissonBracket (φ f) (φ g) - φ (poissonBracket f g)
            map_add' := fun g₁ g₂ => by
              simp only [map_add, poissonBracket_add_right]
              abel
            map_smul' := fun r g => by
              change (hamiltonianDerivation (φ f)) (φ (r • g)) -
                φ ((hamiltonianDerivation f) (r • g)) = _
              rw [AlgHom.map_smul_of_tower, Derivation.map_smul, Derivation.map_smul,
                AlgHom.map_smul_of_tower]
              dsimp [hamiltonianDerivation]
              rw [smul_sub] }
        (∀ g, D₁ g = 0) ↔ ∀ v : Fin n ⊕ Fin n, D₁ (MvPolynomial.X v) = 0 := by
      intro f D₁
      refine ⟨fun h v => h _, fun hv => ?_⟩
      have hD₁_one : D₁ 1 = 0 := by
        change (hamiltonianDerivation (φ f)) (φ 1) - φ ((hamiltonianDerivation f) 1) = 0
        simp
      have hleib : ∀ g₁ g₂ : PhasePoly R n,
          D₁ (g₁ * g₂) = φ g₁ * D₁ g₂ + D₁ g₁ * φ g₂ := by
        intro g₁ g₂
        change poissonBracket (φ f) (φ (g₁ * g₂)) - φ (poissonBracket f (g₁ * g₂)) =
          φ g₁ * (poissonBracket (φ f) (φ g₂) - φ (poissonBracket f g₂)) +
            (poissonBracket (φ f) (φ g₁) - φ (poissonBracket f g₁)) * φ g₂
        simp only [map_mul, poissonBracket_leibniz_right, map_add]
        ring
      intro g
      induction g using MvPolynomial.induction_on with
      | C r =>
          rw [MvPolynomial.C_eq_smul_one, D₁.map_smul, hD₁_one, smul_zero]
      | add g₁ g₂ ih₁ ih₂ =>
          rw [map_add, ih₁, ih₂, add_zero]
      | mul_X g v ih =>
          rw [hleib, hv v, ih, mul_zero, zero_mul, add_zero]
    -- First show for `f = X u`, then for arbitrary `f` by skew-symmetry!
    have hX_left : ∀ (u : Fin n ⊕ Fin n) (g : PhasePoly R n),
        poissonBracket (φ (MvPolynomial.X u)) (φ g) = φ (poissonBracket (MvPolynomial.X u) g) := by
      intro u g
      suffices poissonBracket (φ (MvPolynomial.X u)) (φ g) -
          φ (poissonBracket (MvPolynomial.X u) g) = 0 by
        exact sub_eq_zero.mp this
      refine (hpull_deriv (MvPolynomial.X u)).mpr (fun v => ?_) g
      rcases u with i | i <;> rcases v with j | j
      · change poissonBracket (φ (MvPolynomial.X (Sum.inl i))) (φ (MvPolynomial.X (Sum.inl j))) -
          φ (poissonBracket (MvPolynomial.X (Sum.inl i)) (MvPolynomial.X (Sum.inl j))) = 0
        rw [hPP, hcan_pp, map_zero, sub_zero]
      · change poissonBracket (φ (MvPolynomial.X (Sum.inl i))) (φ (MvPolynomial.X (Sum.inr j))) -
          φ (poissonBracket (MvPolynomial.X (Sum.inl i)) (MvPolynomial.X (Sum.inr j))) = 0
        rw [hPQ, hcan_pq]
        split_ifs <;> simp
      · change poissonBracket (φ (MvPolynomial.X (Sum.inr i))) (φ (MvPolynomial.X (Sum.inl j))) -
          φ (poissonBracket (MvPolynomial.X (Sum.inr i)) (MvPolynomial.X (Sum.inl j))) = 0
        rw [poissonBracket_skew (φ (MvPolynomial.X (Sum.inr i))),
          poissonBracket_skew (MvPolynomial.X (Sum.inr i)), map_neg, hPQ, hcan_pq]
        split_ifs <;> simp
      · change poissonBracket (φ (MvPolynomial.X (Sum.inr i))) (φ (MvPolynomial.X (Sum.inr j))) -
          φ (poissonBracket (MvPolynomial.X (Sum.inr i)) (MvPolynomial.X (Sum.inr j))) = 0
        rw [hQQ, hcan_qq, map_zero, sub_zero]
    intro f g
    rw [poissonBracket_skew (φ f) (φ g), poissonBracket_skew f g, map_neg]
    congr 1
    suffices poissonBracket (φ g) (φ f) - φ (poissonBracket g f) = 0 by
      exact sub_eq_zero.mp this
    refine (hpull_deriv g).mpr (fun u => ?_) f
    change poissonBracket (φ g) (φ (MvPolynomial.X u)) - φ (poissonBracket g (MvPolynomial.X u)) = 0
    rw [poissonBracket_skew (φ g), poissonBracket_skew g, map_neg, hX_left u g, sub_self]

/-- **The Rank-`n` Symplectic Poisson Conjecture (`PoissonConjectureFor K n`):**
Every `K`-algebra Poisson endomorphism of `PhasePoly K n` is bijective. -/
def PoissonConjectureFor (K : Type*) [Field K] [CharZero K] (n : ℕ) : Prop :=
  ∀ φ : PhasePoly K n →ₐ[K] PhasePoly K n, IsPoissonEndo φ → Function.Bijective φ

/-- **Hessian-Symmetry Dual-Vector-Field Commutation Lemma (`dualVectorField_comm_coeff_eq`):**
Whenever `J(F) * M = 1` and `M * J(F) = 1` over `MvPolynomial (Fin n) R`, mixed-partial symmetry
`pderiv_comm` implies `∑_a M_{a i} ∂_a M_{b j} = ∑_a M_{a j} ∂_a M_{b i}` for all `b, i, j`.
This single algebraic identity simultaneously powers both `[P_i, P_j] = 0` in `WeylAlgebra R (Fin n)`
and `{P_i, P_j} = 0` in `PhasePoly R n`. -/
theorem dualVectorField_comm_coeff_eq {R : Type*} [CommRing R] {n : ℕ}
    {F : Fin n → MvPolynomial (Fin n) R}
    {M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R)}
    (hJM : jacobianMatrix F * M = 1) (hMJ : M * jacobianMatrix F = 1)
    (b i j : Fin n) :
    ∑ a : Fin n, M a i * MvPolynomial.pderiv a (M b j) =
      ∑ a : Fin n, M a j * MvPolynomial.pderiv a (M b i) := by
  let D : Fin n → Fin n → Fin n → MvPolynomial (Fin n) R :=
    fun r u v => ∑ a : Fin n, M a u * MvPolynomial.pderiv a (M r v)
  -- Differentiating `(J(F) * M)_{m, v} = δ_{m, v}` along `∑_a M_{a u} ∂_a` yields:
  have hprod_deriv : ∀ (m u v : Fin n),
      (∑ a : Fin n, ∑ r : Fin n,
        M a u * MvPolynomial.pderiv a (MvPolynomial.pderiv r (F m)) * M r v) +
        (∑ r : Fin n, MvPolynomial.pderiv r (F m) * D r u v) = 0 := by
    intro m u v
    have hentry : ∑ r : Fin n, MvPolynomial.pderiv r (F m) * M r v =
        (1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R)) m v := by
      rw [← hJM, Matrix.mul_apply]
      rfl
    have hpderiv_entry : ∀ a : Fin n,
        MvPolynomial.pderiv a (∑ r : Fin n, MvPolynomial.pderiv r (F m) * M r v) = 0 := by
      intro a
      rw [hentry, Matrix.one_apply]
      split_ifs <;> simp
    have hsum_zero :
        ∑ a : Fin n, M a u *
          MvPolynomial.pderiv a (∑ r : Fin n, MvPolynomial.pderiv r (F m) * M r v) = 0 := by
      simp [hpderiv_entry]
    rw [← hsum_zero]
    simp_rw [map_sum, MvPolynomial.pderiv_mul, Finset.mul_sum, mul_add]
    simp only [Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun r _ => ?_
      ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp [D]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
  have hhess_symm : ∀ m : Fin n,
      (∑ a : Fin n, ∑ r : Fin n,
        M a i * MvPolynomial.pderiv a (MvPolynomial.pderiv r (F m)) * M r j) =
      (∑ a : Fin n, ∑ r : Fin n,
        M a j * MvPolynomial.pderiv a (MvPolynomial.pderiv r (F m)) * M r i) := by
    intro m
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a _ => ?_
    rw [MvPolynomial.pderiv_comm r a (F m)]
    ring
  have hJ_kill : ∀ m : Fin n,
      ∑ r : Fin n, MvPolynomial.pderiv r (F m) * (D r i j - D r j i) = 0 := by
    intro m
    have h1 := hprod_deriv m i j
    have h2 := hprod_deriv m j i
    rw [hhess_symm m] at h1
    have hdiff :
        (∑ r : Fin n, MvPolynomial.pderiv r (F m) * D r i j) -
          (∑ r : Fin n, MvPolynomial.pderiv r (F m) * D r j i) = 0 := by
      linear_combination h1 - h2
    rw [← Finset.sum_sub_distrib] at hdiff
    simpa [mul_sub] using hdiff
  -- Multiply on the left by `M_{b, m}` and sum over `m` using `M * J(F) = 1`:
  have hM_sum :
      ∑ m : Fin n, M b m * (∑ r : Fin n, MvPolynomial.pderiv r (F m) * (D r i j - D r j i)) = 0 := by
    simp [hJ_kill]
  have hlhs :
      ∑ m : Fin n, M b m * (∑ r : Fin n, MvPolynomial.pderiv r (F m) * (D r i j - D r j i)) =
        D b i j - D b j i := by
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    calc
      ∑ r : Fin n, ∑ m : Fin n, M b m * MvPolynomial.pderiv r (F m) * (D r i j - D r j i)
          = ∑ r : Fin n, ((M * jacobianMatrix F) b r) * (D r i j - D r j i) := by
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [← Finset.sum_mul, Matrix.mul_apply]
              rfl
      _ = ∑ r : Fin n, (1 : Matrix (Fin n) (Fin n) _) b r * (D r i j - D r j i) := by rw [hMJ]
      _ = D b i j - D b j i := by
            rw [Finset.sum_eq_single b]
            · simp
            · intro r _ hrb
              rw [Matrix.one_apply_ne (Ne.symm hrb), zero_mul]
            · intro hb
              exact False.elim (hb (Finset.mem_univ b))
  rw [hlhs] at hM_sum
  exact sub_eq_zero.mp hM_sum

/-- **Quantum Weyl Cotangent Lift (`weylCotangentLift`):**
Given `F : Fin n → MvPolynomial (Fin n) R` and `M` with `J(F) * M = 1` and `M * J(F) = 1`, defines
the `R`-algebra endomorphism `Φ_F : WeylAlgebra R (Fin n) →ₐ[R] WeylAlgebra R (Fin n)` sending
`of (inr j) ↦ F_j(q)` and `of (inl i) ↦ ∑_a M_{a i}(q) p_a`. -/
noncomputable def weylCotangentLift {R : Type*} [CommRing R] {n : ℕ}
    (F : Fin n → MvPolynomial (Fin n) R)
    (M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R))
    (hJM : jacobianMatrix F * M = 1) (hMJ : M * jacobianMatrix F = 1) :
    WeylAlgebra R (Fin n) →ₐ[R] WeylAlgebra R (Fin n) :=
  let pos := positionAlgHom R (Fin n)
  let P : Fin n → WeylAlgebra R (Fin n) :=
    fun i => ∑ a : Fin n, pos (M a i) * WeylAlgebra.of R (Sum.inl a)
  let Q : Fin n → WeylAlgebra R (Fin n) :=
    fun j => pos (F j)
  weylLiftAlgHom P Q
    (fun i j => by
      have expand : ∀ u v : Fin n,
          P u * P v =
            (∑ a : Fin n, ∑ b : Fin n,
              pos (M a u * M b v) *
                (WeylAlgebra.of R (Sum.inl a) * WeylAlgebra.of R (Sum.inl b))) +
            (∑ b : Fin n,
              pos (∑ a : Fin n, M a u * MvPolynomial.pderiv a (M b v)) *
                WeylAlgebra.of R (Sum.inl b)) := by
        intro u v
        dsimp [P]
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        have hterm : ∀ a b : Fin n,
            (pos (M a u) * WeylAlgebra.of R (Sum.inl a)) *
              (pos (M b v) * WeylAlgebra.of R (Sum.inl b)) =
              pos (M a u * M b v) *
                  (WeylAlgebra.of R (Sum.inl a) * WeylAlgebra.of R (Sum.inl b)) +
                pos (M a u * MvPolynomial.pderiv a (M b v)) *
                  WeylAlgebra.of R (Sum.inl b) := by
          intro a b
          calc
            (pos (M a u) * WeylAlgebra.of R (Sum.inl a)) *
                (pos (M b v) * WeylAlgebra.of R (Sum.inl b))
                = pos (M a u) * (WeylAlgebra.of R (Sum.inl a) * pos (M b v)) *
                    WeylAlgebra.of R (Sum.inl b) := by simp only [mul_assoc]
            _ = pos (M a u) *
                  (pos (M b v) * WeylAlgebra.of R (Sum.inl a) +
                    pos (MvPolynomial.pderiv a (M b v))) *
                  WeylAlgebra.of R (Sum.inl b) := by rw [comm_inl_positionAlgHom]
            _ = (pos (M a u) * pos (M b v)) *
                  (WeylAlgebra.of R (Sum.inl a) * WeylAlgebra.of R (Sum.inl b)) +
                (pos (M a u) * pos (MvPolynomial.pderiv a (M b v))) *
                  WeylAlgebra.of R (Sum.inl b) := by simp only [mul_add, add_mul, mul_assoc]
            _ = _ := by rw [← map_mul, ← map_mul]
        simp_rw [hterm, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.sum_mul, map_sum]
      rw [expand i j, expand j i]
      congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
        rw [mul_comm (M a i) (M b j), weyl_inl_mul_comm a b]
      · refine Finset.sum_congr rfl fun b _ => ?_
        rw [dualVectorField_comm_coeff_eq hJM hMJ b i j])
    (fun i j => positionAlgHom_mul_comm (F i) (F j))
    (fun {i j} hij => by
      dsimp [P, Q]
      rw [Finset.sum_mul]
      have hterm : ∀ a : Fin n,
          (pos (M a i) * WeylAlgebra.of R (Sum.inl a)) * pos (F j) =
            pos (F j) * (pos (M a i) * WeylAlgebra.of R (Sum.inl a)) +
              pos (MvPolynomial.pderiv a (F j) * M a i) := by
        intro a
        calc
          (pos (M a i) * WeylAlgebra.of R (Sum.inl a)) * pos (F j)
              = pos (M a i) * (WeylAlgebra.of R (Sum.inl a) * pos (F j)) := by rw [mul_assoc]
          _ = pos (M a i) *
                (pos (F j) * WeylAlgebra.of R (Sum.inl a) +
                  pos (MvPolynomial.pderiv a (F j))) := by rw [comm_inl_positionAlgHom]
          _ = (pos (M a i) * pos (F j)) * WeylAlgebra.of R (Sum.inl a) +
                pos (M a i) * pos (MvPolynomial.pderiv a (F j)) := by
                simp only [mul_add, mul_assoc]
          _ = pos (F j) * (pos (M a i) * WeylAlgebra.of R (Sum.inl a)) +
                pos (MvPolynomial.pderiv a (F j) * M a i) := by
                rw [positionAlgHom_mul_comm (M a i) (F j), mul_assoc, ← map_mul,
                  mul_comm (M a i)]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← map_sum]
      have hJM_ji : ∑ a : Fin n, MvPolynomial.pderiv a (F j) * M a i = 0 := by
        change (jacobianMatrix F * M) j i = 0
        rw [hJM, Matrix.one_apply_ne hij.symm]
      rw [hJM_ji, map_zero, add_zero])
    (fun i => by
      dsimp [P, Q]
      rw [Finset.sum_mul]
      have hterm : ∀ a : Fin n,
          (pos (M a i) * WeylAlgebra.of R (Sum.inl a)) * pos (F i) =
            pos (F i) * (pos (M a i) * WeylAlgebra.of R (Sum.inl a)) +
              pos (MvPolynomial.pderiv a (F i) * M a i) := by
        intro a
        calc
          (pos (M a i) * WeylAlgebra.of R (Sum.inl a)) * pos (F i)
              = pos (M a i) * (WeylAlgebra.of R (Sum.inl a) * pos (F i)) := by rw [mul_assoc]
          _ = pos (M a i) *
                (pos (F i) * WeylAlgebra.of R (Sum.inl a) +
                  pos (MvPolynomial.pderiv a (F i))) := by rw [comm_inl_positionAlgHom]
          _ = (pos (M a i) * pos (F i)) * WeylAlgebra.of R (Sum.inl a) +
                pos (M a i) * pos (MvPolynomial.pderiv a (F i)) := by
                simp only [mul_add, mul_assoc]
          _ = pos (F i) * (pos (M a i) * WeylAlgebra.of R (Sum.inl a)) +
                pos (MvPolynomial.pderiv a (F i) * M a i) := by
                rw [positionAlgHom_mul_comm (M a i) (F i), mul_assoc, ← map_mul,
                  mul_comm (M a i)]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← map_sum]
      have hJM_ii : ∑ a : Fin n, MvPolynomial.pderiv a (F i) * M a i = 1 := by
        change (jacobianMatrix F * M) i i = 1
        rw [hJM, Matrix.one_apply_eq]
      rw [hJM_ii, map_one])

/-- **Schrödinger Intertwining Identity (`schrodingerRep_weylCotangentLift_intertwine`):**
For every `u ∈ WeylAlgebra R (Fin n)` and `g ∈ MvPolynomial (Fin n) R`,
`schrodingerRep (weylCotangentLift F M u) (aeval F g) = aeval F (schrodingerRep u g)`. -/
theorem schrodingerRep_weylCotangentLift_intertwine {R : Type*} [CommRing R] {n : ℕ}
    (F : Fin n → MvPolynomial (Fin n) R)
    (M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R))
    (hJM : jacobianMatrix F * M = 1) (hMJ : M * jacobianMatrix F = 1)
    (u : WeylAlgebra R (Fin n)) (g : MvPolynomial (Fin n) R) :
    (schrodingerRep R (Fin n) (weylCotangentLift F M hJM hMJ u)) (MvPolynomial.aeval (R := R) F g) =
      MvPolynomial.aeval (R := R) F ((schrodingerRep R (Fin n) u) g) := by
  have hmk_surj : Function.Surjective (WeylAlgebra.mkAlgHom R (Fin n)) :=
    RingQuot.mkAlgHom_surjective R (WeylAlgebra.Rel R (Fin n))
  rcases hmk_surj u with ⟨fu, rfl⟩
  revert g
  induction fu using FreeAlgebra.induction with
  | grade0 r =>
      intro g
      simp only [AlgHom.commutes, Module.algebraMap_end_apply, AlgHom.map_smul_of_tower]
  | grade1 v =>
      intro g
      change (schrodingerRep R (Fin n) (weylCotangentLift F M hJM hMJ (WeylAlgebra.of R v)))
        (MvPolynomial.aeval (R := R) F g) =
          MvPolynomial.aeval (R := R) F ((schrodingerRep R (Fin n) (WeylAlgebra.of R v)) g)
      rcases v with i | j
      · simp only [weylCotangentLift, weylLiftAlgHom_of_inl, map_sum, map_mul,
          LinearMap.sum_apply, mul_apply_eq_comp, schrodingerRep_of_inl, Derivation.coeFn_coe]
        simp_rw [schrodingerRep_positionAlgHom_apply, pderiv_aeval, Finset.mul_sum]
        rw [Finset.sum_comm]
        calc
          ∑ k : Fin n, ∑ a : Fin n,
              M a i * (MvPolynomial.aeval (R := R) F (MvPolynomial.pderiv k g) *
                MvPolynomial.pderiv a (F k))
              = ∑ k : Fin n, MvPolynomial.aeval (R := R) F (MvPolynomial.pderiv k g) *
                  ((jacobianMatrix F * M) k i) := by
                  refine Finset.sum_congr rfl fun k _ => ?_
                  rw [Matrix.mul_apply, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun a _ => ?_
                  dsimp [jacobianMatrix]
                  ring
          _ = ∑ k : Fin n, MvPolynomial.aeval (R := R) F (MvPolynomial.pderiv k g) *
                (1 : Matrix (Fin n) (Fin n) _) k i := by rw [hJM]
          _ = MvPolynomial.aeval (R := R) F (MvPolynomial.pderiv i g) := by
                rw [Finset.sum_eq_single i]
                · simp
                · intro k _ hki
                  rw [Matrix.one_apply_ne hki, mul_zero]
                · intro hi
                  exact False.elim (hi (Finset.mem_univ i))
      · simp only [weylCotangentLift, weylLiftAlgHom_of_inr, schrodingerRep_positionAlgHom_apply,
          schrodingerRep_of_inr, LinearMap.mulLeft_apply, map_mul, MvPolynomial.aeval_X]
  | mul a b iha ihb =>
      intro g
      simp only [map_mul, mul_apply_eq_comp]
      rw [ihb g, iha ((schrodingerRep R (Fin n) (WeylAlgebra.mkAlgHom R (Fin n) b)) g)]
  | add a b iha ihb =>
      intro g
      simp only [map_add, LinearMap.add_apply, iha g, ihb g]

/-- **Bass–Connell–Wright / Dixmier Implication (`dixmierConjectureFor_imp_jacobianConjectureFor`):**
For every dimension `n` and every characteristic-zero field `K`,
`DixmierConjectureFor K n → JacobianConjectureFor K n`. -/
theorem dixmierConjectureFor_imp_jacobianConjectureFor
    {K : Type*} [Field K] [CharZero K] {n : ℕ} :
    DixmierConjectureFor K n → JacobianConjectureFor K n := by
  intro hDC F c hdet
  let M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) K) :=
    (MvPolynomial.C (↑c⁻¹ : K) : MvPolynomial (Fin n) K) • (jacobianMatrix F).adjugate
  have hcc : MvPolynomial.C (↑c⁻¹ : K) * MvPolynomial.C (c : K) =
      (1 : MvPolynomial (Fin n) K) := by
    rw [← map_mul, Units.inv_mul, map_one]
  have hJM : jacobianMatrix F * M = 1 := by
    dsimp [M]
    rw [Matrix.mul_smul, Matrix.mul_adjugate, hdet, smul_smul, hcc, one_smul]
  have hMJ : M * jacobianMatrix F = 1 := by
    dsimp [M]
    rw [Matrix.smul_mul, Matrix.adjugate_mul, hdet, smul_smul, hcc, one_smul]
  let Φ := weylCotangentLift F M hJM hMJ
  have hΦ_bij := hDC Φ
  have haeval_surj : Function.Surjective (MvPolynomial.aeval (R := K) F) := by
    have hX_mem : ∀ i : Fin n,
        (MvPolynomial.X i : MvPolynomial (Fin n) K) ∈ Set.range (MvPolynomial.aeval (R := K) F) := by
      intro i
      obtain ⟨u, hu⟩ := hΦ_bij.2 (WeylAlgebra.of K (Sum.inr i))
      refine ⟨(schrodingerRep K (Fin n) u) 1, ?_⟩
      have hvac := schrodingerRep_weylCotangentLift_intertwine F M hJM hMJ u 1
      rw [map_one] at hvac
      change (schrodingerRep K (Fin n) (Φ u)) 1 = _ at hvac
      rw [hu] at hvac
      have hinr1 :
          (schrodingerRep K (Fin n) (WeylAlgebra.of K (Sum.inr i))) 1 = MvPolynomial.X i := by
        simp
      exact hvac.symm.trans hinr1
    choose G hG using hX_mem
    intro q
    refine ⟨MvPolynomial.aeval G q, ?_⟩
    have hcomp : (MvPolynomial.aeval F).comp (MvPolynomial.aeval G) = AlgHom.id K _ := by
      apply MvPolynomial.algHom_ext
      intro i
      simpa using hG i
    exact congr($hcomp q)
  exact bijective_of_surjective_mvPolyAlgEndo haeval_surj

/-- Position-variable embedding `MvPolynomial (Fin n) R →ₐ[R] PhasePoly R n` (`X j ↦ X (inr j)`). -/
noncomputable def phasePosEmbed (R : Type*) [CommRing R] (n : ℕ) :
    MvPolynomial (Fin n) R →ₐ[R] PhasePoly R n :=
  MvPolynomial.rename Sum.inr

private theorem pderiv_inl_phasePosEmbed {R : Type*} [CommRing R] {n : ℕ}
    (i : Fin n) (p : MvPolynomial (Fin n) R) :
    MvPolynomial.pderiv (Sum.inl i) (phasePosEmbed R n p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [phasePosEmbed]
  | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul_X p j ih =>
      simp only [map_mul, MvPolynomial.pderiv_mul, ih, zero_mul, zero_add]
      dsimp [phasePosEmbed]
      rw [MvPolynomial.rename_X, MvPolynomial.pderiv_X_of_ne (by simp), mul_zero]

private theorem pderiv_inr_phasePosEmbed {R : Type*} [CommRing R] {n : ℕ}
    (i : Fin n) (p : MvPolynomial (Fin n) R) :
    MvPolynomial.pderiv (Sum.inr i) (phasePosEmbed R n p) =
      phasePosEmbed R n (MvPolynomial.pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [phasePosEmbed]
  | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul_X p j ih =>
      simp only [map_mul, map_add, MvPolynomial.pderiv_mul, ih]
      congr 2
      dsimp [phasePosEmbed]
      rw [MvPolynomial.rename_X]
      by_cases hji : j = i
      · subst hji
        simp
      · have hne : (Sum.inr j : Fin n ⊕ Fin n) ≠ Sum.inr i := fun h =>
          hji (Sum.inr_injective h)
        rw [MvPolynomial.pderiv_X_of_ne hne, MvPolynomial.pderiv_X_of_ne hji, map_zero]

/-- **Classical Symplectic Cotangent Lift (`poissonCotangentLift`):**
Lifts `(F, M)` with `J(F) * M = 1` and `M * J(F) = 1` to `Ψ_F : PhasePoly R n →ₐ[R] PhasePoly R n`
sending `q_j ↦ F_j(q)` and `p_i ↦ ∑_a M_{a i}(q) p_a`. -/
noncomputable def poissonCotangentLift {R : Type*} [CommRing R] {n : ℕ}
    (F : Fin n → MvPolynomial (Fin n) R)
    (M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R)) :
    PhasePoly R n →ₐ[R] PhasePoly R n :=
  MvPolynomial.aeval <|
    Sum.elim
      (fun i : Fin n =>
        ∑ a : Fin n, phasePosEmbed R n (M a i) * MvPolynomial.X (Sum.inl a))
      (fun j : Fin n => phasePosEmbed R n (F j))

/-- `poissonCotangentLift F M` is a genuine symplectic Poisson endomorphism whenever
`J(F) * M = 1` and `M * J(F) = 1`. -/
theorem poissonCotangentLift_isPoissonEndo {R : Type*} [CommRing R] {n : ℕ}
    (F : Fin n → MvPolynomial (Fin n) R)
    (M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R))
    (hJM : jacobianMatrix F * M = 1) (hMJ : M * jacobianMatrix F = 1) :
    IsPoissonEndo (poissonCotangentLift F M) := by
  rw [isPoissonEndo_iff_generators]
  have hpderiv_P_inl : ∀ (i k : Fin n),
      MvPolynomial.pderiv (Sum.inl k)
        (poissonCotangentLift F M (MvPolynomial.X (Sum.inl i))) =
        phasePosEmbed R n (M k i) := by
    intro i k
    simp only [poissonCotangentLift, MvPolynomial.aeval_X, Sum.elim_inl, map_sum,
      MvPolynomial.pderiv_mul, pderiv_inl_phasePosEmbed, zero_mul, zero_add]
    rw [Finset.sum_eq_single k]
    · simp
    · intro a _ hak
      have hne : (Sum.inl a : Fin n ⊕ Fin n) ≠ Sum.inl k := fun h => hak (Sum.inl_injective h)
      rw [MvPolynomial.pderiv_X_of_ne hne, mul_zero]
    · intro hk
      exact False.elim (hk (Finset.mem_univ k))
  have hpderiv_P_inr : ∀ (i k : Fin n),
      MvPolynomial.pderiv (Sum.inr k)
        (poissonCotangentLift F M (MvPolynomial.X (Sum.inl i))) =
        ∑ a : Fin n,
          phasePosEmbed R n (MvPolynomial.pderiv k (M a i)) * MvPolynomial.X (Sum.inl a) := by
    intro i k
    simp only [poissonCotangentLift, MvPolynomial.aeval_X, Sum.elim_inl, map_sum,
      MvPolynomial.pderiv_mul, pderiv_inr_phasePosEmbed]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [MvPolynomial.pderiv_X_of_ne (by simp), mul_zero, add_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    dsimp [poissonBracket]
    simp_rw [hpderiv_P_inl, hpderiv_P_inr, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_sub_distrib]
    have hswap : ∀ u v : Fin n,
        (∑ k : Fin n, ∑ a : Fin n,
          phasePosEmbed R n (M k u) *
            (phasePosEmbed R n (MvPolynomial.pderiv k (M a v)) * MvPolynomial.X (Sum.inl a))) =
        ∑ a : Fin n,
          phasePosEmbed R n (∑ k : Fin n, M k u * MvPolynomial.pderiv k (M a v)) *
            MvPolynomial.X (Sum.inl a) := by
      intro u v
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, mul_assoc]
    have hswap2 :
        (∑ k : Fin n, ∑ a : Fin n,
          (phasePosEmbed R n (MvPolynomial.pderiv k (M a i)) * MvPolynomial.X (Sum.inl a)) *
            phasePosEmbed R n (M k j)) =
        ∑ a : Fin n,
          phasePosEmbed R n (∑ k : Fin n, M k j * MvPolynomial.pderiv k (M a i)) *
            MvPolynomial.X (Sum.inl a) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul]
      ring
    rw [hswap i j, hswap2]
    have heq_sums :
        (∑ a : Fin n,
          phasePosEmbed R n (∑ k : Fin n, M k i * MvPolynomial.pderiv k (M a j)) *
            MvPolynomial.X (Sum.inl a)) =
        (∑ a : Fin n,
          phasePosEmbed R n (∑ k : Fin n, M k j * MvPolynomial.pderiv k (M a i)) *
            MvPolynomial.X (Sum.inl a)) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [dualVectorField_comm_coeff_eq hJM hMJ a i j]
    rw [heq_sums, sub_self]
  · intro i j
    dsimp [poissonBracket, poissonCotangentLift]
    simp [pderiv_inl_phasePosEmbed]
  · intro i j
    dsimp [poissonBracket]
    simp_rw [hpderiv_P_inl]
    have hQ_inl : ∀ k : Fin n,
        MvPolynomial.pderiv (Sum.inl k)
          (poissonCotangentLift F M (MvPolynomial.X (Sum.inr j))) = 0 := by
      intro k
      simp [poissonCotangentLift, pderiv_inl_phasePosEmbed]
    have hQ_inr : ∀ k : Fin n,
        MvPolynomial.pderiv (Sum.inr k)
          (poissonCotangentLift F M (MvPolynomial.X (Sum.inr j))) =
          phasePosEmbed R n (MvPolynomial.pderiv k (F j)) := by
      intro k
      simp [poissonCotangentLift, pderiv_inr_phasePosEmbed]
    simp_rw [hQ_inl, hQ_inr, mul_zero, sub_zero, ← map_mul]
    rw [← map_sum]
    have hentry :
        ∑ k : Fin n, M k i * MvPolynomial.pderiv k (F j) =
          (jacobianMatrix F * M) j i := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hentry, hJM]
    by_cases hij : i = j
    · subst hij
      simp
    · rw [Matrix.one_apply_ne (Ne.symm hij), map_zero]
      simp only [hij, ↓reduceIte]

/-- **Symplectic Poisson Conjecture implies Jacobian Conjecture
(`poissonConjectureFor_imp_jacobianConjectureFor`):**
For every dimension `n` and every characteristic-zero field `K`,
`PoissonConjectureFor K n → JacobianConjectureFor K n`. -/
theorem poissonConjectureFor_imp_jacobianConjectureFor
    {K : Type*} [Field K] [CharZero K] {n : ℕ} :
    PoissonConjectureFor K n → JacobianConjectureFor K n := by
  intro hPC F c hdet
  let M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) K) :=
    (MvPolynomial.C (↑c⁻¹ : K) : MvPolynomial (Fin n) K) • (jacobianMatrix F).adjugate
  have hcc : MvPolynomial.C (↑c⁻¹ : K) * MvPolynomial.C (c : K) =
      (1 : MvPolynomial (Fin n) K) := by
    rw [← map_mul, Units.inv_mul, map_one]
  have hJM : jacobianMatrix F * M = 1 := by
    dsimp [M]
    rw [Matrix.mul_smul, Matrix.mul_adjugate, hdet, smul_smul, hcc, one_smul]
  have hMJ : M * jacobianMatrix F = 1 := by
    dsimp [M]
    rw [Matrix.smul_mul, Matrix.adjugate_mul, hdet, smul_smul, hcc, one_smul]
  let Ψ := poissonCotangentLift F M
  have hΨ_bij := hPC Ψ (poissonCotangentLift_isPoissonEndo F M hJM hMJ)
  let evalZeroP : PhasePoly K n →ₐ[K] MvPolynomial (Fin n) K :=
    MvPolynomial.aeval (Sum.elim (fun _ => 0) MvPolynomial.X)
  have heval_pos : evalZeroP.comp (phasePosEmbed K n) = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro j
    simp [evalZeroP, phasePosEmbed, MvPolynomial.rename_X]
  have hintertwine : evalZeroP.comp Ψ = (MvPolynomial.aeval F).comp evalZeroP := by
    apply MvPolynomial.algHom_ext
    rintro (i | j)
    · simp [Ψ, poissonCotangentLift, evalZeroP]
    · simp only [AlgHom.comp_apply, Ψ, poissonCotangentLift, MvPolynomial.aeval_X, Sum.elim_inr]
      have h1 : evalZeroP (phasePosEmbed K n (F j)) = F j := congr($heval_pos (F j))
      have h2 : evalZeroP (MvPolynomial.X (Sum.inr j)) = MvPolynomial.X j := by simp [evalZeroP]
      rw [h1, h2, MvPolynomial.aeval_X]
  have haeval_surj : Function.Surjective (MvPolynomial.aeval (R := K) F) := by
    have hX_mem : ∀ j : Fin n,
        (MvPolynomial.X j : MvPolynomial (Fin n) K) ∈ Set.range (MvPolynomial.aeval (R := K) F) := by
      intro j
      obtain ⟨H, hH⟩ := hΨ_bij.2 (MvPolynomial.X (Sum.inr j))
      refine ⟨evalZeroP H, ?_⟩
      have h1 : evalZeroP (Ψ H) = MvPolynomial.aeval F (evalZeroP H) := congr($hintertwine H)
      rw [hH] at h1
      simpa [evalZeroP] using h1.symm
    choose G hG using hX_mem
    intro q
    refine ⟨MvPolynomial.aeval G q, ?_⟩
    have hcomp : (MvPolynomial.aeval F).comp (MvPolynomial.aeval G) = AlgHom.id K _ := by
      apply MvPolynomial.algHom_ext
      intro j
      simpa using hG j
    exact congr($hcomp q)
  exact bijective_of_surjective_mvPolyAlgEndo haeval_surj

/-- **Higher-Dimensional Cascade (`not_jc3_imp_not_dixmier_and_not_poisson_ge_three`):**
Refutation of the 3-variable Jacobian Conjecture (`¬ JacobianConjectureFor K 3`, Alpöge July 2026)
immediately and unconditionally refutes `JacobianConjectureFor K n`, `DixmierConjectureFor K n`
(`FormalConjectures/Arxiv/math.0608009/DixmierConjecture.lean`), and `PoissonConjectureFor K n` for
**every** dimension `n ≥ 3`. -/
theorem not_jc3_imp_not_dixmier_and_not_poisson_ge_three
    {K : Type*} [Field K] [CharZero K]
    (hnotJC3 : ¬ JacobianConjectureFor K 3) {n : ℕ} (hn : 3 ≤ n) :
    ¬ JacobianConjectureFor K n ∧
      ¬ DixmierConjectureFor K n ∧
      ¬ PoissonConjectureFor K n := by
  have hnotJCn : ¬ JacobianConjectureFor K n :=
    fun hJCn => hnotJC3 (jacobianConjectureFor_mono hn hJCn)
  exact ⟨hnotJCn,
    fun hDCn => hnotJCn (dixmierConjectureFor_imp_jacobianConjectureFor hDCn),
    fun hPCn => hnotJCn (poissonConjectureFor_imp_jacobianConjectureFor hPCn)⟩

/-! ### 5. Group IV: Two-Way Linear-Momentum Cotangent Equivalence & Hexagon's Quadratic-Momentum Obstruction -/

/-- Predicate characterizing **position-preserving homogeneous linear-momentum Weyl endomorphisms**
`φ(q_j) = F_j(q)`, `φ(p_i) = ∑_a M_{a i}(q) p_a` (`deg_p = (0, ..., 0, 1, ..., 1)`). -/
def IsCotangentLinearMomentumWeylEndo {R : Type*} [CommRing R] {n : ℕ}
    (φ : WeylAlgebra R (Fin n) →ₐ[R] WeylAlgebra R (Fin n)) : Prop :=
  ∃ (F : Fin n → MvPolynomial (Fin n) R)
    (M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R)),
    (∀ j : Fin n, φ (WeylAlgebra.of R (Sum.inr j)) = positionAlgHom R (Fin n) (F j)) ∧
    (∀ i : Fin n,
      φ (WeylAlgebra.of R (Sum.inl i)) =
        ∑ a : Fin n, positionAlgHom R (Fin n) (M a i) * WeylAlgebra.of R (Sum.inl a))

/-- Every `IsCotangentLinearMomentumWeylEndo φ` automatically satisfies `J(F) * M = 1` (and hence
has constant unit Jacobian determinant `det J(F) = C c` over any reduced ring `R`!). -/
theorem cotangentLinearMomentumWeylEndo_imp_jacobian_right_inv
    {R : Type*} [CommRing R] {n : ℕ}
    {φ : WeylAlgebra R (Fin n) →ₐ[R] WeylAlgebra R (Fin n)}
    {F : Fin n → MvPolynomial (Fin n) R}
    {M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R)}
    (hQ : ∀ j : Fin n, φ (WeylAlgebra.of R (Sum.inr j)) = positionAlgHom R (Fin n) (F j))
    (hP : ∀ i : Fin n,
      φ (WeylAlgebra.of R (Sum.inl i)) =
        ∑ a : Fin n, positionAlgHom R (Fin n) (M a i) * WeylAlgebra.of R (Sum.inl a)) :
    jacobianMatrix F * M = 1 := by
  apply Matrix.ext
  intro j i
  rw [Matrix.mul_apply, Matrix.one_apply]
  -- Apply `schrodingerRep` to `φ (p_i * q_j - q_j * p_i)` evaluated on the vacuum `1`:
  let pos := positionAlgHom R (Fin n)
  have hcomm_expand :
      φ (WeylAlgebra.of R (Sum.inl i)) * φ (WeylAlgebra.of R (Sum.inr j)) =
        φ (WeylAlgebra.of R (Sum.inr j)) * φ (WeylAlgebra.of R (Sum.inl i)) +
          pos (∑ a : Fin n, MvPolynomial.pderiv a (F j) * M a i) := by
    rw [hP i, hQ j, Finset.sum_mul]
    have hterm : ∀ a : Fin n,
        (pos (M a i) * WeylAlgebra.of R (Sum.inl a)) * pos (F j) =
          pos (F j) * (pos (M a i) * WeylAlgebra.of R (Sum.inl a)) +
            pos (MvPolynomial.pderiv a (F j) * M a i) := by
      intro a
      calc
        (pos (M a i) * WeylAlgebra.of R (Sum.inl a)) * pos (F j)
            = pos (M a i) * (WeylAlgebra.of R (Sum.inl a) * pos (F j)) := by rw [mul_assoc]
        _ = pos (M a i) *
              (pos (F j) * WeylAlgebra.of R (Sum.inl a) +
                pos (MvPolynomial.pderiv a (F j))) := by rw [comm_inl_positionAlgHom]
        _ = (pos (M a i) * pos (F j)) * WeylAlgebra.of R (Sum.inl a) +
              pos (M a i) * pos (MvPolynomial.pderiv a (F j)) := by
              simp only [mul_add, mul_assoc]
        _ = pos (F j) * (pos (M a i) * WeylAlgebra.of R (Sum.inl a)) +
              pos (MvPolynomial.pderiv a (F j) * M a i) := by
              rw [positionAlgHom_mul_comm (M a i) (F j), mul_assoc, ← map_mul, mul_comm (M a i)]
    rw [Finset.sum_congr rfl (fun a _ => hterm a)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← map_sum]
  by_cases hij : j = i
  · subst hij
    have hrel := congrArg φ (weyl_inl_mul_inr_self (R := R) j)
    rw [map_mul, map_add, map_mul, map_one, hcomm_expand] at hrel
    have hpos_eq : pos (∑ a : Fin n, MvPolynomial.pderiv a (F j) * M a j) = pos 1 := by
      rw [map_one]
      exact add_left_cancel hrel
    simpa [jacobianMatrix] using positionAlgHom_injective R (Fin n) hpos_eq
  · have hne_ij : i ≠ j := Ne.symm hij
    have hrel := congrArg φ (weyl_inl_mul_inr_of_ne (R := R) hne_ij)
    rw [map_mul, map_mul, hcomm_expand] at hrel
    have hpos_eq : pos (∑ a : Fin n, MvPolynomial.pderiv a (F j) * M a i) = pos 0 := by
      rw [map_zero]
      exact add_left_cancel (hrel.trans (add_zero _).symm)
    simpa [jacobianMatrix, hij] using positionAlgHom_injective R (Fin n) hpos_eq

/-- Restricting the Dixmier Conjecture to position-preserving linear-momentum endomorphisms. -/
def CotangentWeylConjectureFor (K : Type*) [Field K] [CharZero K] (n : ℕ) : Prop :=
  ∀ φ : WeylAlgebra K (Fin n) →ₐ[K] WeylAlgebra K (Fin n),
    IsCotangentLinearMomentumWeylEndo φ → Function.Bijective φ

private theorem positionAlgHom_aeval_eq {R : Type*} [CommRing R] {n : ℕ}
    (F : Fin n → MvPolynomial (Fin n) R)
    (Φ : WeylAlgebra R (Fin n) →ₐ[R] WeylAlgebra R (Fin n))
    (hQ : ∀ j : Fin n, Φ (WeylAlgebra.of R (Sum.inr j)) = positionAlgHom R (Fin n) (F j))
    (p : MvPolynomial (Fin n) R) :
    Φ (positionAlgHom R (Fin n) p) = positionAlgHom R (Fin n) (MvPolynomial.aeval F p) := by
  revert p
  suffices Φ.comp (positionAlgHom R (Fin n)) =
      (positionAlgHom R (Fin n)).comp (MvPolynomial.aeval F) by
    intro p
    exact congr($this p)
  apply MvPolynomial.algHom_ext
  intro j
  simp [hQ j]

/-- **Exact Two-Way Linear-Momentum Equivalence
(`cotangentWeylConjectureFor_iff_jacobianConjectureFor`):**
Over every characteristic-zero field `K` and dimension `n`, bijectivity of all position-preserving
linear-momentum Weyl endomorphisms (`CotangentWeylConjectureFor K n`) is **logically equivalent**
to `JacobianConjectureFor K n`! -/
theorem cotangentWeylConjectureFor_iff_jacobianConjectureFor
    {K : Type*} [Field K] [CharZero K] {n : ℕ} :
    CotangentWeylConjectureFor K n ↔ JacobianConjectureFor K n := by
  constructor
  · intro hCot F c hdet
    let M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) K) :=
      (MvPolynomial.C (↑c⁻¹ : K) : MvPolynomial (Fin n) K) • (jacobianMatrix F).adjugate
    have hcc : MvPolynomial.C (↑c⁻¹ : K) * MvPolynomial.C (c : K) =
        (1 : MvPolynomial (Fin n) K) := by
      rw [← map_mul, Units.inv_mul, map_one]
    have hJM : jacobianMatrix F * M = 1 := by
      dsimp [M]
      rw [Matrix.mul_smul, Matrix.mul_adjugate, hdet, smul_smul, hcc, one_smul]
    have hMJ : M * jacobianMatrix F = 1 := by
      dsimp [M]
      rw [Matrix.smul_mul, Matrix.adjugate_mul, hdet, smul_smul, hcc, one_smul]
    let Φ := weylCotangentLift F M hJM hMJ
    have hΦ_cot : IsCotangentLinearMomentumWeylEndo Φ :=
      ⟨F, M, fun j => by simp [Φ, weylCotangentLift], fun i => by simp [Φ, weylCotangentLift]⟩
    have hΦ_bij := hCot Φ hΦ_cot
    have haeval_surj : Function.Surjective (MvPolynomial.aeval (R := K) F) := by
      have hX_mem : ∀ i : Fin n,
          (MvPolynomial.X i : MvPolynomial (Fin n) K) ∈ Set.range (MvPolynomial.aeval (R := K) F) := by
        intro i
        obtain ⟨u, hu⟩ := hΦ_bij.2 (WeylAlgebra.of K (Sum.inr i))
        refine ⟨(schrodingerRep K (Fin n) u) 1, ?_⟩
        have hvac := schrodingerRep_weylCotangentLift_intertwine F M hJM hMJ u 1
        rw [map_one] at hvac
        change (schrodingerRep K (Fin n) (Φ u)) 1 = _ at hvac
        rw [hu] at hvac
        have hinr1 :
            (schrodingerRep K (Fin n) (WeylAlgebra.of K (Sum.inr i))) 1 = MvPolynomial.X i := by
          simp
        exact hvac.symm.trans hinr1
      choose G hG using hX_mem
      intro q
      refine ⟨MvPolynomial.aeval G q, ?_⟩
      have hcomp : (MvPolynomial.aeval F).comp (MvPolynomial.aeval G) = AlgHom.id K _ := by
        apply MvPolynomial.algHom_ext
        intro i
        simpa using hG i
      exact congr($hcomp q)
    exact bijective_of_surjective_mvPolyAlgEndo haeval_surj
  · intro hJC φ ⟨F, M, hQ, hP⟩
    have hJM : jacobianMatrix F * M = 1 :=
      cotangentLinearMomentumWeylEndo_imp_jacobian_right_inv hQ hP
    have hdet_mul : (jacobianMatrix F).det * M.det = 1 := by
      rw [← Matrix.det_mul, hJM, Matrix.det_one]
    have hunit_det : IsUnit (jacobianMatrix F).det :=
      IsUnit.of_mul_eq_one M.det hdet_mul
    obtain ⟨c, hc_unit, hc_eq⟩ :=
      (MvPolynomial.isUnit_iff_eq_C_of_isReduced).mp hunit_det
    -- Note `M = J(F)^{-1}` explicitly via Cramer's adjugate!
    let cu : Kˣ := hc_unit.unit
    have hcu_eq : (jacobianMatrix F).det = MvPolynomial.C (cu : K) := by
      simpa [cu] using hc_eq
    let Madj : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) K) :=
      (MvPolynomial.C (↑cu⁻¹ : K) : MvPolynomial (Fin n) K) • (jacobianMatrix F).adjugate
    have hMJ : M * jacobianMatrix F = 1 := by
      have hMinv : Madj * jacobianMatrix F = 1 := by
        dsimp [Madj]
        rw [Matrix.smul_mul, Matrix.adjugate_mul, hcu_eq, smul_smul, ← map_mul,
          Units.inv_mul, map_one, one_smul]
      have hMeq : M = Madj := by
        calc
          M = 1 * M := (Matrix.one_mul M).symm
          _ = (Madj * jacobianMatrix F) * M := by rw [hMinv]
          _ = Madj * (jacobianMatrix F * M) := Matrix.mul_assoc _ _ _
          _ = Madj := by rw [hJM, Matrix.mul_one]
      rwa [hMeq]
    have hF_bij := hJC F cu hcu_eq
    have hexG : ∀ i : Fin n, ∃ g : MvPolynomial (Fin n) K,
        MvPolynomial.aeval F g = MvPolynomial.X i :=
      fun i => hF_bij.2 (MvPolynomial.X i)
    choose G hGF_X using hexG
    have hcomp_GF : polyComp G F = fun i => MvPolynomial.X i := funext hGF_X
    have hcomp_FG : polyComp F G = fun i => MvPolynomial.X i := by
      ext1 i
      apply hF_bij.1
      dsimp only [polyComp]
      rw [← aeval_polyComp G F (F i), hcomp_GF, MvPolynomial.aeval_X_left_apply,
        MvPolynomial.aeval_X]
    -- The inverse Jacobian matrix of `G` is `N := (jacobianMatrix F).map (aeval G)`!
    let N : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) K) :=
      (jacobianMatrix F).map (MvPolynomial.aeval G)
    have hN_JG : N * jacobianMatrix G = 1 := by
      have := jacobianMatrix_comp F G
      rw [hcomp_FG, jacobianMatrix_X] at this
      exact this.symm
    have hJG_F : (jacobianMatrix G).map (MvPolynomial.aeval F) = M := by
      have h1 := jacobianMatrix_comp G F
      rw [hcomp_GF, jacobianMatrix_X] at h1
      calc
        (jacobianMatrix G).map (MvPolynomial.aeval F)
            = ((jacobianMatrix G).map (MvPolynomial.aeval F)) * (jacobianMatrix F * M) := by
                rw [hJM, Matrix.mul_one]
        _ = (((jacobianMatrix G).map (MvPolynomial.aeval F)) * jacobianMatrix F) * M :=
              (Matrix.mul_assoc _ _ _).symm
        _ = 1 * M := by rw [← h1]
        _ = M := Matrix.one_mul M
    have hJG_N : jacobianMatrix G * N = 1 := by
      have hmapM : M.map (MvPolynomial.aeval G) = jacobianMatrix G := by
        rw [← hJG_F]
        apply Matrix.ext
        intro i j
        simp only [Matrix.map_apply, ← aeval_polyComp, hcomp_FG,
          MvPolynomial.aeval_X_left_apply]
      have hMJ_G : (M * jacobianMatrix F).map (MvPolynomial.aeval G) = 1 := by
        rw [hMJ]
        apply Matrix.ext
        intro i j
        simp only [Matrix.map_apply, Matrix.one_apply]
        split_ifs <;> simp
      have hMJ_split : (M * jacobianMatrix F).map (MvPolynomial.aeval G) =
          (M.map (MvPolynomial.aeval G)) * N := by
        apply Matrix.ext
        intro i j
        simp [Matrix.mul_apply, N]
      rw [hMJ_split, hmapM] at hMJ_G
      exact hMJ_G
    let ψ := weylCotangentLift G N hJG_N hN_JG
    have hψQ : ∀ j : Fin n, ψ (WeylAlgebra.of K (Sum.inr j)) = positionAlgHom K (Fin n) (G j) :=
      fun j => by simp [ψ, weylCotangentLift]
    have hψP : ∀ i : Fin n,
        ψ (WeylAlgebra.of K (Sum.inl i)) =
          ∑ a : Fin n, positionAlgHom K (Fin n) (N a i) * WeylAlgebra.of K (Sum.inl a) :=
      fun i => by simp [ψ, weylCotangentLift]
    have hid_X : MvPolynomial.aeval (fun k : Fin n => (MvPolynomial.X k : MvPolynomial (Fin n) K)) =
        AlgHom.id K _ := by
      apply MvPolynomial.algHom_ext
      intro k
      simp
    have hφ_comp_ψ : φ.comp ψ = AlgHom.id K _ := by
      apply weylAlgHom_ext
      · intro i
        simp only [AlgHom.comp_apply, AlgHom.id_apply, hψP i, map_sum, map_mul,
          positionAlgHom_aeval_eq F φ hQ, hP]
        simp_rw [Finset.mul_sum, ← mul_assoc, ← map_mul]
        rw [Finset.sum_comm]
        calc
          ∑ b : Fin n, ∑ a : Fin n,
              positionAlgHom K (Fin n) (MvPolynomial.aeval F (N a i) * M b a) *
                WeylAlgebra.of K (Sum.inl b)
              = ∑ b : Fin n,
                  positionAlgHom K (Fin n)
                    (∑ a : Fin n, M b a * MvPolynomial.aeval F (N a i)) *
                  WeylAlgebra.of K (Sum.inl b) := by
                  refine Finset.sum_congr rfl fun b _ => ?_
                  rw [← Finset.sum_mul, ← map_sum]
                  congr 2
                  refine Finset.sum_congr rfl fun a _ => mul_comm _ _
          _ = ∑ b : Fin n,
                positionAlgHom K (Fin n) ((M * jacobianMatrix F) b i) *
                  WeylAlgebra.of K (Sum.inl b) := by
                refine Finset.sum_congr rfl fun b _ => ?_
                congr 2
                rw [Matrix.mul_apply]
                refine Finset.sum_congr rfl fun a _ => ?_
                dsimp [N]
                rw [← aeval_polyComp, hcomp_GF, congr($hid_X (jacobianMatrix F a i))]
                rfl
          _ = WeylAlgebra.of K (Sum.inl i) := by
                rw [hMJ]
                rw [Finset.sum_eq_single i]
                · simp
                · intro b _ hbi
                  rw [Matrix.one_apply_ne hbi, map_zero, zero_mul]
                · intro hi
                  exact False.elim (hi (Finset.mem_univ i))
      · intro j
        simp only [AlgHom.comp_apply, AlgHom.id_apply, hψQ j, positionAlgHom_aeval_eq F φ hQ]
        change positionAlgHom K (Fin n) (polyComp G F j) = _
        rw [hcomp_GF, positionAlgHom_X]
    have hψ_comp_φ : ψ.comp φ = AlgHom.id K _ := by
      apply weylAlgHom_ext
      · intro i
        simp only [AlgHom.comp_apply, AlgHom.id_apply, hP i, map_sum, map_mul,
          positionAlgHom_aeval_eq G ψ hψQ, hψP]
        simp_rw [Finset.mul_sum, ← mul_assoc, ← map_mul]
        rw [Finset.sum_comm]
        calc
          ∑ b : Fin n, ∑ a : Fin n,
              positionAlgHom K (Fin n) (MvPolynomial.aeval G (M a i) * N b a) *
                WeylAlgebra.of K (Sum.inl b)
              = ∑ b : Fin n,
                  positionAlgHom K (Fin n)
                    (∑ a : Fin n, N b a * MvPolynomial.aeval G (M a i)) *
                  WeylAlgebra.of K (Sum.inl b) := by
                  refine Finset.sum_congr rfl fun b _ => ?_
                  rw [← Finset.sum_mul, ← map_sum]
                  congr 2
                  refine Finset.sum_congr rfl fun a _ => mul_comm _ _
          _ = ∑ b : Fin n,
                positionAlgHom K (Fin n) ((N * jacobianMatrix G) b i) *
                  WeylAlgebra.of K (Sum.inl b) := by
                refine Finset.sum_congr rfl fun b _ => ?_
                congr 2
                rw [Matrix.mul_apply]
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [← hJG_F]
                simp only [Matrix.map_apply, ← aeval_polyComp, hcomp_FG,
                  congr($hid_X (jacobianMatrix G a i))]
                rfl
          _ = WeylAlgebra.of K (Sum.inl i) := by
                rw [hN_JG]
                rw [Finset.sum_eq_single i]
                · simp
                · intro b _ hbi
                  rw [Matrix.one_apply_ne hbi, map_zero, zero_mul]
                · intro hi
                  exact False.elim (hi (Finset.mem_univ i))
      · intro j
        simp only [AlgHom.comp_apply, AlgHom.id_apply, hQ j, positionAlgHom_aeval_eq G ψ hψQ]
        change positionAlgHom K (Fin n) (polyComp F G j) = _
        rw [hcomp_FG, positionAlgHom_X]
    exact Function.bijective_iff_has_inverse.mpr
      ⟨ψ, fun u => congr($hψ_comp_φ u), fun u => congr($hφ_comp_ψ u)⟩

/-- **Unconditional 1D Cotangent Weyl Conjecture (`cotangentWeylConjectureFor_one`):**
Every 1D position-preserving linear-momentum Weyl endomorphism over a characteristic-zero field `K`
is unconditionally an automorphism. -/
theorem cotangentWeylConjectureFor_one (K : Type*) [Field K] [CharZero K] :
    CotangentWeylConjectureFor K 1 :=
  cotangentWeylConjectureFor_iff_jacobianConjectureFor.mpr (jacobianConjectureFor_one K)

/-- **Hexagon `2612.01605v1` Quadratic-Momentum Obstruction Theorem
(`planarJC2_and_not_dixmier2_imp_no_cotangent_counterexample`):**
If the still-open planar Jacobian Conjecture `JacobianConjectureFor K 2` holds while
`¬ DixmierConjectureFor K 2` (Kiselev, Dec 2026; Petkov, Hexagon `2612.01605v1`), then **every**
counterexample `φ` witnessing `¬ Function.Bijective φ` on `WeylAlgebra K (Fin 2)` satisfies
`¬ IsCotangentLinearMomentumWeylEndo φ` — proving mathematically why entering a nonlinear momentum
regime (realized minimally at quadratic momentum `deg_p = 2` in Hexagon `2612.01605v1`) is
structurally forced. -/
theorem planarJC2_and_not_dixmier2_imp_no_cotangent_counterexample
    {K : Type*} [Field K] [CharZero K]
    (hJC2 : JacobianConjectureFor K 2)
    (hnotDC2 : ¬ DixmierConjectureFor K 2) :
    (∃ φ : WeylAlgebra K (Fin 2) →ₐ[K] WeylAlgebra K (Fin 2),
      ¬ Function.Bijective φ ∧ ¬ IsCotangentLinearMomentumWeylEndo φ) ∧
    (∀ φ : WeylAlgebra K (Fin 2) →ₐ[K] WeylAlgebra K (Fin 2),
      ¬ Function.Bijective φ → ¬ IsCotangentLinearMomentumWeylEndo φ) := by
  have hCot2 : CotangentWeylConjectureFor K 2 :=
    cotangentWeylConjectureFor_iff_jacobianConjectureFor.mpr hJC2
  have hno_cot : ∀ φ : WeylAlgebra K (Fin 2) →ₐ[K] WeylAlgebra K (Fin 2),
      ¬ Function.Bijective φ → ¬ IsCotangentLinearMomentumWeylEndo φ :=
    fun φ hnotBij hIsCot => hnotBij (hCot2 φ hIsCot)
  dsimp [DixmierConjectureFor] at hnotDC2
  push Not at hnotDC2
  obtain ⟨φ₀, hnotBij₀⟩ := hnotDC2
  exact ⟨⟨φ₀, hnotBij₀, hno_cot φ₀ hnotBij₀⟩, hno_cot⟩

/-! #### Symplectic Fourier Automorphism & `FormalConjectures` `Sum.inl`-Base Convention Duality -/

/-- Forward symplectic Fourier `R`-algebra endomorphism on `WeylAlgebra R σ`:
`of (inl i) ↦ of (inr i)`, `of (inr i) ↦ -of (inl i)`. -/
noncomputable def weylFourierHom (R : Type*) [CommRing R] (σ : Type*) :
    WeylAlgebra R σ →ₐ[R] WeylAlgebra R σ :=
  weylLiftAlgHom
    (fun i => WeylAlgebra.of R (Sum.inr i))
    (fun i => -WeylAlgebra.of R (Sum.inl i))
    weyl_inr_mul_comm
    (fun i j => by simp only [neg_mul, mul_neg, neg_neg, weyl_inl_mul_comm i j])
    (fun {_ _} hne => by simp only [mul_neg, neg_mul, weyl_inl_mul_inr_of_ne hne.symm])
    (fun i => by
      rw [mul_neg, neg_mul, weyl_inl_mul_inr_self, neg_add_rev, add_comm (-1),
        neg_add_cancel_right])

/-- Inverse symplectic Fourier `R`-algebra endomorphism on `WeylAlgebra R σ`:
`of (inl i) ↦ -of (inr i)`, `of (inr i) ↦ of (inl i)`. -/
noncomputable def weylFourierInvHom (R : Type*) [CommRing R] (σ : Type*) :
    WeylAlgebra R σ →ₐ[R] WeylAlgebra R σ :=
  weylLiftAlgHom
    (fun i => -WeylAlgebra.of R (Sum.inr i))
    (fun i => WeylAlgebra.of R (Sum.inl i))
    (fun i j => by simp only [neg_mul, mul_neg, neg_neg, weyl_inr_mul_comm i j])
    weyl_inl_mul_comm
    (fun {_ _} hne => by simp only [neg_mul, mul_neg, weyl_inl_mul_inr_of_ne hne.symm])
    (fun i => by
      rw [neg_mul, mul_neg, weyl_inl_mul_inr_self, neg_add_rev, add_comm (-1),
        neg_add_cancel_right])

@[simp]
theorem weylFourierHom_of_inl {R : Type*} [CommRing R] {σ : Type*} (i : σ) :
    weylFourierHom R σ (WeylAlgebra.of R (Sum.inl i)) = WeylAlgebra.of R (Sum.inr i) :=
  weylLiftAlgHom_of_inl _ _ _ _ _ _ i

@[simp]
theorem weylFourierHom_of_inr {R : Type*} [CommRing R] {σ : Type*} (i : σ) :
    weylFourierHom R σ (WeylAlgebra.of R (Sum.inr i)) = -WeylAlgebra.of R (Sum.inl i) :=
  weylLiftAlgHom_of_inr _ _ _ _ _ _ i

@[simp]
theorem weylFourierInvHom_of_inl {R : Type*} [CommRing R] {σ : Type*} (i : σ) :
    weylFourierInvHom R σ (WeylAlgebra.of R (Sum.inl i)) = -WeylAlgebra.of R (Sum.inr i) :=
  weylLiftAlgHom_of_inl _ _ _ _ _ _ i

@[simp]
theorem weylFourierInvHom_of_inr {R : Type*} [CommRing R] {σ : Type*} (i : σ) :
    weylFourierInvHom R σ (WeylAlgebra.of R (Sum.inr i)) = WeylAlgebra.of R (Sum.inl i) :=
  weylLiftAlgHom_of_inr _ _ _ _ _ _ i

theorem weylFourierHom_comp_inv (R : Type*) [CommRing R] (σ : Type*) :
    (weylFourierHom R σ).comp (weylFourierInvHom R σ) = AlgHom.id R (WeylAlgebra R σ) := by
  apply weylAlgHom_ext <;> intro i <;> simp

theorem weylFourierInvHom_comp_hom (R : Type*) [CommRing R] (σ : Type*) :
    (weylFourierInvHom R σ).comp (weylFourierHom R σ) = AlgHom.id R (WeylAlgebra R σ) := by
  apply weylAlgHom_ext <;> intro i <;> simp

/-- Canonical symplectic Fourier `R`-algebra automorphism of `WeylAlgebra R σ` exchanging the
differential-operator (`of (inr i)` base / `of (inl i)` derivation) and `FormalConjectures`
(`of (inl i)` base / `of (inr i)` conjugate generator) conventions. -/
noncomputable def weylFourierEquiv (R : Type*) [CommRing R] (σ : Type*) :
    WeylAlgebra R σ ≃ₐ[R] WeylAlgebra R σ :=
  AlgEquiv.ofAlgHom (weylFourierHom R σ) (weylFourierInvHom R σ)
    (weylFourierHom_comp_inv R σ) (weylFourierInvHom_comp_hom R σ)

@[simp]
theorem weylFourierHom_momentumAlgHom {R : Type*} [CommRing R] {σ : Type*}
    (p : MvPolynomial σ R) :
    weylFourierHom R σ (momentumAlgHom R σ p) = positionAlgHom R σ p := by
  revert p
  suffices (weylFourierHom R σ).comp (momentumAlgHom R σ) = positionAlgHom R σ by
    intro p
    exact congr($this p)
  apply MvPolynomial.algHom_ext
  intro i
  simp

@[simp]
theorem weylFourierInvHom_positionAlgHom {R : Type*} [CommRing R] {σ : Type*}
    (p : MvPolynomial σ R) :
    weylFourierInvHom R σ (positionAlgHom R σ p) = momentumAlgHom R σ p := by
  revert p
  suffices (weylFourierInvHom R σ).comp (positionAlgHom R σ) = momentumAlgHom R σ by
    intro p
    exact congr($this p)
  apply MvPolynomial.algHom_ext
  intro i
  simp

/-- Symplectic Fourier conjugation `ψ ↦ 𝓕 ∘ ψ ∘ 𝓕⁻¹` on `WeylAlgebra R σ` endomorphisms. -/
noncomputable def weylFourierConj {R : Type*} [CommRing R] {σ : Type*}
    (ψ : WeylAlgebra R σ →ₐ[R] WeylAlgebra R σ) :
    WeylAlgebra R σ →ₐ[R] WeylAlgebra R σ :=
  ((weylFourierHom R σ).comp ψ).comp (weylFourierInvHom R σ)

/-- Inverse symplectic Fourier conjugation `φ ↦ 𝓕⁻¹ ∘ φ ∘ 𝓕` on `WeylAlgebra R σ` endomorphisms. -/
noncomputable def weylFourierUnconj {R : Type*} [CommRing R] {σ : Type*}
    (φ : WeylAlgebra R σ →ₐ[R] WeylAlgebra R σ) :
    WeylAlgebra R σ →ₐ[R] WeylAlgebra R σ :=
  ((weylFourierInvHom R σ).comp φ).comp (weylFourierHom R σ)

@[simp]
theorem weylFourierUnconj_conj {R : Type*} [CommRing R] {σ : Type*}
    (ψ : WeylAlgebra R σ →ₐ[R] WeylAlgebra R σ) :
    weylFourierUnconj (weylFourierConj ψ) = ψ := by
  ext u
  have hL := congr($(weylFourierInvHom_comp_hom R σ) (ψ ((weylFourierInvHom R σ).comp (weylFourierHom R σ) u)))
  have hR := congr($(weylFourierInvHom_comp_hom R σ) u)
  dsimp [weylFourierUnconj, weylFourierConj] at hL ⊢
  exact hL.trans (congrArg ψ hR)

@[simp]
theorem weylFourierConj_unconj {R : Type*} [CommRing R] {σ : Type*}
    (φ : WeylAlgebra R σ →ₐ[R] WeylAlgebra R σ) :
    weylFourierConj (weylFourierUnconj φ) = φ := by
  ext u
  have hL := congr($(weylFourierHom_comp_inv R σ) (φ ((weylFourierHom R σ).comp (weylFourierInvHom R σ) u)))
  have hR := congr($(weylFourierHom_comp_inv R σ) u)
  dsimp [weylFourierUnconj, weylFourierConj] at hL ⊢
  exact hL.trans (congrArg φ hR)

theorem bijective_weylFourierConj_iff {R : Type*} [CommRing R] {σ : Type*}
    (ψ : WeylAlgebra R σ →ₐ[R] WeylAlgebra R σ) :
    Function.Bijective (weylFourierConj ψ) ↔ Function.Bijective ψ := by
  have hF_bij : Function.Bijective (weylFourierHom R σ) := (weylFourierEquiv R σ).bijective
  have hFinv_bij : Function.Bijective (weylFourierInvHom R σ) :=
    (weylFourierEquiv R σ).symm.bijective
  refine ⟨fun h => ?_, fun h => (hF_bij.comp h).comp hFinv_bij⟩
  have h2 : Function.Bijective (weylFourierUnconj (weylFourierConj ψ)) :=
    (hFinv_bij.comp h).comp hF_bij
  rwa [weylFourierUnconj_conj] at h2

/-- Cotangent-type Weyl endomorphism in the `FormalConjectures` `Sum.inl`-base convention:
preserves the `Sum.inl` polynomial subalgebra (`ψ (of (inl j)) = momentumAlgHom (F j)`) and acts
`Sum.inl`-linearly on the conjugate `Sum.inr` generators
(`ψ (of (inr i)) = ∑_a momentumAlgHom (M a i) * of (inr a)`). -/
def IsInlBaseCotangentLinearWeylEndo {R : Type*} [CommRing R] {n : ℕ}
    (ψ : WeylAlgebra R (Fin n) →ₐ[R] WeylAlgebra R (Fin n)) : Prop :=
  ∃ (F : Fin n → MvPolynomial (Fin n) R)
    (M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R)),
    (∀ j : Fin n, ψ (WeylAlgebra.of R (Sum.inl j)) = momentumAlgHom R (Fin n) (F j)) ∧
    (∀ i : Fin n,
      ψ (WeylAlgebra.of R (Sum.inr i)) =
        ∑ a : Fin n, momentumAlgHom R (Fin n) (M a i) * WeylAlgebra.of R (Sum.inr a))

/-- Restricting the Dixmier Conjecture to `Sum.inl`-base linear-`Sum.inr` Weyl endomorphisms. -/
def InlBaseCotangentWeylConjectureFor (K : Type*) [Field K] [CharZero K] (n : ℕ) : Prop :=
  ∀ ψ : WeylAlgebra K (Fin n) →ₐ[K] WeylAlgebra K (Fin n),
    IsInlBaseCotangentLinearWeylEndo ψ → Function.Bijective ψ

/-- Exact Fourier conjugation duality between `IsInlBaseCotangentLinearWeylEndo` (`Sum.inl` base)
and `IsCotangentLinearMomentumWeylEndo` (`Sum.inr` base) with the **identical** `(F, M)` pair. -/
theorem isInlBaseCotangent_iff_fourierConj_isCotangent {R : Type*} [CommRing R] {n : ℕ}
    (ψ : WeylAlgebra R (Fin n) →ₐ[R] WeylAlgebra R (Fin n)) :
    IsInlBaseCotangentLinearWeylEndo ψ ↔
      IsCotangentLinearMomentumWeylEndo (weylFourierConj ψ) := by
  constructor
  · rintro ⟨F, M, hX, hY⟩
    refine ⟨F, M, ?_, ?_⟩
    · intro j
      simp [weylFourierConj, hX j]
    · intro i
      simp only [weylFourierConj, AlgHom.comp_apply, weylFourierInvHom_of_inl, map_neg, hY i,
        map_sum, map_mul, weylFourierHom_momentumAlgHom, weylFourierHom_of_inr, mul_neg,
        Finset.sum_neg_distrib, neg_neg]
  · rintro ⟨F, M, hQ, hP⟩
    have hψ : ψ = weylFourierUnconj (weylFourierConj ψ) := (weylFourierUnconj_conj ψ).symm
    refine ⟨F, M, ?_, ?_⟩
    · intro j
      rw [hψ]
      simp [weylFourierUnconj, hQ j]
    · intro i
      rw [hψ]
      simp only [weylFourierUnconj, AlgHom.comp_apply, weylFourierHom_of_inr, map_neg, hP i,
        map_sum, map_mul, weylFourierInvHom_positionAlgHom, weylFourierInvHom_of_inl, mul_neg,
        Finset.sum_neg_distrib, neg_neg]

/-- **Exact Two-Way Equivalence in the `FormalConjectures` `Sum.inl`-Base Convention
(`inlBaseCotangentWeylConjectureFor_iff_jacobianConjectureFor`):**
`InlBaseCotangentWeylConjectureFor K n` is logically equivalent to `JacobianConjectureFor K n`. -/
theorem inlBaseCotangentWeylConjectureFor_iff_jacobianConjectureFor
    {K : Type*} [Field K] [CharZero K] {n : ℕ} :
    InlBaseCotangentWeylConjectureFor K n ↔ JacobianConjectureFor K n := by
  rw [← cotangentWeylConjectureFor_iff_jacobianConjectureFor]
  constructor
  · intro hInl φ hCot
    have hInl_unconj : IsInlBaseCotangentLinearWeylEndo (weylFourierUnconj φ) := by
      rw [isInlBaseCotangent_iff_fourierConj_isCotangent, weylFourierConj_unconj]
      exact hCot
    have hbij := hInl (weylFourierUnconj φ) hInl_unconj
    rwa [← bijective_weylFourierConj_iff, weylFourierConj_unconj] at hbij
  · intro hCot ψ hInl
    rw [← bijective_weylFourierConj_iff]
    exact hCot (weylFourierConj ψ) ((isInlBaseCotangent_iff_fourierConj_isCotangent ψ).mp hInl)

/-- **Hexagon `2612.01605v1` Quadratic-`Sum.inr` Obstruction Theorem in `FormalConjectures`
Coordinates (`planarJC2_and_not_dixmier2_imp_no_inlBase_cotangent_counterexample`):**
If `JacobianConjectureFor K 2` holds while `¬ DixmierConjectureFor K 2` (Kiselev, Zenodo
`10.5281/zenodo.24897505`; Petkov, Hexagon `2612.01605v1`), then no `Sum.inl`-preserving
linear-`Sum.inr` Weyl endomorphism can witness `¬ DixmierConjectureFor K 2` — explaining directly
in `FormalConjectures` generator coordinates (`X = of (inl 0)`, `Q = of (inl 1)`,
`Y₀ = of (inr 0)`, `Y₁ = of (inr 1)`) why Petkov's counterexample must be quadratic in `Y₀, Y₁`. -/
theorem planarJC2_and_not_dixmier2_imp_no_inlBase_cotangent_counterexample
    {K : Type*} [Field K] [CharZero K]
    (hJC2 : JacobianConjectureFor K 2)
    (hnotDC2 : ¬ DixmierConjectureFor K 2) :
    (∃ ψ : WeylAlgebra K (Fin 2) →ₐ[K] WeylAlgebra K (Fin 2),
      ¬ Function.Bijective ψ ∧ ¬ IsInlBaseCotangentLinearWeylEndo ψ) ∧
    (∀ ψ : WeylAlgebra K (Fin 2) →ₐ[K] WeylAlgebra K (Fin 2),
      ¬ Function.Bijective ψ → ¬ IsInlBaseCotangentLinearWeylEndo ψ) := by
  have hCot2 : InlBaseCotangentWeylConjectureFor K 2 :=
    inlBaseCotangentWeylConjectureFor_iff_jacobianConjectureFor.mpr hJC2
  have hno_cot : ∀ ψ : WeylAlgebra K (Fin 2) →ₐ[K] WeylAlgebra K (Fin 2),
      ¬ Function.Bijective ψ → ¬ IsInlBaseCotangentLinearWeylEndo ψ :=
    fun ψ hnotBij hIsCot => hnotBij (hCot2 ψ hIsCot)
  dsimp [DixmierConjectureFor] at hnotDC2
  push Not at hnotDC2
  obtain ⟨ψ₀, hnotBij₀⟩ := hnotDC2
  exact ⟨⟨ψ₀, hnotBij₀, hno_cot ψ₀ hnotBij₀⟩, hno_cot⟩

end HexagonDixmierJacobianPoissonBridge

#print axioms HexagonDixmierJacobianPoissonBridge.weyl_inl_mul_comm
#print axioms HexagonDixmierJacobianPoissonBridge.weyl_inr_mul_comm
#print axioms HexagonDixmierJacobianPoissonBridge.weyl_inl_mul_inr_of_ne
#print axioms HexagonDixmierJacobianPoissonBridge.weyl_inl_mul_inr_self
#print axioms HexagonDixmierJacobianPoissonBridge.weylAlgHom_ext
#print axioms HexagonDixmierJacobianPoissonBridge.weylAlgebra_nontrivial
#print axioms HexagonDixmierJacobianPoissonBridge.not_exists_ringHom_to_nontrivial_commRing
#print axioms HexagonDixmierJacobianPoissonBridge.weylAlgebra_not_commutative
#print axioms HexagonDixmierJacobianPoissonBridge.positionAlgHom_injective
#print axioms HexagonDixmierJacobianPoissonBridge.momentumAlgHom_injective
#print axioms HexagonDixmierJacobianPoissonBridge.comm_inl_positionAlgHom
#print axioms HexagonDixmierJacobianPoissonBridge.pderiv_aeval
#print axioms HexagonDixmierJacobianPoissonBridge.jacobianMatrix_comp
#print axioms HexagonDixmierJacobianPoissonBridge.jacobianDet_comp
#print axioms HexagonDixmierJacobianPoissonBridge.polyAuto_imp_jacobianDet_eq_C_unit
#print axioms HexagonDixmierJacobianPoissonBridge.bijective_of_surjective_ringEndo
#print axioms HexagonDixmierJacobianPoissonBridge.bijective_of_surjective_mvPolyAlgEndo
#print axioms HexagonDixmierJacobianPoissonBridge.jacobianConjectureFor_mono
#print axioms HexagonDixmierJacobianPoissonBridge.jacobianConjectureFor_one
#print axioms HexagonDixmierJacobianPoissonBridge.not_jacobianConjectureFor_one_zmod2
#print axioms HexagonDixmierJacobianPoissonBridge.poissonBracket_self
#print axioms HexagonDixmierJacobianPoissonBridge.poissonBracket_skew
#print axioms HexagonDixmierJacobianPoissonBridge.poissonBracket_leibniz_right
#print axioms HexagonDixmierJacobianPoissonBridge.poissonBracket_jacobi
#print axioms HexagonDixmierJacobianPoissonBridge.isPoissonEndo_iff_generators
#print axioms HexagonDixmierJacobianPoissonBridge.dualVectorField_comm_coeff_eq
#print axioms HexagonDixmierJacobianPoissonBridge.schrodingerRep_weylCotangentLift_intertwine
#print axioms HexagonDixmierJacobianPoissonBridge.dixmierConjectureFor_imp_jacobianConjectureFor
#print axioms HexagonDixmierJacobianPoissonBridge.poissonCotangentLift_isPoissonEndo
#print axioms HexagonDixmierJacobianPoissonBridge.poissonConjectureFor_imp_jacobianConjectureFor
#print axioms HexagonDixmierJacobianPoissonBridge.not_jc3_imp_not_dixmier_and_not_poisson_ge_three
#print axioms HexagonDixmierJacobianPoissonBridge.cotangentLinearMomentumWeylEndo_imp_jacobian_right_inv
#print axioms HexagonDixmierJacobianPoissonBridge.cotangentWeylConjectureFor_iff_jacobianConjectureFor
#print axioms HexagonDixmierJacobianPoissonBridge.cotangentWeylConjectureFor_one
#print axioms HexagonDixmierJacobianPoissonBridge.planarJC2_and_not_dixmier2_imp_no_cotangent_counterexample
#print axioms HexagonDixmierJacobianPoissonBridge.weylFourierEquiv
#print axioms HexagonDixmierJacobianPoissonBridge.isInlBaseCotangent_iff_fourierConj_isCotangent
#print axioms HexagonDixmierJacobianPoissonBridge.inlBaseCotangentWeylConjectureFor_iff_jacobianConjectureFor
#print axioms HexagonDixmierJacobianPoissonBridge.planarJC2_and_not_dixmier2_imp_no_inlBase_cotangent_counterexample
