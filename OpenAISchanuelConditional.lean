module

public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Conditional Exponential-Rank Cascade from `SchanuelStatement` (`openai/math` Family 382)

Standalone, low-memory (`< 600 MB` RAM) Lean `v4.36.0` formalization proving conditional
deductions `(hS : SchanuelStatement) → ...` (`0` `sorry`s, `0` custom `axiom`s, `0` `native_decide`,
standard axioms `[propext, Classical.choice, Quot.sound]` only):

1. **Branch-Cut-Free Arbitrary-Preimage Core (`schanuel_preimage_not_all_isAlgebraic_over`):**
   Works directly over complex exponential preimages `∀ i, Complex.exp (z i) = α i` without
   invoking `Complex.log` principal-branch additivity (`log (x * y) ≠ log x + log y`).
2. **Direct Algebraic Independence of `e` and `π` (`schanuel_imp_algInd_e_pi`):**
   Evaluates Schanuel at $n = 2$, $z = ![1, i\pi]$ ($\exp z_0 = e$, $\exp z_1 = -1$) to prove
   `AlgIndEPiStatement` (`AlgebraicIndependent ℚ ![Real.exp 1, Real.pi]`) directly from
   `SchanuelStatement` — eliminating the separate `AlgIndEPiStatement` premise and discharging
   transcendence and irrationality of `e + π` and `e * π` from `SchanuelStatement` alone.
3. **Algebraic Independence of `e` and `ln 2` & Transcendence of `2^e` (`ExponentialPowers.lean`):**
   Proves `schanuel_imp_rlog_two_transcendental` ($n = 1$), `schanuel_imp_algInd_e_rlog_two`
   ($n = 2$, `AlgebraicIndependent ℚ ![Real.exp 1, Real.log 2]`), and
   `schanuel_imp_two_pow_e_transcendental` / `schanuel_imp_irrational_two_pow_e`
   ($n = 3$, $z = ![1, \ln 2, e \ln 2]$).
4. **Complex Four Exponentials Conjecture (`FourExponentials.lean` & `FormalConjectures`):**
   Proves `schanuel_imp_four_exponentials` (`schanuel_imp_four_exponentials_conjecture`) via
   rational-rank case splitting on $\{x_0 y_0, x_0 y_1, x_1 y_0, x_1 y_1\}$ ($n = 4, 3, 2$),
   plus its classical real power corollary `schanuel_imp_two_pow_three_pow_transcendental`
   (`Transcendental ℚ ((2 : ℝ) ^ t) ∨ Transcendental ℚ ((3 : ℝ) ^ t)` for irrational `t : ℝ`).

**Scope Note (Negative Mathematical Certificate):** Qualitative `SchanuelStatement` bounds only
field transcendence degree and does *not* imply quantitative Diophantine approximation exponents
such as $\mu(\pi) = 2$ (`PiPolynomialApproximation.lean`); see `REPORT.md` for the explicit
non-implication analysis.
-/

@[expose] public section

open scoped Cardinal Real Complex BigOperators
open IntermediateField

namespace OpenAISchanuelConditional

/-- `openai/math/lean/ComparatorChallenges/Schanuel.lean` (`Family 382`) stated as a pure `Prop`
(never declared as an `axiom`). -/
def SchanuelStatement : Prop :=
  ∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z →
    (n : Cardinal) ≤ Algebra.trdeg ℚ (adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)))

/-- `openai/math/lean/ComparatorChallenges/AlgebraicIndependenceEPi.lean` &
`FormalConjectures/Wikipedia/Irrational.lean` (`Irrational.algebraicIndependent_e_pi`). -/
def AlgIndEPiStatement : Prop :=
  AlgebraicIndependent ℚ ![Real.exp 1, Real.pi]

/-- `openai/math/lean/ComparatorChallenges/FourExponentials.lean` &
`FormalConjectures/Wikipedia/Exponentials.lean` (`Exponentials.four_exponentials_conjecture`). -/
def FourExponentialsStatement : Prop :=
  ∀ (x y : Fin 2 → ℂ), LinearIndependent ℚ x → LinearIndependent ℚ y →
    ∃ i j : Fin 2, Transcendental ℚ (Complex.exp (x i * y j))

/-! ## 1. Transcendence-Degree Upper Bounds & Branch-Cut-Free Preimage Core -/

/-- A real number `x` is transcendental over `ℚ` iff `(x : ℂ)` is transcendental over `ℚ`. -/
lemma transcendental_real_iff_complex (x : ℝ) :
    Transcendental ℚ x ↔ Transcendental ℚ (x : ℂ) :=
  (transcendental_algebraMap_iff (R := ℚ) (S := ℝ) (A := ℂ) Complex.ofReal_injective).symm

/-- Any real number transcendental over `ℚ` is irrational. -/
lemma irrational_of_transcendental {x : ℝ} (h : Transcendental ℚ x) : Irrational x := by
  rintro ⟨q, rfl⟩
  exact h (isAlgebraic_algebraMap q)

/-- Every element of `IntermediateField.adjoin ℚ T` is a fraction of elements of
`Algebra.adjoin ℚ {x : adjoin ℚ T | x.1 ∈ T}`, yielding `Algebra.trdeg ℚ (adjoin ℚ T) ≤ #T`. -/
lemma trdeg_adjoin_le_card (T : Set ℂ) :
    Algebra.trdeg ℚ (adjoin ℚ T) ≤ #T := by
  set K₀ := adjoin ℚ T
  let T₀ : Set K₀ := {x : K₀ | x.1 ∈ T}
  let R₀ : Subalgebra ℚ K₀ := Algebra.adjoin ℚ T₀
  have hcard : #T₀ ≤ #T := by
    refine Cardinal.mk_le_of_injective (f := fun x : T₀ => (⟨x.1.1, x.2⟩ : T)) ?_
    intro x y hxy
    have hv : x.1.1 = y.1.1 := congrArg (fun u : T => u.1) hxy
    exact Subtype.ext (Subtype.ext hv)
  have hfrac : ∀ y : K₀, ∃ a b : R₀, b ≠ 0 ∧ y = (a : K₀) / (b : K₀) := by
    let FracSet : Set ℂ := {z : ℂ | ∃ a b : R₀, b ≠ 0 ∧ z = (a : K₀).1 / (b : K₀).1}
    have h1_ne : (1 : R₀) ≠ 0 := one_ne_zero
    let L : IntermediateField ℚ ℂ :=
      { carrier := FracSet
        add_mem' := by
          rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
          refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
          have hb₁' : ((b₁ : K₀).1 : ℂ) ≠ 0 := by
            intro h0; apply hb₁; ext1; ext1; exact h0
          have hb₂' : ((b₂ : K₀).1 : ℂ) ≠ 0 := by
            intro h0; apply hb₂; ext1; ext1; exact h0
          push_cast
          field_simp [hb₁', hb₂']
        zero_mem' := ⟨0, 1, h1_ne, by simp⟩
        mul_mem' := by
          rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
          refine ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
          push_cast; ring
        one_mem' := ⟨1, 1, h1_ne, by simp⟩
        inv_mem' := by
          rintro _ ⟨a, b, hb, rfl⟩
          by_cases ha : a = 0
          · subst ha; refine ⟨0, 1, h1_ne, by simp⟩
          · refine ⟨b, a, ha, ?_⟩
            simp [inv_div]
        algebraMap_mem' := fun q => ⟨algebraMap ℚ R₀ q, 1, h1_ne, by simp⟩ }
    have hT_sub : T ⊆ (L : Set ℂ) := by
      intro t ht
      let kt : K₀ := ⟨t, subset_adjoin ℚ T ht⟩
      let rt : R₀ := ⟨kt, Algebra.subset_adjoin ht⟩
      exact ⟨rt, 1, h1_ne, by simp [rt, kt]⟩
    have hK_le : K₀ ≤ L := adjoin_le_iff.mpr hT_sub
    intro y
    rcases hK_le y.2 with ⟨a, b, hb, hy⟩
    refine ⟨a, b, hb, ?_⟩
    ext1
    simpa using hy
  have halg : Algebra.IsAlgebraic R₀ K₀ := by
    refine ⟨fun y => ?_⟩
    rcases hfrac y with ⟨a, b, hb, rfl⟩
    refine ⟨Polynomial.C b * Polynomial.X - Polynomial.C a, ?_, ?_⟩
    · intro hp
      have hcoeff : (Polynomial.C b * Polynomial.X - Polynomial.C a).coeff 1 = b := by simp
      rw [hp, Polynomial.coeff_zero] at hcoeff
      exact hb hcoeff.symm
    · have hb' : (b : K₀) ≠ 0 := fun h0 => hb (Subtype.ext h0)
      simp [mul_div_cancel₀ _ hb']
  have : Algebra.IsAlgebraic R₀ K₀ := halg
  exact le_trans (Algebra.IsAlgebraic.trdeg_le_cardinalMk ℚ T₀) hcard

/-- If every element `x ∈ S` is algebraic over `adjoin ℚ T`, then `trdeg ℚ (adjoin ℚ S) ≤ #T`. -/
theorem trdeg_adjoin_le_card_of_isAlgebraic_over (T S : Set ℂ)
    (hS : ∀ x ∈ S, IsAlgebraic (adjoin ℚ T) x) :
    Algebra.trdeg ℚ (adjoin ℚ S) ≤ #T := by
  set K₀ := adjoin ℚ T
  let K₁ : IntermediateField K₀ ℂ := adjoin K₀ S
  have halg : Algebra.IsAlgebraic K₀ K₁ :=
    (IntermediateField.isAlgebraic_adjoin_iff_isAlgebraic (F := K₀) (E := ℂ) (S := S)).mpr hS
  have : Algebra.IsAlgebraic K₀ K₁ := halg
  have htr0 : Algebra.trdeg K₀ K₁ = 0 := trdeg_eq_zero
  have hadd : Algebra.trdeg ℚ K₀ + Algebra.trdeg K₀ K₁ = Algebra.trdeg ℚ K₁ :=
    trdeg_add_eq ℚ K₀ (A := K₁)
  rw [htr0, add_zero] at hadd
  have hsub : adjoin ℚ S ≤ K₁.restrictScalars ℚ := by
    rw [adjoin_le_iff]
    intro x hx
    exact subset_adjoin K₀ S hx
  let ι : adjoin ℚ S →ₐ[ℚ] K₁ :=
    { toFun := fun x => ⟨x.1, hsub x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have hι_inj : Function.Injective ι :=
    fun x y hxy => Subtype.ext (congrArg (fun w : K₁ => w.1) hxy)
  exact le_trans (trdeg_le_of_injective ι hι_inj)
    (hadd ▸ trdeg_adjoin_le_card T)

/-- **Arbitrary-Preimage Exponential-Rank Obstruction (Branch-Cut-Free Core Lemma):**
Given `z : Fin n → ℂ` linearly independent over `ℚ` and target values `α : Fin n → ℂ` with
`∀ i, Complex.exp (z i) = α i` (working directly on complex preimages without `Complex.log`),
`z` and `α` cannot all be algebraic over an intermediate field `adjoin ℚ T` of size `#T ≤ m < n`. -/
theorem schanuel_preimage_not_all_isAlgebraic_over
    (hS : SchanuelStatement) {n m : ℕ} (hmn : m < n)
    (z α : Fin n → ℂ) (hlin : LinearIndependent ℚ z)
    (hexp : ∀ i : Fin n, Complex.exp (z i) = α i)
    (T : Set ℂ) (hT : #T ≤ (m : Cardinal))
    (hz_alg : ∀ i : Fin n, IsAlgebraic (adjoin ℚ T) (z i))
    (hα_alg : ∀ i : Fin n, IsAlgebraic (adjoin ℚ T) (α i)) : False := by
  have hn := hS n z hlin
  have hle : Algebra.trdeg ℚ (adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z))) ≤ #T := by
    apply trdeg_adjoin_le_card_of_isAlgebraic_over T
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact hz_alg i
    · change IsAlgebraic (adjoin ℚ T) (Complex.exp (z i))
      rw [hexp i]
      exact hα_alg i
  have hcard : (n : Cardinal) ≤ (m : Cardinal) := le_trans hn (le_trans hle hT)
  have hnat : n ≤ m := Nat.cast_le.1 hcard
  omega

lemma isAlgebraic_of_mem_adjoin {T : Set ℂ} {x : ℂ} (hx : x ∈ adjoin ℚ T) :
    IsAlgebraic (adjoin ℚ T) x := by
  let k : adjoin ℚ T := ⟨x, hx⟩
  exact isAlgebraic_algebraMap k

lemma isAlgebraic_I_rat : IsAlgebraic ℚ (Complex.I : ℂ) := by
  refine ⟨Polynomial.X ^ 2 + 1, ?_, ?_⟩
  · intro h
    have hc : (Polynomial.X ^ 2 + 1 : Polynomial ℚ).coeff 2 = 1 := by
      simp [Polynomial.coeff_one]
    rw [h, Polynomial.coeff_zero] at hc
    exact one_ne_zero hc.symm
  · simp [Complex.I_sq]

lemma linearIndependent_fin1 {c : ℂ} (hc : c ≠ 0) : LinearIndependent ℚ ![c] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  fin_cases i
  rw [Fin.sum_univ_one] at hg
  simp only [Matrix.cons_val_zero, Algebra.smul_def, eq_ratCast, mul_eq_zero, hc, or_false,
    Rat.cast_eq_zero] at hg
  exact hg

lemma card_pair_le_two (a b : ℂ) : #({a, b} : Set ℂ) ≤ 2 := by
  calc
    #({a, b} : Set ℂ) ≤ #({b} : Set ℂ) + 1 := Cardinal.mk_insert_le
    _ = 1 + 1 := by rw [Cardinal.mk_singleton]
    _ = 2 := by norm_num

lemma card_triple_le_three (a b c : ℂ) : #({a, b, c} : Set ℂ) ≤ 3 := by
  calc
    #({a, b, c} : Set ℂ) ≤ #({b, c} : Set ℂ) + 1 := Cardinal.mk_insert_le
    _ ≤ 2 + 1 := by gcongr; exact card_pair_le_two b c
    _ = 3 := by norm_num

/-- Two real numbers `a, b` are algebraically independent over `ℚ` whenever `(a : ℂ)` is
transcendental over `ℚ` and `(b : ℂ)` is not algebraic over `IntermediateField.adjoin ℚ {(a : ℂ)}`. -/
lemma algebraicIndependent_pair_real_of_complex
    {a b : ℝ}
    (ha : Transcendental ℚ (a : ℂ))
    (hb : ¬ IsAlgebraic (adjoin ℚ {(a : ℂ)}) (b : ℂ)) :
    AlgebraicIndependent ℚ ![a, b] := by
  let u : ℂ := (a : ℂ)
  let v : ℂ := (b : ℂ)
  have hu_ind : AlgebraicIndependent ℚ ![u] :=
    algebraicIndependent_iff_transcendental.mpr ha
  have hv_tr : Transcendental (Algebra.adjoin ℚ (Set.range ![u])) v := by
    intro halg
    have hsub : Algebra.adjoin ℚ (Set.range ![u]) ≤ (adjoin ℚ {u}).toSubalgebra := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      change u ∈ adjoin ℚ {u}
      exact subset_adjoin ℚ {u} (Set.mem_singleton u)
    let ι_ring : Algebra.adjoin ℚ (Set.range ![u]) →+* adjoin ℚ {u} :=
      { toFun := fun x => ⟨x.1, hsub x.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hι_inj : Function.Injective ι_ring :=
      fun x y hxy => Subtype.ext (congrArg (fun w : adjoin ℚ {u} => w.1) hxy)
    have hcomp : RingHom.comp (algebraMap (adjoin ℚ {u}) ℂ) ι_ring =
        RingHom.comp (RingHom.id ℂ) (algebraMap (Algebra.adjoin ℚ (Set.range ![u])) ℂ) := by
      ext x; rfl
    exact hb (halg.ringHom_of_comp_eq ι_ring (RingHom.id ℂ) hι_inj hcomp)
  have hopt : AlgebraicIndependent ℚ (fun o : Option (Fin 1) => o.elim v ![u]) :=
    AlgebraicIndependent.option_iff.mpr ⟨hu_ind, hv_tr⟩
  let idx : Fin 2 → Option (Fin 1) := ![some 0, none]
  have hidx_inj : Function.Injective idx := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · simp [idx] at hij
    · simp [idx] at hij
    · rfl
  have hpairC : AlgebraicIndependent ℚ ![u, v] := by
    have hcomp := hopt.comp idx hidx_inj
    have heq : ((fun o : Option (Fin 1) => o.elim v ![u]) ∘ idx) = ![u, v] := by
      ext i; fin_cases i <;> rfl
    rwa [heq] at hcomp
  let ofRealAlg : ℝ →ₐ[ℚ] ℂ :=
    { toFun := fun r => (r : ℂ)
      map_one' := by simp
      map_mul' := fun x y => by simp
      map_zero' := by simp
      map_add' := fun x y => by simp
      commutes' := fun q => by simp }
  have hreal_eq : (ofRealAlg ∘ ![a, b]) = ![u, v] := by
    ext i; fin_cases i <;> rfl
  rw [← hreal_eq] at hpairC
  exact hpairC.of_comp ofRealAlg

/-- Schanuel ($n = 1$) at `z = ![1]` yields transcendence of `e = Real.exp 1`. -/
theorem schanuel_imp_exp_one_transcendental (hS : SchanuelStatement) :
    Transcendental ℚ (Real.exp 1) := by
  rw [transcendental_real_iff_complex]
  intro halg
  let z : Fin 1 → ℂ := ![(1 : ℂ)]
  let α : Fin 1 → ℂ := ![(Real.exp 1 : ℂ)]
  have hlin : LinearIndependent ℚ z := linearIndependent_fin1 one_ne_zero
  have hexp : ∀ i : Fin 1, Complex.exp (z i) = α i := by
    intro i; fin_cases i
    dsimp [z, α]
    rw [← Complex.ofReal_one, ← Complex.ofReal_exp]
  have hempty : #(∅ : Set ℂ) ≤ (0 : Cardinal) := by simp
  exact schanuel_preimage_not_all_isAlgebraic_over hS (Nat.zero_lt_one) z α hlin hexp ∅ hempty
    (fun i => by fin_cases i; exact isAlgebraic_of_mem_adjoin (adjoin ℚ ∅).one_mem)
    (fun i => by fin_cases i; exact halg.tower_top (adjoin ℚ ∅))

/-! ## 2. `SchanuelStatement → AlgIndEPiStatement` (and `e + π`, `e * π` Without Extra Premises) -/

/-- Schanuel ($n = 2$) at `z = ![1, i * π]` proves `π` is not algebraic over `ℚ(e)`. -/
lemma pi_not_isAlgebraic_over_e (hS : SchanuelStatement) :
    ¬ IsAlgebraic (adjoin ℚ {(Real.exp 1 : ℂ)}) (Real.pi : ℂ) := by
  intro hpi_alg
  let z : Fin 2 → ℂ := ![(1 : ℂ), Complex.I * (Real.pi : ℂ)]
  let α : Fin 2 → ℂ := ![(Real.exp 1 : ℂ), (-1 : ℂ)]
  have hlin : LinearIndependent ℚ z := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_two] at hg
    dsimp [z] at hg
    have hg1 : g 1 = 0 := by
      have him : (g 1 : ℝ) * Real.pi = 0 := by
        simpa [Algebra.smul_def, eq_ratCast] using congrArg Complex.im hg
      exact Rat.cast_eq_zero.mp ((mul_eq_zero.mp him).resolve_right Real.pi_ne_zero)
    have hre := congrArg Complex.re hg
    simp [hg1, Algebra.smul_def, eq_ratCast] at hre
    intro i; fin_cases i <;> assumption
  have hexp : ∀ i : Fin 2, Complex.exp (z i) = α i := by
    intro i; fin_cases i
    · dsimp [z, α]
      rw [← Complex.ofReal_one, ← Complex.ofReal_exp]
    · dsimp [z, α]
      rw [mul_comm, Complex.exp_mul_I]
      simp
  let T : Set ℂ := {(Real.exp 1 : ℂ)}
  have hT : #T ≤ (1 : Cardinal) := by rw [Cardinal.mk_singleton]
  exact schanuel_preimage_not_all_isAlgebraic_over hS (by omega : 1 < 2) z α hlin hexp T hT
    (fun i => by
      fin_cases i
      · exact isAlgebraic_of_mem_adjoin (adjoin ℚ T).one_mem
      · exact (isAlgebraic_I_rat.tower_top (adjoin ℚ T)).mul hpi_alg)
    (fun i => by
      fin_cases i
      · exact isAlgebraic_of_mem_adjoin (subset_adjoin ℚ T (Set.mem_singleton _))
      · exact isAlgebraic_of_mem_adjoin (neg_mem (adjoin ℚ T).one_mem))

/-- **Direct Deduction 1 (`AlgebraicIndependenceEPi.lean` & `Irrational.algebraicIndependent_e_pi`):**
`SchanuelStatement` directly implies `AlgebraicIndependent ℚ ![Real.exp 1, Real.pi]`. -/
theorem schanuel_imp_algInd_e_pi (hS : SchanuelStatement) :
    AlgIndEPiStatement :=
  algebraicIndependent_pair_real_of_complex
    ((transcendental_real_iff_complex _).mp (schanuel_imp_exp_one_transcendental hS))
    (pi_not_isAlgebraic_over_e hS)

/-- **FormalConjectures `Transcendental.exp_add_pi_transcendental`** from `SchanuelStatement` alone. -/
theorem schanuel_imp_exp_add_pi_transcendental (hS : SchanuelStatement) :
    Transcendental ℚ (Real.exp 1 + Real.pi) := by
  have hEPi := schanuel_imp_algInd_e_pi hS
  rintro ⟨p, hp0, hp⟩
  let Q : MvPolynomial (Fin 2) ℚ := Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.X 1) p
  have hQeval : MvPolynomial.aeval ![Real.exp 1, Real.pi] Q = 0 := by
    dsimp [Q]
    rw [← Polynomial.aeval_algHom_apply]
    simpa using hp
  have hQ0 : Q = 0 := (algebraicIndependent_iff.mp hEPi) Q hQeval
  let ev : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Polynomial ℚ :=
    MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℚ)]
  have hev : ev Q = p := by
    dsimp [Q, ev]
    rw [← Polynomial.aeval_algHom_apply]
    simp
  rw [hQ0, map_zero] at hev
  exact hp0 hev.symm

/-- **FormalConjectures `Transcendental.exp_mul_pi_transcendental`** from `SchanuelStatement` alone. -/
theorem schanuel_imp_exp_mul_pi_transcendental (hS : SchanuelStatement) :
    Transcendental ℚ (Real.exp 1 * Real.pi) := by
  have hEPi := schanuel_imp_algInd_e_pi hS
  rintro ⟨p, hp0, hp⟩
  let Q : MvPolynomial (Fin 2) ℚ := Polynomial.aeval (MvPolynomial.X 0 * MvPolynomial.X 1) p
  have hQeval : MvPolynomial.aeval ![Real.exp 1, Real.pi] Q = 0 := by
    dsimp [Q]
    rw [← Polynomial.aeval_algHom_apply]
    simpa using hp
  have hQ0 : Q = 0 := (algebraicIndependent_iff.mp hEPi) Q hQeval
  let ev : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Polynomial ℚ :=
    MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℚ)]
  have hev : ev Q = p := by
    dsimp [Q, ev]
    rw [← Polynomial.aeval_algHom_apply]
    simp
  rw [hQ0, map_zero] at hev
  exact hp0 hev.symm

/-- **FormalConjectures `Irrational.irrational_e_plus_pi`** from `SchanuelStatement` alone. -/
theorem schanuel_imp_irrational_e_plus_pi (hS : SchanuelStatement) :
    Irrational (Real.exp 1 + Real.pi) :=
  irrational_of_transcendental (schanuel_imp_exp_add_pi_transcendental hS)

/-- **FormalConjectures `Irrational.irrational_e_times_pi`** from `SchanuelStatement` alone. -/
theorem schanuel_imp_irrational_e_times_pi (hS : SchanuelStatement) :
    Irrational (Real.exp 1 * Real.pi) :=
  irrational_of_transcendental (schanuel_imp_exp_mul_pi_transcendental hS)

/-! ## 3. Algebraic Independence of `e` and `ln 2` & Transcendence of `2^e` (`ExponentialPowers.lean`) -/

/-- Schanuel ($n = 1$) at `z = ![Real.log 2]` yields transcendence of `ln 2`. -/
theorem schanuel_imp_rlog_two_transcendental (hS : SchanuelStatement) :
    Transcendental ℚ (Real.log 2) := by
  rw [transcendental_real_iff_complex]
  intro halg
  have hlog2_ne : (Real.log 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos one_lt_two).ne'
  let z : Fin 1 → ℂ := ![(Real.log 2 : ℂ)]
  let α : Fin 1 → ℂ := ![(2 : ℂ)]
  have hlin : LinearIndependent ℚ z := linearIndependent_fin1 hlog2_ne
  have hexp : ∀ i : Fin 1, Complex.exp (z i) = α i := by
    intro i; fin_cases i
    dsimp [z, α]
    rw [← Complex.ofReal_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hempty : #(∅ : Set ℂ) ≤ (0 : Cardinal) := by simp
  exact schanuel_preimage_not_all_isAlgebraic_over hS Nat.zero_lt_one z α hlin hexp ∅ hempty
    (fun i => by fin_cases i; exact halg.tower_top (adjoin ℚ ∅))
    (fun i => by
      fin_cases i
      dsimp [α]
      rw [show (2 : ℂ) = 1 + 1 by norm_num]
      exact isAlgebraic_of_mem_adjoin (add_mem (adjoin ℚ ∅).one_mem (adjoin ℚ ∅).one_mem))

/-- Schanuel ($n = 2$) at `z = ![1, Real.log 2]` proves `ln 2` is transcendental over `ℚ(e)`. -/
lemma rlog_two_not_isAlgebraic_over_e (hS : SchanuelStatement) :
    ¬ IsAlgebraic (adjoin ℚ {(Real.exp 1 : ℂ)}) (Real.log 2 : ℂ) := by
  intro hlog_alg
  have hirr : Irrational (Real.log 2) :=
    irrational_of_transcendental (schanuel_imp_rlog_two_transcendental hS)
  let z : Fin 2 → ℂ := ![(1 : ℂ), (Real.log 2 : ℂ)]
  let α : Fin 2 → ℂ := ![(Real.exp 1 : ℂ), (2 : ℂ)]
  have hlin : LinearIndependent ℚ z := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_two] at hg
    dsimp [z] at hg
    have hre : (g 0 : ℝ) + (g 1 : ℝ) * Real.log 2 = 0 := by
      have h0 := congrArg Complex.re hg
      simp only [Algebra.smul_def, eq_ratCast, Complex.add_re, Complex.mul_re,
        Complex.ratCast_re, Complex.ratCast_im, Complex.one_re, Complex.one_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re] at h0
      linarith
    by_cases hg1 : g 1 = 0
    · have hg0 : g 0 = 0 := by simpa [hg1] using hre
      intro i; fin_cases i <;> assumption
    · exfalso
      apply hirr
      refine ⟨-g 0 / g 1, ?_⟩
      have hg1_real : (g 1 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hg1
      push_cast
      field_simp [hg1_real]
      linarith
  have hexp : ∀ i : Fin 2, Complex.exp (z i) = α i := by
    intro i; fin_cases i
    · dsimp [z, α]
      rw [← Complex.ofReal_one, ← Complex.ofReal_exp]
    · dsimp [z, α]
      rw [← Complex.ofReal_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      norm_num
  let T : Set ℂ := {(Real.exp 1 : ℂ)}
  have hT : #T ≤ (1 : Cardinal) := by rw [Cardinal.mk_singleton]
  exact schanuel_preimage_not_all_isAlgebraic_over hS (by omega : 1 < 2) z α hlin hexp T hT
    (fun i => by
      fin_cases i
      · exact isAlgebraic_of_mem_adjoin (adjoin ℚ T).one_mem
      · exact hlog_alg)
    (fun i => by
      fin_cases i
      · exact isAlgebraic_of_mem_adjoin (subset_adjoin ℚ T (Set.mem_singleton _))
      · dsimp [α]
        rw [show (2 : ℂ) = 1 + 1 by norm_num]
        exact isAlgebraic_of_mem_adjoin (add_mem (adjoin ℚ T).one_mem (adjoin ℚ T).one_mem))

/-- **Direct Deduction 2a:** `SchanuelStatement` implies `e` and `ln 2` are algebraically
independent over `ℚ`. -/
theorem schanuel_imp_algInd_e_rlog_two (hS : SchanuelStatement) :
    AlgebraicIndependent ℚ ![Real.exp 1, Real.log 2] :=
  algebraicIndependent_pair_real_of_complex
    ((transcendental_real_iff_complex _).mp (schanuel_imp_exp_one_transcendental hS))
    (rlog_two_not_isAlgebraic_over_e hS)

/-- **Direct Deduction 2b (`ExponentialPowers.transcendental_two_pow_e`):**
Schanuel ($n = 3$) at `z = ![1, Real.log 2, Real.exp 1 * Real.log 2]` proves `2^e` is
transcendental over `ℚ`. -/
theorem schanuel_imp_two_pow_e_transcendental (hS : SchanuelStatement) :
    Transcendental ℚ ((2 : ℝ) ^ Real.exp 1) := by
  have he_trans := schanuel_imp_exp_one_transcendental hS
  have hlog_not_alg := rlog_two_not_isAlgebraic_over_e hS
  rw [transcendental_real_iff_complex]
  intro halg
  let z : Fin 3 → ℂ :=
    ![(1 : ℂ), (Real.log 2 : ℂ), ((Real.exp 1 * Real.log 2 : ℝ) : ℂ)]
  let α : Fin 3 → ℂ :=
    ![(Real.exp 1 : ℂ), (2 : ℂ), (((2 : ℝ) ^ Real.exp 1 : ℝ) : ℂ)]
  have hlin : LinearIndependent ℚ z := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_three] at hg
    dsimp [z] at hg
    have hre : (g 0 : ℝ) + (g 1 : ℝ) * Real.log 2 +
        (g 2 : ℝ) * (Real.exp 1 * Real.log 2) = 0 := by
      have h0 := congrArg Complex.re hg
      simp only [Algebra.smul_def, eq_ratCast, Complex.add_re, Complex.mul_re,
        Complex.ratCast_re, Complex.ratCast_im, Complex.one_re, Complex.one_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re] at h0
      linarith
    by_cases h12 : g 1 = 0 ∧ g 2 = 0
    · have hg0 : g 0 = 0 := by simpa [h12.1, h12.2] using hre
      intro i; fin_cases i
      · exact hg0
      · exact h12.1
      · exact h12.2
    · exfalso
      have hdenom_ne : (g 1 : ℝ) + (g 2 : ℝ) * Real.exp 1 ≠ 0 := by
        intro hd
        by_cases hg2 : g 2 = 0
        · have hg1 : g 1 = 0 := by simpa [hg2] using hd
          exact h12 ⟨hg1, hg2⟩
        · apply he_trans
          refine ⟨Polynomial.C (g 2) * Polynomial.X + Polynomial.C (g 1), ?_, ?_⟩
          · intro hp
            have hc : (Polynomial.C (g 2) * Polynomial.X + Polynomial.C (g 1)).coeff 1 = g 2 := by
              simp
            rw [hp, Polynomial.coeff_zero] at hc
            exact hg2 hc.symm
          · simpa [Algebra.smul_def, eq_ratCast, add_comm] using hd
      have hlog_eq : (Real.log 2 : ℂ) =
          (-(g 0 : ℂ)) / ((g 1 : ℂ) + (g 2 : ℂ) * (Real.exp 1 : ℂ)) := by
        have hreal : Real.log 2 = -(g 0 : ℝ) / ((g 1 : ℝ) + (g 2 : ℝ) * Real.exp 1) := by
          rw [eq_div_iff hdenom_ne]
          linarith
        have hcast := congrArg (fun r : ℝ => (r : ℂ)) hreal
        simpa using hcast
      apply hlog_not_alg
      apply isAlgebraic_of_mem_adjoin
      rw [hlog_eq]
      let T₀ : Set ℂ := {(Real.exp 1 : ℂ)}
      have he_mem : (Real.exp 1 : ℂ) ∈ adjoin ℚ T₀ := subset_adjoin ℚ T₀ (Set.mem_singleton _)
      refine div_mem (neg_mem ((adjoin ℚ T₀).algebraMap_mem (g 0))) ?_
      exact add_mem ((adjoin ℚ T₀).algebraMap_mem (g 1))
        (mul_mem ((adjoin ℚ T₀).algebraMap_mem (g 2)) he_mem)
  have hexp : ∀ i : Fin 3, Complex.exp (z i) = α i := by
    intro i; fin_cases i
    · dsimp [z, α]
      rw [← Complex.ofReal_one, ← Complex.ofReal_exp]
    · dsimp [z, α]
      rw [← Complex.ofReal_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      norm_num
    · dsimp [z, α]
      rw [← Complex.ofReal_exp]
      congr 1
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  let T : Set ℂ := {(Real.exp 1 : ℂ), (Real.log 2 : ℂ)}
  have hT : #T ≤ (2 : Cardinal) := card_pair_le_two _ _
  have he_mem : (Real.exp 1 : ℂ) ∈ adjoin ℚ T := subset_adjoin ℚ T (Set.mem_insert _ _)
  have hlog_mem : (Real.log 2 : ℂ) ∈ adjoin ℚ T :=
    subset_adjoin ℚ T (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  exact schanuel_preimage_not_all_isAlgebraic_over hS (by omega : 2 < 3) z α hlin hexp T hT
    (fun i => by
      fin_cases i
      · exact isAlgebraic_of_mem_adjoin (adjoin ℚ T).one_mem
      · exact isAlgebraic_of_mem_adjoin hlog_mem
      · dsimp [z]
        rw [Complex.ofReal_mul]
        exact isAlgebraic_of_mem_adjoin (mul_mem he_mem hlog_mem))
    (fun i => by
      fin_cases i
      · exact isAlgebraic_of_mem_adjoin he_mem
      · dsimp [α]
        rw [show (2 : ℂ) = 1 + 1 by norm_num]
        exact isAlgebraic_of_mem_adjoin (add_mem (adjoin ℚ T).one_mem (adjoin ℚ T).one_mem)
      · exact halg.tower_top (adjoin ℚ T))

/-- Irrationality of `2^e` conditional on `SchanuelStatement`. -/
theorem schanuel_imp_irrational_two_pow_e (hS : SchanuelStatement) :
    Irrational ((2 : ℝ) ^ Real.exp 1) :=
  irrational_of_transcendental (schanuel_imp_two_pow_e_transcendental hS)

/-! ## 4. Complex Four Exponentials Conjecture (`FourExponentials.lean` & `Exponentials.lean`) -/

lemma eq_zero_of_rat_linear_of_transcendental
    {w : ℂ} (hw : Transcendental ℚ w) {a b : ℚ}
    (h : (a : ℂ) + (b : ℂ) * w = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · refine ⟨?_, hb⟩
    have haC : (a : ℂ) = 0 := by simpa [hb] using h
    exact Rat.cast_eq_zero.mp haC
  · exfalso
    apply hw
    refine ⟨Polynomial.C b * Polynomial.X + Polynomial.C a, ?_, ?_⟩
    · intro hp
      have hc : (Polynomial.C b * Polynomial.X + Polynomial.C a).coeff 1 = b := by simp
      rw [hp, Polynomial.coeff_zero] at hc
      exact hb hc.symm
    · simpa [Algebra.smul_def, eq_ratCast, add_comm] using h

lemma eq_zero_of_rat_quadratic_of_transcendental
    {w : ℂ} (hw : Transcendental ℚ w) {a b c : ℚ}
    (h : (a : ℂ) + (b : ℂ) * w + (c : ℂ) * w ^ 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  by_cases hc : c = 0
  · have hlin : (a : ℂ) + (b : ℂ) * w = 0 := by simpa [hc] using h
    rcases eq_zero_of_rat_linear_of_transcendental hw hlin with ⟨ha, hb⟩
    exact ⟨ha, hb, hc⟩
  · exfalso
    apply hw
    refine ⟨Polynomial.C c * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C a,
      ?_, ?_⟩
    · intro hp
      have h2 : (Polynomial.C c * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X +
          Polynomial.C a).coeff 2 = c := by
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [hp, Polynomial.coeff_zero] at h2
      exact hc h2.symm
    · have hev : Polynomial.aeval w
          (Polynomial.C c * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C a) =
          (a : ℂ) + (b : ℂ) * w + (c : ℂ) * w ^ 2 := by
        simp only [map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, eq_ratCast]
        ring
      rw [hev]
      exact h

/-- **Direct Deduction 3a (`FourExponentials.four_exponentials_conjecture`):**
Complex Four Exponentials Conjecture conditional on `SchanuelStatement`.
Proved via rational-rank case splitting ($n = 2$ yields `Transcendental ℚ (y 1 / y 0)`, followed by
$n = 4$ vs. $n = 3$ on `{u, uσ, uτ, uτσ}`). -/
theorem schanuel_imp_four_exponentials_conjecture
    (hS : SchanuelStatement)
    (x y : Fin 2 → ℂ)
    (hx : LinearIndependent ℚ x)
    (hy : LinearIndependent ℚ y) :
    ∃ i j : Fin 2, Transcendental ℚ (Complex.exp (x i * y j)) := by
  by_contra hnot
  have halg : ∀ i j : Fin 2, IsAlgebraic ℚ (Complex.exp (x i * y j)) := by
    intro i j
    by_contra htr
    exact hnot ⟨i, j, htr⟩
  have hx0 : x 0 ≠ 0 := by
    intro h0
    let g : Fin 2 → ℚ := ![1, 0]
    have hg : ∑ i : Fin 2, g i • x i = 0 := by
      rw [Fin.sum_univ_two]; simp [g, h0]
    have h10 : g 0 = 0 := Fintype.linearIndependent_iff.mp hx g hg 0
    norm_num [g] at h10
  have hy0 : y 0 ≠ 0 := by
    intro h0
    let g : Fin 2 → ℚ := ![1, 0]
    have hg : ∑ i : Fin 2, g i • y i = 0 := by
      rw [Fin.sum_univ_two]; simp [g, h0]
    have h10 : g 0 = 0 := Fintype.linearIndependent_iff.mp hy g hg 0
    norm_num [g] at h10
  set u : ℂ := x 0 * y 0
  have hu0 : u ≠ 0 := mul_ne_zero hx0 hy0
  set τ : ℂ := x 1 / x 0
  set σ : ℂ := y 1 / y 0
  have hτ_not_rat : ∀ q : ℚ, τ ≠ (q : ℂ) := by
    intro q hq
    have hx1 : x 1 = (q : ℂ) * x 0 := by
      dsimp [τ] at hq
      exact (div_eq_iff hx0).mp hq
    let g : Fin 2 → ℚ := ![-q, 1]
    have hg : ∑ i : Fin 2, g i • x i = 0 := by
      rw [Fin.sum_univ_two]
      dsimp [g]
      rw [hx1]
      simp only [Algebra.smul_def, eq_ratCast, Rat.cast_neg, Rat.cast_one]
      ring
    have h10 : g 1 = 0 := Fintype.linearIndependent_iff.mp hx g hg 1
    norm_num [g] at h10
  have hσ_not_rat : ∀ q : ℚ, σ ≠ (q : ℂ) := by
    intro q hq
    have hy1 : y 1 = (q : ℂ) * y 0 := by
      dsimp [σ] at hq
      exact (div_eq_iff hy0).mp hq
    let g : Fin 2 → ℚ := ![-q, 1]
    have hg : ∑ i : Fin 2, g i • y i = 0 := by
      rw [Fin.sum_univ_two]
      dsimp [g]
      rw [hy1]
      simp only [Algebra.smul_def, eq_ratCast, Rat.cast_neg, Rat.cast_one]
      ring
    have h10 : g 1 = 0 := Fintype.linearIndependent_iff.mp hy g hg 1
    norm_num [g] at h10
  have hw00 : u = x 0 * y 0 := rfl
  have hw01 : u * σ = x 0 * y 1 := by dsimp [u, σ]; field_simp [hy0]
  have hw10 : u * τ = x 1 * y 0 := by dsimp [u, τ]; field_simp [hx0]
  have hw11 : u * τ * σ = x 1 * y 1 := by dsimp [u, τ, σ]; field_simp [hx0, hy0]
  -- Step 1 (n = 2): Schanuel on ![u, u * σ] over T₁ = {u} forces Transcendental ℚ σ.
  have hσ_trans : Transcendental ℚ σ := by
    intro hσ_alg
    let z₂ : Fin 2 → ℂ := ![u, u * σ]
    let α₂ : Fin 2 → ℂ := ![Complex.exp (x 0 * y 0), Complex.exp (x 0 * y 1)]
    have hlin₂ : LinearIndependent ℚ z₂ := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      rw [Fin.sum_univ_two] at hg
      dsimp [z₂] at hg
      have hrel : (g 0 : ℂ) + (g 1 : ℂ) * σ = 0 := by
        have hg' : (g 0 : ℂ) * u + (g 1 : ℂ) * (u * σ) = 0 := by
          simpa [Algebra.smul_def, eq_ratCast] using hg
        apply mul_left_cancel₀ hu0
        calc
          u * ((g 0 : ℂ) + (g 1 : ℂ) * σ) = (g 0 : ℂ) * u + (g 1 : ℂ) * (u * σ) := by ring
          _ = 0 := hg'
          _ = u * 0 := (mul_zero u).symm
      by_cases hg1 : g 1 = 0
      · have hg0 : g 0 = 0 := by simpa [hg1] using hrel
        intro i; fin_cases i <;> assumption
      · exfalso
        apply hσ_not_rat (-g 0 / g 1)
        have hg1C : (g 1 : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hg1
        push_cast
        rw [eq_div_iff hg1C]
        calc
          σ * (g 1 : ℂ) = ((g 0 : ℂ) + (g 1 : ℂ) * σ) - (g 0 : ℂ) := by ring
          _ = 0 - (g 0 : ℂ) := by rw [hrel]
          _ = -(g 0 : ℂ) := by ring
    have hexp₂ : ∀ i : Fin 2, Complex.exp (z₂ i) = α₂ i := by
      intro i; fin_cases i
      · exact congrArg Complex.exp hw00
      · exact congrArg Complex.exp hw01
    let T₁ : Set ℂ := {u}
    have hT₁ : #T₁ ≤ (1 : Cardinal) := by rw [Cardinal.mk_singleton]
    have hu_mem₁ : u ∈ adjoin ℚ T₁ := subset_adjoin ℚ T₁ (Set.mem_singleton u)
    exact schanuel_preimage_not_all_isAlgebraic_over hS (by omega : 1 < 2) z₂ α₂ hlin₂ hexp₂ T₁ hT₁
      (fun i => by
        fin_cases i
        · exact isAlgebraic_of_mem_adjoin hu_mem₁
        · exact (isAlgebraic_of_mem_adjoin hu_mem₁).mul (hσ_alg.tower_top (adjoin ℚ T₁)))
      (fun i => by
        fin_cases i
        · exact (halg 0 0).tower_top (adjoin ℚ T₁)
        · exact (halg 0 1).tower_top (adjoin ℚ T₁))
  -- Step 2 (Rank 4 vs Rank ≤ 3): Test ![u, u * σ, u * τ, u * τ * σ]
  let z₄ : Fin 4 → ℂ := ![u, u * σ, u * τ, u * τ * σ]
  let α₄ : Fin 4 → ℂ :=
    ![Complex.exp (x 0 * y 0), Complex.exp (x 0 * y 1),
      Complex.exp (x 1 * y 0), Complex.exp (x 1 * y 1)]
  by_cases hlin₄ : LinearIndependent ℚ z₄
  · have hexp₄ : ∀ i : Fin 4, Complex.exp (z₄ i) = α₄ i := by
      intro i; fin_cases i
      · exact congrArg Complex.exp hw00
      · exact congrArg Complex.exp hw01
      · exact congrArg Complex.exp hw10
      · exact congrArg Complex.exp hw11
    let T₃ : Set ℂ := {u, σ, τ}
    have hT₃ : #T₃ ≤ (3 : Cardinal) := card_triple_le_three u σ τ
    have hu_mem₃ : u ∈ adjoin ℚ T₃ := subset_adjoin ℚ T₃ (by simp [T₃])
    have hσ_mem₃ : σ ∈ adjoin ℚ T₃ := subset_adjoin ℚ T₃ (by simp [T₃])
    have hτ_mem₃ : τ ∈ adjoin ℚ T₃ := subset_adjoin ℚ T₃ (by simp [T₃])
    exact schanuel_preimage_not_all_isAlgebraic_over hS (by omega : 3 < 4) z₄ α₄ hlin₄ hexp₄ T₃ hT₃
      (fun i => by
        fin_cases i
        · exact isAlgebraic_of_mem_adjoin hu_mem₃
        · exact isAlgebraic_of_mem_adjoin (mul_mem hu_mem₃ hσ_mem₃)
        · exact isAlgebraic_of_mem_adjoin (mul_mem hu_mem₃ hτ_mem₃)
        · exact isAlgebraic_of_mem_adjoin (mul_mem (mul_mem hu_mem₃ hτ_mem₃) hσ_mem₃))
      (fun i => by
        fin_cases i
        · exact (halg 0 0).tower_top (adjoin ℚ T₃)
        · exact (halg 0 1).tower_top (adjoin ℚ T₃)
        · exact (halg 1 0).tower_top (adjoin ℚ T₃)
        · exact (halg 1 1).tower_top (adjoin ℚ T₃))
  · -- Non-rank-4 forces τ ∈ adjoin ℚ {u, σ}!
    obtain ⟨g, hg, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.1 hlin₄
    rw [Fin.sum_univ_four] at hg
    dsimp [z₄] at hg
    have hrel₄ : (g 0 : ℂ) + (g 1 : ℂ) * σ + ((g 2 : ℂ) + (g 3 : ℂ) * σ) * τ = 0 := by
      have hg' : (g 0 : ℂ) * u + (g 1 : ℂ) * (u * σ) + (g 2 : ℂ) * (u * τ) +
          (g 3 : ℂ) * (u * τ * σ) = 0 := by
        simpa [Algebra.smul_def, eq_ratCast, add_assoc] using hg
      apply mul_left_cancel₀ hu0
      calc
        u * ((g 0 : ℂ) + (g 1 : ℂ) * σ + ((g 2 : ℂ) + (g 3 : ℂ) * σ) * τ) =
            (g 0 : ℂ) * u + (g 1 : ℂ) * (u * σ) + (g 2 : ℂ) * (u * τ) +
            (g 3 : ℂ) * (u * τ * σ) := by ring
        _ = 0 := hg'
        _ = u * 0 := (mul_zero u).symm
    have hden_ne : (g 2 : ℂ) + (g 3 : ℂ) * σ ≠ 0 := by
      intro hden0
      rcases eq_zero_of_rat_linear_of_transcendental hσ_trans hden0 with ⟨hg2, hg3⟩
      have hnum0 : (g 0 : ℂ) + (g 1 : ℂ) * σ = 0 := by
        simpa [hden0] using hrel₄
      rcases eq_zero_of_rat_linear_of_transcendental hσ_trans hnum0 with ⟨hg0, hg1⟩
      fin_cases i₀
      · exact hi₀ hg0
      · exact hi₀ hg1
      · exact hi₀ hg2
      · exact hi₀ hg3
    have hτ_eq : τ = -((g 0 : ℂ) + (g 1 : ℂ) * σ) / ((g 2 : ℂ) + (g 3 : ℂ) * σ) := by
      rw [eq_div_iff hden_ne]
      calc
        τ * ((g 2 : ℂ) + (g 3 : ℂ) * σ) =
            ((g 0 : ℂ) + (g 1 : ℂ) * σ + ((g 2 : ℂ) + (g 3 : ℂ) * σ) * τ) -
            ((g 0 : ℂ) + (g 1 : ℂ) * σ) := by ring
        _ = 0 - ((g 0 : ℂ) + (g 1 : ℂ) * σ) := by rw [hrel₄]
        _ = -((g 0 : ℂ) + (g 1 : ℂ) * σ) := by ring
    let T₂ : Set ℂ := {u, σ}
    have hT₂ : #T₂ ≤ (2 : Cardinal) := card_pair_le_two u σ
    have hu_mem₂ : u ∈ adjoin ℚ T₂ := subset_adjoin ℚ T₂ (Set.mem_insert u {σ})
    have hσ_mem₂ : σ ∈ adjoin ℚ T₂ :=
      subset_adjoin ℚ T₂ (Set.mem_insert_of_mem u (Set.mem_singleton σ))
    have hτ_mem₂ : τ ∈ adjoin ℚ T₂ := by
      rw [hτ_eq]
      refine div_mem (neg_mem ?_) ?_
      · exact add_mem ((adjoin ℚ T₂).algebraMap_mem (g 0))
          (mul_mem ((adjoin ℚ T₂).algebraMap_mem (g 1)) hσ_mem₂)
      · exact add_mem ((adjoin ℚ T₂).algebraMap_mem (g 2))
          (mul_mem ((adjoin ℚ T₂).algebraMap_mem (g 3)) hσ_mem₂)
    -- Step 3: Split on LinearIndependent ℚ ![u, u * σ, u * τ]
    let z₃ : Fin 3 → ℂ := ![u, u * σ, u * τ]
    let α₃ : Fin 3 → ℂ :=
      ![Complex.exp (x 0 * y 0), Complex.exp (x 0 * y 1), Complex.exp (x 1 * y 0)]
    by_cases hlin₃ : LinearIndependent ℚ z₃
    · have hexp₃ : ∀ i : Fin 3, Complex.exp (z₃ i) = α₃ i := by
        intro i; fin_cases i
        · exact congrArg Complex.exp hw00
        · exact congrArg Complex.exp hw01
        · exact congrArg Complex.exp hw10
      exact schanuel_preimage_not_all_isAlgebraic_over hS (by omega : 2 < 3) z₃ α₃ hlin₃ hexp₃ T₂ hT₂
        (fun i => by
          fin_cases i
          · exact isAlgebraic_of_mem_adjoin hu_mem₂
          · exact isAlgebraic_of_mem_adjoin (mul_mem hu_mem₂ hσ_mem₂)
          · exact isAlgebraic_of_mem_adjoin (mul_mem hu_mem₂ hτ_mem₂))
        (fun i => by
          fin_cases i
          · exact (halg 0 0).tower_top (adjoin ℚ T₂)
          · exact (halg 0 1).tower_top (adjoin ℚ T₂)
          · exact (halg 1 0).tower_top (adjoin ℚ T₂))
    · -- Otherwise τ = a + b * σ with b ≠ 0, making ![u, u * σ, u * τ * σ] linearly independent!
      obtain ⟨r, hr, j₀, hj₀⟩ := Fintype.not_linearIndependent_iff.1 hlin₃
      rw [Fin.sum_univ_three] at hr
      dsimp [z₃] at hr
      have hrel₃ : (r 0 : ℂ) + (r 1 : ℂ) * σ + (r 2 : ℂ) * τ = 0 := by
        have hr' : (r 0 : ℂ) * u + (r 1 : ℂ) * (u * σ) + (r 2 : ℂ) * (u * τ) = 0 := by
          simpa [Algebra.smul_def, eq_ratCast, add_assoc] using hr
        apply mul_left_cancel₀ hu0
        calc
          u * ((r 0 : ℂ) + (r 1 : ℂ) * σ + (r 2 : ℂ) * τ) =
              (r 0 : ℂ) * u + (r 1 : ℂ) * (u * σ) + (r 2 : ℂ) * (u * τ) := by ring
          _ = 0 := hr'
          _ = u * 0 := (mul_zero u).symm
      have hr2_ne : r 2 ≠ 0 := by
        intro hr2
        have h01 : (r 0 : ℂ) + (r 1 : ℂ) * σ = 0 := by simpa [hr2] using hrel₃
        rcases eq_zero_of_rat_linear_of_transcendental hσ_trans h01 with ⟨hr0, hr1⟩
        fin_cases j₀
        · exact hj₀ hr0
        · exact hj₀ hr1
        · exact hj₀ hr2
      let a : ℚ := -r 0 / r 2
      let b : ℚ := -r 1 / r 2
      have hτ_aff : τ = (a : ℂ) + (b : ℂ) * σ := by
        have hr2C : (r 2 : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hr2_ne
        dsimp [a, b]
        push_cast
        have hmul : τ * (r 2 : ℂ) = -((r 0 : ℂ) + (r 1 : ℂ) * σ) := by
          calc
            τ * (r 2 : ℂ) = ((r 0 : ℂ) + (r 1 : ℂ) * σ + (r 2 : ℂ) * τ) -
                ((r 0 : ℂ) + (r 1 : ℂ) * σ) := by ring
            _ = 0 - ((r 0 : ℂ) + (r 1 : ℂ) * σ) := by rw [hrel₃]
            _ = -((r 0 : ℂ) + (r 1 : ℂ) * σ) := by ring
        have hdiv : τ = -((r 0 : ℂ) + (r 1 : ℂ) * σ) / (r 2 : ℂ) :=
          (eq_div_iff hr2C).mpr hmul
        rw [hdiv]
        field_simp [hr2C]
        ring
      have hb_ne : b ≠ 0 := by
        intro hb0
        have hτ_rat : τ = (a : ℂ) := by simpa [hb0] using hτ_aff
        exact hτ_not_rat a hτ_rat
      let z₃' : Fin 3 → ℂ := ![u, u * σ, u * τ * σ]
      let α₃' : Fin 3 → ℂ :=
        ![Complex.exp (x 0 * y 0), Complex.exp (x 0 * y 1), Complex.exp (x 1 * y 1)]
      have hlin₃' : LinearIndependent ℚ z₃' := by
        rw [Fintype.linearIndependent_iff]
        intro s hs
        rw [Fin.sum_univ_three] at hs
        dsimp [z₃'] at hs
        have hquad : ((s 0 : ℚ) : ℂ) + (((s 1 + a * s 2 : ℚ)) : ℂ) * σ +
            (((b * s 2 : ℚ)) : ℂ) * σ ^ 2 = 0 := by
          have hs' : (s 0 : ℂ) * u + (s 1 : ℂ) * (u * σ) + (s 2 : ℂ) * (u * τ * σ) = 0 := by
            simpa [Algebra.smul_def, eq_ratCast, add_assoc] using hs
          apply mul_left_cancel₀ hu0
          calc
            u * (((s 0 : ℚ) : ℂ) + (((s 1 + a * s 2 : ℚ)) : ℂ) * σ +
                (((b * s 2 : ℚ)) : ℂ) * σ ^ 2)
                = (s 0 : ℂ) * u + (s 1 : ℂ) * (u * σ) +
                  (s 2 : ℂ) * (u * ((a : ℂ) + (b : ℂ) * σ) * σ) := by push_cast; ring
            _ = (s 0 : ℂ) * u + (s 1 : ℂ) * (u * σ) + (s 2 : ℂ) * (u * τ * σ) := by rw [← hτ_aff]
            _ = 0 := hs'
            _ = u * 0 := (mul_zero u).symm
        rcases eq_zero_of_rat_quadratic_of_transcendental hσ_trans hquad with ⟨hs0, hs1a, hbs2⟩
        have hs2 : s 2 = 0 := (mul_eq_zero.mp hbs2).resolve_left hb_ne
        have hs1 : s 1 = 0 := by simpa [hs2] using hs1a
        intro i; fin_cases i
        · exact hs0
        · exact hs1
        · exact hs2
      have hexp₃' : ∀ i : Fin 3, Complex.exp (z₃' i) = α₃' i := by
        intro i; fin_cases i
        · exact congrArg Complex.exp hw00
        · exact congrArg Complex.exp hw01
        · exact congrArg Complex.exp hw11
      exact schanuel_preimage_not_all_isAlgebraic_over hS (by omega : 2 < 3) z₃' α₃' hlin₃'
        hexp₃' T₂ hT₂
        (fun i => by
          fin_cases i
          · exact isAlgebraic_of_mem_adjoin hu_mem₂
          · exact isAlgebraic_of_mem_adjoin (mul_mem hu_mem₂ hσ_mem₂)
          · exact isAlgebraic_of_mem_adjoin (mul_mem (mul_mem hu_mem₂ hτ_mem₂) hσ_mem₂))
        (fun i => by
          fin_cases i
          · exact (halg 0 0).tower_top (adjoin ℚ T₂)
          · exact (halg 0 1).tower_top (adjoin ℚ T₂)
          · exact (halg 1 1).tower_top (adjoin ℚ T₂))

/-- Bundled `SchanuelStatement → FourExponentialsStatement` implication. -/
theorem schanuel_imp_four_exponentials (hS : SchanuelStatement) :
    FourExponentialsStatement :=
  fun x y hx hy => schanuel_imp_four_exponentials_conjecture hS x y hx hy

/-! ## 5. Corollary: `2^t` or `3^t` Transcendental for Irrational `t` (`Exponentials.lean`) -/

lemma pow_three_mod_two (n : ℕ) : (3 ^ n) % 2 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ]
    omega

lemma no_pos_pow_two_eq_pow_three (k m : ℕ) (hk : 0 < k) : (2 : ℕ) ^ k ≠ 3 ^ m := by
  intro heq
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hmod2 : (2 ^ (k' + 1)) % 2 = 0 := by
    rw [pow_succ]
    omega
  have hmod3 : (3 ^ m) % 2 = 1 := pow_three_mod_two m
  rw [heq] at hmod2
  omega

lemma int_linear_rlog_two_three_eq_zero {a b : ℤ}
    (h : (a : ℝ) * Real.log 2 + (b : ℝ) * Real.log 3 = 0) : a = 0 ∧ b = 0 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num : (1 : ℝ) < 3)
  cases a with
  | ofNat ka =>
    have hka : ((Int.ofNat ka : ℤ) : ℝ) = (ka : ℝ) := by
      have hz : (Int.ofNat ka : ℤ) = (ka : ℤ) := rfl
      exact_mod_cast hz
    rw [hka] at h
    rcases Nat.eq_zero_or_pos ka with rfl | hka_pos
    · simp only [Nat.cast_zero, zero_mul, zero_add, mul_eq_zero, hlog3.ne', or_false,
        Int.cast_eq_zero] at h
      exact ⟨rfl, h⟩
    · exfalso
      cases b with
      | ofNat kb =>
        have hkb : ((Int.ofNat kb : ℤ) : ℝ) = (kb : ℝ) := by
          have hz : (Int.ofNat kb : ℤ) = (kb : ℤ) := rfl
          exact_mod_cast hz
        rw [hkb] at h
        have hpos_a : 0 < (ka : ℝ) * Real.log 2 :=
          mul_pos (Nat.cast_pos.mpr hka_pos) hlog2
        have hnonneg_b : 0 ≤ (kb : ℝ) * Real.log 3 :=
          mul_nonneg (Nat.cast_nonneg kb) hlog3.le
        linarith
      | negSucc kb =>
        have hkb : ((Int.negSucc kb : ℤ) : ℝ) = -((kb + 1 : ℕ) : ℝ) := by
          have hz : (Int.negSucc kb : ℤ) = -((kb + 1 : ℕ) : ℤ) := by omega
          exact_mod_cast hz
        rw [hkb] at h
        have heq_log : (ka : ℝ) * Real.log 2 = ((kb + 1 : ℕ) : ℝ) * Real.log 3 := by linarith
        have hexp_eq : ((2 : ℝ) ^ ka) = ((3 : ℝ) ^ (kb + 1)) := by
          have h1 : Real.exp ((ka : ℝ) * Real.log 2) = (2 : ℝ) ^ ka := by
            rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
          have h2 : Real.exp (((kb + 1 : ℕ) : ℝ) * Real.log 3) = (3 : ℝ) ^ (kb + 1) := by
            rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
          rw [← h1, ← h2, heq_log]
        have hnat_eq : (2 : ℕ) ^ ka = 3 ^ (kb + 1) := by exact_mod_cast hexp_eq
        exact no_pos_pow_two_eq_pow_three ka (kb + 1) hka_pos hnat_eq
  | negSucc ka =>
    exfalso
    have hka : ((Int.negSucc ka : ℤ) : ℝ) = -((ka + 1 : ℕ) : ℝ) := by
      have hz : (Int.negSucc ka : ℤ) = -((ka + 1 : ℕ) : ℤ) := by omega
      exact_mod_cast hz
    rw [hka] at h
    cases b with
    | ofNat kb =>
      have hkb : ((Int.ofNat kb : ℤ) : ℝ) = (kb : ℝ) := by
        have hz : (Int.ofNat kb : ℤ) = (kb : ℤ) := rfl
        exact_mod_cast hz
      rw [hkb] at h
      have heq_log : ((ka + 1 : ℕ) : ℝ) * Real.log 2 = (kb : ℝ) * Real.log 3 := by linarith
      have hexp_eq : ((2 : ℝ) ^ (ka + 1)) = ((3 : ℝ) ^ kb) := by
        have h1 : Real.exp (((ka + 1 : ℕ) : ℝ) * Real.log 2) = (2 : ℝ) ^ (ka + 1) := by
          rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        have h2 : Real.exp ((kb : ℝ) * Real.log 3) = (3 : ℝ) ^ kb := by
          rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
        rw [← h1, ← h2, heq_log]
      have hnat_eq : (2 : ℕ) ^ (ka + 1) = 3 ^ kb := by exact_mod_cast hexp_eq
      exact no_pos_pow_two_eq_pow_three (ka + 1) kb (Nat.succ_pos ka) hnat_eq
    | negSucc kb =>
      have hkb : ((Int.negSucc kb : ℤ) : ℝ) = -((kb + 1 : ℕ) : ℝ) := by
        have hz : (Int.negSucc kb : ℤ) = -((kb + 1 : ℕ) : ℤ) := by omega
        exact_mod_cast hz
      rw [hkb] at h
      have hpos_a : 0 < ((ka + 1 : ℕ) : ℝ) * Real.log 2 :=
        mul_pos (Nat.cast_pos.mpr (Nat.succ_pos ka)) hlog2
      have hpos_b : 0 < ((kb + 1 : ℕ) : ℝ) * Real.log 3 :=
        mul_pos (Nat.cast_pos.mpr (Nat.succ_pos kb)) hlog3
      linarith

/-- **Direct Deduction 3b (`Exponentials.two_pow_three_pow_transcendental`):**
From `SchanuelStatement` (via `schanuel_imp_four_exponentials_conjecture`), for every irrational
`t : ℝ`, at least one of `2^t` or `3^t` is transcendental over `ℚ`. -/
theorem schanuel_imp_two_pow_three_pow_transcendental
    (hS : SchanuelStatement) (t : ℝ) (ht : Irrational t) :
    Transcendental ℚ ((2 : ℝ) ^ t) ∨ Transcendental ℚ ((3 : ℝ) ^ t) := by
  let x : Fin 2 → ℂ := ![(1 : ℂ), (t : ℂ)]
  let y : Fin 2 → ℂ := ![(Real.log 2 : ℂ), (Real.log 3 : ℂ)]
  have hx : LinearIndependent ℚ x := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_two] at hg
    dsimp [x] at hg
    have hre : (g 0 : ℝ) + (g 1 : ℝ) * t = 0 := by
      simpa [Algebra.smul_def, eq_ratCast] using congrArg Complex.re hg
    by_cases hg1 : g 1 = 0
    · have hg0 : g 0 = 0 := by simpa [hg1] using hre
      intro i; fin_cases i <;> assumption
    · exfalso
      apply ht
      refine ⟨-g 0 / g 1, ?_⟩
      have hg1_real : (g 1 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hg1
      push_cast
      field_simp [hg1_real]
      linarith
  have hy : LinearIndependent ℚ y := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_two] at hg
    dsimp [y] at hg
    have hre : (g 0 : ℝ) * Real.log 2 + (g 1 : ℝ) * Real.log 3 = 0 := by
      have h0 := congrArg Complex.re hg
      simp only [Algebra.smul_def, eq_ratCast, Complex.add_re, Complex.mul_re,
        Complex.ratCast_re, Complex.ratCast_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.zero_re] at h0
      linarith
    set d0 : ℕ := (g 0).den
    set d1 : ℕ := (g 1).den
    have hd0_pos : 0 < d0 := (g 0).den_pos
    have hd1_pos : 0 < d1 := (g 1).den_pos
    have hm0 : (g 0 : ℝ) * (d0 : ℝ) = ((g 0).num : ℝ) := by
      exact_mod_cast Rat.mul_den_eq_num (g 0)
    have hm1 : (g 1 : ℝ) * (d1 : ℝ) = ((g 1).num : ℝ) := by
      exact_mod_cast Rat.mul_den_eq_num (g 1)
    let a : ℤ := (g 0).num * (d1 : ℤ)
    let b : ℤ := (g 1).num * (d0 : ℤ)
    have hab : (a : ℝ) * Real.log 2 + (b : ℝ) * Real.log 3 = 0 := by
      dsimp [a, b]
      push_cast
      calc
        ((g 0).num : ℝ) * (d1 : ℝ) * Real.log 2 + ((g 1).num : ℝ) * (d0 : ℝ) * Real.log 3
            = ((g 0 : ℝ) * (d0 : ℝ)) * (d1 : ℝ) * Real.log 2 +
              ((g 1 : ℝ) * (d1 : ℝ)) * (d0 : ℝ) * Real.log 3 := by rw [hm0, hm1]
        _ = ((d0 : ℝ) * (d1 : ℝ)) * ((g 0 : ℝ) * Real.log 2 + (g 1 : ℝ) * Real.log 3) := by ring
        _ = 0 := by rw [hre, mul_zero]
    rcases int_linear_rlog_two_three_eq_zero hab with ⟨ha0, hb0⟩
    have hd1_int_ne : (d1 : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hd1_pos.ne'
    have hd0_int_ne : (d0 : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hd0_pos.ne'
    have hnum0 : (g 0).num = 0 := (mul_eq_zero.mp ha0).resolve_right hd1_int_ne
    have hnum1 : (g 1).num = 0 := (mul_eq_zero.mp hb0).resolve_right hd0_int_ne
    have hg0 : g 0 = 0 := by
      have hcast0 : (g 0 : ℝ) * (d0 : ℝ) = 0 := by
        rw [hnum0, Int.cast_zero] at hm0
        exact hm0
      have hd0_real_ne : (d0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd0_pos.ne'
      exact Rat.cast_eq_zero.mp ((mul_eq_zero.mp hcast0).resolve_right hd0_real_ne)
    have hg1 : g 1 = 0 := by
      have hcast1 : (g 1 : ℝ) * (d1 : ℝ) = 0 := by
        rw [hnum1, Int.cast_zero] at hm1
        exact hm1
      have hd1_real_ne : (d1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd1_pos.ne'
      exact Rat.cast_eq_zero.mp ((mul_eq_zero.mp hcast1).resolve_right hd1_real_ne)
    intro i; fin_cases i
    · exact hg0
    · exact hg1
  obtain ⟨i, j, hij⟩ := schanuel_imp_four_exponentials_conjecture hS x y hx hy
  fin_cases i <;> fin_cases j
  · exfalso
    dsimp [x, y] at hij
    rw [one_mul, ← Complex.ofReal_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hij
    have h2 : (((2 : ℝ) : ℂ)) = algebraMap ℚ ℂ 2 := by norm_num
    rw [h2] at hij
    exact hij (isAlgebraic_algebraMap (2 : ℚ))
  · exfalso
    dsimp [x, y] at hij
    rw [one_mul, ← Complex.ofReal_exp, Real.exp_log (by norm_num : (0 : ℝ) < 3)] at hij
    have h3 : (((3 : ℝ) : ℂ)) = algebraMap ℚ ℂ 3 := by norm_num
    rw [h3] at hij
    exact hij (isAlgebraic_algebraMap (3 : ℚ))
  · left
    rw [transcendental_real_iff_complex]
    dsimp [x, y] at hij
    rw [← Complex.ofReal_mul, ← Complex.ofReal_exp] at hij
    have hpow : Real.exp (t * Real.log 2) = (2 : ℝ) ^ t := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    rwa [hpow] at hij
  · right
    rw [transcendental_real_iff_complex]
    dsimp [x, y] at hij
    rw [← Complex.ofReal_mul, ← Complex.ofReal_exp] at hij
    have hpow : Real.exp (t * Real.log 3) = (3 : ℝ) ^ t := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), mul_comm]
    rwa [hpow] at hij

end OpenAISchanuelConditional

#print axioms OpenAISchanuelConditional.trdeg_adjoin_le_card_of_isAlgebraic_over
#print axioms OpenAISchanuelConditional.schanuel_preimage_not_all_isAlgebraic_over
#print axioms OpenAISchanuelConditional.schanuel_imp_exp_one_transcendental
#print axioms OpenAISchanuelConditional.schanuel_imp_algInd_e_pi
#print axioms OpenAISchanuelConditional.schanuel_imp_exp_add_pi_transcendental
#print axioms OpenAISchanuelConditional.schanuel_imp_exp_mul_pi_transcendental
#print axioms OpenAISchanuelConditional.schanuel_imp_irrational_e_plus_pi
#print axioms OpenAISchanuelConditional.schanuel_imp_irrational_e_times_pi
#print axioms OpenAISchanuelConditional.schanuel_imp_rlog_two_transcendental
#print axioms OpenAISchanuelConditional.schanuel_imp_algInd_e_rlog_two
#print axioms OpenAISchanuelConditional.schanuel_imp_two_pow_e_transcendental
#print axioms OpenAISchanuelConditional.schanuel_imp_irrational_two_pow_e
#print axioms OpenAISchanuelConditional.schanuel_imp_four_exponentials_conjecture
#print axioms OpenAISchanuelConditional.schanuel_imp_four_exponentials
#print axioms OpenAISchanuelConditional.schanuel_imp_two_pow_three_pow_transcendental
