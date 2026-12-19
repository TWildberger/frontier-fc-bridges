module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Pairwise.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Kernel Specification Bridges & Explicit-Cutoff Corollaries Across Six Erdős Problems
(`OpenAIErdosSpecBridges.lean`)

Toolchain: `leanprover/lean4:v4.36.0` · Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
Pinned Upstream Revisions Audited:
* `openai/math`: `d8a83e95f2784780115951f4e26343f0de305676`
* `google-deepmind/formal-conjectures`: `a951c5bc9fcfe19d16594949ef1fd3ee9ab6de6e`
* `AndrewVSutherland/alpoge-anon-claude`: `statements/AbcInequalityRationals.lean`
  (sha256 `3272d992967acfe7799c9d401e6b77ae1fe6ff5dc43827cfd61ddfb9d7e8f1af`)
* Noted External Context on `#398`: `Tariolle/brocard-ramanujan` (`arXiv:2612.26449`,
  `PALOMAR-2026-12-18-000178`), proving unconditional `{n | ∃ m, n! + 1 = m^2} = {4, 5, 7}`
  via OpenAI Family 385's spectral height inequality and a kernel-checked modular sieve.

Mechanical declaration diff confirms **0 / 5** verbatim copies across `#508`, `#184`, `#3`, `#120`,
and `#416`. Every `Prop`-level bridge below verifies specification transfer from the verbatim
`ComparatorChallenges/*.lean` (or `AbcInequalityRationals.lean`) proposition to the verbatim
`FormalConjectures/ErdosProblems/*.lean` target (`0` `sorry`, `0` `native_decide`, standard axioms
`[propext, Classical.choice, Quot.sound]` only); it does not re-execute the ~166 GiB upstream
`PPOmegaAction` proof modules.
-/

@[expose] public section

open Filter SimpleGraph MeasureTheory Asymptotics
open scoped BigOperators Topology ENNReal

/-! ## 1. Conditional Brocard Finiteness & Explicit Symbolic Cutoff (`#936` / `abc` → `#398` Prefix) -/

namespace BrocardConditionalBridge

/-- `k`-full natural numbers (`FormalConjecturesForMathlib/Data/Nat/Full.lean`). -/
def Full (k : ℕ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p ^ k ∣ n

/-- Powerful (`2`-full) natural numbers (`FormalConjecturesForMathlib/Data/Nat/Full.lean`). -/
abbrev Powerful : ℕ → Prop := Full 2

/-- Eventual non-powerfulness (`FormalConjectures/ErdosProblems/936.lean`). -/
def EventuallyNotPowerful (a : ℕ → ℕ) : Prop :=
  atTop.Eventually (fun n => ¬ Powerful (a n))

/-- `FC.Erdos936.erdos_936_factorial_add_one_statement` (`936.lean`). -/
def Erdos936FactorialAddOneStatement : Prop :=
  EventuallyNotPowerful (fun n => Nat.factorial n + 1)

/-- `AbcInequalityRationals` radical (`statements/AbcInequalityRationals.lean`). -/
def naturalRadical (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

/-- `AbcInequalityRationals.AbcStatement.NaturalInequalityAt`. -/
def NaturalInequalityAt (ε K : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    (c : ℝ) ≤ K * (naturalRadical (a * b * c) : ℝ) ^ (1 + ε)

/-- `AbcInequalityRationals.AbcStatement.tower`. -/
def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

/-- `AbcInequalityRationals.Statement`. -/
def AbcInequalityRationalsStatement : Prop :=
  ∀ n : ℕ, NaturalInequalityAt (1 / (((n : ℕ) : ℝ) + 1)) (tower 3 (12 * n + 90) : ℕ)

/-- Polymorphic explicit factorial-dominates-geometric threshold `2D + (K^4 · D^{2D} + 1)`. -/
def abcFactorialCutoff (K D : ℕ) : ℕ :=
  2 * D + (K ^ 4 * D ^ (2 * D) + 1)

/-- Explicit symbolic threshold `N₀` on `n` derived from `AbcInequalityRationalsStatement` at `n = 1`
(`ε = 1/2`, `K = tower 3 (12 * 1 + 90)`, `D = 4^6 = 4096`), kept symbolic as an `abbrev` so kernel
typechecking never evaluates closed `tower` powers. -/
abbrev brocardAbcExplicitCutoff : ℕ :=
  abcFactorialCutoff (tower 3 (12 * 1 + 90)) 4096

/-- Every positive square `m^2` (`m ≥ 1`) is `Powerful` (`2`-full). -/
theorem positive_sq_is_powerful {m : ℕ} (_hm : 1 ≤ m) : Powerful (m ^ 2) := by
  intro p hp
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hdvd_sq : p ∣ m ^ 2 := Nat.dvd_of_mem_primeFactors hp
  have hdvd_m : p ∣ m := hp_prime.dvd_of_dvd_pow hdvd_sq
  exact pow_dvd_pow_of_dvd hdvd_m 2

/-- Modular conditional corollary: `Erdos936FactorialAddOneStatement` directly implies finiteness
of the Brocard solution set `{n : ℕ | ∃ m : ℕ, n! + 1 = m^2}` (strictly weaker than `#398`'s exact
set `{4, 5, 7}`). -/
theorem finite_brocard_solutions_of_erdos936
    (h936 : Erdos936FactorialAddOneStatement) :
    {n : ℕ | ∃ m : ℕ, Nat.factorial n + 1 = m ^ 2}.Finite := by
  rw [Erdos936FactorialAddOneStatement, EventuallyNotPowerful, Filter.eventually_atTop] at h936
  obtain ⟨N, hN⟩ := h936
  refine (Set.finite_lt_nat N).subset ?_
  rintro n ⟨m, hm⟩
  by_contra hge
  have hn : N ≤ n := Nat.le_of_not_lt hge
  have hm1 : 1 ≤ m := by
    by_contra hm0
    have h0 : m = 0 := by omega
    subst h0
    have hpos : 0 < Nat.factorial n := Nat.factorial_pos n
    omega
  have hpow : Powerful (Nat.factorial n + 1) := by
    rw [hm]
    exact positive_sq_is_powerful hm1
  exact hN n hn hpow

private lemma finset_prod_dvd_of_nat_coprime {t : Finset ℕ} {f : ℕ → ℕ} {z : ℕ}
    (hcop : ∀ p ∈ t, ∀ q ∈ t, p ≠ q → Nat.Coprime (f p) (f q))
    (hdvd : ∀ p ∈ t, f p ∣ z) :
    (∏ p ∈ t, f p) ∣ z := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hcop_prod : Nat.Coprime (f a) (∏ p ∈ s, f p) :=
      Nat.Coprime.prod_right fun p hp =>
        hcop a (Finset.mem_insert_self a s) p (Finset.mem_insert_of_mem hp)
          (fun heq => ha (heq ▸ hp))
    rw [← hcop_prod.lcm_eq_mul]
    exact Nat.lcm_dvd (hdvd a (Finset.mem_insert_self a s))
      (ih (fun p hp q hq hpq => hcop p (Finset.mem_insert_of_mem hp) q
        (Finset.mem_insert_of_mem hq) hpq)
        (fun p hp => hdvd p (Finset.mem_insert_of_mem hp)))

private lemma sq_naturalRadical_le_of_powerful {m : ℕ} (hm : 0 < m) (hpow : Powerful m) :
    naturalRadical m ^ 2 ≤ m := by
  have hdvd : naturalRadical m ^ 2 ∣ m := by
    rw [naturalRadical, ← Finset.prod_pow]
    refine finset_prod_dvd_of_nat_coprime ?_ ?_
    · intro p hp q hq hpq
      exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow 2 2
    · intro p hp
      exact hpow p hp
  exact Nat.le_of_dvd hm hdvd

private lemma naturalRadical_mul_le (x y : ℕ) :
    naturalRadical (x * y) ≤ naturalRadical x * naturalRadical y := by
  unfold naturalRadical
  by_cases hx : x = 0
  · subst hx
    simp
    exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  · by_cases hy : y = 0
    · subst hy
      simp
      exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
    · have hsub : (x * y).primeFactors ⊆ x.primeFactors ∪ y.primeFactors := by
        intro p hp
        rw [Finset.mem_union, Nat.mem_primeFactors, Nat.mem_primeFactors]
        have hp_mem := Nat.mem_primeFactors.mp hp
        rcases hp_mem.1.dvd_mul.mp hp_mem.2.1 with hdx | hdy
        · exact Or.inl ⟨hp_mem.1, hdx, hx⟩
        · exact Or.inr ⟨hp_mem.1, hdy, hy⟩
      have h1 : ∏ p ∈ (x * y).primeFactors, p ≤ ∏ p ∈ x.primeFactors ∪ y.primeFactors, p := by
        refine Finset.prod_le_prod_of_subset_of_one_le hsub ?_
        intro p hp _
        rcases Finset.mem_union.mp hp with hpx | hpy
        · exact (Nat.prime_of_mem_primeFactors hpx).one_le
        · exact (Nat.prime_of_mem_primeFactors hpy).one_le
      have h2 : ∏ p ∈ x.primeFactors ∪ y.primeFactors, p ≤
          (∏ p ∈ x.primeFactors, p) * (∏ p ∈ y.primeFactors, p) := by
        classical
        rw [← Finset.prod_union_inter]
        exact Nat.le_mul_of_pos_right _ (Finset.prod_pos fun p hp =>
          (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).pos)
      exact h1.trans h2

private lemma fourth_power_abc_elimination {c R K : ℕ}
    (habc : (c : ℝ) ≤ (K : ℝ) * (R : ℝ) ^ (1 + 1 / (((1 : ℕ) : ℝ) + 1))) :
    c ^ 4 ≤ K ^ 4 * R ^ 6 := by
  have hexp : (1 + 1 / (((1 : ℕ) : ℝ) + 1)) = (3 : ℝ) / 2 := by norm_num
  rw [hexp] at habc
  have hc0 : (0 : ℝ) ≤ (c : ℝ) := by positivity
  have hR0 : (0 : ℝ) ≤ (R : ℝ) := by positivity
  have hpow4 : (c : ℝ) ^ 4 ≤ ((K : ℝ) * (R : ℝ) ^ ((3 : ℝ) / 2)) ^ 4 :=
    pow_le_pow_left₀ hc0 habc 4
  have hrhs : ((K : ℝ) * (R : ℝ) ^ ((3 : ℝ) / 2)) ^ 4 = (K : ℝ) ^ 4 * (R : ℝ) ^ 6 := by
    rw [mul_pow, ← Real.rpow_natCast ((R : ℝ) ^ ((3 : ℝ) / 2)) 4, ← Real.rpow_mul hR0]
    norm_num
  rw [hrhs] at hpow4
  exact_mod_cast hpow4

private lemma le_of_add_one_powerful {K : ℕ}
    (hAbc1 : NaturalInequalityAt (1 / (((1 : ℕ) : ℝ) + 1)) (K : ℝ))
    {X : ℕ} (hX : 0 < X) (hpow : Powerful (X + 1)) :
    X ≤ K ^ 4 * naturalRadical X ^ 6 := by
  have h1 := hAbc1 1 X (X + 1) Nat.one_pos hX (Nat.coprime_one_left X) (Nat.add_comm 1 X)
  have hnat4 : (X + 1) ^ 4 ≤ K ^ 4 * naturalRadical (1 * X * (X + 1)) ^ 6 :=
    fourth_power_abc_elimination h1
  have h1mul : 1 * X * (X + 1) = X * (X + 1) := by ring
  rw [h1mul] at hnat4
  have hR_le : naturalRadical (X * (X + 1)) ≤ naturalRadical X * naturalRadical (X + 1) :=
    naturalRadical_mul_le X (X + 1)
  have hrad_sq : naturalRadical (X + 1) ^ 2 ≤ X + 1 :=
    sq_naturalRadical_le_of_powerful (Nat.succ_pos X) hpow
  have hR6 : naturalRadical (X * (X + 1)) ^ 6 ≤
      naturalRadical X ^ 6 * (naturalRadical (X + 1) ^ 2) ^ 3 := by
    calc naturalRadical (X * (X + 1)) ^ 6
        ≤ (naturalRadical X * naturalRadical (X + 1)) ^ 6 := Nat.pow_le_pow_left hR_le 6
      _ = naturalRadical X ^ 6 * (naturalRadical (X + 1) ^ 2) ^ 3 := by ring
  have hchain : (X + 1) * (X + 1) ^ 3 ≤ (K ^ 4 * naturalRadical X ^ 6) * (X + 1) ^ 3 := by
    calc (X + 1) * (X + 1) ^ 3
        = (X + 1) ^ 4 := by ring
      _ ≤ K ^ 4 * naturalRadical (X * (X + 1)) ^ 6 := hnat4
      _ ≤ K ^ 4 * (naturalRadical X ^ 6 * (naturalRadical (X + 1) ^ 2) ^ 3) :=
          Nat.mul_le_mul_left _ hR6
      _ ≤ K ^ 4 * (naturalRadical X ^ 6 * (X + 1) ^ 3) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrad_sq 3))
      _ = (K ^ 4 * naturalRadical X ^ 6) * (X + 1) ^ 3 := by ring
  have hcancel : X + 1 ≤ K ^ 4 * naturalRadical X ^ 6 :=
    Nat.le_of_mul_le_mul_right hchain (Nat.pow_pos (Nat.succ_pos X))
  exact (Nat.le_succ X).trans hcancel

private def primorialUpTo (n : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p

private lemma prime_dvd_factorial_iff : ∀ {n p : ℕ}, Nat.Prime p → (p ∣ Nat.factorial n ↔ p ≤ n)
  | 0, _, hp => iff_of_false hp.not_dvd_one (Nat.not_le_of_gt hp.pos)
  | n + 1, p, hp => by
    rw [Nat.factorial_succ, hp.dvd_mul, prime_dvd_factorial_iff hp]
    refine ⟨fun h => h.elim (Nat.le_of_dvd (Nat.succ_pos n)) Nat.le_succ_of_le, fun h => ?_⟩
    rcases Nat.lt_or_eq_of_le h with hlt | rfl
    · exact Or.inr (Nat.le_of_lt_succ hlt)
    · exact Or.inl dvd_rfl

private lemma naturalRadical_factorial_le_primorial (n : ℕ) :
    naturalRadical (Nat.factorial n) ≤ primorialUpTo n := by
  unfold naturalRadical primorialUpTo
  refine Finset.prod_le_prod_of_subset_of_one_le ?_ ?_
  · intro p hp
    obtain ⟨hp_prime, hp_dvd, _⟩ := Nat.mem_primeFactors.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((prime_dvd_factorial_iff hp_prime).mp hp_dvd)), hp_prime⟩
  · intro p hp _
    exact (Finset.mem_filter.mp hp).2.one_le

private lemma choose_odd_half_le_four_pow (m : ℕ) :
    Nat.choose (2 * m + 1) (m + 1) ≤ 4 ^ m := by
  have hsum := Nat.sum_range_choose (2 * m + 1)
  have hsymm : Nat.choose (2 * m + 1) m = Nat.choose (2 * m + 1) (m + 1) := by
    have hsub : 2 * m + 1 - m = m + 1 := by omega
    rw [← Nat.choose_symm (by omega : m ≤ 2 * m + 1), hsub]
  have hpair : ({m, m + 1} : Finset ℕ) ⊆ Finset.range (2 * m + 2) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact Finset.mem_range.mpr (by omega)
    · rw [Finset.mem_singleton.mp hx1]
      exact Finset.mem_range.mpr (by omega)
  have hle : ∑ i ∈ ({m, m + 1} : Finset ℕ), Nat.choose (2 * m + 1) i ≤
      ∑ i ∈ Finset.range (2 * m + 2), Nat.choose (2 * m + 1) i :=
    Finset.sum_le_sum_of_subset hpair
  rw [Finset.sum_pair (by omega : m ≠ m + 1), hsymm, hsum] at hle
  have hpow : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by
    rw [pow_succ, pow_mul]
    norm_num
    ring
  omega

private lemma primorialUpTo_eq_one_of_lt_two {n : ℕ} (hn : n < 2) : primorialUpTo n = 1 := by
  unfold primorialUpTo
  have hemp : (Finset.range (n + 1)).filter Nat.Prime = ∅ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
    intro hx hp
    have h2 := hp.two_le
    omega
  rw [hemp, Finset.prod_empty]

private lemma primorialUpTo_le_four_pow : ∀ n : ℕ, primorialUpTo n ≤ 4 ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rcases m with _ | m
      · rw [primorialUpTo_eq_one_of_lt_two (by omega)]
        decide
      · rcases m with _ | m
        · have hsub2 : (Finset.range (2 * (0 + 1) + 1)).filter Nat.Prime ⊆ {2} := by
            intro x hx
            obtain ⟨hr, hp⟩ := Finset.mem_filter.mp hx
            have hlt3 : x < 3 := Finset.mem_range.mp hr
            have hge2 : 2 ≤ x := hp.two_le
            exact Finset.mem_singleton.mpr (by omega)
          have hle2 : primorialUpTo (2 * (0 + 1)) ≤ ∏ x ∈ ({2} : Finset ℕ), x := by
            unfold primorialUpTo
            refine Finset.prod_le_prod_of_subset_of_one_le hsub2 ?_
            intro x hx _
            have hx2 := Finset.mem_singleton.mp hx
            omega
          exact hle2.trans (by decide)
        · have hfilt : (Finset.range (2 * (m + 1 + 1) + 1)).filter Nat.Prime =
              (Finset.range (2 * (m + 1) + 2)).filter Nat.Prime := by
            ext p
            simp only [Finset.mem_filter, Finset.mem_range]
            constructor
            · rintro ⟨hp_lt, hp_p⟩
              refine ⟨?_, hp_p⟩
              by_contra hge
              have hpeq : p = 2 * (m + 1 + 1) := by omega
              have hdvd2 : 2 ∣ p := by
                rw [hpeq]
                exact ⟨m + 1 + 1, rfl⟩
              have h2 : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp_p).mp hdvd2
              omega
            · rintro ⟨hp_lt, hp_p⟩
              exact ⟨by omega, hp_p⟩
          have hprim : primorialUpTo (2 * (m + 1 + 1)) = primorialUpTo (2 * (m + 1) + 1) := by
            unfold primorialUpTo
            rw [hfilt]
          rw [hprim]
          exact (ih (2 * (m + 1) + 1) (by omega)).trans
            (Nat.pow_le_pow_right (by decide : 0 < 4) (by omega))
    · rcases eq_or_ne m 0 with rfl | hm0
      · rw [primorialUpTo_eq_one_of_lt_two (by omega)]
        decide
      · set S := (Finset.range (2 * m + 2)).filter Nat.Prime
        set Slo := (Finset.range (m + 2)).filter Nat.Prime
        have hsub : Slo ⊆ S := by
          intro p hp
          obtain ⟨hr, hpr⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
            (by have := Finset.mem_range.mp hr; omega), hpr⟩
        set Shi := S \ Slo
        have hprod : primorialUpTo (2 * m + 1) = primorialUpTo (m + 1) * ∏ p ∈ Shi, p := by
          unfold primorialUpTo
          change ∏ p ∈ S, p = (∏ p ∈ Slo, p) * ∏ p ∈ Shi, p
          rw [← Finset.prod_sdiff hsub, mul_comm]
        have hdvd_choose : (∏ p ∈ Shi, p) ∣ Nat.choose (2 * m + 1) (m + 1) := by
          refine finset_prod_dvd_of_nat_coprime (f := fun p => p) ?_ ?_
          · intro p hp q hq hpq
            exact (Nat.coprime_primes (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
              (Finset.mem_filter.mp (Finset.mem_sdiff.mp hq).1).2).mpr hpq
          · intro p hp
            obtain ⟨hpS, hpNot⟩ := Finset.mem_sdiff.mp hp
            obtain ⟨hpRange, hpPrime⟩ := Finset.mem_filter.mp hpS
            have hp_le : p ≤ 2 * m + 1 := by
              have := Finset.mem_range.mp hpRange; omega
            have hp_gt : m + 1 < p :=
              Nat.lt_of_not_ge fun hle =>
                hpNot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpPrime⟩)
            have hdvd_top : p ∣ Nat.factorial (2 * m + 1) :=
              (prime_dvd_factorial_iff hpPrime).mpr hp_le
            have hndvd_1 : ¬ p ∣ Nat.factorial (m + 1) :=
              mt (prime_dvd_factorial_iff hpPrime).mp (by omega)
            have hndvd_2 : ¬ p ∣ Nat.factorial m :=
              mt (prime_dvd_factorial_iff hpPrime).mp (by omega)
            have hid : Nat.choose (2 * m + 1) (m + 1) *
                Nat.factorial (m + 1) * Nat.factorial m = Nat.factorial (2 * m + 1) := by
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
          (Nat.le_of_dvd (Nat.choose_pos (by omega)) hdvd_choose).trans
            (choose_odd_half_le_four_pow m)
        have hSlo_le : primorialUpTo (m + 1) ≤ 4 ^ (m + 1) := ih (m + 1) (by omega)
        calc primorialUpTo (2 * m + 1)
            = primorialUpTo (m + 1) * ∏ p ∈ Shi, p := hprod
          _ ≤ 4 ^ (m + 1) * 4 ^ m := Nat.mul_le_mul hSlo_le hShi_le
          _ = 4 ^ (2 * m + 1) := by ring

private lemma factorial_beats_geometric_explicit (A D : ℕ) (hD : 0 < D)
    {n : ℕ} (hn : 2 * D + (A * D ^ (2 * D) + 1) ≤ n) :
    A * D ^ n < Nat.factorial n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * D + k := Nat.exists_eq_add_of_le (by omega)
  have hk_ge : A * D ^ (2 * D) + 1 ≤ k := by omega
  have hstep : ∀ j : ℕ, 2 ^ j * D ^ j ≤ Nat.factorial (2 * D + j) := by
    intro j
    induction j with
    | zero => exact Nat.factorial_pos (2 * D)
    | succ j ih =>
      have hm_ge : 2 * D ≤ 2 * D + j + 1 := by omega
      calc 2 ^ (j + 1) * D ^ (j + 1)
          = (2 * D) * (2 ^ j * D ^ j) := by ring
        _ ≤ (2 * D + j + 1) * Nat.factorial (2 * D + j) := Nat.mul_le_mul hm_ge ih
        _ = Nat.factorial (2 * D + (j + 1)) := by
          have hadd : 2 * D + (j + 1) = (2 * D + j) + 1 := by omega
          rw [hadd, Nat.factorial_succ]
  have h2k : A * D ^ (2 * D) < 2 ^ k := by
    have hlt := Nat.lt_two_pow_self (n := k)
    omega
  calc A * D ^ (2 * D + k)
      = (A * D ^ (2 * D)) * D ^ k := by ring
    _ < 2 ^ k * D ^ k := Nat.mul_lt_mul_of_pos_right h2k (Nat.pow_pos hD)
    _ ≤ Nat.factorial (2 * D + k) := hstep k

private lemma not_powerful_factorial_add_one_of_ge_abcCutoff
    {K D : ℕ} (hDpos : 0 < D) (h46 : 4 ^ 6 ≤ D)
    (hAbc1 : NaturalInequalityAt (1 / (((1 : ℕ) : ℝ) + 1)) (K : ℝ))
    {n : ℕ} (hn : abcFactorialCutoff K D ≤ n) :
    ¬ Powerful (Nat.factorial n + 1) := by
  intro hpow
  have hle : Nat.factorial n ≤ K ^ 4 * naturalRadical (Nat.factorial n) ^ 6 :=
    le_of_add_one_powerful hAbc1 (Nat.factorial_pos n) hpow
  have hrad_le : naturalRadical (Nat.factorial n) ≤ 4 ^ n :=
    (naturalRadical_factorial_le_primorial n).trans (primorialUpTo_le_four_pow n)
  have h4n6 : (4 ^ n) ^ 6 ≤ D ^ n := by
    have hswap : (4 ^ n) ^ 6 = (4 ^ 6) ^ n := by
      rw [← pow_mul, mul_comm n 6, pow_mul]
    rw [hswap]
    exact Nat.pow_le_pow_left h46 n
  have hrad6 : naturalRadical (Nat.factorial n) ^ 6 ≤ D ^ n :=
    (Nat.pow_le_pow_left hrad_le 6).trans h4n6
  have hfact_le : Nat.factorial n ≤ K ^ 4 * D ^ n :=
    hle.trans (Nat.mul_le_mul_left _ hrad6)
  have hfact_gt : K ^ 4 * D ^ n < Nat.factorial n :=
    factorial_beats_geometric_explicit (K ^ 4) D hDpos hn
  exact Nat.not_le_of_gt hfact_gt hfact_le

/-- Explicit-threshold `abc` theorem: for every `n ≥ brocardAbcExplicitCutoff`,
`n! + 1` is not powerful. -/
theorem not_powerful_factorial_add_one_of_ge_cutoff
    (hAbc : AbcInequalityRationalsStatement)
    {n : ℕ} (hn : brocardAbcExplicitCutoff ≤ n) :
    ¬ Powerful (Nat.factorial n + 1) :=
  not_powerful_factorial_add_one_of_ge_abcCutoff
    (K := tower 3 (12 * 1 + 90)) (D := 4096)
    (by decide) (by decide) (hAbc 1) hn

/-- Explicit-cutoff Brocard exclusion from `AbcInequalityRationalsStatement`:
no integer square `m^2` equals `n! + 1` once `n ≥ brocardAbcExplicitCutoff`. -/
theorem not_brocard_square_of_ge_cutoff
    (hAbc : AbcInequalityRationalsStatement)
    {n : ℕ} (hn : brocardAbcExplicitCutoff ≤ n) (m : ℕ) :
    Nat.factorial n + 1 ≠ m ^ 2 := by
  intro heq
  rcases m with _ | m'
  · exact Nat.succ_ne_zero (Nat.factorial n) heq
  · have hpow : Powerful (Nat.factorial n + 1) := by
      rw [heq]
      exact positive_sq_is_powerful (Nat.succ_le_succ (Nat.zero_le m'))
    exact not_powerful_factorial_add_one_of_ge_cutoff hAbc hn hpow

/-- Conditional Brocard finiteness directly from `AbcInequalityRationalsStatement`. -/
theorem finite_brocard_solutions_of_abc
    (hAbc : AbcInequalityRationalsStatement) :
    {n : ℕ | ∃ m : ℕ, Nat.factorial n + 1 = m ^ 2}.Finite := by
  refine (Set.finite_lt_nat brocardAbcExplicitCutoff).subset ?_
  rintro n ⟨m, hm⟩
  by_contra hge
  exact not_brocard_square_of_ge_cutoff hAbc (Nat.le_of_not_lt hge) m hm

end BrocardConditionalBridge

/-! ## 2. Erdős #508 (`EuclideanFiveColor.lean` & `PlaneColoring.lean` ↔ `ErdosProblems/508.lean`) -/

namespace Erdos508Bridge

/-- Verbatim `OAI.EuclideanFiveColor.ProperColoring` (`EuclideanFiveColor.lean`). -/
def OAIComplexProperColoring (colorCount : ℕ) (coloring : ℂ → Fin colorCount) : Prop :=
  ∀ point otherPoint : ℂ, ‖point - otherPoint‖ = 1 → coloring point ≠ coloring otherPoint

/-- Verbatim `OAI.EuclideanFiveColor.no_proper_five_coloring` `Prop`. -/
def OAINoProperFiveColoring : Prop :=
  ¬ ∃ coloring : ℂ → Fin 5, OAIComplexProperColoring 5 coloring

/-- Verbatim `OAI.Problem160.Plane` (`PlaneColoring.lean`). -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Verbatim `OAI.Problem160.ProperColoring` (`PlaneColoring.lean`). -/
def OAIPlaneProperColoring (k : ℕ) : Prop :=
  ∃ c : Plane → Fin k, ∀ x y : Plane, dist x y = 1 → c x ≠ c y

/-- Verbatim `SimpleGraph.UnitDistancePlaneGraph` (`UnitDistancePlaneGraph.lean`). -/
def UnitDistancePlaneGraph (V : Set Plane) : SimpleGraph V where
  Adj x y := dist x y = 1
  symm := ⟨fun _ _ h => by simpa [dist_comm] using h⟩
  loopless := ⟨fun _ h => by norm_num [dist_self] at h⟩

/-- Verbatim `FC.Erdos508` plane chromatic number (`508.lean`). -/
noncomputable def fcPlaneChromaticNumber : ℕ∞ :=
  (UnitDistancePlaneGraph Set.univ).chromaticNumber

/-- Explicit coordinate map `ℂ → EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def complexToPlane (z : ℂ) : Plane :=
  !₂[z.re, z.im]

/-- Explicit coordinate inverse `EuclideanSpace ℝ (Fin 2) → ℂ`. -/
def planeToComplex (p : Plane) : ℂ :=
  ⟨p 0, p 1⟩

private lemma dist_complexToPlane (z w : ℂ) :
    dist (complexToPlane z) (complexToPlane w) = ‖z - w‖ := by
  rw [PiLp.dist_eq_of_L2, Complex.norm_def, Complex.normSq_apply]
  simp only [complexToPlane, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.dist_eq, Complex.sub_re, Complex.sub_im, sq_abs]
  ring_nf

private lemma norm_planeToComplex_sub (p q : Plane) :
    ‖planeToComplex p - planeToComplex q‖ = dist p q := by
  rw [PiLp.dist_eq_of_L2, Complex.norm_def, Complex.normSq_apply]
  simp only [planeToComplex, Fin.sum_univ_two, Real.dist_eq, Complex.sub_re, Complex.sub_im, sq_abs]
  ring_nf

/-- Two-way equivalence between `ℂ` norm-1 `k`-colorings and `EuclideanSpace ℝ (Fin 2)` `dist = 1`
`k`-colorings. -/
theorem oai_complex_coloring_iff_plane_coloring (k : ℕ) :
    (∃ c : ℂ → Fin k, OAIComplexProperColoring k c) ↔ OAIPlaneProperColoring k := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun p => c (planeToComplex p), ?_⟩
    intro x y hdist
    apply hc
    rw [norm_planeToComplex_sub, hdist]
  · rintro ⟨c, hc⟩
    refine ⟨fun z => c (complexToPlane z), ?_⟩
    intro z w hnorm
    apply hc
    rw [dist_complexToPlane, hnorm]

/-- Two-way equivalence between `OAIPlaneProperColoring k` and
`(UnitDistancePlaneGraph Set.univ).Colorable k`. -/
theorem oai_plane_coloring_iff_unitDistanceGraph_colorable (k : ℕ) :
    OAIPlaneProperColoring k ↔ (UnitDistancePlaneGraph Set.univ).Colorable k := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨SimpleGraph.Coloring.mk (fun u => c u.1) ?_⟩
    intro u v hadj
    have hd : dist u.1 v.1 = 1 := by
      rw [← Subtype.dist_eq]
      exact hadj
    exact hc u.1 v.1 hd
  · rintro ⟨col⟩
    refine ⟨fun p => col ⟨p, Set.mem_univ p⟩, ?_⟩
    intro x y hdist
    have hadj : (UnitDistancePlaneGraph Set.univ).Adj ⟨x, Set.mem_univ x⟩ ⟨y, Set.mem_univ y⟩ := by
      change dist (⟨x, Set.mem_univ x⟩ : (Set.univ : Set Plane)) ⟨y, Set.mem_univ y⟩ = 1
      rw [Subtype.dist_eq]
      exact hdist
    exact col.valid hadj

/-- Bridge (`508.lean` `HadwigerNelsonAtLeastSix`): `OAINoProperFiveColoring` implies `6 ≤ χ(ℝ²)`. -/
theorem fc_hadwigerNelsonAtLeastSix_of_oai (h5 : OAINoProperFiveColoring) :
    (6 : ℕ∞) ≤ fcPlaneChromaticNumber := by
  unfold fcPlaneChromaticNumber
  change ((6 : ℕ) : ℕ∞) ≤ (UnitDistancePlaneGraph Set.univ).chromaticNumber
  rw [SimpleGraph.le_chromaticNumber_iff_colorable]
  intro m hm
  by_contra hlt
  have hm5 : m ≤ 5 := by omega
  have hcol5 : (UnitDistancePlaneGraph Set.univ).Colorable 5 := hm.mono hm5
  have hplane5 : OAIPlaneProperColoring 5 :=
    (oai_plane_coloring_iff_unitDistanceGraph_colorable 5).mpr hcol5
  have hcomplex5 : ∃ c : ℂ → Fin 5, OAIComplexProperColoring 5 c :=
    (oai_complex_coloring_iff_plane_coloring 5).mpr hplane5
  exact h5 hcomplex5

/-- Bridge (`508.lean` `HadwigerNelsonAtMostSeven`): `OAIPlaneProperColoring 7` implies `χ(ℝ²) ≤ 7`. -/
theorem fc_hadwigerNelsonAtMostSeven_of_oai (h7 : OAIPlaneProperColoring 7) :
    fcPlaneChromaticNumber ≤ (7 : ℕ∞) := by
  unfold fcPlaneChromaticNumber
  exact (SimpleGraph.chromaticNumber_le_iff_colorable (n := 7)).mpr
    ((oai_plane_coloring_iff_unitDistanceGraph_colorable 7).mp h7)

/-- Partial-coverage audit theorem for `HadwigerNelsonProblem` (`508.lean`):
together `EuclideanFiveColor.lean` and `PlaneColoring.lean` confine `χ(ℝ²)` to `{6, 7}`. -/
theorem fc_hadwigerNelson_six_or_seven_of_oai
    (h5 : OAINoProperFiveColoring) (h7 : OAIPlaneProperColoring 7) :
    fcPlaneChromaticNumber = 6 ∨ fcPlaneChromaticNumber = 7 := by
  have hlo := fc_hadwigerNelsonAtLeastSix_of_oai h5
  have hhi := fc_hadwigerNelsonAtMostSeven_of_oai h7
  have hne_top : fcPlaneChromaticNumber ≠ ⊤ := ne_top_of_le_ne_top (by simp) hhi
  lift fcPlaneChromaticNumber to ℕ using hne_top with n
  norm_cast at hlo hhi ⊢
  omega

end Erdos508Bridge

/-! ## 3. Erdős #3 (`ErdosReciprocal.lean` ↔ `FormalConjectures/ErdosProblems/3.lean`) -/

namespace Erdos3Bridge

/-- Verbatim `OAI.Erdos3.HasAP` (`ErdosReciprocal.lean`). -/
def OAIHasAP (A : Set ℕ) (k : ℕ) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A

/-- Verbatim `OAI.Erdos3.reciprocalTerm` (`ErdosReciprocal.lean`). -/
noncomputable def oaiReciprocalTerm (A : Set ℕ) (n : ℕ) : ℝ := by
  classical
  exact if n ∈ A then (n : ℝ)⁻¹ else 0

/-- Verbatim `OAI.Erdos3.ReciprocalProgressionTheorem` (`ErdosReciprocal.lean`). -/
def OAIReciprocalProgressionTheorem : Prop :=
  ∀ A : Set ℕ, ¬ Summable (oaiReciprocalTerm A) → ∀ k : ℕ, OAIHasAP A k

/-- Verbatim `Set.IsAPOfLengthWith` (`FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean`). -/
def FCIsAPOfLengthWith {α : Type*} [AddCommMonoid α] (s : Set α) (l : ℕ∞) (a d : α) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : (n : ℕ∞) < l)}

/-- Verbatim `Set.IsAPOfLength` (`FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean`). -/
def FCIsAPOfLength {α : Type*} [AddCommMonoid α] (s : Set α) (l : ℕ∞) : Prop :=
  ∃ a d : α, FCIsAPOfLengthWith s l a d

/-- Verbatim `FC.Erdos3.erdos_3` `Prop` (`FormalConjectures/ErdosProblems/3.lean`). -/
def FCErdos3Statement : Prop :=
  ∀ A : Set ℕ, (¬ Summable fun a : A ↦ 1 / (a : ℝ)) →
    ∃ᶠ (k : ℕ) in Filter.atTop, ∃ S ⊆ A, FCIsAPOfLength S k

/-- Verbatim `FC.Erdos3.erdos_3.variants.three` `Prop` (`FormalConjectures/ErdosProblems/3.lean`). -/
def FCErdos3ThreeStatement : Prop :=
  ∀ A : Set ℕ, (¬ Summable fun a : A ↦ 1 / (a : ℝ)) → ∃ S ⊆ A, FCIsAPOfLength S 3

/-- Exact equivalence between OpenAI's `ℕ`-indicator reciprocal series and FormalConjectures'
subtype `↥A` reciprocal series (including when `0 ∈ A`, since `(0 : ℝ)⁻¹ = 0 = 1 / (0 : ℝ)`). -/
theorem summable_oaiReciprocalTerm_iff_fc_subtype (A : Set ℕ) :
    Summable (oaiReciprocalTerm A) ↔ Summable (fun a : A ↦ 1 / (a : ℝ)) := by
  classical
  have hfun : oaiReciprocalTerm A = A.indicator (fun n : ℕ ↦ 1 / (n : ℝ)) := by
    ext n
    unfold oaiReciprocalTerm Set.indicator
    split_ifs <;> simp [one_div]
  rw [hfun]
  exact (summable_subtype_iff_indicator (f := fun n : ℕ ↦ 1 / (n : ℝ)) (s := A)).symm

private lemma oaiHasAP_imp_fcIsAPOfLength {A : Set ℕ} {k : ℕ} (h : OAIHasAP A k) :
    ∃ S ⊆ A, FCIsAPOfLength S (k : ℕ∞) := by
  obtain ⟨a, d, hd, hmem⟩ := h
  let f : ℕ → ℕ := fun n => a + n * d
  have hinj : Function.Injective f := by
    intro i j hij
    dsimp [f] at hij
    have hmul : i * d = j * d := Nat.add_left_cancel hij
    exact Nat.eq_of_mul_eq_mul_right hd hmul
  let F : Finset ℕ := (Finset.range k).image f
  refine ⟨(F : Set ℕ), ?_, a, d, ?_, ?_⟩
  · intro x hx
    simp only [F, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact hmem i hi
  · have hcardF : F.card = k := by
      dsimp [F]
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    rw [ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard, hcardF]
  · ext x
    simp only [F, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio, f]
    constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨i, by exact_mod_cast hi, ?_⟩
      simp
    · rintro ⟨i, hi, rfl⟩
      have hik : i < k := by exact_mod_cast hi
      refine ⟨i, hik, ?_⟩
      simp

private lemma fcIsAPOfLength_imp_oaiHasAP_of_two_le {A S : Set ℕ} {K : ℕ}
    (hK : 2 ≤ K) (hSA : S ⊆ A) (hAP : FCIsAPOfLength S (K : ℕ∞)) :
    OAIHasAP A K := by
  obtain ⟨a, d, hcard, hSeq⟩ := hAP
  have hd_pos : 0 < d := by
    by_contra hd0
    have h0 : d = 0 := by omega
    subst h0
    have hsub : S ⊆ {a} := by
      rw [hSeq]
      rintro x ⟨n, _, rfl⟩
      simp
    have hle1 : ENat.card S ≤ 1 := by
      rw [ENat.card_coe_set_eq]
      exact (Set.encard_le_encard hsub).trans (by simp)
    rw [hcard] at hle1
    have h2 : (2 : ℕ∞) ≤ (K : ℕ∞) := by exact_mod_cast hK
    have : (2 : ℕ∞) ≤ 1 := h2.trans hle1
    norm_cast at this
  refine ⟨a, d, hd_pos, ?_⟩
  intro i hi
  apply hSA
  rw [hSeq]
  refine ⟨i, by exact_mod_cast hi, ?_⟩
  simp

/-- Two-way specification equivalence between `OAI.Erdos3.ReciprocalProgressionTheorem`
(`ErdosReciprocal.lean`) and `FC.Erdos3.erdos_3` (`FormalConjectures/ErdosProblems/3.lean`). -/
theorem oai_erdosReciprocal_iff_fc_erdos3 :
    OAIReciprocalProgressionTheorem ↔ FCErdos3Statement := by
  constructor
  · intro hOAI A hNotSum
    have hNotSumOAI : ¬ Summable (oaiReciprocalTerm A) :=
      mt (summable_oaiReciprocalTerm_iff_fc_subtype A).mp hNotSum
    rw [Filter.frequently_atTop]
    intro N
    exact ⟨N, le_rfl, oaiHasAP_imp_fcIsAPOfLength (hOAI A hNotSumOAI N)⟩
  · intro hFC A hNotSumOAI k
    have hNotSumFC : ¬ Summable (fun a : A ↦ 1 / (a : ℝ)) :=
      mt (summable_oaiReciprocalTerm_iff_fc_subtype A).mpr hNotSumOAI
    have hfreq := Filter.frequently_atTop.mp (hFC A hNotSumFC) (max k 2)
    obtain ⟨K, hKmax, S, hSA, hAP⟩ := hfreq
    have hK2 : 2 ≤ K := le_trans (le_max_right k 2) hKmax
    have hkK : k ≤ K := le_trans (le_max_left k 2) hKmax
    obtain ⟨a, d, hd, hmemK⟩ := fcIsAPOfLength_imp_oaiHasAP_of_two_le hK2 hSA hAP
    exact ⟨a, d, hd, fun i hi => hmemK i (lt_of_lt_of_le hi hkK)⟩

/-- Conditional specification transfer to `FC.Erdos3.erdos_3.variants.three` (`3.lean`) from
`OAIReciprocalProgressionTheorem` (`hOAI`), without `3.lean`'s separate `kelley_meka` premise. -/
theorem fc_erdos3_variants_three_of_oai (hOAI : OAIReciprocalProgressionTheorem) :
    FCErdos3ThreeStatement := by
  intro A hNotSum
  have hNotSumOAI : ¬ Summable (oaiReciprocalTerm A) :=
    mt (summable_oaiReciprocalTerm_iff_fc_subtype A).mp hNotSum
  exact oaiHasAP_imp_fcIsAPOfLength (hOAI A hNotSumOAI 3)

end Erdos3Bridge

/-! ## 4. Erdős #120 (`DyadicAvoidance.lean` → `FormalConjectures/ErdosProblems/120.lean` Dyadic Case) -/

namespace Erdos120Bridge

/-- Verbatim `OAI.Problem310.dyadicPoint` (`DyadicAvoidance.lean`). -/
noncomputable def dyadicPoint (n : ℕ) : ℝ :=
  (2 : ℝ)⁻¹ ^ n

/-- Verbatim `OAI.Problem310.dyadic_affine_avoidance` `Prop` (`DyadicAvoidance.lean`). -/
def OAIDyadicAffineAvoidance : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 → ∃ E : Set ℝ,
    E ⊆ Set.Icc (0 : ℝ) 1 ∧ IsCompact E ∧
    volume E > ENNReal.ofReal (1 - η) ∧
    ∀ x s : ℝ, s ≠ 0 → ∃ n : ℕ, 1 ≤ n ∧ x + s * dyadicPoint n ∉ E

/-- Verbatim `FC.Erdos120.Erdos120For` (`FormalConjectures/ErdosProblems/120.lean`). -/
def FCErdos120For (A : Set ℝ) : Prop :=
  ∃ E : Set ℝ, MeasurableSet E ∧ 0 < volume E ∧
    ∀ a b : ℝ, a ≠ 0 → ¬ Set.image (fun x => a * x + b) A ⊆ E

/-- Verbatim `FC.Erdos120.erdos_120` `Prop` (`FormalConjectures/ErdosProblems/120.lean`). -/
def FCErdos120Statement : Prop :=
  ∀ A : Set ℝ, A.Infinite → FCErdos120For A

/-- The infinite dyadic geometric sequence `{2^{-n} | n ≥ 1}` targeted by `DyadicAvoidance.lean`. -/
noncomputable def dyadicGeometricSet : Set ℝ :=
  Set.range (fun k : ℕ => dyadicPoint (k + 1))

/-- `dyadicGeometricSet` is an infinite subset of `ℝ`, qualifying as an instance of `erdos_120`. -/
theorem dyadicGeometricSet_infinite : dyadicGeometricSet.Infinite := by
  apply Set.infinite_range_of_injective
  have hanti : StrictAnti (fun k : ℕ => dyadicPoint (k + 1)) := by
    intro i j hij
    unfold dyadicPoint
    exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.add_lt_add_right hij 1)
  exact hanti.injective

/-- Specialization bridge: `OAIDyadicAffineAvoidance` (`hOAI`) implies `FCErdos120For` on the
infinite set `dyadicGeometricSet` (currently unlinked in `FormalConjectures/ErdosProblems/120.lean`). -/
theorem fc_erdos120For_dyadicGeometricSet_of_oai (hOAI : OAIDyadicAffineAvoidance) :
    FCErdos120For dyadicGeometricSet := by
  obtain ⟨E, _, hComp, hVol, hAvoid⟩ := hOAI (1 / 2 : ℝ) (by norm_num) (by norm_num)
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 - (1 / 2 : ℝ)) :=
    ENNReal.ofReal_pos.mpr (by norm_num)
  refine ⟨E, hComp.measurableSet, lt_trans hpos hVol, ?_⟩
  intro a b ha hsub
  obtain ⟨n, hn1, hnotMem⟩ := hAvoid b a ha
  apply hnotMem
  apply hsub
  refine ⟨dyadicPoint n, ?_, by ring⟩
  refine ⟨n - 1, ?_⟩
  dsimp [dyadicPoint]
  congr 1
  omega

/-- Reverse specialization sanity check: full open `FCErdos120Statement` specializes to
`FCErdos120For dyadicGeometricSet`, confirming `DyadicAvoidance.lean` resolves one specific
infinite geometric instance of `120.lean` rather than all `A.Infinite`. -/
theorem fc_erdos120_general_imp_dyadic (hFC : FCErdos120Statement) :
    FCErdos120For dyadicGeometricSet :=
  hFC dyadicGeometricSet dyadicGeometricSet_infinite

end Erdos120Bridge

/-! ## 5. Erdős #416 (`TotientAsymptotic.lean` → `FormalConjectures/ErdosProblems/416.lean`) -/

namespace Erdos416Bridge

/-- Verbatim `OAI.TotientAsymptotic` & `FC.Erdos416.MainTerm` definitions (`TotientAsymptotic.lean`
 matches `fc_416.lean` `MainTerm` verbatim). -/
def IsTotient (v : ℕ) : Prop := ∃ n : ℕ, 0 < n ∧ n.totient = v

noncomputable def oaiV (x : ℝ) : ℝ := by
  classical
  exact (((Finset.Icc 1 ⌊x⌋₊).filter IsTotient).card : ℝ)

/-- Verbatim `FC.Erdos416.V` (`416.lean` lines 38-40, omitting `0 < m` in the totient witness). -/
noncomputable def fcV (x : ℝ) : ℝ := by
  classical
  exact (((Finset.Icc 1 ⌊x⌋₊).filter (fun n => ∃ m : ℕ, m.totient = n)).card : ℝ)

noncomputable def ell (v : ℕ) : ℕ := by
  classical
  exact if h : IsTotient v then Nat.find h else 0

noncomputable def a (j : ℕ) : ℝ := (j + 1 : ℝ) * Real.log (j + 1) - j * Real.log j - 1

def RenewalRootSet : Set ℝ :=
  {z | 0 < z ∧ z < 1 ∧ (∑' j : ℕ, a (j + 1) * z ^ (j + 1)) = 1}

noncomputable def rho : ℝ := sInf RenewalRootSet
noncomputable def lam : ℝ := Real.log (1 / rho)
noncomputable def gamma : ℝ := (∑' j : ℕ, (j + 1 : ℝ) * a (j + 1) * rho ^ (j + 1))⁻¹

noncomputable def g : ℕ → ℝ
  | 0 => 1
  | n + 1 => ∑ d ∈ Finset.range (n + 1), a (d + 1) * g (n - d)

noncomputable def B (x : ℝ) : ℝ := Real.log (Real.log x)
noncomputable def psi (b : ℝ) : ℝ := (Real.log b - Real.log (Real.log b)) / lam
noncomputable def m (x : ℝ) : ℕ := ⌊psi (B x)⌋₊
noncomputable def theta (x : ℝ) : ℝ := psi (B x) - m x

noncomputable def G (x : ℝ) (j : ℕ) : ℝ :=
  (B x) ^ j / ((Nat.factorial j : ℝ) * ∏ i ∈ Finset.Icc 1 j, g i)

noncomputable def P (H : ℕ) : ℕ := ⌊Real.log (Real.log (H : ℝ))⌋₊
noncomputable def alpha (s : ℝ) : ℝ := lam * Real.exp (lam * s)
def largestPrimeFactor (n : ℕ) : ℕ := max 1 (n.primeFactors.sup id)

structure TailDatum (H : ℕ) where
  Q : Fin H → ℕ
  cofactor : ℕ

def tailPrime {H : ℕ} (η : TailDatum H) (h : ℕ) : ℕ :=
  if hH : h < H then η.Q ⟨h, hH⟩ else 1

noncomputable def tailLog {H : ℕ} (η : TailDatum H) (h : ℕ) : ℝ :=
  Real.log (Real.log (tailPrime η h : ℝ))

def IsWitness (H : ℕ) (s : ℝ) (η : TailDatum H) : Prop :=
  (∀ h : Fin H, h.val < P H → η.Q h = 1) ∧
  0 < η.cofactor ∧
  (∀ h ∈ Finset.Ico (P H) H, (tailPrime η h).Prime ∧
    (9 / 10 : ℝ) * alpha s * h * (rho ^ h)⁻¹ ≤ tailLog η h ∧
    tailLog η h ≤ (11 / 10 : ℝ) * alpha s * h * (rho ^ h)⁻¹ ∧
    (∑ l ∈ Finset.Ico (P H) h, a (h - l) * tailLog η l) ≤
      (1 + (1 / 10000 : ℝ) * Real.exp (-(h : ℝ) / 40)) * tailLog η h) ∧
  largestPrimeFactor η.cofactor ≤ tailPrime η (P H) ∧
  Real.log (η.cofactor : ℝ) ≤
    Real.exp (2 * alpha s * (P H : ℝ) * (rho ^ (P H))⁻¹)

noncomputable def w {H : ℕ} (η : TailDatum H) : ℕ :=
  η.cofactor * ∏ h ∈ Finset.Ico (P H) H, tailPrime η h

def witnesses (H : ℕ) (s : ℝ) (d : ℕ) : Set (TailDatum H) :=
  {η | IsWitness H s η ∧ (w η).totient = d}

noncomputable def D {H : ℕ} (h : ℕ) (η : TailDatum H) : ℝ :=
  ∑ l ∈ Finset.Ico (P H) H, a (h - l) * tailLog η l

noncomputable def maxD {H : ℕ} (h : ℕ) (T : Finset (TailDatum H)) : ℝ := by
  classical
  exact if ht : T.Nonempty then T.sup' ht (D h) else 0

noncomputable def AH (H : ℕ) (f : ℝ → ℝ) (s : ℝ) : ℝ := by
  classical
  exact rho ^ (H * (H - 1) / 2) * (gamma / alpha s) ^ H *
    ∑ᶠ d : ℕ,
      if IsTotient d then
        f ((ell d : ℝ) / d) / d *
          ∑ᶠ T : Finset (TailDatum H),
            if T.Nonempty ∧ (↑T : Set (TailDatum H)) ⊆ witnesses H s d then
              (-1 : ℝ) ^ (T.card - 1) *
                Real.exp (-(gamma / alpha s) *
                  ∑' n : ℕ, rho ^ (H + n) * maxD (H + n) T)
            else 0
      else 0

noncomputable def A (f : ℝ → ℝ) (s : ℝ) : ℝ := limUnder atTop (fun H : ℕ => AH H f s)

noncomputable def mainTerm (x : ℝ) : ℝ :=
  x / Real.log x * G x (m x) * A (fun _ => 1) (theta x)

/-- Verbatim `OAI.TotientAsymptotic.totient_asymptotic_formula` `Prop` (`TotientAsymptotic.lean`). -/
def OAITotientAsymptoticFormula : Prop :=
  TendstoUniformlyOn (fun H => AH H (fun _ => 1)) (A (fun _ => 1)) atTop (Set.Ico (0 : ℝ) 1) ∧
  (∃ cMinus cPlus : ℝ, 0 < cMinus ∧ ∀ s ∈ Set.Ico (0 : ℝ) 1,
    cMinus ≤ A (fun _ => 1) s ∧ A (fun _ => 1) s ≤ cPlus) ∧
  Tendsto (fun x => oaiV x / mainTerm x) atTop (nhds 1) ∧
  ∀ c : ℝ, 0 < c → Tendsto (fun x => oaiV (c * x) / oaiV x) atTop (nhds c)

/-- Non-definitional `m = 0` totient-guard alignment lemma: because `Nat.totient 0 = 0` and
`Finset.Icc 1 ⌊x⌋₊` restricts to `1 ≤ n`, OpenAI's `oaiV` (`0 < m ∧ m.totient = n`) equals
FormalConjectures' `fcV` (`∃ m, m.totient = n`) pointwise for every `x : ℝ`. -/
theorem oaiV_eq_fcV (x : ℝ) : oaiV x = fcV x := by
  classical
  unfold oaiV fcV
  congr 2
  refine Finset.filter_congr ?_
  intro v hv
  have hv1 : 1 ≤ v := (Finset.mem_Icc.mp hv).1
  unfold IsTotient
  constructor
  · rintro ⟨n, _, hn⟩
    exact ⟨n, hn⟩
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_, hn⟩
    by_contra hn0
    have h0 : n = 0 := by omega
    subst h0
    simp only [Nat.totient_zero] at hn
    omega

/-- Bridge (`416.lean` `erdos_416.variants.regularly_varying`). -/
theorem fc_erdos416_regularly_varying_of_oai
    (hOAI : OAITotientAsymptoticFormula) (c : ℝ) (hc : 0 < c) :
    Tendsto (fun x => fcV (c * x) / fcV x) atTop (nhds c) := by
  simpa only [← oaiV_eq_fcV] using hOAI.2.2.2 c hc

/-- Bridge (`416.lean` `erdos_416.parts.i`). -/
theorem fc_erdos416_parts_i_of_oai (hOAI : OAITotientAsymptoticFormula) :
    Tendsto (fun x => fcV (2 * x) / fcV x) atTop (nhds 2) :=
  fc_erdos416_regularly_varying_of_oai hOAI 2 (by norm_num)

/-- Bridge (`416.lean` `erdos_416.parts.ii`, currently missing `@[formal_proof]` in `416.lean`). -/
theorem fc_erdos416_parts_ii_of_oai (hOAI : OAITotientAsymptoticFormula) :
    Tendsto (fun x => fcV x / mainTerm x) atTop (nhds 1) := by
  simpa only [← oaiV_eq_fcV] using hOAI.2.2.1

end Erdos416Bridge

/-! ## 6. Erdős #184 (`CycleDecomposition.lean` → `FormalConjectures/ErdosProblems/184.lean`) -/

namespace Erdos184Bridge

/-- Verbatim `OAI.ErdosGallai.CycleOrSingleEdge` (`CycleDecomposition.lean`). -/
def OAICycleOrSingleEdge {V : Type} (G : SimpleGraph V) (s : Set (Sym2 V)) : Prop :=
  (∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ s = p.edgeSet) ∨
  ∃ e ∈ G.edgeSet, s = {e}

/-- Verbatim `OAI.ErdosGallai.EdgeDecomposition` (`CycleDecomposition.lean`). -/
def OAIEdgeDecomposition {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ parts : Fin k → Set (Sym2 V),
    (∀ i, OAICycleOrSingleEdge G (parts i)) ∧
    Pairwise (fun i j => Disjoint (parts i) (parts j)) ∧
    (⋃ i, parts i) = G.edgeSet

/-- Verbatim `OAI.ErdosGallai.MainStatement` (`CycleDecomposition.lean`). -/
def OAIErdosGallaiMainStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    ∃ k : ℕ, OAIEdgeDecomposition G k ∧ (k : ℝ) ≤ C * n

/-- Verbatim `FC.Erdos184.IsCycleOrEdge` (`FormalConjectures/ErdosProblems/184.lean`). -/
def FCIsCycleOrEdge {U : Type*} [Fintype U] (H : SimpleGraph U) : Prop :=
  open scoped Classical in
  (H.Connected ∧ H.IsRegularOfDegree 2) ∨ H.edgeFinset.card = 1

/-- Verbatim `SimpleGraph.IsDecomposition` (`FormalConjecturesForMathlib/.../Decomposition.lean`). -/
def FCIsDecomposition {V : Type*} (G : SimpleGraph V) (D : Finset G.Subgraph) : Prop :=
  Set.PairwiseDisjoint (D : Set G.Subgraph) (fun H ↦ H.edgeSet) ∧
  (⋃ H ∈ D, H.edgeSet) = G.edgeSet

/-- Verbatim `FC.Erdos184.erdos_184` `Prop` (across arbitrary universe `V : Type*`, `184.lean`). -/
def FCErdos184Statement : Prop :=
  open scoped Classical in
  ∃ f : ℕ → ℝ,
    (f =O[atTop] fun n : ℕ ↦ (n : ℝ)) ∧
    ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    ∃ (D : Finset G.Subgraph),
      (∀ H ∈ D, FCIsCycleOrEdge H.coe) ∧
      FCIsDecomposition G D ∧
      (D.card : ℝ) ≤ f (Fintype.card V)

private lemma walk_toSubgraph_isRegularOfDegree_two
    {V : Type*} {G : SimpleGraph V} {u : V} {p : G.Walk u u}
    {inst : p.toSubgraph.coe.LocallyFinite}
    (hpc : p.IsCycle) :
    @SimpleGraph.IsRegularOfDegree _ p.toSubgraph.coe inst 2 := by
  let _ : p.toSubgraph.coe.LocallyFinite := inst
  intro x
  rw [← p.toSubgraph.coe.ncard_neighborSet x]
  have hx_supp : x.1 ∈ p.support := p.mem_verts_toSubgraph.mp x.2
  have hncard : (p.toSubgraph.neighborSet x.1).ncard = 2 :=
    hpc.ncard_neighborSet_toSubgraph_eq_two hx_supp
  have himg : Subtype.val '' (p.toSubgraph.coe.neighborSet x) =
      p.toSubgraph.neighborSet x.1 := by
    ext y
    simp only [Set.mem_image, SimpleGraph.mem_neighborSet, Subgraph.coe_adj]
    constructor
    · rintro ⟨⟨_, _⟩, hadj, rfl⟩
      exact hadj
    · intro hadj
      exact ⟨⟨y, p.toSubgraph.edge_vert hadj.symm⟩, hadj, rfl⟩
  rw [← hncard, ← himg, Set.ncard_image_of_injective _ Subtype.val_injective]

private lemma subgraphOfAdj_coe_edgeFinset_card_one
    {V : Type*} [Fintype V] {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v) :
    open scoped Classical in
    (G.subgraphOfAdj hadj).coe.edgeFinset.card = 1 := by
  classical
  have hu : u ∈ (G.subgraphOfAdj hadj).verts := by simp
  have hv : v ∈ (G.subgraphOfAdj hadj).verts := by simp
  let e₀ : Sym2 (G.subgraphOfAdj hadj).verts := s(⟨u, hu⟩, ⟨v, hv⟩)
  have heq : (G.subgraphOfAdj hadj).coe.edgeFinset = {e₀} := by
    ext e
    rw [SimpleGraph.mem_edgeFinset, Finset.mem_singleton]
    refine Sym2.ind (fun a b => ?_) e
    simp only [SimpleGraph.mem_edgeSet, Subgraph.coe_adj, SimpleGraph.subgraphOfAdj_adj,
      e₀, Sym2.eq_iff, Subtype.ext_iff]
    tauto
  rw [heq, Finset.card_singleton]

private lemma oaiPiece_to_fcSubgraph_on_fin
    {n : ℕ} {G : SimpleGraph (Fin n)} {s : Set (Sym2 (Fin n))}
    (hs : OAICycleOrSingleEdge G s) :
    open scoped Classical in
    ∃ H : G.Subgraph, H.edgeSet = s ∧ FCIsCycleOrEdge H.coe := by
  classical
  rcases hs with ⟨u, p, hpc, rfl⟩ | ⟨e, he, rfl⟩
  · refine ⟨p.toSubgraph, p.edgeSet_toSubgraph, Or.inl ⟨?_, ?_⟩⟩
    · exact p.toSubgraph_connected.coe
    · exact walk_toSubgraph_isRegularOfDegree_two hpc
  · refine Sym2.ind (fun u v huv => ?_) e he
    have hadj : G.Adj u v := G.mem_edgeSet.mp huv
    refine ⟨G.subgraphOfAdj hadj, ?_, Or.inr (subgraphOfAdj_coe_edgeFinset_card_one hadj)⟩
    simp

open scoped Classical in
private lemma subgraph_map_iso_isCycleOrEdge
    {W V : Type*} [Fintype W] [Fintype V]
    {G' : SimpleGraph W} {G : SimpleGraph V}
    (φ : G' ≃g G) (H : G'.Subgraph)
    (hH : FCIsCycleOrEdge H.coe) :
    FCIsCycleOrEdge (H.map φ.toHom).coe := by
  let ψ : H.coe ≃g (H.map φ.toHom).coe :=
    { toFun := fun x => ⟨φ x.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y => ⟨φ.symm y.1, by
        obtain ⟨x, hx, hxy⟩ := y.2
        have : x = φ.symm y.1 := by
          rw [← hxy]; exact (φ.symm_apply_apply x).symm
        rwa [← this]⟩
      left_inv := fun x => Subtype.ext (φ.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (φ.apply_symm_apply y.1)
      map_rel_iff' := by
        intro a b
        simp only [Equiv.coe_fn_mk, Subgraph.coe_adj, Subgraph.map_adj]
        constructor
        · rintro ⟨x, y, hxy, hxa, hyb⟩
          have hx : x = a.1 := φ.injective hxa
          have hy : y = b.1 := φ.injective hyb
          rwa [← hx, ← hy]
        · intro hab
          exact ⟨a.1, b.1, hab, rfl, rfl⟩ }
  rcases hH with ⟨hConn, hReg⟩ | hCard1
  · left
    refine ⟨?_, ?_⟩
    · exact ψ.connected_iff.mp hConn
    · intro y
      have hdeg := ψ.symm.degree_eq y
      simpa [hdeg] using hReg (ψ.symm y)
  · right
    rw [SimpleGraph.edgeFinset_card]
    rw [SimpleGraph.edgeFinset_card] at hCard1
    exact (Fintype.card_congr ψ.mapEdgeSet.symm).trans hCard1

/-- Full universe-polymorphic kernel implication bridge from OpenAI's `Fin n` walk-based
`OAI.ErdosGallai.MainStatement` (`CycleDecomposition.lean`) to FormalConjectures' subgraph-based
`FC.Erdos184.erdos_184` (`FormalConjectures/ErdosProblems/184.lean`). -/
theorem fc_erdos184_of_oai (hOAI : OAIErdosGallaiMainStatement) :
    FCErdos184Statement := by
  classical
  obtain ⟨C, hCpos, hDecomp⟩ := hOAI
  refine ⟨fun n : ℕ => C * (n : ℝ), ?_, ?_⟩
  · rw [Asymptotics.isBigO_iff]
    refine ⟨C, Filter.Eventually.of_forall ?_⟩
    intro n
    simp [abs_of_pos hCpos]
  · intro V _ _ G
    set n := Fintype.card V
    let e : V ≃ Fin n := Fintype.equivFin V
    let G' : SimpleGraph (Fin n) := SimpleGraph.comap e.symm G
    let φ : G' ≃g G :=
      { toEquiv := e.symm
        map_rel_iff' := Iff.rfl }
    obtain ⟨k, ⟨parts, hPieces, hDisj, hUnion⟩, hkBound⟩ := hDecomp n G'
    choose Hsub hHedge hHcycle using fun i : Fin k => oaiPiece_to_fcSubgraph_on_fin (hPieces i)
    let M : Fin k → G.Subgraph := fun i => (Hsub i).map φ.toHom
    have hM_edge : ∀ i : Fin k, (M i).edgeSet = Sym2.map φ '' (parts i) := by
      intro i
      dsimp [M]
      rw [Subgraph.edgeSet_map, hHedge i]
      rfl
    let D : Finset G.Subgraph := Finset.univ.image M
    refine ⟨D, ?_, ⟨?_, ?_⟩, ?_⟩
    · intro H hH
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hH
      exact subgraph_map_iso_isCycleOrEdge φ (Hsub i) (hHcycle i)
    · intro H₁ hH₁ H₂ hH₂ hne
      obtain ⟨i, _, rfl⟩ := Finset.mem_coe.mp hH₁ |> Finset.mem_image.mp
      obtain ⟨j, _, rfl⟩ := Finset.mem_coe.mp hH₂ |> Finset.mem_image.mp
      have hij : i ≠ j := fun h => hne (congrArg M h)
      rw [Function.onFun, hM_edge i, hM_edge j]
      exact Set.disjoint_image_of_injective (Sym2.map.injective φ.injective) (hDisj hij)
    · ext x
      simp only [D, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨H, ⟨i, rfl⟩, hx⟩
        exact SimpleGraph.Subgraph.edgeSet_subset (M i) hx
      · intro hx
        refine Sym2.ind (fun u v huv => ?_) x hx
        have hadjG : G.Adj u v := G.mem_edgeSet.mp huv
        have hadjG' : G'.Adj (e u) (e v) := by
          change G.Adj (e.symm (e u)) (e.symm (e v))
          simpa using hadjG
        have hmemUnion : s(e u, e v) ∈ ⋃ i, parts i := by
          rw [hUnion]
          exact G'.mem_edgeSet.mpr hadjG'
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hmemUnion
        refine ⟨M i, ⟨i, rfl⟩, ?_⟩
        rw [hM_edge i]
        refine ⟨s(e u, e v), hi, ?_⟩
        change s(e.symm (e u), e.symm (e v)) = s(u, v)
        simp
    · have hcardD : D.card ≤ k :=
        Finset.card_image_le.trans (by simp)
      exact (Nat.cast_le.mpr hcardD).trans hkBound

end Erdos184Bridge

/-! ## 7. Axiom Audit across All Exported Specification Bridges -/

#print axioms BrocardConditionalBridge.positive_sq_is_powerful
#print axioms BrocardConditionalBridge.finite_brocard_solutions_of_erdos936
#print axioms BrocardConditionalBridge.not_powerful_factorial_add_one_of_ge_cutoff
#print axioms BrocardConditionalBridge.not_brocard_square_of_ge_cutoff
#print axioms BrocardConditionalBridge.finite_brocard_solutions_of_abc
#print axioms Erdos508Bridge.oai_complex_coloring_iff_plane_coloring
#print axioms Erdos508Bridge.oai_plane_coloring_iff_unitDistanceGraph_colorable
#print axioms Erdos508Bridge.fc_hadwigerNelsonAtLeastSix_of_oai
#print axioms Erdos508Bridge.fc_hadwigerNelsonAtMostSeven_of_oai
#print axioms Erdos508Bridge.fc_hadwigerNelson_six_or_seven_of_oai
#print axioms Erdos3Bridge.summable_oaiReciprocalTerm_iff_fc_subtype
#print axioms Erdos3Bridge.oai_erdosReciprocal_iff_fc_erdos3
#print axioms Erdos3Bridge.fc_erdos3_variants_three_of_oai
#print axioms Erdos120Bridge.dyadicGeometricSet_infinite
#print axioms Erdos120Bridge.fc_erdos120For_dyadicGeometricSet_of_oai
#print axioms Erdos120Bridge.fc_erdos120_general_imp_dyadic
#print axioms Erdos416Bridge.oaiV_eq_fcV
#print axioms Erdos416Bridge.fc_erdos416_regularly_varying_of_oai
#print axioms Erdos416Bridge.fc_erdos416_parts_i_of_oai
#print axioms Erdos416Bridge.fc_erdos416_parts_ii_of_oai
#print axioms Erdos184Bridge.fc_erdos184_of_oai
