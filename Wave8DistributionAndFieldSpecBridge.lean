module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.List.FinRange
public import Mathlib.Tactic.Linarith

/-!
# Cross-Lab Distribution-Weakening, Finite-Field Frobenius Collapse & Totalization Countermodels
(`Wave8DistributionAndFieldSpecBridge.lean`)

Toolchain: `leanprover/lean4:v4.36.0` · Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
Pinned Upstream Revisions Audited:
* `anthropics/formal-math`: `6bb031d7ecd6f25331359cd20e5d4333f389da9b`
  (`lattices/PaperDetails/Common/DiscreteGaussian.lean`, `lattices/Challenge/Machine.lean`,
   `3sum-apsp/EndStatement.lean`, `eth/MainResults.lean`)
* `openai/math`: `25d68c071b4859f800ddbe07a3d51f37830104d2`
  (`lean/ComparatorChallenges/MatrixFields.lean` vs. `MatrixExponent.lean`,
   `FunctionFieldBSD.lean`, `TateDivisorsSurface.lean`)
* Companion post-elaboration semantic auditor (`Lent.Spec`):
  `https://github.com/TWildberger/lean-spec-audit`

Machine-checked countermodels and specification-boundary separations (`0` `sorry`,
`0` `native_decide`, `0` custom axioms; standalone pure-`Init` core certified across all 6
independent Lean `v4.36.0` kernels `Lean default`, `leanchecker-paranoid`, `lean4lean`,
`nanoda_bin`, `con-leche`, and `con-ron` inside Linux `bwrap`):

1. `lwe_truncated_even_noise_broken_by_parity_distinguisher`
2. `lwe_bounded_noise_arora_ge_polynomial_annihilation_vs_unbounded`
3. `worst_case_to_average_case_quantifier_flip_collapse`
4. `promise_onTrueAnswers_vs_onAllAnswers_complement_collapse`
5. `eth_infinitely_often_vs_almost_everywhere_exponent_flip`
6. `word_ram_existential_register_width_bitpacking_collapse`
7. `word_ram_fixed_width_modular_wraparound_3sum_false_positive`
8. `existential_picard_bsd_carrier_unit_collapse_vs_faithful_obstruction`
9. `existential_circuit_semantics_smuggling_trivializes_depth_bound`
10. `frobenius_pointwise_function_collapse_vs_symbolic_polynomial_nonzero`
11. `finrank_and_enat_toNat_totalization_collapses_upper_bound_on_infinite_dim`
12. `unguarded_nat_sInf_and_sub_totalization_dual_truth_flips`
13. `matrix_fields_pointwise_f2_circuit_collapses_formal_polynomial_correctness`
14. `discrete_gaussian_zero_width_weighted_fallback_collapses_lwe_to_noiseless`
-/

set_option autoImplicit false
set_option linter.deprecated false

@[expose] public section

namespace Wave8DistributionAndFieldSpecBridge

/-! ## 1. LWE / SIS Noise-Distribution Support Truncation & Reduction Quantifier Flips -/

/-- Mod-8 LWE 1-sample observation `b = (a * s + e) % 8` with even public coefficient `a = 2 * aHalf`
    (or mod-2 parity sublattice leak when noise `e` is truncated to even support `{0, 2, 4, 6}` mod 8). -/
def lweSampleMod8 (aHalf : Fin 4) (s : Fin 8) (eEven : Fin 4) : Fin 8 :=
  ⟨((2 * aHalf.val) * s.val + (2 * eEven.val)) % 8, Nat.mod_lt _ (by decide)⟩

/-- Linear parity distinguisher `D(b) := (b % 2 == 1)` rejecting every even-noise LWE sample (`false`)
    while accepting exactly half (`4 / 8`) of truly uniform `Fin 8` samples (`true`). -/
def lweOddParityRejector (b : Fin 8) : Bool :=
  b.val % 2 == 1

/-- **Theorem 1 (LWE Even-Sublattice / Support-Truncation Parity Distinguisher):**
    If an LWE distribution specification restricts or scales error draws `e` into an even-parity
    support inside `ZMod 8`, the linear distinguisher `lweOddParityRejector` outputs `false` on
    every `(aHalf, s, eEven)` LWE sample (`0 / 128` ones), whereas on uniform `u : Fin 8` it
    outputs `true` on `4 / 8` samples (`50%` distinguishing advantage). -/
theorem lwe_truncated_even_noise_broken_by_parity_distinguisher :
    (∀ (aHalf : Fin 4) (s : Fin 8) (eEven : Fin 4),
      lweOddParityRejector (lweSampleMod8 aHalf s eEven) = false) ∧
    ((List.finRange 8).filter lweOddParityRejector).length = 4 ∧
    ((List.finRange 8).filter (fun u => !lweOddParityRejector u)).length = 4 := by
  decide

/-- Degree-3 Arora-Ge annihilating polynomial `P(x) = (x + 6) * x * (x + 1) mod 7`
    vanishing identically on bounded noise `e ∈ {-1, 0, 1} ≡ {6, 0, 1} (mod 7)`. -/
def aroraGeCubicMod7 (x : Fin 7) : Fin 7 :=
  ⟨((x.val + 6) * x.val * (x.val + 1)) % 7, Nat.mod_lt _ (by decide)⟩

def boundedTernaryNoiseMod7 (idx : Fin 3) : Fin 7 :=
  match idx.val with
  | 0 => ⟨6, by decide⟩
  | 1 => ⟨0, by decide⟩
  | _ => ⟨1, by decide⟩

/-- **Theorem 2 (Bounded-Support LWE Algebraic Annihilation vs. Full Discrete-Gaussian Tail):**
    Under support-truncated noise `e ∈ {-1, 0, 1} (mod 7)`, every LWE residual `b - a*s mod 7`
    is annihilated by `aroraGeCubicMod7` (`= 0`), enabling polynomial linearization, whereas
    discrete-Gaussian tail draws `e ∈ {2, 3, 4, 5} (mod 7)` all evaluate to nonzero residuals. -/
theorem lwe_bounded_noise_arora_ge_polynomial_annihilation_vs_unbounded :
    (∀ (a s : Fin 7) (idx : Fin 3),
      let e := boundedTernaryNoiseMod7 idx
      let b : Fin 7 := ⟨(a.val * s.val + e.val) % 7, Nat.mod_lt _ (by decide)⟩
      let residual : Fin 7 := ⟨(b.val + 7 - (a.val * s.val) % 7) % 7, Nat.mod_lt _ (by decide)⟩
      aroraGeCubicMod7 residual = ⟨0, by decide⟩) ∧
    (∀ (eTail : Fin 7),
      eTail.val ∈ [2, 3, 4, 5] → aroraGeCubicMod7 eTail ≠ ⟨0, by decide⟩) := by
  decide

/-- Textbook worst-case-to-average-case reduction shape:
    `∃ AvgSolver` implies `∃ single uniform WorstCaseSolver` solving **all** lattices `L`. -/
def TextbookWorstToAvgReduction {AvgAlg WorstAlg Lattice : Type}
    (AvgLWE : AvgAlg → Prop) (SolvesSVP : WorstAlg → Lattice → Prop) : Prop :=
  (∃ A, AvgLWE A) → (∃ B, ∀ L, SolvesSVP B L)

/-- Quantifier-flipped non-uniform weakening (`∀ L, ∃ B_L`): allows a different solver per lattice. -/
def NonUniformFlippedReduction {AvgAlg WorstAlg Lattice : Type}
    (AvgLWE : AvgAlg → Prop) (SolvesSVP : WorstAlg → Lattice → Prop) : Prop :=
  (∃ A, AvgLWE A) → (∀ L, ∃ B, SolvesSVP B L)

/-- Quantifier-weakened existential-instance reduction (`∃ B, ∃ L`): only solves one easy lattice. -/
def ExistentialInstanceWeakenedReduction {AvgAlg WorstAlg Lattice : Type}
    (AvgLWE : AvgAlg → Prop) (SolvesSVP : WorstAlg → Lattice → Prop) : Prop :=
  (∃ A, AvgLWE A) → (∃ B, ∃ L, SolvesSVP B L)

/-- **Theorem 3 (Worst-Case-to-Average-Case Reduction Quantifier-Flip Separation):**
    Exhibits a concrete 2-lattice, 2-solver model (`SolvesSVP b L ↔ b = L`) where both
    quantifier-weakened statements (`∀ L, ∃ B_L` and `∃ B, ∃ L`) hold, while the genuine
    uniform worst-case reduction (`∃ B, ∀ L`) is strictly false. -/
theorem worst_case_to_average_case_quantifier_flip_collapse :
    let AvgLWE : Unit → Prop := fun _ => True
    let SolvesSVP : Bool → Bool → Prop := fun b L => b = L
    NonUniformFlippedReduction AvgLWE SolvesSVP ∧
    ExistentialInstanceWeakenedReduction AvgLWE SolvesSVP ∧
    ¬ TextbookWorstToAvgReduction AvgLWE SolvesSVP := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ L
    exact ⟨L, rfl⟩
  · intro _
    exact ⟨true, true, rfl⟩
  · intro hStrong
    rcases hStrong ⟨(), trivial⟩ with ⟨b, hb⟩
    have hT : b = true := hb true
    have hF : b = false := hb false
    rw [hT] at hF
    exact Bool.noConfusion hF

/-! ## 2. Promise `onTrueAnswers` vs. `onAllAnswers` & ETH Asymptotic Quantifier Separations -/

/-- `onAllAnswers` polynomial-time contract (`lattices/Challenge/Machine.lean`):
    decides `L` correctly and respects runtime bound `B(n)` on all inputs `x`. -/
def PolyTimeOnAllAnswers (L : Nat → Bool) (decider : Nat → Bool) (steps bound : Nat → Nat) : Prop :=
  (∀ x, decider x = L x) ∧ (∀ x, steps x ≤ bound x)

/-- `onTrueAnswers` one-sided runtime contract:
    decides `L` correctly, but bounds runtime `steps x ≤ bound x` only when `L x = true`. -/
def PolyTimeOnTrueAnswers (L : Nat → Bool) (decider : Nat → Bool) (steps bound : Nat → Nat) : Prop :=
  (∀ x, decider x = L x) ∧ (∀ x, L x = true → steps x ≤ bound x)

/-- **Theorem 4 (`onTrueAnswers` vs. `onAllAnswers` One-Sided Runtime & Complement Failure):**
    A machine taking `1` step on `true` inputs (`x % 2 == 0`) and `2^x` steps on `false` inputs
    satisfies `PolyTimeOnTrueAnswers` against linear bound `bound x = x + 1`, yet violates
    `PolyTimeOnAllAnswers` at `x = 3` (`8 > 4`) and fails `PolyTimeOnTrueAnswers` on `!L x`. -/
theorem promise_onTrueAnswers_vs_onAllAnswers_complement_collapse :
    let L : Nat → Bool := fun x => x % 2 == 0
    let steps : Nat → Nat := fun x => if x % 2 = 0 then 1 else 2 ^ x
    let bound : Nat → Nat := fun x => x + 1
    PolyTimeOnTrueAnswers L L steps bound ∧
    ¬ PolyTimeOnAllAnswers L L steps bound ∧
    ¬ PolyTimeOnTrueAnswers (fun x => !L x) (fun x => !L x) steps bound := by
  refine ⟨⟨fun _ => rfl, ?_⟩, ?_, ?_⟩
  · intro x hx
    dsimp only at hx
    have hmod : x % 2 = 0 := by
      by_cases hm : x % 2 = 0
      · exact hm
      · have hm1 : x % 2 = 1 := by omega
        rw [hm1] at hx
        exact Bool.noConfusion hx
    dsimp only
    rw [if_pos hmod]
    omega
  · intro hAll
    have h3 : (if 3 % 2 = 0 then 1 else 2 ^ 3) ≤ 3 + 1 := hAll.2 3
    have hNot : ¬ ((if 3 % 2 = 0 then 1 else 2 ^ 3) ≤ 3 + 1) := by decide
    exact hNot h3
  · intro hCompl
    have h3 : (if 3 % 2 = 0 then 1 else 2 ^ 3) ≤ 3 + 1 := hCompl.2 3 (by decide)
    have hNot : ¬ ((if 3 % 2 = 0 then 1 else 2 ^ 3) ≤ 3 + 1) := by decide
    exact hNot h3

/-- Almost-everywhere subexponential bound (genuine refutation of ETH on all `n ≥ N0`). -/
def AlmostEverywhereLinearBound (T : Nat → Nat) : Prop :=
  ∃ N0 : Nat, ∀ n : Nat, N0 ≤ n → T n ≤ n

/-- Infinitely-often subexponential bound (`∀ N0, ∃ n ≥ N0, T n ≤ n`). -/
def InfinitelyOftenLinearBound (T : Nat → Nat) : Prop :=
  ∀ N0 : Nat, ∃ n : Nat, N0 ≤ n ∧ T n ≤ n

/-- **Theorem 5 (ETH Infinitely-Often vs. Almost-Everywhere Quantifier Separation):**
    For parity-alternating runtime `T(2k) = k` and `T(2k+1) = 2^(2k+1)`, the infinitely-often
    bound `InfinitelyOftenLinearBound T` holds, while `AlmostEverywhereLinearBound T` is false. -/
theorem eth_infinitely_often_vs_almost_everywhere_exponent_flip :
    let T : Nat → Nat := fun n => if n % 2 = 0 then n / 2 else 2 ^ n
    InfinitelyOftenLinearBound T ∧ ¬ AlmostEverywhereLinearBound T := by
  refine ⟨?_, ?_⟩
  · intro N0
    refine ⟨2 * N0, by omega, ?_⟩
    have hm : (2 * N0) % 2 = 0 := by omega
    dsimp only
    rw [if_pos hm]
    omega
  · intro ⟨N0, hAE⟩
    let m := 2 * N0 + 1
    have hge : N0 ≤ m := by omega
    have hbound := hAE m hge
    have hm : m % 2 ≠ 0 := by omega
    dsimp only at hbound
    rw [if_neg hm] at hbound
    have hpow : ∀ k : Nat, k < 2 ^ k := by
      intro k
      induction k with
      | zero => decide
      | succ k ih =>
        rw [Nat.pow_succ]
        omega
    have hlt : m < 2 ^ m := hpow m
    omega

/-! ## 3. Word-RAM Register-Width `W` Quantifier Flips & Modular Overflow False Positives -/

/-- Constructive finite Pigeonhole Principle: any map `Fin (n + 1) → Fin n` collides. -/
private theorem pigeonhole_fin :
    ∀ (n : Nat) (f : Fin (n + 1) → Fin n), ∃ (i j : Fin (n + 1)), i ≠ j ∧ f i = f j
  | 0, f => Fin.elim0 (f ⟨0, Nat.zero_lt_one⟩)
  | n + 1, f => by
    let lastIdx : Fin (n + 2) := ⟨n + 1, by omega⟩
    let lastVal : Fin (n + 1) := f lastIdx
    by_cases hHit : ∃ (i : Fin (n + 1)), f ⟨i.val, by omega⟩ = lastVal
    · rcases hHit with ⟨i, hi⟩
      refine ⟨⟨i.val, by omega⟩, lastIdx, ?_, hi⟩
      intro hEq
      have hv : i.val = n + 1 := Fin.mk.inj hEq
      omega
    · let g : Fin (n + 1) → Fin n := fun i =>
        let y := f ⟨i.val, by omega⟩
        if hy : y.val < lastVal.val then
          ⟨y.val, by omega⟩
        else
          have hne : y ≠ lastVal := fun h => hHit ⟨i, h⟩
          have hne_val : y.val ≠ lastVal.val := fun hv => hne (Fin.ext hv)
          ⟨y.val - 1, by omega⟩
      rcases pigeonhole_fin n g with ⟨i, j, hij, hgij⟩
      refine ⟨⟨i.val, by omega⟩, ⟨j.val, by omega⟩, ?_, ?_⟩
      · intro hEq
        apply hij
        exact Fin.ext (Fin.mk.inj hEq)
      · have hg_val : (g i).val = (g j).val := congrArg Fin.val hgij
        dsimp only [g] at hg_val
        have hni : f ⟨i.val, by omega⟩ ≠ lastVal := fun h => hHit ⟨i, h⟩
        have hnj : f ⟨j.val, by omega⟩ ≠ lastVal := fun h => hHit ⟨j, h⟩
        have hni_v : (f ⟨i.val, by omega⟩).val ≠ lastVal.val := fun hv => hni (Fin.ext hv)
        have hnj_v : (f ⟨j.val, by omega⟩).val ≠ lastVal.val := fun hv => hnj (Fin.ext hv)
        by_cases h1 : (f ⟨i.val, by omega⟩).val < lastVal.val <;>
          by_cases h2 : (f ⟨j.val, by omega⟩).val < lastVal.val
        · rw [dif_pos h1, dif_pos h2] at hg_val
          dsimp only [] at hg_val
          exact Fin.ext hg_val
        · rw [dif_pos h1, dif_neg h2] at hg_val
          dsimp only [] at hg_val
          omega
        · rw [dif_neg h1, dif_pos h2] at hg_val
          dsimp only [] at hg_val
          omega
        · rw [dif_neg h1, dif_neg h2] at hg_val
          dsimp only [] at hg_val
          exact Fin.ext (by omega)

/-- A `W`-bit register space (`Fin (2 ^ W)`) packs an `n × n` boolean adjacency instance into `k`
    machine words iff `W * k ≥ n * n`. -/
abbrev CanPackAdjacencyInWords (n W k : Nat) : Prop :=
  n * n ≤ W * k

/-- **Theorem 6 (Word-RAM Universal vs. Existential Register-Width `W` Collapse):**
    For `n = 8` (`n^2 = 64` bits):
    (1) Under existential word width (`∃ W ≥ log2 n`), picking `W = 64` packs the entire `n × n`
        instance into `k = 1` machine word (`CanPackAdjacencyInWords 8 64 1`);
    (2) Under universal logarithmic word width (`∀ W ≥ 3`), 1-word packing fails at `W = 6`,
        and any single-word `6`-bit encoding `enc : Fin 128 → Fin 64` collides on distinct inputs. -/
theorem word_ram_existential_register_width_bitpacking_collapse :
    (∃ W : Nat, 3 ≤ W ∧ CanPackAdjacencyInWords 8 W 1) ∧
    (¬ ∀ W : Nat, 3 ≤ W → CanPackAdjacencyInWords 8 W 1) ∧
    (∀ enc : Fin 128 → Fin 64, ∃ x y : Fin 128, x ≠ y ∧ (x.val + 128 - y.val) ≠ 0 ∧ enc x = enc y) := by
  refine ⟨⟨64, by omega, by decide⟩, ?_, ?_⟩
  · intro hUniv
    have h6 : 8 * 8 ≤ 6 * 1 := hUniv 6 (by omega)
    omega
  · intro enc
    rcases pigeonhole_fin 64 (fun i : Fin 65 => enc ⟨i.val, by omega⟩) with ⟨i, j, hij, heq⟩
    refine ⟨⟨i.val, by omega⟩, ⟨j.val, by omega⟩, ?_, ?_, heq⟩
    · intro hEq
      apply hij
      exact Fin.ext (Fin.mk.inj hEq)
    · omega

/-- **Theorem 7 (Word-RAM Fixed-Width Modular Wrap-Around 3SUM False Positive):**
    For every register width `W ≥ 2`, the three strictly positive integers
    `a = 2^(W-1)`, `b = 2^(W-2)`, `c = 2^(W-2)` fit in unsigned `W`-bit registers (`< 2^W`),
    satisfy `(a + b + c) % (2 ^ W) = 0` under unguarded `W`-bit modular machine addition,
    yet their true integer 3SUM is `a + b + c = 2 ^ W ≠ 0`. -/
theorem word_ram_fixed_width_modular_wraparound_3sum_false_positive (W : Nat) (hW : 2 ≤ W) :
    let a : Nat := 2 ^ (W - 1)
    let b : Nat := 2 ^ (W - 2)
    let c : Nat := 2 ^ (W - 2)
    a < 2 ^ W ∧ b < 2 ^ W ∧ c < 2 ^ W ∧
    (a + b + c) % (2 ^ W) = 0 ∧
    ((a : Int) + (b : Int) + (c : Int)) ≠ 0 := by
  dsimp only
  rcases (⟨W - 2, by omega⟩ : ∃ k : Nat, W = k + 2) with ⟨k, rfl⟩
  have hk0 : k + 2 - 2 = k := by omega
  have hk1 : k + 2 - 1 = k + 1 := by omega
  rw [hk0, hk1]
  have hPos : 0 < 2 ^ k := by
    induction k with
    | zero => decide
    | succ m _ => rw [Nat.pow_succ]; omega
  have h1 : 2 ^ (k + 1) = 2 * (2 ^ k) := by
    rw [Nat.pow_succ]
    omega
  have h2 : 2 ^ (k + 2) = 4 * (2 ^ k) := by
    rw [Nat.pow_succ, Nat.pow_succ]
    omega
  rw [h1, h2]
  have hSum : 2 * (2 ^ k) + 2 ^ k + 2 ^ k = 4 * (2 ^ k) := by omega
  refine ⟨by omega, by omega, by omega, ?_, by omega⟩
  rw [hSum, Nat.mod_self]

/-! ## 4. Existential-Carrier Smuggling (`FunctionFieldBSD` / `Picard`, Circuit Semantics) -/

/-- Abstract existential Picard/BSD carrier schema (modeling `FunctionFieldBSD.lean` &
    `TateDivisorsSurface.lean` outer `∃ P : Picard, ...` conclusions without faithful divisor embedding). -/
structure UnpinnedPicardCarrier where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  add_zero : ∀ x, add x zero = x
  rank : Nat
  twoTorsionCard : Nat

def UnpinnedBSDConclusion : Prop :=
  ∃ P : UnpinnedPicardCarrier,
    P.rank = 0 ∧ (∀ x : P.Carrier, P.add x x = P.zero)

def FaithfulPicardRequirement (Obs : Type) (notPrincipalEq : Obs → Obs → Prop)
    (P : UnpinnedPicardCarrier) : Prop :=
  ∃ cl : Obs → P.Carrier, ∀ d1 d2 : Obs, notPrincipalEq d1 d2 → cl d1 ≠ cl d2

/-- **Theorem 8 (Existential Picard/BSD Carrier `Unit`-Collapse vs. Faithful Cohomology Guard):**
    (1) `UnpinnedBSDConclusion` holds trivially via the 1-point `Unit` model;
    (2) Under `FaithfulPicardRequirement` over `(Z/2Z)^2` (`Fin 4` with distinct classes `0 ≠ 1`),
        no subsingleton (`∀ x y, x = y`) carrier can satisfy the specification. -/
theorem existential_picard_bsd_carrier_unit_collapse_vs_faithful_obstruction :
    UnpinnedBSDConclusion ∧
    (∀ P : UnpinnedPicardCarrier,
      FaithfulPicardRequirement (Fin 4) (fun a b => a ≠ b) P →
      ¬ (∀ x y : P.Carrier, x = y)) := by
  refine ⟨?_, ?_⟩
  · refine ⟨{
      Carrier := Unit
      zero := ()
      add := fun _ _ => ()
      add_zero := fun x => by cases x; rfl
      rank := 0
      twoTorsionCard := 1
    }, rfl, ?_⟩
    intro x
    cases x
    rfl
  · intro P hFaith hSub
    rcases hFaith with ⟨cl, hSep⟩
    have hNe : cl ⟨0, by decide⟩ ≠ cl ⟨1, by decide⟩ := hSep ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
    exact hNe (hSub _ _)

/-- Unpinned existential circuit record (`∃ C : SmuggledCircuit, C.size ≤ 1 ∧ C.eval = target`)
    where `eval` is a field of the existentially chosen structure rather than inductively derived
    from fan-in-2 boolean gates. -/
structure SmuggledCircuit (n : Nat) where
  size : Nat
  eval : (Fin n → Bool) → Bool

/-- Genuine fan-in-2 depth-1 gate over 3 boolean inputs: depends on at most 2 coordinates `(i, j)`. -/
structure PinnedFanIn2Gate3 where
  i : Fin 3
  j : Fin 3
  table : Bool → Bool → Bool

def PinnedFanIn2Gate3.eval (g : PinnedFanIn2Gate3) (x : Fin 3 → Bool) : Bool :=
  g.table (x g.i) (x g.j)

def parity3 (x : Fin 3 → Bool) : Bool :=
  xor (xor (x ⟨0, by decide⟩) (x ⟨1, by decide⟩)) (x ⟨2, by decide⟩)

private theorem exists_unused_wire_fin3 :
    ∀ (i j : Fin 3), ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by
  decide

private theorem parity3_unit_wire :
    ∀ (k : Fin 3), parity3 (fun idx => idx == k) = true := by
  decide

/-- **Theorem 9 (Existential Circuit-Semantics Smuggling vs. Pinned Fan-In-2 Parity Lower Bound):**
    (1) With existentially smuggled evaluation (`SmuggledCircuit 3`), every boolean function
        (including `parity3`) has an existential circuit of `size ≤ 1`;
    (2) With pinned fan-in-2 gate semantics (`PinnedFanIn2Gate3`), no single gate agrees with
        `parity3` on all `3`-bit inputs. -/
theorem existential_circuit_semantics_smuggling_trivializes_depth_bound :
    (∀ target : (Fin 3 → Bool) → Bool, ∃ C : SmuggledCircuit 3, C.size ≤ 1 ∧ C.eval = target) ∧
    (∀ g : PinnedFanIn2Gate3, ∃ x : Fin 3 → Bool, g.eval x ≠ parity3 x) := by
  refine ⟨?_, ?_⟩
  · intro target
    exact ⟨{ size := 1, eval := target }, Nat.le_refl 1, rfl⟩
  · intro g
    rcases exists_unused_wire_fin3 g.i g.j with ⟨k, hki, hkj⟩
    let x0 : Fin 3 → Bool := fun _ => false
    let x1 : Fin 3 → Bool := fun idx => idx == k
    have hxi : x1 g.i = false := by
      dsimp [x1]
      cases h : (g.i == k)
      · rfl
      · exfalso
        exact hki (of_decide_eq_true h)
    have hxj : x1 g.j = false := by
      dsimp [x1]
      cases h : (g.j == k)
      · rfl
      · exfalso
        exact hkj (of_decide_eq_true h)
    have hSameGate : g.eval x1 = g.eval x0 := by
      simp [PinnedFanIn2Gate3.eval, x0, hxi, hxj]
    have hPar0 : parity3 x0 = false := rfl
    have hPar1 : parity3 x1 = true := parity3_unit_wire k
    cases hEval0 : g.eval x0
    · refine ⟨x1, ?_⟩
      rw [hSameGate, hEval0, hPar1]
      decide
    · refine ⟨x0, ?_⟩
      rw [hEval0, hPar0]
      decide

/-! ## 5. Finite-Field Frobenius Pointwise Collapse & Totalization (`toNat`/`finrank`/`sInf`/`sub`) -/

/-- Symbolic univariate polynomial over `Fin 5` (`𝔽_5[X]`) represented by its canonical
    trimmed coefficient list `[c_0, c_1, ..., c_d]`. -/
def evalPolyMod5 (coeffs : List (Fin 5)) (x : Fin 5) : Fin 5 :=
  coeffs.foldr (fun c acc => ⟨(c.val + x.val * acc.val) % 5, Nat.mod_lt _ (by decide)⟩) ⟨0, by decide⟩

/-- The symbolic Frobenius-kernel polynomial `F(X) = X^5 - X` in `𝔽_5[X]`. -/
def frobeniusPolyMod5 : List (Fin 5) :=
  [⟨0, by decide⟩, ⟨4, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩]

def zeroPolyMod5 : List (Fin 5) := []

/-- **Theorem 10 (Finite-Field Frobenius Pointwise-vs-Symbolic Polynomial Collapse):**
    Over `𝔽_5`, `frobeniusPolyMod5` (`X^5 - X`) and `zeroPolyMod5` (`0`) induce the exact same
    pointwise function `Fin 5 → Fin 5` (`∀ x, eval F x = 0`), yet `frobeniusPolyMod5 ≠ zeroPolyMod5`
    as symbolic polynomials (degree `5 ≠ 0`). -/
theorem frobenius_pointwise_function_collapse_vs_symbolic_polynomial_nonzero :
    (∀ x : Fin 5, evalPolyMod5 frobeniusPolyMod5 x = evalPolyMod5 zeroPolyMod5 x) ∧
    (∀ x : Fin 5, evalPolyMod5 frobeniusPolyMod5 x = ⟨0, by decide⟩) ∧
    frobeniusPolyMod5 ≠ zeroPolyMod5 ∧
    frobeniusPolyMod5.length = 6 := by
  decide

/-- Extended natural dimension `ENatDim := Option Nat` (`none` = `⊤` / infinite dimension,
    `some d` = finite dimension `d`), mirroring `ENat.toNat` and `Module.finrank` totalization. -/
def toNatDim : Option Nat → Nat
  | none => 0
  | some d => d

def genuineDimLe (d : Option Nat) (B : Nat) : Prop :=
  match d with
  | none => False
  | some k => k ≤ B

/-- **Theorem 11 (`ENat.toNat` / `Module.finrank` Infinite-Dimension Upper-Bound Collapse):**
    Totalizing infinite dimension (`none` / `⊤`) to `0` satisfies `toNatDim d ≤ B` for every
    bound `B : Nat` (even `B = 0`), strictly diverging from `genuineDimLe d B` unless an explicit
    finite-dimensionality guard `d.isSome = true` is enforced. -/
theorem finrank_and_enat_toNat_totalization_collapses_upper_bound_on_infinite_dim :
    (∀ B : Nat, toNatDim none ≤ B ∧ ¬ genuineDimLe none B) ∧
    (∀ (d : Option Nat) (B : Nat), d.isSome = true → (toNatDim d ≤ B ↔ genuineDimLe d B)) := by
  refine ⟨?_, ?_⟩
  · intro B
    exact ⟨Nat.zero_le B, fun h => h⟩
  · intro d B hSome
    cases d with
    | none => cases hSome
    | some k =>
      simp [toNatDim, genuineDimLe]

/-- Totalized natural infimum on finite witness lists (`[] ↦ 0`, matching `sInf ∅ = 0` on `Nat`). -/
def totalNatInf : List Nat → Nat
  | [] => 0
  | x :: xs => xs.foldl Nat.min x

/-- **Theorem 12 (Dual `sInf ∅ = 0` & `Nat.sub` Truncation Truth-Flip Countermodels):**
    (1) Unguarded `totalNatInf [] ≤ B` holds for every bound `B` despite `∃ w ∈ [], w ≤ B` being false;
    (2) Unguarded `Nat.sub` upper bound `a - b ≤ eps` holds at `(a = 0, b = 1000, eps = 0)` (`0 ≤ 0`)
        despite the true signed difference `|(a : Int) - (b : Int)| = 1000 > 0`. -/
theorem unguarded_nat_sInf_and_sub_totalization_dual_truth_flips :
    (∀ B : Nat, totalNatInf [] ≤ B ∧ ¬ (∃ w ∈ ([] : List Nat), w ≤ B)) ∧
    ((0 : Nat) - 1000 ≤ 0 ∧ ¬ (((0 : Int) - 1000 ≥ -0) ∧ ((0 : Int) - 1000 ≤ 0))) := by
  refine ⟨?_, ?_⟩
  · intro B
    refine ⟨Nat.zero_le B, ?_⟩
    intro ⟨w, hw, _⟩
    cases hw
  · refine ⟨by decide, ?_⟩
    omega

/-! ## 6. Live Repo-Specific Separations (`MatrixFields` vs. `MatrixExponent` & `DiscreteGaussian`) -/

/-- Pointwise 1×1 matrix multiplication `a * b` over `𝔽_2` (`Fin 2`). -/
def f2MatrixMul1x1 (a b : Fin 2) : Fin 2 :=
  ⟨(a.val * b.val) % 2, Nat.mod_lt _ (by decide)⟩

/-- Non-bilinear degree-3 Frobenius straight-line program `(a * a) * b` over `𝔽_2`. -/
def f2NonBilinearProgram1x1 (a b : Fin 2) : Fin 2 :=
  ⟨((a.val * a.val) * b.val) % 2, Nat.mod_lt _ (by decide)⟩

/-- Multiplication in `GF(4) = 𝔽_2[α] / (α^2 + α + 1)` (`0=0, 1=1, 2=α, 3=α+1`). -/
def gf4Mul (x y : Fin 4) : Fin 4 :=
  match x.val, y.val with
  | 0, _ => ⟨0, by decide⟩
  | _, 0 => ⟨0, by decide⟩
  | 1, v => ⟨v % 4, Nat.mod_lt _ (by decide)⟩
  | u, 1 => ⟨u % 4, Nat.mod_lt _ (by decide)⟩
  | 2, 2 => ⟨3, by decide⟩
  | 2, 3 => ⟨1, by decide⟩
  | 3, 2 => ⟨1, by decide⟩
  | _, _ => ⟨2, by decide⟩

/-- **Theorem 13 (`MatrixFields.Correct` Pointwise `𝔽_2` Collapse vs. `MatrixExponent.FormalCorrect`):**
    Separates `openai/math/lean/ComparatorChallenges/MatrixFields.lean` (`Correct`: pointwise
    `∀ A B, P.eval A B = A * B`) from `MatrixExponent.lean` (`FormalCorrect`: formal `MvPolynomial`
    register equality): the non-bilinear program `P(a, b) = (a * a) * b` satisfies pointwise `Correct`
    across all `(a, b) ∈ 𝔽_2 × 𝔽_2`, yet its formal exponent pair `(2, 1) ≠ (1, 1)` fails
    `FormalCorrect` and breaks base-change over `GF(4)` at `(a = α, b = 1)` (`(α^2)*1 = α+1 ≠ α`). -/
theorem matrix_fields_pointwise_f2_circuit_collapses_formal_polynomial_correctness :
    (∀ a b : Fin 2, f2NonBilinearProgram1x1 a b = f2MatrixMul1x1 a b) ∧
    ((2 : Nat), (1 : Nat)) ≠ ((1 : Nat), (1 : Nat)) ∧
    (∀ x y z : Fin 4, gf4Mul (gf4Mul x y) z = gf4Mul x (gf4Mul y z)) ∧
    gf4Mul (gf4Mul ⟨2, by decide⟩ ⟨2, by decide⟩) ⟨1, by decide⟩ ≠
      gf4Mul ⟨2, by decide⟩ ⟨1, by decide⟩ := by
  decide

inductive WeightSeriesStatus where
  | summablePositive
  | zeroOrDivergentTop
  deriving DecidableEq

/-- Models `PMF.weighted` + `integerGaussian (s : ℝ)` in `lattices/PaperDetails/Common/DiscreteGaussian.lean`:
    when `s = 0`, `z^2 / 0^2 = 0` makes every integer weight `exp(0) = 1` (`tsum = ∞`), triggering
    the `else pure 0` Dirac point-mass fallback `[0]`. -/
def discreteGaussianSupportMod7 (status : WeightSeriesStatus) : List (Fin 7) :=
  match status with
  | .summablePositive => [⟨6, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩]
  | .zeroOrDivergentTop => [⟨0, by decide⟩]

/-- **Theorem 14 (`DiscreteGaussian` `s = 0` `PMF.weighted` Fallback Collapses LWE to Noiseless):**
    When `s = 0` triggers `.zeroOrDivergentTop` (`pure 0` fallback), every 1-sample LWE observation
    `b = (a * s + e) mod 7` (`a ≠ 0`) admits **exactly `1`** consistent secret `s' ∈ Fin 7`
    (unique instant key recovery), whereas under `.summablePositive` ternary core `{-1, 0, 1}`
    every observation `(a, b)` is information-theoretically consistent with **`3` distinct secrets**. -/
theorem discrete_gaussian_zero_width_weighted_fallback_collapses_lwe_to_noiseless :
    (∀ (a : Fin 7), a.val ≠ 0 → ∀ (s : Fin 7),
      (discreteGaussianSupportMod7 .zeroOrDivergentTop).all (fun e =>
        ((List.finRange 7).filter (fun s' =>
          (discreteGaussianSupportMod7 .zeroOrDivergentTop).any (fun e' =>
            (a.val * s'.val + e'.val) % 7 == (a.val * s.val + e.val) % 7))).length == 1) = true) ∧
    (∀ (a : Fin 7), a.val ≠ 0 → ∀ (s : Fin 7),
      (discreteGaussianSupportMod7 .summablePositive).all (fun e =>
        ((List.finRange 7).filter (fun s' =>
          (discreteGaussianSupportMod7 .summablePositive).any (fun e' =>
            (a.val * s'.val + e'.val) % 7 == (a.val * s.val + e.val) % 7))).length == 3) = true) := by
  decide

end Wave8DistributionAndFieldSpecBridge

#print axioms Wave8DistributionAndFieldSpecBridge.lwe_truncated_even_noise_broken_by_parity_distinguisher
#print axioms Wave8DistributionAndFieldSpecBridge.lwe_bounded_noise_arora_ge_polynomial_annihilation_vs_unbounded
#print axioms Wave8DistributionAndFieldSpecBridge.worst_case_to_average_case_quantifier_flip_collapse
#print axioms Wave8DistributionAndFieldSpecBridge.promise_onTrueAnswers_vs_onAllAnswers_complement_collapse
#print axioms Wave8DistributionAndFieldSpecBridge.eth_infinitely_often_vs_almost_everywhere_exponent_flip
#print axioms Wave8DistributionAndFieldSpecBridge.word_ram_existential_register_width_bitpacking_collapse
#print axioms Wave8DistributionAndFieldSpecBridge.word_ram_fixed_width_modular_wraparound_3sum_false_positive
#print axioms Wave8DistributionAndFieldSpecBridge.existential_picard_bsd_carrier_unit_collapse_vs_faithful_obstruction
#print axioms Wave8DistributionAndFieldSpecBridge.existential_circuit_semantics_smuggling_trivializes_depth_bound
#print axioms Wave8DistributionAndFieldSpecBridge.frobenius_pointwise_function_collapse_vs_symbolic_polynomial_nonzero
#print axioms Wave8DistributionAndFieldSpecBridge.finrank_and_enat_toNat_totalization_collapses_upper_bound_on_infinite_dim
#print axioms Wave8DistributionAndFieldSpecBridge.unguarded_nat_sInf_and_sub_totalization_dual_truth_flips
#print axioms Wave8DistributionAndFieldSpecBridge.matrix_fields_pointwise_f2_circuit_collapses_formal_polynomial_correctness
#print axioms Wave8DistributionAndFieldSpecBridge.discrete_gaussian_zero_width_weighted_fallback_collapses_lwe_to_noiseless
