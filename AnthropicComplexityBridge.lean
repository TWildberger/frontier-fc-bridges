module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Computability.TuringMachine.StackTuringMachine
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.BitVec

/-!
# Kernel Specification Audit & Bridges: `anthropics/formal-math/{vp-vnp, eth, 3sum-apsp}`
-/

@[expose] public section

open MvPolynomial Turing
open scoped NNReal ENNReal

namespace AnthropicVpVnp

universe u

def Computes {R : Type u} {V : Type} [CommSemiring R] (f : MvPolynomial V R) (s : ℕ) : Prop :=
  ∃ l : ℕ → MvPolynomial V R,
    (∀ k < s, (∃ v : V, l k = X v) ∨ (∃ a : R, l k = C a) ∨
      (∃ i < k, ∃ j < k, l k = l i + l j) ∨ (∃ i < k, ∃ j < k, l k = l i * l j)) ∧
    ∃ k < s, l k = f

def Approximates {F : Type u} {V : Type} [Field F] (f : MvPolynomial V F) (s : ℕ) : Prop :=
  ∃ q : MvPolynomial V (LaurentSeries F), Computes q s ∧
    ∀ (d : V →₀ ℕ) (i : ℤ), i ≤ 0 →
      (q.coeff d).coeff i = if i = 0 then f.coeff d else 0

structure Family (F : Type u) [CommSemiring F] where
  vars : ℕ → Type
  [fin : ∀ n, Fintype (vars n)]
  poly : ∀ n, MvPolynomial (vars n) F

attribute [instance] Family.fin

def VP (F : Type u) [CommSemiring F] : Set (Family F) :=
  {f | ∃ a : ℕ, ∀ n, Fintype.card (f.vars n) ≤ n ^ a + a ∧ (f.poly n).totalDegree ≤ n ^ a + a ∧
    Computes (f.poly n) (n ^ a + a)}

def VPBar (F : Type u) [Field F] : Set (Family F) :=
  {f | ∃ a : ℕ, ∀ n, Fintype.card (f.vars n) ≤ n ^ a + a ∧ (f.poly n).totalDegree ≤ n ^ a + a ∧
    Approximates (f.poly n) (n ^ a + a)}

def VNP (F : Type u) [CommSemiring F] : Set (Family F) :=
  {f | ∃ (r : ℕ → ℕ) (g : ∀ n, MvPolynomial (f.vars n ⊕ Fin (r n)) F),
    ({ vars := fun n => f.vars n ⊕ Fin (r n), poly := g } : Family F) ∈ VP F ∧
      ∀ n, f.poly n = ∑ e : Fin (r n) → Bool, aeval (Sum.elim X fun i => if e i then 1 else 0) (g n)}

def Separation : Prop := ∀ (F : Type u) [Field F], VP F ⊂ VNP F

def SeparationClosure : Prop := ∀ (F : Type u) [Field F], ¬ VNP F ⊆ VPBar F

def TextbookVP (F : Type u) [CommSemiring F] : Set (Family F) :=
  {f | ∃ p : Polynomial ℕ, ∀ n,
    Fintype.card (f.vars n) ≤ p.eval n ∧
    (f.poly n).totalDegree ≤ p.eval n ∧
    Computes (f.poly n) (p.eval n)}

lemma computes_mono {R : Type u} {V : Type} [CommSemiring R] {f : MvPolynomial V R}
    {s₁ s₂ : ℕ} (h : Computes f s₁) (hle : s₁ ≤ s₂) : Computes f s₂ := by
  rcases h with ⟨l, hl, k, hk, hfk⟩
  refine ⟨fun i => if i < s₁ then l i else C 0, ?_, k, lt_of_lt_of_le hk hle, ?_⟩
  · intro m hm
    by_cases hms : m < s₁
    · simp only [hms, ↓reduceIte]
      rcases hl m hms with ⟨v, hv⟩ | ⟨a, ha⟩ | ⟨i, hi, j, hj, hij⟩ | ⟨i, hi, j, hj, hij⟩
      · exact Or.inl ⟨v, hv⟩
      · exact Or.inr (Or.inl ⟨a, ha⟩)
      · refine Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, ?_⟩))
        simp [lt_trans hi hms, lt_trans hj hms, hij]
      · refine Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, ?_⟩))
        simp [lt_trans hi hms, lt_trans hj hms, hij]
    · simp only [hms, ↓reduceIte]
      exact Or.inr (Or.inl ⟨0, rfl⟩)
  · simp [hk, hfk]

lemma computes_map {R : Type u} {S : Type u} {V : Type} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) {f : MvPolynomial V R} {s : ℕ} (h : Computes f s) :
    Computes (MvPolynomial.map φ f) s := by
  rcases h with ⟨l, hl, k, hk, rfl⟩
  refine ⟨fun i => MvPolynomial.map φ (l i), ?_, k, hk, rfl⟩
  intro m hm
  rcases hl m hm with ⟨v, hv⟩ | ⟨a, ha⟩ | ⟨i, hi, j, hj, hij⟩ | ⟨i, hi, j, hj, hij⟩
  · exact Or.inl ⟨v, by simp [hv]⟩
  · exact Or.inr (Or.inl ⟨φ a, by simp [ha]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by simp [hij]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by simp [hij]⟩))

lemma computes_rename {R : Type u} {V W : Type} [CommSemiring R]
    (e : V → W) {f : MvPolynomial V R} {s : ℕ} (h : Computes f s) :
    Computes (MvPolynomial.rename e f) s := by
  rcases h with ⟨l, hl, k, hk, rfl⟩
  refine ⟨fun i => MvPolynomial.rename e (l i), ?_, k, hk, rfl⟩
  intro m hm
  rcases hl m hm with ⟨v, hv⟩ | ⟨a, ha⟩ | ⟨i, hi, j, hj, hij⟩ | ⟨i, hi, j, hj, hij⟩
  · exact Or.inl ⟨e v, by simp [hv]⟩
  · exact Or.inr (Or.inl ⟨a, by simp [ha]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by simp [hij]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by simp [hij]⟩))

lemma poly_le_pow_add (p : Polynomial ℕ) : ∃ a : ℕ, ∀ n : ℕ, p.eval n ≤ n ^ a + a := by
  classical
  let S : ℕ := ∑ i ∈ p.support, p.coeff i
  let D : ℕ := p.natDegree
  refine ⟨D + S + 1, fun n => ?_⟩
  have hSa : S ≤ D + S + 1 := by omega
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  rcases eq_or_ne n 0 with rfl | hn0
  · have h0 : ∑ i ∈ p.support, p.coeff i * 0 ^ i ≤ ∑ i ∈ p.support, p.coeff i * 1 := by
      refine Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ ?_
      rcases eq_or_ne i 0 with rfl | hi
      · simp
      · simp [zero_pow hi]
    have hsum1 : ∑ i ∈ p.support, p.coeff i * 1 = S := by simp [S]
    rw [hsum1] at h0
    exact le_trans h0 (le_trans hSa (Nat.le_add_left _ _))
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    rcases eq_or_lt_of_le hn1 with rfl | hn2
    · have h1 : ∑ i ∈ p.support, p.coeff i * 1 ^ i = S := by simp [S]
      rw [h1]
      exact le_trans hSa (Nat.le_add_left _ _)
    · have hsum_le : ∑ i ∈ p.support, p.coeff i * n ^ i ≤ ∑ i ∈ p.support, p.coeff i * n ^ D :=
        Finset.sum_le_sum fun i hi =>
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 (Polynomial.le_natDegree_of_mem_supp i hi))
      rw [← Finset.sum_mul] at hsum_le
      have hSn : S * n ^ D ≤ n ^ (D + S + 1) := by
        have hS2 : S ≤ 2 ^ S := Nat.le_of_lt Nat.lt_two_pow_self
        have h2n : 2 ^ S ≤ n ^ S := Nat.pow_le_pow_left hn2 S
        calc
          S * n ^ D ≤ n ^ S * n ^ D := Nat.mul_le_mul_right (n ^ D) (le_trans hS2 h2n)
          _ = n ^ (S + D) := (pow_add n S D).symm
          _ ≤ n ^ (D + S + 1) := Nat.pow_le_pow_right hn1 (by omega)
      exact le_trans hsum_le (le_trans hSn (Nat.le_add_right _ _))

/-- **Bridge 1:** Anthropic's `VP F` (`n ^ a + a`) equals textbook `Polynomial ℕ`-bounded `VP`. -/
theorem vp_eq_textbookVP (F : Type u) [CommSemiring F] : VP F = TextbookVP F := by
  ext f
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨Polynomial.X ^ a + Polynomial.C a, fun n => ?_⟩
    simpa [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      using ha n
  · rintro ⟨p, hp⟩
    rcases poly_le_pow_add p with ⟨a, ha⟩
    refine ⟨a, fun n => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hp n
    exact ⟨le_trans h1 (ha n), le_trans h2 (ha n), computes_mono h3 (ha n)⟩

lemma computes_imp_approximates {F : Type u} {V : Type} [Field F]
    {f : MvPolynomial V F} {s : ℕ} (h : Computes f s) : Approximates f s := by
  let φ : F →+* HahnSeries ℤ F := HahnSeries.C
  refine ⟨MvPolynomial.map φ f, computes_map φ h, ?_⟩
  intro d i _hi
  change (φ (f.coeff d)).coeff i = if i = 0 then f.coeff d else 0
  dsimp [φ]
  rw [HahnSeries.C_apply]
  by_cases hi0 : i = 0
  · subst hi0
    exact HahnSeries.coeff_single_same 0 (f.coeff d)
  · simp [HahnSeries.coeff_single_of_ne hi0, hi0]

/-- **Bridge 2:** `VP F ⊆ VPBar F` holds unconditionally. -/
theorem vp_subset_vpBar (F : Type u) [Field F] : VP F ⊆ VPBar F := by
  rintro f ⟨a, ha⟩
  refine ⟨a, fun n => ?_⟩
  obtain ⟨h1, h2, h3⟩ := ha n
  exact ⟨h1, h2, computes_imp_approximates h3⟩

/-- **Bridge 3:** `VP F ⊆ VNP F` holds unconditionally (`r n = 0` auxiliary sum bits). -/
theorem vp_subset_vnp (F : Type u) [CommSemiring F] : VP F ⊆ VNP F := by
  rintro f ⟨a, ha⟩
  let g : ∀ n, MvPolynomial (f.vars n ⊕ Fin 0) F :=
    fun n => MvPolynomial.rename Sum.inl (f.poly n)
  refine ⟨fun _ => 0, g, ⟨a, fun n => ?_⟩, fun n => ?_⟩
  · obtain ⟨hcard, hdeg, hcomp⟩ := ha n
    refine ⟨?_, le_trans (MvPolynomial.totalDegree_rename_le Sum.inl (f.poly n)) hdeg,
      computes_rename Sum.inl hcomp⟩
    simpa [Fintype.card_sum] using hcard
  · simp only [Finset.univ_unique, Finset.sum_singleton, aeval_eq_bind₁]
    dsimp [g]
    rw [MvPolynomial.bind₁_rename]
    simp [Sum.elim_comp_inl, MvPolynomial.bind₁_X_left]

/-- **Bridge 4:** `SeparationClosure` unconditionally implies `Separation`. -/
theorem separationClosure_imp_separation (h : SeparationClosure.{u}) : Separation.{u} := by
  intro F _
  refine ⟨vp_subset_vnp F, ?_⟩
  intro hsub
  exact h F (Set.Subset.trans hsub (vp_subset_vpBar F))

end AnthropicVpVnp

namespace AnthropicETH

abbrev Lit (n : ℕ) : Type := Fin n × Bool
abbrev CNF (n : ℕ) : Type := List (List (Lit n))

def IsKCNF (k : ℕ) {n : ℕ} (φ : CNF n) : Prop := (∀ C ∈ φ, C.length ≤ k) ∧ φ.Nodup

def slot {n : ℕ} : Option (Lit n) → ℕ
  | none => 0
  | some l => 2 * l.1.val + 1 + l.2.toNat

def Satisfiable {n : ℕ} (φ : CNF n) : Prop := ∃ a : Fin n → Bool, ∀ C ∈ φ, ∃ l ∈ C, a l.1 = l.2

def encClauses (k : ℕ) {n : ℕ} (φ : CNF n) : List Bool :=
  List.replicate n true ++ false :: φ.flatMap fun C => (List.range k).flatMap fun j =>
    (List.range (Nat.log2 (2 * n) + 1)).map (slot C[j]?).testBit

def DecidesKSat (k : ℕ) (M : TM2ComputableAux Bool Bool) (t : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (φ : CNF n), IsKCNF k φ → ∃ b : Bool, (b = true ↔ Satisfiable φ) ∧
    Nonempty (TM2OutputsInTime M.tm ((encClauses k φ).map M.inputAlphabet.invFun)
      (some ([b].map M.outputAlphabet.invFun)) (t n))

def InTime (k : ℕ) (δ : ℝ≥0) : Prop :=
  ∃ (M : TM2ComputableAux Bool Bool) (c : ℕ), (∀ i, Finite (M.tm.Γ i)) ∧
    DecidesKSat k M fun n => ⌊(c : ℝ) * (2 : ℝ) ^ ((δ : ℝ) * n)⌋₊

noncomputable def s (k : ℕ) : ℝ≥0∞ := ⨅ (δ : ℝ≥0) (_ : InTime k δ), (δ : ℝ≥0∞)

def ETH : Prop := 0 < s 3
def ETHIsFalse : Prop := ¬ ETH

lemma inTime_mono {k : ℕ} {δ₁ δ₂ : ℝ≥0} (h : InTime k δ₁) (hle : δ₁ ≤ δ₂) : InTime k δ₂ := by
  rcases h with ⟨M, c, hfin, hdec⟩
  refine ⟨M, c, hfin, fun n φ hφ => ?_⟩
  rcases hdec n φ hφ with ⟨b, hb, ⟨hout⟩⟩
  refine ⟨b, hb, ⟨?_⟩⟩
  have hsteps : ⌊(c : ℝ) * (2 : ℝ) ^ ((δ₁ : ℝ) * n)⌋₊ ≤ ⌊(c : ℝ) * (2 : ℝ) ^ ((δ₂ : ℝ) * n)⌋₊ := by
    apply Nat.floor_mono
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg c)
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hle) (Nat.cast_nonneg n)
  exact ⟨hout.toEvalsTo, le_trans hout.steps_le_m hsteps⟩

/-- **Bridge 5:** `ETHIsFalse` (`¬ (0 < s 3)`) ↔ `∀ δ : ℝ≥0, 0 < δ → InTime 3 δ`. -/
theorem ethIsFalse_iff_forall_pos_inTime :
    ETHIsFalse ↔ ∀ δ : ℝ≥0, 0 < δ → InTime 3 δ := by
  unfold ETHIsFalse ETH s
  rw [not_lt, nonpos_iff_eq_zero]
  constructor
  · intro hs δ hδ
    have hlt : (⨅ (δ' : ℝ≥0) (_ : InTime 3 δ'), (δ' : ℝ≥0∞)) < (δ : ℝ≥0∞) := by
      rw [hs]
      exact ENNReal.coe_pos.mpr hδ
    rw [iInf_lt_iff] at hlt
    rcases hlt with ⟨δ', hlt'⟩
    rw [iInf_lt_iff] at hlt'
    rcases hlt' with ⟨hIn, hδ'⟩
    exact inTime_mono hIn (ENNReal.coe_le_coe.mp hδ'.le)
  · intro hall
    by_contra hne
    set val := ⨅ (δ' : ℝ≥0) (_ : InTime 3 δ'), (δ' : ℝ≥0∞)
    by_cases htop : val = ⊤
    · have h1 : val ≤ (1 : ℝ≥0) := iInf₂_le 1 (hall 1 zero_lt_one)
      rw [htop] at h1
      exact absurd h1 (by simp)
    · lift val to ℝ≥0 using htop with r hr
      have hr_pos : 0 < r := by
        apply pos_iff_ne_zero.mpr
        intro hr0
        exact hne (by simp [hr0])
      have hhalf_pos : (0 : ℝ≥0) < r / 2 := half_pos hr_pos
      have hle : (r : ℝ≥0∞) ≤ ((r / 2 : ℝ≥0) : ℝ≥0∞) := by
        rw [hr]
        exact iInf₂_le (r / 2) (hall (r / 2) hhalf_pos)
      have hle' : r ≤ r / 2 := ENNReal.coe_le_coe.mp hle
      exact not_lt_of_ge hle' (NNReal.half_lt_self hr_pos.ne')

/-- **Bridge 6:** Clause deduplication via `List.dedup` produces a valid `IsKCNF k` preserving
`Satisfiable`. -/
theorem dedup_isKCNF_and_satisfiable {k n : ℕ} (φ : CNF n) (hlen : ∀ C ∈ φ, C.length ≤ k) :
    IsKCNF k φ.dedup ∧ (Satisfiable φ.dedup ↔ Satisfiable φ) ∧ φ.dedup.length ≤ φ.length := by
  refine ⟨⟨fun C hC => hlen C (List.mem_dedup.mp hC), List.nodup_dedup φ⟩, ?_,
    List.Sublist.length_le (List.dedup_sublist φ)⟩
  unfold Satisfiable
  simp only [List.mem_dedup]

end AnthropicETH

namespace AnthropicWordRAM

inductive Instr where
  | one (i : Int)
  | add (i j k : Int)
  | sub (i j k : Int)
  | mul (i j k : Int)
  | load (i j : Int)
  | store (i j : Int)
  | bltz (i : Int) (l : Nat)
  | accept
  | reject
  deriving DecidableEq

def exec {W : Nat} (P : List Instr) : (t pc : Nat) → (m : Int → BitVec W) → Option (Bool × (Int → BitVec W))
  | 0, _, _ => none
  | t + 1, pc, m =>
    let write (i : Int) (v : BitVec W) := exec P t (pc + 1) fun x => if x = i then v else m x
    match P.getD pc .reject with
    | .one i => write i 1
    | .add i j k => write i (m j + m k)
    | .sub i j k => write i (m j - m k)
    | .mul i j k => write i (m j * m k)
    | .load i j => write i (m (m j).toInt)
    | .store i j => write (m i).toInt (m j)
    | .bltz i l => exec P t (if (m i).toInt < 0 then l else pc + 1) m
    | .accept => some (true, m)
    | .reject => some (false, m)

theorem wordRam_unit_cost_mul_arbitrary_width (W : ℕ) (m : Int → BitVec W) :
    ∃ m', exec [Instr.mul 3 1 2, Instr.accept] 2 0 m = some (true, m') ∧ m' 3 = m 1 * m 2 :=
  ⟨fun x => if x = 3 then m 1 * m 2 else m x, rfl, by simp⟩

theorem wordRam_direct_negative_cell_address (m : Int → BitVec 1) :
    ∃ m', exec [Instr.one (-1000), Instr.accept] 2 0 m = some (true, m') ∧ m' (-1000) = 1 :=
  ⟨fun x => if x = -1000 then 1 else m x, rfl, by simp⟩

/-!
## Word-RAM Width-Quantifier Specification Theorems (`3sum-apsp` / `EndStatement.lean`):
1. **Universal-Width (`∀ W ≥ b(⌊log₂ n⌋ + 1)`) Exact Specialization:**
   `EndStatement.Problem.SolvedInTime` universally quantifies `W` *after* fixing `(P, b, T)` and `(n, x)`,
   yielding the one-way chain `SolvedInTime ⟹ SolvedInExactLogWidth ⟹ SolvedInTimeExistsW`
   (`solvedInTime_imp_solvedInExactLogWidth`, `solvedInExactLogWidth_imp_solvedInTimeExistsW`) with
   identical program `P` and step budget `T(n)` at the pinned endpoint `W = b(⌊log₂ n⌋ + 1)` in the same
   `exec` semantics; enlarging the slope to `b' = max b (progMaxAddrAbs P + 2) ≥ 2` ensures `W = Θ(log n)`
   while bounding every static literal `Int` register in `P` inside one signed `W`-bit word
   (`solvedInTime_imp_wordBoundedStaticAddresses`).
2. **Existential-Width (`∃ W ≥ b(⌊log₂ n⌋ + 1)`) Constructive `BinarySubsetSum` Algorithm:**
   Replacing `∀ W ≥ b(⌊log₂ n⌋ + 1)` by `∃ W ≥ b(⌊log₂ n⌋ + 1)` (`Problem.SolvedInTimeExistsW`) admits
   one fixed 59-instruction, store-free `Instr` program (`subsetSumProg`, slope `b = 3`) deciding
   `BinarySubsetSum` within explicit unit-cost step budget `T(n) = 10n² + 36n + 30 = O(n²)` (`O(N + 1)`
   in the `N = n² + n` `{0,1}` payload cells) via two's-complement generating-polynomial modular
   truncation at instance-dependent width `W = (3n + 6)(S + 1)` (`subsetSum_twoComplement_wrap_iff`,
   `binarySubsetSum_solvedInTimeExistsW`).
-/

def loadWords (W : Nat) (ws : List Int) : Int → BitVec W :=
  fun a => if a < 0 then 0 else BitVec.ofInt W (ws.getD a.toNat 0)

def BigO (T : Nat → Nat) (r : Rat) : Prop :=
  ∃ K : Nat, ∀ n ≥ 2, T n ^ r.den ≤ K * n ^ r.num.toNat

structure Problem where
  Instance : Nat → Type
  input {n : Nat} : Instance n → List Int
  yes {n : Nat} : Instance n → Prop := fun _ => True
  output {n : Nat} : Instance n → (Nat → Int) → Prop := fun _ _ => True

def Problem.SolvedBy (Q : Problem) {n : Nat} (x : Q.Instance n) (P : List Instr) (W t : Nat) : Prop :=
  ∃ verdict m, exec P t 0 (loadWords W ((n : Int) :: Q.input x)) = some (verdict, m) ∧
    (verdict = true ↔ Q.yes x) ∧ Q.output x fun a => (m (1 + (Q.input x).length + a : Nat)).toInt

def Problem.SolvedInTime (Q : Problem) (r : Rat) : Prop :=
  ∀ κ : Nat, ∃ (P : List Instr) (b : Nat) (T : Nat → Nat), BigO T r ∧
    ∀ (n : Nat) (x : Q.Instance n), (∀ a ∈ Q.input x, a.natAbs ≤ n ^ κ) → ∀ W ≥ b * (Nat.log2 n + 1),
      Q.SolvedBy x P W (T n)

def Problem.SolvedInExactLogWidth (Q : Problem) (r : Rat) : Prop :=
  ∀ κ : Nat, ∃ (P : List Instr) (b : Nat) (T : Nat → Nat), BigO T r ∧
    ∀ (n : Nat) (x : Q.Instance n), (∀ a ∈ Q.input x, a.natAbs ≤ n ^ κ) →
      Q.SolvedBy x P (b * (Nat.log2 n + 1)) (T n)

def Problem.SolvedInTimeExistsW (Q : Problem) (r : Rat) : Prop :=
  ∀ κ : Nat, ∃ (P : List Instr) (b : Nat) (T : Nat → Nat), BigO T r ∧
    ∀ (n : Nat) (x : Q.Instance n), (∀ a ∈ Q.input x, a.natAbs ≤ n ^ κ) → ∃ W ≥ b * (Nat.log2 n + 1),
      Q.SolvedBy x P W (T n)

/-- **Bridge 7 (Universal-Width Exact Specialization):** `EndStatement.Problem.SolvedInTime`
(`∀ W ≥ b(⌊log₂ n⌋+1)`) specializes with identical program `P` and step budget `T(n)` to the pinned
endpoint `W = b(⌊log₂ n⌋ + 1)` in the same `exec` semantics. -/
theorem solvedInTime_imp_solvedInExactLogWidth {Q : Problem} {r : Rat}
    (h : Q.SolvedInTime r) : Q.SolvedInExactLogWidth r := by
  intro κ
  rcases h κ with ⟨P, b, T, hO, hS⟩
  exact ⟨P, b, T, hO, fun n x hx => hS n x hx (b * (Nat.log2 n + 1)) (Nat.le_refl _)⟩

theorem solvedInExactLogWidth_imp_solvedInTimeExistsW {Q : Problem} {r : Rat}
    (h : Q.SolvedInExactLogWidth r) : Q.SolvedInTimeExistsW r := by
  intro κ
  rcases h κ with ⟨P, b, T, hO, hS⟩
  exact ⟨P, b, T, hO, fun n x hx => ⟨b * (Nat.log2 n + 1), Nat.le_refl _, hS n x hx⟩⟩

def Instr.maxAddrAbs : Instr → Nat
  | .one i => i.natAbs
  | .add i j k | .sub i j k | .mul i j k => max i.natAbs (max j.natAbs k.natAbs)
  | .load i j | .store i j => max i.natAbs j.natAbs
  | .bltz i _ => i.natAbs
  | .accept | .reject => 0

def progMaxAddrAbs : List Instr → Nat
  | [] => 0
  | ins :: rest => max ins.maxAddrAbs (progMaxAddrAbs rest)

def SignedWordFits (W : Nat) (i : Int) : Prop :=
  -(2 ^ (W - 1) : Int) ≤ i ∧ i < (2 ^ (W - 1) : Int)

def Instr.AddrsFitSignedWord (W : Nat) : Instr → Prop
  | .one i => SignedWordFits W i
  | .add i j k | .sub i j k | .mul i j k =>
      SignedWordFits W i ∧ SignedWordFits W j ∧ SignedWordFits W k
  | .load i j | .store i j => SignedWordFits W i ∧ SignedWordFits W j
  | .bltz i _ => SignedWordFits W i
  | .accept | .reject => True

private lemma signedWordFits_of_natAbs_le {W M : Nat} {i : Int}
    (hi : i.natAbs ≤ M) (hW : M + 2 ≤ W) : SignedWordFits W i := by
  have hlt1 : M < 2 ^ M := Nat.lt_two_pow_self
  have hle2 : 2 ^ M ≤ 2 ^ (W - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hlt : i.natAbs < 2 ^ (W - 1) := lt_of_le_of_lt hi (lt_of_lt_of_le hlt1 hle2)
  have hltZ : (i.natAbs : Int) < (2 ^ (W - 1) : Int) := by exact_mod_cast hlt
  unfold SignedWordFits
  omega

private lemma instr_addrsFitSignedWord_of_le {W M : Nat} {ins : Instr}
    (hins : ins.maxAddrAbs ≤ M) (hW : M + 2 ≤ W) : ins.AddrsFitSignedWord W := by
  cases ins with
  | one i =>
    exact signedWordFits_of_natAbs_le hins hW
  | add i j k | sub i j k | mul i j k =>
    simp only [Instr.maxAddrAbs, Nat.max_le] at hins
    exact ⟨signedWordFits_of_natAbs_le hins.1 hW,
      signedWordFits_of_natAbs_le hins.2.1 hW,
      signedWordFits_of_natAbs_le hins.2.2 hW⟩
  | load i j | store i j =>
    simp only [Instr.maxAddrAbs, Nat.max_le] at hins
    exact ⟨signedWordFits_of_natAbs_le hins.1 hW, signedWordFits_of_natAbs_le hins.2 hW⟩
  | bltz i _ =>
    exact signedWordFits_of_natAbs_le hins hW
  | accept | reject =>
    trivial

private lemma mem_progMaxAddrAbs_le {P : List Instr} {ins : Instr} (h : ins ∈ P) :
    ins.maxAddrAbs ≤ progMaxAddrAbs P := by
  induction P with
  | nil => cases h
  | cons hd tl ih =>
    simp only [List.mem_cons] at h
    rcases h with rfl | htl
    · exact Nat.le_max_left _ _
    · exact le_trans (ih htl) (Nat.le_max_right _ _)

/-- **Bridge 8 (Static-Address Word Normalization):** Under `Problem.SolvedInTime`, increasing the
constant word-size slope `b` to `b' = max b (progMaxAddrAbs P + 2)` preserves the exact running-time
bound `T(n) = O(n^r)` at `W = b'(⌊log₂ n⌋ + 1) = Θ(log n)` while guaranteeing that every static
literal `Int` cell operand in `P` fits inside one signed `W`-bit machine word. -/
theorem solvedInTime_imp_wordBoundedStaticAddresses {Q : Problem} {r : Rat}
    (h : Q.SolvedInTime r) :
    ∀ κ : Nat, ∃ (P : List Instr) (b' : Nat) (T : Nat → Nat), BigO T r ∧ 1 ≤ b' ∧
      (∀ (n : Nat), ∀ ins ∈ P, ins.AddrsFitSignedWord (b' * (Nat.log2 n + 1))) ∧
      ∀ (n : Nat) (x : Q.Instance n), (∀ a ∈ Q.input x, a.natAbs ≤ n ^ κ) →
        Q.SolvedBy x P (b' * (Nat.log2 n + 1)) (T n) := by
  intro κ
  rcases h κ with ⟨P, b, T, hO, hS⟩
  let b' : Nat := max b (progMaxAddrAbs P + 2)
  have hb1 : 1 ≤ b' := le_trans (by omega : 1 ≤ progMaxAddrAbs P + 2) (Nat.le_max_right _ _)
  refine ⟨P, b', T, hO, hb1, ?_, ?_⟩
  · intro n ins hins
    have hM : progMaxAddrAbs P + 2 ≤ b' * (Nat.log2 n + 1) := by
      calc
        progMaxAddrAbs P + 2 ≤ b' := Nat.le_max_right _ _
        _ = b' * 1 := (Nat.mul_one b').symm
        _ ≤ b' * (Nat.log2 n + 1) := Nat.mul_le_mul_left b' (by omega)
    exact instr_addrsFitSignedWord_of_le (mem_progMaxAddrAbs_le hins) hM
  · intro n x hx
    have hbb : b * (Nat.log2 n + 1) ≤ b' * (Nat.log2 n + 1) :=
      Nat.mul_le_mul_right _ (Nat.le_max_left _ _)
    exact hS n x hx (b' * (Nat.log2 n + 1)) hbb

/-! ### Generating-Polynomial Modular Truncation & Two's-Complement `SubsetSum` Collapse -/

def hornerBits (acc : Nat) : List Bool → Nat
  | [] => acc
  | b :: bs => hornerBits (2 * acc + if b then 1 else 0) bs

def sublists {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => sublists xs ++ (sublists xs).map (fun l => x :: l)

private lemma sublists_length {α : Type} (xs : List α) :
    (sublists xs).length = 2 ^ xs.length := by
  induction xs with
  | nil => simp [sublists]
  | cons x xs ih =>
    simp only [sublists, List.length_append, List.length_map, List.length_cons, ih, Nat.pow_succ]
    omega

private lemma list_mul_sum (c : Nat) (L : List Nat) :
    c * L.sum = (L.map (fun x => c * x)).sum := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.sum_cons, List.map_cons, Nat.mul_add, ih]

theorem subsetSum_generatingPoly_expansion (B : Nat) (ws : List Nat) :
    (ws.map (fun w => 1 + B ^ w)).prod = ((sublists ws).map (fun sub => B ^ sub.sum)).sum := by
  induction ws with
  | nil => simp [sublists]
  | cons w ws ih =>
    simp only [List.map_cons, List.prod_cons, ih, sublists, List.map_append, List.sum_append,
      List.map_map]
    rw [Nat.add_mul, one_mul, list_mul_sum, List.map_map]
    congr 1
    refine congrArg List.sum (List.map_congr_left fun sub _ => ?_)
    simp [Function.comp, List.sum_cons, Nat.pow_add]

private def lowSum (B S : Nat) (exps : List Nat) : Nat :=
  ((exps.filter (fun e => decide (e ≤ S))).map (fun e => B ^ e)).sum

private def strictLowSum (B S : Nat) (exps : List Nat) : Nat :=
  ((exps.filter (fun e => decide (e < S))).map (fun e => B ^ e)).sum

private def eqCount (S : Nat) (exps : List Nat) : Nat :=
  (exps.filter (fun e => decide (e = S))).length

private lemma sum_pow_mod_eq_lowSum_mod (B S : Nat) (exps : List Nat) :
    ((exps.map (fun e => B ^ e)).sum) % (B ^ (S + 1)) = (lowSum B S exps) % (B ^ (S + 1)) := by
  induction exps with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons, lowSum, List.filter_cons]
    by_cases hle : e ≤ S
    · simp only [decide_eq_true hle, ↓reduceIte, List.map_cons, List.sum_cons]
      rw [Nat.add_mod, ih, ← Nat.add_mod]
      rfl
    · simp only [decide_eq_false hle]
      have hgt : S + 1 ≤ e := by omega
      have hdvd : B ^ (S + 1) ∣ B ^ e := Nat.pow_dvd_pow B hgt
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, zero_add, Nat.mod_mod]
      exact ih

private lemma lowSum_eq_strictLowSum_add_eqCount (B S : Nat) (exps : List Nat) :
    lowSum B S exps = strictLowSum B S exps + eqCount S exps * B ^ S := by
  induction exps with
  | nil => simp [lowSum, strictLowSum, eqCount]
  | cons e es ih =>
    simp only [lowSum, strictLowSum, eqCount, List.filter_cons]
    by_cases hlt : e < S
    · have hle : e ≤ S := Nat.le_of_lt hlt
      have hne : ¬ (e = S) := Nat.ne_of_lt hlt
      simp only [decide_eq_true hle, decide_eq_true hlt, decide_eq_false hne,
        Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
      change B ^ e + lowSum B S es = (B ^ e + strictLowSum B S es) + eqCount S es * B ^ S
      omega
    · by_cases heq : e = S
      · subst heq
        have hle : e ≤ e := Nat.le_refl e
        have hnlt : ¬ (e < e) := Nat.lt_irrefl e
        simp only [decide_eq_true hle, decide_eq_false hnlt, decide_true,
          Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, List.length_cons]
        change B ^ e + lowSum B e es = strictLowSum B e es + (eqCount e es + 1) * B ^ e
        rw [Nat.add_mul, one_mul]
        omega
      · have hnle : ¬ (e ≤ S) := by omega
        simp only [decide_eq_false hnle, decide_eq_false hlt, decide_eq_false heq,
          Bool.false_eq_true, ↓reduceIte]
        exact ih

private lemma list_sum_map_le_length_mul {α : Type} (L : List α) (f : α → Nat) (M : Nat)
    (hf : ∀ x ∈ L, f x ≤ M) : (L.map f).sum ≤ L.length * M := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 : f hd ≤ M := hf hd (List.mem_cons_self ..)
    have h2 : (tl.map f).sum ≤ tl.length * M :=
      ih fun x hx => hf x (List.mem_cons_of_mem hd hx)
    rw [Nat.add_mul, one_mul]
    omega

private lemma strictLowSum_lt_pow (B S : Nat) (exps : List Nat)
    (hB : (exps.filter (fun e => decide (e < S))).length < B) :
    strictLowSum B S exps < B ^ S := by
  rcases S with _ | S'
  · have hnil : exps.filter (fun e => decide (e < 0)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro e _
      simp
    rw [strictLowSum, hnil]
    simp
  · have hBpos : 1 ≤ B := by omega
    have hle : strictLowSum B (S' + 1) exps ≤
        (exps.filter (fun e => decide (e < S' + 1))).length * B ^ S' := by
      refine list_sum_map_le_length_mul _ _ _ fun e he => ?_
      rw [List.mem_filter] at he
      have hlt : e < S' + 1 := of_decide_eq_true he.2
      exact Nat.pow_le_pow_right hBpos (by omega)
    have hmul : (exps.filter (fun e => decide (e < S' + 1))).length * B ^ S' < B * B ^ S' :=
      Nat.mul_lt_mul_of_pos_right hB (Nat.pow_pos hBpos)
    calc
      strictLowSum B (S' + 1) exps ≤
          (exps.filter (fun e => decide (e < S' + 1))).length * B ^ S' := hle
      _ < B * B ^ S' := hmul
      _ = B ^ (S' + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

private lemma eqCount_pos_iff_mem (S : Nat) (exps : List Nat) :
    0 < eqCount S exps ↔ S ∈ exps := by
  unfold eqCount
  rw [List.length_pos_iff_exists_mem]
  constructor
  · rintro ⟨x, hx⟩
    rw [List.mem_filter] at hx
    have hxs : x = S := of_decide_eq_true hx.2
    exact hxs ▸ hx.1
  · intro hS
    exact ⟨S, List.mem_filter.mpr ⟨hS, decide_eq_true rfl⟩⟩

private lemma bitvec_toInt_eq_of_two_mul_lt {W : Nat} (v : BitVec W)
    (h : 2 * v.toNat < 2 ^ W) : v.toInt = (v.toNat : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]
  simp [h]

private lemma bitvec_toInt_eq_sub_of_le_two_mul {W : Nat} (v : BitVec W)
    (h : 2 ^ W ≤ 2 * v.toNat) : v.toInt = (v.toNat : Int) - ((2 ^ W : Nat) : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]
  have hnot : ¬ (2 * v.toNat < 2 ^ W) := by omega
  simp [hnot, Nat.cast_pow]

private lemma two_mul_pow_sub_one {W : Nat} (hW : 1 ≤ W) :
    2 * 2 ^ (W - 1) = 2 ^ W := by
  rcases W with _ | W'
  · omega
  · simp [Nat.pow_succ, Nat.mul_comm]

private lemma ofNat_sub_toInt_lt_zero_iff {W a b : Nat} (hW : 1 ≤ W)
    (ha : a < 2 ^ (W - 1)) (hb : b < 2 ^ (W - 1)) :
    ((BitVec.ofNat W a - BitVec.ofNat W b).toInt < 0) ↔ a < b := by
  have h2W : 2 * 2 ^ (W - 1) = 2 ^ W := two_mul_pow_sub_one hW
  have haW : a < 2 ^ W := by omega
  have hbW : b < 2 ^ W := by omega
  have hta : (BitVec.ofNat W a).toNat = a := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt haW]
  have htb : (BitVec.ofNat W b).toNat = b := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbW]
  by_cases hlt : a < b
  · have hsub_lt : 2 ^ W - b + a < 2 ^ W := by omega
    have htn : (BitVec.ofNat W a - BitVec.ofNat W b).toNat = 2 ^ W - b + a := by
      rw [BitVec.toNat_sub, hta, htb, Nat.mod_eq_of_lt hsub_lt]
    have hge : 2 ^ W ≤ 2 * (BitVec.ofNat W a - BitVec.ofNat W b).toNat := by
      rw [htn]; omega
    rw [bitvec_toInt_eq_sub_of_le_two_mul _ hge, htn]
    constructor
    · intro _; exact hlt
    · intro _; omega
  · have hle : b ≤ a := by omega
    have htn : (BitVec.ofNat W a - BitVec.ofNat W b).toNat = a - b := by
      rw [BitVec.toNat_sub, hta, htb]
      have heq : 2 ^ W - b + a = 2 ^ W + (a - b) := by omega
      rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hlt2 : 2 * (BitVec.ofNat W a - BitVec.ofNat W b).toNat < 2 ^ W := by
      rw [htn]; omega
    rw [bitvec_toInt_eq_of_two_mul_lt _ hlt2, htn]
    constructor
    · intro hneg; omega
    · intro hab; exact absurd hab hlt

/-- **Bridge 9 (Two's-Complement Generating-Polynomial `SubsetSum` Equivalence):**
For any weights `ws : List ℕ`, target `S : ℕ`, and slot width `K ≥ ws.length + 2`, setting
`B = 2^K` and `W = K(S + 1)` makes modular `BitVec W` arithmetic truncate all subset sums `> S`
identically to `0` while keeping all subset sums `≤ S` carry-free below `2^(W - 1)`, so a single
signed two's-complement test `¬ ((G - B^S).toInt < 0)` decides `SubsetSum` exactly. -/
theorem subsetSum_twoComplement_wrap_iff (ws : List Nat) (S K : Nat)
    (hK : ws.length + 2 ≤ K) :
    let B := 2 ^ K
    let W := K * (S + 1)
    let bvG := BitVec.ofNat W ((ws.map (fun w => 1 + B ^ w)).prod)
    let bvBS := BitVec.ofNat W (B ^ S)
    ¬ ((bvG - bvBS).toInt < 0) ↔ ∃ sub ∈ sublists ws, sub.sum = S := by
  intro B W bvG bvBS
  have hW1 : 1 ≤ W := by
    have : 2 ≤ K := by omega
    have : 1 ≤ S + 1 := by omega
    exact le_trans (by decide : 1 ≤ 2 * 1) (Nat.mul_le_mul ‹2 ≤ K› ‹1 ≤ S + 1›)
  have h2W : 2 ^ W = B ^ (S + 1) := by
    dsimp [W, B]
    rw [Nat.pow_mul]
  let exps : List Nat := (sublists ws).map List.sum
  have hexps_len : exps.length = 2 ^ ws.length := by
    dsimp [exps]
    rw [List.length_map, sublists_length]
  have hfilt_lt_B : (exps.filter (fun e => decide (e < S))).length < B := by
    have hle : (exps.filter (fun e => decide (e < S))).length ≤ exps.length :=
      List.length_filter_le _ _
    rw [hexps_len] at hle
    exact lt_of_le_of_lt hle (Nat.pow_lt_pow_right (by decide) (by omega))
  have hstrict : strictLowSum B S exps < B ^ S := strictLowSum_lt_pow B S exps hfilt_lt_B
  have heq_le : eqCount S exps ≤ 2 ^ ws.length := by
    rw [← hexps_len]
    exact List.length_filter_le _ _
  have hfactor : 2 ^ ws.length + 1 ≤ 2 ^ (K - 1) := by
    have h1 : ws.length ≤ K - 2 := by omega
    have h2 : 2 ^ ws.length ≤ 2 ^ (K - 2) := Nat.pow_le_pow_right (by decide) h1
    have h3 : 1 ≤ 2 ^ (K - 2) := Nat.one_le_two_pow
    have h4 : 2 * 2 ^ (K - 2) = 2 ^ (K - 1) := by
      have hK2 : K - 1 = (K - 2) + 1 := by omega
      rw [hK2, Nat.pow_succ, Nat.mul_comm]
    omega
  have hhalf_eq : 2 ^ (K - 1) * B ^ S = 2 ^ (W - 1) := by
    dsimp [B, W]
    rw [← Nat.pow_mul, ← Nat.pow_add]
    congr 1
    have : 1 ≤ K := by omega
    have : K * (S + 1) = K * S + K := Nat.mul_succ K S
    omega
  have hlow_lt_half : lowSum B S exps < 2 ^ (W - 1) := by
    rw [lowSum_eq_strictLowSum_add_eqCount]
    have h1 : strictLowSum B S exps + eqCount S exps * B ^ S <
        B ^ S + 2 ^ ws.length * B ^ S := by
      have hm : eqCount S exps * B ^ S ≤ 2 ^ ws.length * B ^ S :=
        Nat.mul_le_mul_right _ heq_le
      omega
    have h2 : B ^ S + 2 ^ ws.length * B ^ S = (2 ^ ws.length + 1) * B ^ S := by ring
    have h3 : (2 ^ ws.length + 1) * B ^ S ≤ 2 ^ (K - 1) * B ^ S :=
      Nat.mul_le_mul_right _ hfactor
    rw [hhalf_eq] at h3
    omega
  have hBS_lt_half : B ^ S < 2 ^ (W - 1) := by
    have hK2 : 2 ≤ K := by omega
    have h2pos : 1 < 2 ^ (K - 1) := Nat.one_lt_pow (by omega) (by decide)
    have hBpos : 0 < B ^ S := Nat.pow_pos (Nat.two_pow_pos K)
    calc
      B ^ S = 1 * B ^ S := (one_mul _).symm
      _ < 2 ^ (K - 1) * B ^ S := Nat.mul_lt_mul_of_pos_right h2pos hBpos
      _ = 2 ^ (W - 1) := hhalf_eq
  have hG_mod : ((ws.map (fun w => 1 + B ^ w)).prod) % (2 ^ W) = lowSum B S exps := by
    rw [subsetSum_generatingPoly_expansion, h2W]
    have hmap : (sublists ws).map (fun sub => B ^ sub.sum) = exps.map (fun e => B ^ e) := by
      dsimp [exps]; rw [List.map_map]; rfl
    rw [hmap, sum_pow_mod_eq_lowSum_mod]
    have hlow_lt_2W : lowSum B S exps < B ^ (S + 1) := by
      rw [← h2W]
      exact lt_trans hlow_lt_half (Nat.pow_lt_pow_right (by decide) (by omega))
    exact Nat.mod_eq_of_lt hlow_lt_2W
  have hbvG_eq : bvG = BitVec.ofNat W (lowSum B S exps) := by
    apply BitVec.eq_of_toNat_eq
    dsimp [bvG]
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, hG_mod]
    have hlow_lt_2W : lowSum B S exps < 2 ^ W :=
      lt_trans hlow_lt_half (Nat.pow_lt_pow_right (by decide) (by omega))
    exact (Nat.mod_eq_of_lt hlow_lt_2W).symm
  rw [hbvG_eq]
  dsimp [bvBS]
  rw [ofNat_sub_toInt_lt_zero_iff hW1 hlow_lt_half hBS_lt_half]
  rw [lowSum_eq_strictLowSum_add_eqCount]
  have hBpos : 0 < B ^ S := Nat.pow_pos (Nat.two_pow_pos K)
  have hnot_lt_iff : ¬ (strictLowSum B S exps + eqCount S exps * B ^ S < B ^ S) ↔
      0 < eqCount S exps := by
    rcases eq_or_ne (eqCount S exps) 0 with h0 | hne
    · simp [h0, hstrict]
    · have hge1 : 1 ≤ eqCount S exps := Nat.pos_of_ne_zero hne
      have hgeB : B ^ S ≤ eqCount S exps * B ^ S := by
        simpa using Nat.mul_le_mul_right (B ^ S) hge1
      constructor
      · intro _; omega
      · intro _; omega
  rw [hnot_lt_iff, eqCount_pos_iff_mem]
  dsimp [exps]
  simp only [List.mem_map]

/-! ### Executable 59-Instruction Store-Free `EndStatement.Instr` `BinarySubsetSum` Program -/

def BinarySubsetSum : Problem where
  Instance n := (Fin n → Bool) × (Fin n → Fin n → Bool)
  input := fun (tBits, wBits) =>
    (List.ofFn fun j => if tBits j then (1 : Int) else 0) ++
    (List.ofFn fun i => List.ofFn fun j => if wBits i j then (1 : Int) else 0).flatten
  yes := fun (tBits, wBits) =>
    ∃ sub ∈ sublists (List.ofFn fun i => hornerBits 0 (List.ofFn (wBits i))),
      sub.sum = hornerBits 0 (List.ofFn tBits)

/-- Equivalent textbook `Fin n → Bool` subset-mask characterization of `BinarySubsetSum.yes`. -/
theorem binarySubsetSum_yes_iff_exists_mask {n : Nat} (x : BinarySubsetSum.Instance n) :
    BinarySubsetSum.yes x ↔
      ∃ mask : Fin n → Bool,
        (∑ i : Fin n, if mask i then hornerBits 0 (List.ofFn (x.2 i)) else 0) =
          hornerBits 0 (List.ofFn x.1) := by
  suffices ∀ (m : Nat) (f : Fin m → Nat) (S : Nat),
      (∃ sub ∈ sublists (List.ofFn f), sub.sum = S) ↔
        ∃ mask : Fin m → Bool, (∑ i : Fin m, if mask i then f i else 0) = S from
    this n (fun i => hornerBits 0 (List.ofFn (x.2 i))) (hornerBits 0 (List.ofFn x.1))
  intro m
  induction m with
  | zero =>
    intro f S
    simp only [List.ofFn_zero, sublists, List.mem_singleton, Finset.univ_eq_empty, Finset.sum_empty]
    constructor
    · rintro ⟨sub, rfl, hS⟩; exact ⟨Fin.elim0, hS⟩
    · rintro ⟨_, hS⟩; exact ⟨[], rfl, hS⟩
  | succ m ih =>
    intro f S
    rw [List.ofFn_succ]
    simp only [sublists, List.mem_append, List.mem_map]
    constructor
    · rintro ⟨sub, hmem | ⟨sub', hmem', rfl⟩, hS⟩
      · obtain ⟨mask', hmask'⟩ := (ih (fun i => f i.succ) S).1 ⟨sub, hmem, hS⟩
        refine ⟨Fin.cases false mask', ?_⟩
        rw [Fin.sum_univ_succ]
        have hsum_eq :
            (∑ i : Fin m, if Fin.cases false mask' i.succ = true then f i.succ else 0) =
              ∑ i : Fin m, if mask' i = true then f i.succ else 0 :=
          Finset.sum_congr rfl fun i _ => by cases h : mask' i <;> simp [Fin.cases_succ, h]
        rw [hsum_eq, hmask']
        simp
      · simp only [List.sum_cons] at hS
        obtain ⟨mask', hmask'⟩ := (ih (fun i => f i.succ) sub'.sum).1 ⟨sub', hmem', rfl⟩
        refine ⟨Fin.cases true mask', ?_⟩
        rw [Fin.sum_univ_succ]
        have hsum_eq :
            (∑ i : Fin m, if Fin.cases true mask' i.succ = true then f i.succ else 0) =
              ∑ i : Fin m, if mask' i = true then f i.succ else 0 :=
          Finset.sum_congr rfl fun i _ => by cases h : mask' i <;> simp [Fin.cases_succ, h]
        rw [hsum_eq, hmask']
        simpa using hS
    · rintro ⟨mask, hmask⟩
      rw [Fin.sum_univ_succ] at hmask
      by_cases h0 : mask 0 = true
      · simp only [h0, ↓reduceIte] at hmask
        obtain ⟨sub', hmem', hsum'⟩ :=
          (ih (fun i => f i.succ) (∑ i : Fin m, if mask i.succ then f i.succ else 0)).2
            ⟨fun i => mask i.succ, rfl⟩
        refine ⟨f 0 :: sub', Or.inr ⟨sub', hmem', rfl⟩, ?_⟩
        simp only [List.sum_cons]
        omega
      · simp only [Bool.not_eq_true] at h0
        simp only [h0, Bool.false_eq_true, ↓reduceIte, zero_add] at hmask
        obtain ⟨sub', hmem', hsum'⟩ := (ih (fun i => f i.succ) S).2 ⟨fun i => mask i.succ, hmask⟩
        exact ⟨sub', Or.inl hmem', hsum'⟩

def subsetSumProg : List Instr :=
  [ .one (-3),              --  0
    .sub (-2) (-3) (-3),    --  1
    .sub (-1) (-2) (-3),    --  2
    .load (-4) (-2),        --  3
    .add (-5) (-3) (-3),    --  4
    .add (-5) (-5) (-5),    --  5
    .add (-5) (-5) (-5),    --  6
    .add (-5) (-5) (-5),    --  7
    .add (-5) (-5) (-5),    --  8
    .add (-5) (-5) (-5),    --  9
    .add (-7) (-4) (-4),    -- 10
    .add (-7) (-7) (-4),    -- 11
    .sub (-9) (-2) (-7),    -- 12
    .bltz (-9) 15,          -- 13
    .bltz (-1) 18,          -- 14
    .add (-5) (-5) (-5),    -- 15
    .sub (-7) (-7) (-3),    -- 16
    .bltz (-1) 12,          -- 17
    .sub (-6) (-5) (-3),    -- 18
    .add (-8) (-3) (-2),    -- 19
    .add (-10) (-3) (-2),   -- 20
    .add (-13) (-4) (-2),   -- 21
    .sub (-9) (-2) (-13),   -- 22
    .bltz (-9) 25,          -- 23
    .bltz (-1) 33,          -- 24
    .mul (-10) (-10) (-10), -- 25
    .load (-9) (-8),        -- 26
    .add (-8) (-8) (-3),    -- 27
    .mul (-9) (-9) (-6),    -- 28
    .add (-9) (-9) (-3),    -- 29
    .mul (-10) (-10) (-9),  -- 30
    .sub (-13) (-13) (-3),  -- 31
    .bltz (-1) 22,          -- 32
    .add (-11) (-3) (-2),   -- 33
    .add (-12) (-4) (-2),   -- 34
    .sub (-9) (-2) (-12),   -- 35
    .bltz (-9) 38,          -- 36
    .bltz (-1) 55,          -- 37
    .add (-14) (-3) (-2),   -- 38
    .add (-13) (-4) (-2),   -- 39
    .sub (-9) (-2) (-13),   -- 40
    .bltz (-9) 43,          -- 41
    .bltz (-1) 51,          -- 42
    .mul (-14) (-14) (-14), -- 43
    .load (-9) (-8),        -- 44
    .add (-8) (-8) (-3),    -- 45
    .mul (-9) (-9) (-6),    -- 46
    .add (-9) (-9) (-3),    -- 47
    .mul (-14) (-14) (-9),  -- 48
    .sub (-13) (-13) (-3),  -- 49
    .bltz (-1) 40,          -- 50
    .add (-9) (-3) (-14),   -- 51
    .mul (-11) (-11) (-9),  -- 52
    .sub (-12) (-12) (-3),  -- 53
    .bltz (-1) 35,          -- 54
    .sub (-9) (-11) (-10),  -- 55
    .bltz (-9) 58,          -- 56
    .accept,                -- 57
    .reject                 -- 58
  ]

def subsetSumSteps (n : Nat) : Nat := 10 * n ^ 2 + 36 * n + 30

private def updMem {W : Nat} (m : Int → BitVec W) (i : Int) (v : BitVec W) : Int → BitVec W :=
  fun x => if x = i then v else m x

private lemma ofNat_add_ofNat (W a b : Nat) :
    BitVec.ofNat W a + BitVec.ofNat W b = BitVec.ofNat W (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]

private lemma ofNat_mul_ofNat (W a b : Nat) :
    BitVec.ofNat W a * BitVec.ofNat W b = BitVec.ofNat W (a * b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_mod]

private lemma ofNat_sub_ofNat_of_le (W : Nat) {a b : Nat} (hle : b ≤ a) :
    BitVec.ofNat W a - BitVec.ofNat W b = BitVec.ofNat W (a - b) := by
  have heq : a = (a - b) + b := by omega
  calc
    BitVec.ofNat W a - BitVec.ofNat W b
        = (BitVec.ofNat W (a - b) + BitVec.ofNat W b) - BitVec.ofNat W b := by
            rw [ofNat_add_ofNat, ← heq]
    _ = BitVec.ofNat W (a - b) := by simp

private lemma neg_one_toInt_lt_zero {W : Nat} (hW : 2 ≤ W) :
    ((BitVec.ofNat W 0 - BitVec.ofNat W 1).toInt < 0) := by
  have h1 : 1 < 2 ^ (W - 1) := Nat.one_lt_pow (by omega) (by decide)
  have h0 : 0 < 2 ^ (W - 1) := by omega
  exact (ofNat_sub_toInt_lt_zero_iff (by omega) h0 h1).mpr (by decide)

private lemma ofNat_toInt_eq_natCast {W a : Nat} (hW : 1 ≤ W) (ha : a < 2 ^ (W - 1)) :
    (BitVec.ofNat W a).toInt = (a : Int) := by
  have h2W : 2 * 2 ^ (W - 1) = 2 ^ W := two_mul_pow_sub_one hW
  have haW : a < 2 ^ W := by omega
  have htn : (BitVec.ofNat W a).toNat = a := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt haW]
  rw [bitvec_toInt_eq_of_two_mul_lt _ (by rw [htn]; omega), htn]

@[simp] private lemma updMem_same {W : Nat} (m : Int → BitVec W) (i : Int) (v : BitVec W) :
    updMem m i v i = v := by
  simp [updMem]

private lemma updMem_ne {W : Nat} (m : Int → BitVec W) (i x : Int) (v : BitVec W) (h : x ≠ i) :
    updMem m i v x = m x := by
  simp [updMem, h]

private lemma exec_step_one {W : Nat} (P : List Instr) (t pc : Nat) (i : Int)
    (m : Int → BitVec W) (h : P.getD pc .reject = .one i) :
    exec P (t + 1) pc m = exec P t (pc + 1) (updMem m i (BitVec.ofNat W 1)) := by
  conv_lhs => unfold exec
  rw [h]; rfl

private lemma exec_step_add {W : Nat} (P : List Instr) (t pc : Nat) (i j k : Int)
    (m : Int → BitVec W) (h : P.getD pc .reject = .add i j k) :
    exec P (t + 1) pc m = exec P t (pc + 1) (updMem m i (m j + m k)) := by
  conv_lhs => unfold exec
  rw [h]; rfl

private lemma exec_step_sub {W : Nat} (P : List Instr) (t pc : Nat) (i j k : Int)
    (m : Int → BitVec W) (h : P.getD pc .reject = .sub i j k) :
    exec P (t + 1) pc m = exec P t (pc + 1) (updMem m i (m j - m k)) := by
  conv_lhs => unfold exec
  rw [h]; rfl

private lemma exec_step_mul {W : Nat} (P : List Instr) (t pc : Nat) (i j k : Int)
    (m : Int → BitVec W) (h : P.getD pc .reject = .mul i j k) :
    exec P (t + 1) pc m = exec P t (pc + 1) (updMem m i (m j * m k)) := by
  conv_lhs => unfold exec
  rw [h]; rfl

private lemma exec_step_load {W : Nat} (P : List Instr) (t pc : Nat) (i j : Int)
    (m : Int → BitVec W) (h : P.getD pc .reject = .load i j) :
    exec P (t + 1) pc m = exec P t (pc + 1) (updMem m i (m (m j).toInt)) := by
  conv_lhs => unfold exec
  rw [h]; rfl

private lemma exec_step_bltz_true {W : Nat} (P : List Instr) (t pc l : Nat) (i : Int)
    (m : Int → BitVec W) (h : P.getD pc .reject = .bltz i l) (hlt : (m i).toInt < 0) :
    exec P (t + 1) pc m = exec P t l m := by
  conv_lhs => unfold exec
  rw [h]; simp [hlt]

private lemma exec_step_bltz_false {W : Nat} (P : List Instr) (t pc l : Nat) (i : Int)
    (m : Int → BitVec W) (h : P.getD pc .reject = .bltz i l) (hnlt : ¬ ((m i).toInt < 0)) :
    exec P (t + 1) pc m = exec P t (pc + 1) m := by
  conv_lhs => unfold exec
  rw [h]; simp [hnlt]

private lemma exec_step_accept {W : Nat} (P : List Instr) (t pc : Nat)
    (m : Int → BitVec W) (h : P.getD pc .reject = .accept) :
    exec P (t + 1) pc m = some (true, m) := by
  conv_lhs => unfold exec
  rw [h]

private lemma exec_step_reject {W : Nat} (P : List Instr) (t pc : Nat)
    (m : Int → BitVec W) (h : P.getD pc .reject = .reject) :
    exec P (t + 1) pc m = some (false, m) := by
  conv_lhs => unfold exec
  rw [h]

private lemma exec_loop_B {W : Nat} (hW : 2 ≤ W) :
    ∀ (k bVal t : Nat) (m : Int → BitVec W),
      k < 2 ^ (W - 1) →
      m (-1) = BitVec.ofNat W 0 - BitVec.ofNat W 1 →
      m (-2) = BitVec.ofNat W 0 →
      m (-3) = BitVec.ofNat W 1 →
      m (-5) = BitVec.ofNat W bVal →
      m (-7) = BitVec.ofNat W k →
      ∃ m' : Int → BitVec W,
        exec subsetSumProg (5 * k + 3 + t) 12 m = exec subsetSumProg t 18 m' ∧
        m' (-5) = BitVec.ofNat W (bVal * 2 ^ k) ∧
        (∀ a : Int, a ≠ -5 → a ≠ -7 → a ≠ -9 → m' a = m a) := by
  intro k
  induction k with
  | zero =>
    intro bVal t m _ hm1 hm2 _ hm5 hm7
    have h0lt : 0 < 2 ^ (W - 1) := by omega
    have hnot : ¬ ((BitVec.ofNat W 0 - BitVec.ofNat W 0).toInt < 0) := by
      rw [ofNat_sub_toInt_lt_zero_iff (by omega) h0lt h0lt]; omega
    have hneg1 : (m (-1)).toInt < 0 := hm1 ▸ neg_one_toInt_lt_zero hW
    let m1 := updMem m (-9) (BitVec.ofNat W 0 - BitVec.ofNat W 0)
    refine ⟨m1, ?_, ?_, ?_⟩
    · rw [show 5 * 0 + 3 + t = ((t + 1) + 1) + 1 by omega]
      rw [exec_step_sub _ _ _ _ _ _ m (by rfl), hm2, hm7]
      change exec subsetSumProg ((t + 1) + 1) 13 m1 = _
      rw [exec_step_bltz_false _ _ _ _ _ m1 (by rfl) (by dsimp only [m1]; rw [updMem_same]; exact hnot)]
      rw [exec_step_bltz_true _ _ _ _ _ m1 (by rfl)
        (by dsimp only [m1]; rw [updMem_ne _ (-9) (-1) _ (by decide)]; exact hneg1)]
    · dsimp only [m1]; rw [updMem_ne _ (-9) (-5) _ (by decide), hm5]; simp
    · intro a _ _ ha9; dsimp only [m1]; exact updMem_ne m (-9) a _ ha9
  | succ k ih =>
    intro bVal t m hk hm1 hm2 hm3 hm5 hm7
    have h0lt : 0 < 2 ^ (W - 1) := by omega
    have hyes : (BitVec.ofNat W 0 - BitVec.ofNat W (k + 1)).toInt < 0 := by
      rw [ofNat_sub_toInt_lt_zero_iff (by omega) h0lt hk]; omega
    have hneg1 : (m (-1)).toInt < 0 := hm1 ▸ neg_one_toInt_lt_zero hW
    let mA := updMem m (-9) (BitVec.ofNat W 0 - BitVec.ofNat W (k + 1))
    let mB := updMem mA (-5) (BitVec.ofNat W (bVal + bVal))
    let mC := updMem mB (-7) (BitVec.ofNat W k)
    have h5steps : exec subsetSumProg (5 * (k + 1) + 3 + t) 12 m =
        exec subsetSumProg (5 * k + 3 + t) 12 mC := by
      rw [show 5 * (k + 1) + 3 + t = ((((5 * k + 3 + t) + 1) + 1) + 1) + 1 + 1 by omega]
      rw [exec_step_sub _ _ _ _ _ _ m (by rfl), hm2, hm7]
      change exec subsetSumProg ((((5 * k + 3 + t) + 1) + 1) + 1 + 1) 13 mA = _
      rw [exec_step_bltz_true _ _ _ _ _ mA (by rfl) (by dsimp only [mA]; rw [updMem_same]; exact hyes)]
      rw [exec_step_add _ _ _ _ _ _ mA (by rfl)]
      have hmA5 : mA (-5) = BitVec.ofNat W bVal := by
        dsimp only [mA]; rw [updMem_ne _ (-9) (-5) _ (by decide), hm5]
      rw [hmA5, ofNat_add_ofNat]
      change exec subsetSumProg (((5 * k + 3 + t) + 1) + 1) 16 mB = _
      rw [exec_step_sub _ _ _ _ _ _ mB (by rfl)]
      have hmB7 : mB (-7) = BitVec.ofNat W (k + 1) := by
        dsimp only [mB, mA]
        rw [updMem_ne _ (-5) (-7) _ (by decide), updMem_ne _ (-9) (-7) _ (by decide), hm7]
      have hmB3 : mB (-3) = BitVec.ofNat W 1 := by
        dsimp only [mB, mA]
        rw [updMem_ne _ (-5) (-3) _ (by decide), updMem_ne _ (-9) (-3) _ (by decide), hm3]
      rw [hmB7, hmB3, ofNat_sub_ofNat_of_le W (by omega), show k + 1 - 1 = k by omega]
      change exec subsetSumProg ((5 * k + 3 + t) + 1) 17 mC = _
      have hmC1 : (mC (-1)).toInt < 0 := by
        dsimp only [mC, mB, mA]
        rw [updMem_ne _ (-7) (-1) _ (by decide),
            updMem_ne _ (-5) (-1) _ (by decide),
            updMem_ne _ (-9) (-1) _ (by decide)]
        exact hneg1
      rw [exec_step_bltz_true _ _ _ _ _ mC (by rfl) hmC1]
    rw [h5steps]
    have hmC_keep : ∀ a : Int, a ≠ -5 → a ≠ -7 → a ≠ -9 → mC a = m a := by
      intro a ha5 ha7 ha9
      dsimp only [mC, mB, mA]
      rw [updMem_ne _ (-7) a _ ha7, updMem_ne _ (-5) a _ ha5, updMem_ne _ (-9) a _ ha9]
    obtain ⟨m', hexec, hm5', hother⟩ := ih (bVal + bVal) t mC (by omega)
      (by rw [hmC_keep (-1) (by decide) (by decide) (by decide), hm1])
      (by rw [hmC_keep (-2) (by decide) (by decide) (by decide), hm2])
      (by rw [hmC_keep (-3) (by decide) (by decide) (by decide), hm3])
      (by dsimp only [mC, mB]; rw [updMem_ne _ (-7) (-5) _ (by decide), updMem_same])
      (by dsimp only [mC]; exact updMem_same _ _ _)
    refine ⟨m', hexec, ?_, ?_⟩
    · rw [hm5']
      congr 1
      rw [Nat.pow_succ]
      ring
    · intro a ha5 ha7 ha9
      rw [hother a ha5 ha7 ha9, hmC_keep a ha5 ha7 ha9]

private lemma exec_horner_loop {W : Nat} (hW : 2 ≤ W) (B : Nat) (hB1 : 1 ≤ B)
    (accReg : Int) (pcHead : Nat) (hAccNeg : accReg < 0)
    (hAccDisj : accReg ≠ -1 ∧ accReg ≠ -2 ∧ accReg ≠ -3 ∧ accReg ≠ -6 ∧
      accReg ≠ -8 ∧ accReg ≠ -9 ∧ accReg ≠ -13)
    (hCode :
      subsetSumProg.getD pcHead .reject = .sub (-9) (-2) (-13) ∧
      subsetSumProg.getD (pcHead + 1) .reject = .bltz (-9) (pcHead + 3) ∧
      subsetSumProg.getD (pcHead + 2) .reject = .bltz (-1) (pcHead + 11) ∧
      subsetSumProg.getD (pcHead + 3) .reject = .mul accReg accReg accReg ∧
      subsetSumProg.getD (pcHead + 4) .reject = .load (-9) (-8) ∧
      subsetSumProg.getD (pcHead + 5) .reject = .add (-8) (-8) (-3) ∧
      subsetSumProg.getD (pcHead + 6) .reject = .mul (-9) (-9) (-6) ∧
      subsetSumProg.getD (pcHead + 7) .reject = .add (-9) (-9) (-3) ∧
      subsetSumProg.getD (pcHead + 8) .reject = .mul accReg accReg (-9) ∧
      subsetSumProg.getD (pcHead + 9) .reject = .sub (-13) (-13) (-3) ∧
      subsetSumProg.getD (pcHead + 10) .reject = .bltz (-1) pcHead) :
    ∀ (bs : List Bool) (acc ptr t : Nat) (m : Int → BitVec W),
      ptr + bs.length < 2 ^ (W - 1) →
      (∀ (r : Nat) (hr : r < bs.length),
        m ((ptr + r : Nat) : Int) = BitVec.ofNat W (if bs[r]'hr then 1 else 0)) →
      m (-1) = BitVec.ofNat W 0 - BitVec.ofNat W 1 →
      m (-2) = BitVec.ofNat W 0 →
      m (-3) = BitVec.ofNat W 1 →
      m (-6) = BitVec.ofNat W (B - 1) →
      m (-8) = BitVec.ofNat W ptr →
      m (-13) = BitVec.ofNat W bs.length →
      m accReg = BitVec.ofNat W (B ^ acc) →
      ∃ m' : Int → BitVec W,
        exec subsetSumProg (10 * bs.length + 3 + t) pcHead m =
          exec subsetSumProg t (pcHead + 11) m' ∧
        m' accReg = BitVec.ofNat W (B ^ hornerBits acc bs) ∧
        m' (-8) = BitVec.ofNat W (ptr + bs.length) ∧
        (∀ a : Int, a ≠ accReg → a ≠ -8 → a ≠ -9 → a ≠ -13 → m' a = m a) := by
  rcases hAccDisj with ⟨ha1, ha2, ha3, ha6, ha8, ha9, ha13⟩
  rcases hCode with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10⟩
  intro bs
  induction bs with
  | nil =>
    intro acc ptr t m _ _ hm1 hm2 _ _ hm8 hm13 hmAcc
    have h0lt : 0 < 2 ^ (W - 1) := by omega
    have hnot : ¬ ((BitVec.ofNat W 0 - BitVec.ofNat W 0).toInt < 0) := by
      rw [ofNat_sub_toInt_lt_zero_iff (by omega) h0lt h0lt]; omega
    have hneg1 : (m (-1)).toInt < 0 := hm1 ▸ neg_one_toInt_lt_zero hW
    let m1 := updMem m (-9) (BitVec.ofNat W 0 - BitVec.ofNat W 0)
    refine ⟨m1, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_nil, Nat.mul_zero, zero_add] at hm13 ⊢
      rw [show 3 + t = ((t + 1) + 1) + 1 by omega]
      rw [exec_step_sub _ _ _ _ _ _ m hc0, hm2, hm13]
      change exec subsetSumProg ((t + 1) + 1) (pcHead + 1) m1 = _
      rw [exec_step_bltz_false _ _ _ _ _ m1 hc1 (by dsimp only [m1]; rw [updMem_same]; exact hnot)]
      rw [exec_step_bltz_true _ _ _ _ _ m1 hc2
        (by dsimp only [m1]; rw [updMem_ne _ (-9) (-1) _ (by decide)]; exact hneg1)]
    · dsimp only [m1]; rw [updMem_ne _ (-9) accReg _ ha9, hmAcc]; rfl
    · dsimp only [m1]; rw [updMem_ne _ (-9) (-8) _ (by decide), hm8]; simp
    · intro a _ _ ha9_ _; dsimp only [m1]; exact updMem_ne m (-9) a _ ha9_
  | cons b bs ih =>
    intro acc ptr t m hptr hmemBits hm1 hm2 hm3 hm6 hm8 hm13 hmAcc
    simp only [List.length_cons] at hptr hm13 ⊢
    have h0lt : 0 < 2 ^ (W - 1) := by omega
    have hlen_lt : bs.length + 1 < 2 ^ (W - 1) := by omega
    have hyes : (BitVec.ofNat W 0 - BitVec.ofNat W (bs.length + 1)).toInt < 0 := by
      rw [ofNat_sub_toInt_lt_zero_iff (by omega) h0lt hlen_lt]; omega
    have hneg1 : (m (-1)).toInt < 0 := hm1 ▸ neg_one_toInt_lt_zero hW
    have hptr_lt : ptr < 2 ^ (W - 1) := by omega
    have hptr_toInt : (BitVec.ofNat W ptr).toInt = (ptr : Int) :=
      ofNat_toInt_eq_natCast (by omega) hptr_lt
    let bitVal : Nat := if b then 1 else 0
    have hm_ptr : m (ptr : Int) = BitVec.ofNat W bitVal := by
      have h0 := hmemBits 0 (Nat.zero_lt_succ bs.length)
      simpa [bitVal] using h0
    have hbit_factor : bitVal * (B - 1) + 1 = B ^ bitVal := by
      dsimp [bitVal]
      cases b
      · simp
      · simp; omega
    have hacc_next : B ^ acc * B ^ acc * B ^ bitVal = B ^ (2 * acc + bitVal) := by
      rw [← Nat.pow_add, ← Nat.pow_add]
      congr 1; omega
    let m1 := updMem m (-9) (BitVec.ofNat W 0 - BitVec.ofNat W (bs.length + 1))
    let m2 := updMem m1 accReg (BitVec.ofNat W (B ^ acc * B ^ acc))
    let m3 := updMem m2 (-9) (BitVec.ofNat W bitVal)
    let m4 := updMem m3 (-8) (BitVec.ofNat W (ptr + 1))
    let m5 := updMem m4 (-9) (BitVec.ofNat W (bitVal * (B - 1)))
    let m6 := updMem m5 (-9) (BitVec.ofNat W (B ^ bitVal))
    let m7 := updMem m6 accReg (BitVec.ofNat W (B ^ (2 * acc + bitVal)))
    let m8 := updMem m7 (-13) (BitVec.ofNat W bs.length)
    have h10steps : exec subsetSumProg (10 * (bs.length + 1) + 3 + t) pcHead m =
        exec subsetSumProg (10 * bs.length + 3 + t) pcHead m8 := by
      let tNext := 10 * bs.length + 3 + t
      rw [show 10 * (bs.length + 1) + 3 + t =
          (((((((((tNext + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by omega]
      -- 0: sub (-9) (-2) (-13)
      rw [exec_step_sub _ _ _ _ _ _ m hc0, hm2, hm13]
      change exec subsetSumProg _ (pcHead + 1) m1 = _
      -- 1: bltz (-9) (pcHead + 3)
      rw [exec_step_bltz_true _ _ _ _ _ m1 hc1 (by dsimp only [m1]; rw [updMem_same]; exact hyes)]
      -- 2: mul accReg accReg accReg
      rw [exec_step_mul _ _ _ _ _ _ m1 hc3]
      have hm1_acc : m1 accReg = BitVec.ofNat W (B ^ acc) := by
        dsimp only [m1]; rw [updMem_ne _ (-9) accReg _ ha9, hmAcc]
      rw [hm1_acc, ofNat_mul_ofNat, show pcHead + 3 + 1 = pcHead + 4 by omega]
      change exec subsetSumProg _ (pcHead + 4) m2 = _
      -- 3: load (-9) (-8)
      rw [exec_step_load _ _ _ _ _ m2 hc4]
      have hm2_8 : m2 (-8) = BitVec.ofNat W ptr := by
        dsimp only [m2, m1]
        rw [updMem_ne _ accReg (-8) _ (Ne.symm ha8), updMem_ne _ (-9) (-8) _ (by decide), hm8]
      have hm2_ptr : m2 (ptr : Int) = BitVec.ofNat W bitVal := by
        dsimp only [m2, m1]
        rw [updMem_ne _ accReg (ptr : Int) _ (by omega),
            updMem_ne _ (-9) (ptr : Int) _ (by omega), hm_ptr]
      rw [hm2_8, hptr_toInt, hm2_ptr, show pcHead + 4 + 1 = pcHead + 5 by omega]
      change exec subsetSumProg _ (pcHead + 5) m3 = _
      -- 4: add (-8) (-8) (-3)
      rw [exec_step_add _ _ _ _ _ _ m3 hc5]
      have hm3_8 : m3 (-8) = BitVec.ofNat W ptr := by
        dsimp only [m3]; rw [updMem_ne _ (-9) (-8) _ (by decide), hm2_8]
      have hm3_3 : m3 (-3) = BitVec.ofNat W 1 := by
        dsimp only [m3, m2, m1]
        rw [updMem_ne _ (-9) (-3) _ (by decide),
            updMem_ne _ accReg (-3) _ (Ne.symm ha3),
            updMem_ne _ (-9) (-3) _ (by decide), hm3]
      rw [hm3_8, hm3_3, ofNat_add_ofNat, show pcHead + 5 + 1 = pcHead + 6 by omega]
      change exec subsetSumProg _ (pcHead + 6) m4 = _
      -- 5: mul (-9) (-9) (-6)
      rw [exec_step_mul _ _ _ _ _ _ m4 hc6]
      have hm4_9 : m4 (-9) = BitVec.ofNat W bitVal := by
        dsimp only [m4, m3]; rw [updMem_ne _ (-8) (-9) _ (by decide), updMem_same]
      have hm4_6 : m4 (-6) = BitVec.ofNat W (B - 1) := by
        dsimp only [m4, m3, m2, m1]
        rw [updMem_ne _ (-8) (-6) _ (by decide),
            updMem_ne _ (-9) (-6) _ (by decide),
            updMem_ne _ accReg (-6) _ (Ne.symm ha6),
            updMem_ne _ (-9) (-6) _ (by decide), hm6]
      rw [hm4_9, hm4_6, ofNat_mul_ofNat, show pcHead + 6 + 1 = pcHead + 7 by omega]
      change exec subsetSumProg _ (pcHead + 7) m5 = _
      -- 6: add (-9) (-9) (-3)
      rw [exec_step_add _ _ _ _ _ _ m5 hc7]
      have hm5_9 : m5 (-9) = BitVec.ofNat W (bitVal * (B - 1)) := by
        dsimp only [m5]; exact updMem_same _ _ _
      have hm5_3 : m5 (-3) = BitVec.ofNat W 1 := by
        dsimp only [m5, m4]
        rw [updMem_ne _ (-9) (-3) _ (by decide),
            updMem_ne _ (-8) (-3) _ (by decide), hm3_3]
      rw [hm5_9, hm5_3, ofNat_add_ofNat, hbit_factor, show pcHead + 7 + 1 = pcHead + 8 by omega]
      change exec subsetSumProg _ (pcHead + 8) m6 = _
      -- 7: mul accReg accReg (-9)
      rw [exec_step_mul _ _ _ _ _ _ m6 hc8]
      have hm6_acc : m6 accReg = BitVec.ofNat W (B ^ acc * B ^ acc) := by
        dsimp only [m6, m5, m4, m3, m2]
        rw [updMem_ne _ (-9) accReg _ ha9,
            updMem_ne _ (-9) accReg _ ha9,
            updMem_ne _ (-8) accReg _ ha8,
            updMem_ne _ (-9) accReg _ ha9, updMem_same]
      have hm6_9 : m6 (-9) = BitVec.ofNat W (B ^ bitVal) := by
        dsimp only [m6]; exact updMem_same _ _ _
      rw [hm6_acc, hm6_9, ofNat_mul_ofNat, hacc_next, show pcHead + 8 + 1 = pcHead + 9 by omega]
      change exec subsetSumProg _ (pcHead + 9) m7 = _
      -- 8: sub (-13) (-13) (-3)
      rw [exec_step_sub _ _ _ _ _ _ m7 hc9]
      have hm7_13 : m7 (-13) = BitVec.ofNat W (bs.length + 1) := by
        dsimp only [m7, m6, m5, m4, m3, m2, m1]
        rw [updMem_ne _ accReg (-13) _ (Ne.symm ha13),
            updMem_ne _ (-9) (-13) _ (by decide),
            updMem_ne _ (-9) (-13) _ (by decide),
            updMem_ne _ (-8) (-13) _ (by decide),
            updMem_ne _ (-9) (-13) _ (by decide),
            updMem_ne _ accReg (-13) _ (Ne.symm ha13),
            updMem_ne _ (-9) (-13) _ (by decide), hm13]
      have hm7_3 : m7 (-3) = BitVec.ofNat W 1 := by
        dsimp only [m7, m6]
        rw [updMem_ne _ accReg (-3) _ (Ne.symm ha3),
            updMem_ne _ (-9) (-3) _ (by decide), hm5_3]
      rw [hm7_13, hm7_3, ofNat_sub_ofNat_of_le W (by omega),
          show bs.length + 1 - 1 = bs.length by omega,
          show pcHead + 9 + 1 = pcHead + 10 by omega]
      change exec subsetSumProg _ (pcHead + 10) m8 = _
      -- 9: bltz (-1) pcHead
      have hm8_1 : (m8 (-1)).toInt < 0 := by
        dsimp only [m8, m7, m6, m5, m4, m3, m2, m1]
        rw [updMem_ne _ (-13) (-1) _ (by decide),
            updMem_ne _ accReg (-1) _ (Ne.symm ha1),
            updMem_ne _ (-9) (-1) _ (by decide),
            updMem_ne _ (-9) (-1) _ (by decide),
            updMem_ne _ (-8) (-1) _ (by decide),
            updMem_ne _ (-9) (-1) _ (by decide),
            updMem_ne _ accReg (-1) _ (Ne.symm ha1),
            updMem_ne _ (-9) (-1) _ (by decide)]
        exact hneg1
      rw [exec_step_bltz_true _ _ _ _ _ m8 hc10 hm8_1]
    rw [h10steps]
    have hm8_other : ∀ a : Int, a ≠ accReg → a ≠ -8 → a ≠ -9 → a ≠ -13 → m8 a = m a := by
      intro a haAcc ha8_ ha9_ ha13_
      dsimp only [m8, m7, m6, m5, m4, m3, m2, m1]
      rw [updMem_ne _ (-13) a _ ha13_,
          updMem_ne _ accReg a _ haAcc,
          updMem_ne _ (-9) a _ ha9_,
          updMem_ne _ (-9) a _ ha9_,
          updMem_ne _ (-8) a _ ha8_,
          updMem_ne _ (-9) a _ ha9_,
          updMem_ne _ accReg a _ haAcc,
          updMem_ne _ (-9) a _ ha9_]
    obtain ⟨m', hexec, hmAcc', hm8', hother'⟩ :=
      ih (2 * acc + bitVal) (ptr + 1) t m8 (by omega)
        (fun r hr => by
          rw [hm8_other _ (by omega) (by omega) (by omega) (by omega)]
          have hshift := hmemBits (r + 1) (Nat.succ_lt_succ hr)
          have hcast : ((ptr + 1 + r : Nat) : Int) = ((ptr + (r + 1) : Nat) : Int) := by
            congr 1; omega
          rw [hcast]
          exact hshift)
        (by rw [hm8_other (-1) (Ne.symm ha1) (by decide) (by decide) (by decide), hm1])
        (by rw [hm8_other (-2) (Ne.symm ha2) (by decide) (by decide) (by decide), hm2])
        (by rw [hm8_other (-3) (Ne.symm ha3) (by decide) (by decide) (by decide), hm3])
        (by rw [hm8_other (-6) (Ne.symm ha6) (by decide) (by decide) (by decide), hm6])
        (by
          dsimp only [m8, m7, m6, m5, m4]
          rw [updMem_ne _ (-13) (-8) _ (by decide),
              updMem_ne _ accReg (-8) _ (Ne.symm ha8),
              updMem_ne _ (-9) (-8) _ (by decide),
              updMem_ne _ (-9) (-8) _ (by decide), updMem_same])
        (by dsimp only [m8]; exact updMem_same _ _ _)
        (by dsimp only [m8, m7]; rw [updMem_ne _ (-13) accReg _ ha13, updMem_same])
    refine ⟨m', hexec, ?_, ?_, ?_⟩
    · simpa [hornerBits, bitVal] using hmAcc'
    · rw [hm8']; congr 1; omega
    · intro a haAcc ha8_ ha9_ ha13_
      rw [hother' a haAcc ha8_ ha9_ ha13_, hm8_other a haAcc ha8_ ha9_ ha13_]

private lemma updMem_overwrite {W : Nat} (m : Int → BitVec W) (i : Int) (v1 v2 : BitVec W) :
    updMem (updMem m i v1) i v2 = updMem m i v2 := by
  funext x
  by_cases h : x = i <;> simp [updMem, h]

private lemma exec_outer_loop {W : Nat} (hW : 2 ≤ W) (B n : Nat) (hB1 : 1 ≤ B) :
    ∀ (items : List (List Bool)) (gVal ptr t : Nat) (m : Int → BitVec W),
      (∀ row ∈ items, row.length = n) →
      items.length < 2 ^ (W - 1) →
      ptr + items.flatten.length < 2 ^ (W - 1) →
      (∀ (r : Nat) (hr : r < items.flatten.length),
        m ((ptr + r : Nat) : Int) = BitVec.ofNat W (if items.flatten[r]'hr then 1 else 0)) →
      m (-1) = BitVec.ofNat W 0 - BitVec.ofNat W 1 →
      m (-2) = BitVec.ofNat W 0 →
      m (-3) = BitVec.ofNat W 1 →
      m (-4) = BitVec.ofNat W n →
      m (-6) = BitVec.ofNat W (B - 1) →
      m (-8) = BitVec.ofNat W ptr →
      m (-11) = BitVec.ofNat W gVal →
      m (-12) = BitVec.ofNat W items.length →
      ∃ m' : Int → BitVec W,
        exec subsetSumProg ((10 * n + 11) * items.length + 3 + t) 35 m =
          exec subsetSumProg t 55 m' ∧
        m' (-11) = BitVec.ofNat W
          (gVal * (items.map (fun row => 1 + B ^ hornerBits 0 row)).prod) ∧
        (∀ a : Int, 0 ≤ a ∨ a = -10 → m' a = m a) := by
  have hCode40' :
      subsetSumProg.getD 40 .reject = .sub (-9) (-2) (-13) ∧
      subsetSumProg.getD (40 + 1) .reject = .bltz (-9) (40 + 3) ∧
      subsetSumProg.getD (40 + 2) .reject = .bltz (-1) (40 + 11) ∧
      subsetSumProg.getD (40 + 3) .reject = .mul (-14) (-14) (-14) ∧
      subsetSumProg.getD (40 + 4) .reject = .load (-9) (-8) ∧
      subsetSumProg.getD (40 + 5) .reject = .add (-8) (-8) (-3) ∧
      subsetSumProg.getD (40 + 6) .reject = .mul (-9) (-9) (-6) ∧
      subsetSumProg.getD (40 + 7) .reject = .add (-9) (-9) (-3) ∧
      subsetSumProg.getD (40 + 8) .reject = .mul (-14) (-14) (-9) ∧
      subsetSumProg.getD (40 + 9) .reject = .sub (-13) (-13) (-3) ∧
      subsetSumProg.getD (40 + 10) .reject = .bltz (-1) 40 := by
    decide
  intro items
  induction items with
  | nil =>
    intro gVal ptr t m _ _ _ _ hm1 hm2 _ _ _ _ hm11 hm12
    have h0lt : 0 < 2 ^ (W - 1) := by omega
    have hnot : ¬ ((BitVec.ofNat W 0 - BitVec.ofNat W 0).toInt < 0) := by
      rw [ofNat_sub_toInt_lt_zero_iff (by omega) h0lt h0lt]; omega
    have hneg1 : (m (-1)).toInt < 0 := hm1 ▸ neg_one_toInt_lt_zero hW
    let m1 := updMem m (-9) (BitVec.ofNat W 0 - BitVec.ofNat W 0)
    refine ⟨m1, ?_, ?_, ?_⟩
    · simp only [List.length_nil, Nat.mul_zero, zero_add] at hm12 ⊢
      rw [show 3 + t = ((t + 1) + 1) + 1 by omega]
      rw [exec_step_sub _ _ _ _ _ _ m (by rfl), hm2, hm12]
      change exec subsetSumProg ((t + 1) + 1) 36 m1 = _
      rw [exec_step_bltz_false _ _ _ _ _ m1 (by rfl) (by dsimp only [m1]; rw [updMem_same]; exact hnot)]
      rw [exec_step_bltz_true _ _ _ _ _ m1 (by rfl)
        (by dsimp only [m1]; rw [updMem_ne _ (-9) (-1) _ (by decide)]; exact hneg1)]
    · dsimp only [m1]; rw [updMem_ne _ (-9) (-11) _ (by decide), hm11]; simp
    · intro a ha
      dsimp only [m1]
      rcases ha with hge0 | rfl
      · exact updMem_ne m (-9) a _ (by omega)
      · exact updMem_ne m (-9) (-10) _ (by decide)
  | cons row rest ih =>
    intro gVal ptr t m hrows hitems_lt hptr hmemBits hm1 hm2 hm3 hm4 hm6 hm8 hm11 hm12
    have hrow_len : row.length = n := hrows row (List.mem_cons_self ..)
    have hrest_rows : ∀ r ∈ rest, r.length = n :=
      fun r hr => hrows r (List.mem_cons_of_mem row hr)
    simp only [List.flatten_cons] at hmemBits
    simp only [List.length_cons, List.flatten_cons, List.length_append] at hitems_lt hptr hm12 ⊢
    have h0lt : 0 < 2 ^ (W - 1) := by omega
    have hyes : (BitVec.ofNat W 0 - BitVec.ofNat W (rest.length + 1)).toInt < 0 := by
      rw [ofNat_sub_toInt_lt_zero_iff (by omega) h0lt hitems_lt]; omega
    have hneg1 : (m (-1)).toInt < 0 := hm1 ▸ neg_one_toInt_lt_zero hW
    let mA1 := updMem m (-9) (BitVec.ofNat W 0 - BitVec.ofNat W (rest.length + 1))
    let mA2 := updMem mA1 (-14) (BitVec.ofNat W 1)
    let mA3 := updMem mA2 (-13) (BitVec.ofNat W row.length)
    let tAfterHorner : Nat := 4 + ((10 * n + 11) * rest.length + 3 + t)
    have h4steps :
        exec subsetSumProg ((10 * n + 11) * (rest.length + 1) + 3 + t) 35 m =
          exec subsetSumProg (10 * row.length + 3 + tAfterHorner) 40 mA3 := by
      have htime : (10 * n + 11) * (rest.length + 1) + 3 + t =
          (((10 * row.length + 3 + tAfterHorner) + 1) + 1) + 1 + 1 := by
        dsimp [tAfterHorner]; rw [hrow_len]; ring
      rw [htime]
      -- 35: sub (-9) (-2) (-12)
      rw [exec_step_sub _ _ _ _ _ _ m (by rfl), hm2, hm12]
      change exec subsetSumProg (((10 * row.length + 3 + tAfterHorner) + 1) + 1 + 1) 36 mA1 = _
      -- 36: bltz (-9) 38
      rw [exec_step_bltz_true _ _ _ _ _ mA1 (by rfl) (by dsimp only [mA1]; rw [updMem_same]; exact hyes)]
      -- 38: add (-14) (-3) (-2)
      rw [exec_step_add _ _ _ _ _ _ mA1 (by rfl)]
      have hmA1_3 : mA1 (-3) = BitVec.ofNat W 1 := by
        dsimp only [mA1]; rw [updMem_ne _ (-9) (-3) _ (by decide), hm3]
      have hmA1_2 : mA1 (-2) = BitVec.ofNat W 0 := by
        dsimp only [mA1]; rw [updMem_ne _ (-9) (-2) _ (by decide), hm2]
      rw [hmA1_3, hmA1_2, ofNat_add_ofNat, show 1 + 0 = 1 by rfl]
      change exec subsetSumProg ((10 * row.length + 3 + tAfterHorner) + 1) 39 mA2 = _
      -- 39: add (-13) (-4) (-2)
      rw [exec_step_add _ _ _ _ _ _ mA2 (by rfl)]
      have hmA2_4 : mA2 (-4) = BitVec.ofNat W n := by
        dsimp only [mA2, mA1]
        rw [updMem_ne _ (-14) (-4) _ (by decide),
            updMem_ne _ (-9) (-4) _ (by decide), hm4]
      have hmA2_2 : mA2 (-2) = BitVec.ofNat W 0 := by
        dsimp only [mA2]; rw [updMem_ne _ (-14) (-2) _ (by decide), hmA1_2]
      rw [hmA2_4, hmA2_2, ofNat_add_ofNat, Nat.add_zero, ← hrow_len]
      rfl
    rw [h4steps]
    have hmA3_other : ∀ a : Int, a ≠ -9 → a ≠ -13 → a ≠ -14 → mA3 a = m a := by
      intro a h9 h13 h14
      dsimp only [mA3, mA2, mA1]
      rw [updMem_ne _ (-13) a _ h13, updMem_ne _ (-14) a _ h14, updMem_ne _ (-9) a _ h9]
    obtain ⟨mH, hexecH, hmH14, hmH8, hmH_other⟩ :=
      exec_horner_loop hW B hB1 (-14) 40 (by decide)
        ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
        hCode40' row 0 ptr tAfterHorner mA3 (by omega)
        (fun r hr => by
          rw [hmA3_other _ (by omega) (by omega) (by omega)]
          have hlt_app : r < (row ++ rest.flatten).length := by
            rw [List.length_append]; omega
          have h := hmemBits r hlt_app
          have hbit : (row ++ rest.flatten)[r]'hlt_app = row[r]'hr :=
            List.getElem_append_left hr
          exact h.trans (congrArg (fun b : Bool => BitVec.ofNat W (if b then 1 else 0)) hbit))
        (by rw [hmA3_other (-1) (by decide) (by decide) (by decide), hm1])
        (by rw [hmA3_other (-2) (by decide) (by decide) (by decide), hm2])
        (by rw [hmA3_other (-3) (by decide) (by decide) (by decide), hm3])
        (by rw [hmA3_other (-6) (by decide) (by decide) (by decide), hm6])
        (by rw [hmA3_other (-8) (by decide) (by decide) (by decide), hm8])
        (by dsimp only [mA3]; exact updMem_same _ _ _)
        (by dsimp only [mA3, mA2]; rw [updMem_ne _ (-13) (-14) _ (by decide), updMem_same]; simp)
    rw [hexecH]
    let gNext : Nat := gVal * (1 + B ^ hornerBits 0 row)
    let mB1 := updMem mH (-9) (BitVec.ofNat W (1 + B ^ hornerBits 0 row))
    let mB2 := updMem mB1 (-11) (BitVec.ofNat W gNext)
    let mB3 := updMem mB2 (-12) (BitVec.ofNat W rest.length)
    have hmH_keep : ∀ a : Int, a ≠ -14 → a ≠ -8 → a ≠ -9 → a ≠ -13 → mH a = m a := by
      intro a h14 h8 h9 h13
      rw [hmH_other a h14 h8 h9 h13, hmA3_other a h9 h13 h14]
    have h4tail :
        exec subsetSumProg tAfterHorner (40 + 11) mH =
          exec subsetSumProg ((10 * n + 11) * rest.length + 3 + t) 35 mB3 := by
      let tNext := (10 * n + 11) * rest.length + 3 + t
      have htime2 : tAfterHorner = (((tNext + 1) + 1) + 1) + 1 := by
        dsimp [tAfterHorner, tNext]; omega
      rw [htime2, show 40 + 11 = 51 by rfl]
      -- 51: add (-9) (-3) (-14)
      rw [exec_step_add _ _ _ _ _ _ mH (by rfl)]
      have hmH3 : mH (-3) = BitVec.ofNat W 1 := by
        rw [hmH_keep (-3) (by decide) (by decide) (by decide) (by decide), hm3]
      rw [hmH3, hmH14, ofNat_add_ofNat]
      change exec subsetSumProg (((tNext + 1) + 1) + 1) 52 mB1 = _
      -- 52: mul (-11) (-11) (-9)
      rw [exec_step_mul _ _ _ _ _ _ mB1 (by rfl)]
      have hmB1_11 : mB1 (-11) = BitVec.ofNat W gVal := by
        dsimp only [mB1]
        rw [updMem_ne _ (-9) (-11) _ (by decide),
            hmH_keep (-11) (by decide) (by decide) (by decide) (by decide), hm11]
      have hmB1_9 : mB1 (-9) = BitVec.ofNat W (1 + B ^ hornerBits 0 row) := by
        dsimp only [mB1]; exact updMem_same _ _ _
      rw [hmB1_11, hmB1_9, ofNat_mul_ofNat]
      change exec subsetSumProg ((tNext + 1) + 1) 53 mB2 = _
      -- 53: sub (-12) (-12) (-3)
      rw [exec_step_sub _ _ _ _ _ _ mB2 (by rfl)]
      have hmB2_12 : mB2 (-12) = BitVec.ofNat W (rest.length + 1) := by
        dsimp only [mB2, mB1]
        rw [updMem_ne _ (-11) (-12) _ (by decide),
            updMem_ne _ (-9) (-12) _ (by decide),
            hmH_keep (-12) (by decide) (by decide) (by decide) (by decide), hm12]
      have hmB2_3 : mB2 (-3) = BitVec.ofNat W 1 := by
        dsimp only [mB2, mB1]
        rw [updMem_ne _ (-11) (-3) _ (by decide),
            updMem_ne _ (-9) (-3) _ (by decide), hmH3]
      rw [hmB2_12, hmB2_3, ofNat_sub_ofNat_of_le W (by omega),
          show rest.length + 1 - 1 = rest.length by omega]
      change exec subsetSumProg (tNext + 1) 54 mB3 = _
      -- 54: bltz (-1) 35
      have hmB3_1 : (mB3 (-1)).toInt < 0 := by
        dsimp only [mB3, mB2, mB1]
        rw [updMem_ne _ (-12) (-1) _ (by decide),
            updMem_ne _ (-11) (-1) _ (by decide),
            updMem_ne _ (-9) (-1) _ (by decide),
            hmH_keep (-1) (by decide) (by decide) (by decide) (by decide)]
        exact hneg1
      rw [exec_step_bltz_true _ _ _ _ _ mB3 (by rfl) hmB3_1]
    rw [h4tail]
    have hmB3_keep : ∀ a : Int, a ≠ -8 → a ≠ -9 → a ≠ -11 → a ≠ -12 → a ≠ -13 → a ≠ -14 → mB3 a = m a := by
      intro a h8 h9 h11 h12 h13 h14
      dsimp only [mB3, mB2, mB1]
      rw [updMem_ne _ (-12) a _ h12,
          updMem_ne _ (-11) a _ h11,
          updMem_ne _ (-9) a _ h9,
          hmH_keep a h14 h8 h9 h13]
    obtain ⟨m', hexec', hm11', hkeep'⟩ :=
      ih gNext (ptr + row.length) t mB3 hrest_rows (by omega) (by omega)
        (fun r hr => by
          rw [hmB3_keep _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
          have hlt_app : row.length + r < (row ++ rest.flatten).length := by
            rw [List.length_append]; omega
          have h := hmemBits (row.length + r) hlt_app
          have hIdx : ∀ (k : Nat) (hk : k = r) (hlt : k < rest.flatten.length),
              rest.flatten[k]'hlt = rest.flatten[r]'hr := by
            rintro k rfl _; rfl
          have hbit : (row ++ rest.flatten)[row.length + r]'hlt_app = rest.flatten[r]'hr :=
            (List.getElem_append_right (Nat.le_add_right row.length r)).trans
              (hIdx _ (Nat.add_sub_cancel_left row.length r) _)
          have hcast : ((ptr + row.length + r : Nat) : Int) =
              ((ptr + (row.length + r) : Nat) : Int) := by congr 1; omega
          rw [hcast]
          exact h.trans (congrArg (fun b : Bool => BitVec.ofNat W (if b then 1 else 0)) hbit))
        (by rw [hmB3_keep (-1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hm1])
        (by rw [hmB3_keep (-2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hm2])
        (by rw [hmB3_keep (-3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hm3])
        (by rw [hmB3_keep (-4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hm4])
        (by rw [hmB3_keep (-6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hm6])
        (by
          dsimp only [mB3, mB2, mB1]
          rw [updMem_ne _ (-12) (-8) _ (by decide),
              updMem_ne _ (-11) (-8) _ (by decide),
              updMem_ne _ (-9) (-8) _ (by decide), hmH8])
        (by dsimp only [mB3, mB2]; rw [updMem_ne _ (-12) (-11) _ (by decide), updMem_same])
        (by dsimp only [mB3]; exact updMem_same _ _ _)
    refine ⟨m', hexec', ?_, ?_⟩
    · rw [hm11']
      congr 1
      simp only [List.map_cons, List.prod_cons, gNext]
      ring
    · intro a ha
      rw [hkeep' a ha]
      rcases ha with hge0 | rfl
      · exact hmB3_keep a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact hmB3_keep (-10) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma nat_log2_le_self (n : Nat) : Nat.log2 n ≤ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have h1 : Nat.log2 n < 2 ^ Nat.log2 n := Nat.lt_two_pow_self
    have h2 : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le hn
    omega

private lemma addr_bound_lt_two_pow (n : Nat) :
    1 + n + n * n + 3 * n < 2 ^ (3 * n + 5) := by
  induction n with
  | zero => decide
  | succ k ih =>
    have hstep : 2 ^ (3 * (k + 1) + 5) = 8 * 2 ^ (3 * k + 5) := by
      rw [show 3 * (k + 1) + 5 = (3 * k + 5) + 3 by omega, Nat.pow_add]
      ring
    have hgrow : 1 + (k + 1) + (k + 1) * (k + 1) + 3 * (k + 1) =
        (1 + k + k * k + 3 * k) + (2 * k + 5) := by ring
    have hk_pow : 2 * k + 5 < 2 ^ (3 * k + 5) := by
      have h1 : 3 * k + 3 < 2 ^ (3 * k + 3) := Nat.lt_two_pow_self
      have h2 : 4 * 2 ^ (3 * k + 3) = 2 ^ (3 * k + 5) := by
        rw [show 3 * k + 5 = (3 * k + 3) + 2 by omega, Nat.pow_add]; ring
      omega
    omega

private lemma loadWords_natCast (W : Nat) (ws : List Int) (p : Nat) :
    loadWords W ws (p : Int) = BitVec.ofInt W (ws.getD p 0) := by
  have h : ¬ ((p : Int) < 0) := by omega
  have ht : (p : Int).toNat = p := Int.toNat_natCast p
  unfold loadWords
  simp only [h, ↓reduceIte, ht]

private lemma sum_replicate_nat : ∀ (k c : Nat), (List.replicate k c).sum = k * c
  | 0, _ => by simp
  | k + 1, c => by
    rw [List.replicate_succ, List.sum_cons, sum_replicate_nat k c]
    ring

/-- **Bridge 10 (Existential-Width `BinarySubsetSum` Construction):**
Under `∃ W ≥ b(⌊log₂ n⌋ + 1)` (`Problem.SolvedInTimeExistsW`), one fixed 59-instruction, store-free
`Instr` program (`subsetSumProg`, slope `b = 3`, using only `{one, add, sub, mul, load, bltz, accept, reject}`)
decides `BinarySubsetSum` within explicit unit-cost step budget `T(n) = 10n² + 36n + 30 = O(n²)`
(`O(N + 1)` in the `N = n² + n` `{0,1}` payload cells) at instance-dependent width `W = (3n + 6)(S + 1)`. -/
theorem binarySubsetSum_solvedInTimeExistsW : BinarySubsetSum.SolvedInTimeExistsW 2 := by
  intro κ
  refine ⟨subsetSumProg, 3, subsetSumSteps, ?_, ?_⟩
  · refine ⟨76, fun n hn => ?_⟩
    show (10 * n ^ 2 + 36 * n + 30) ^ (2 : Rat).den ≤ 76 * n ^ (2 : Rat).num.toNat
    have hden : (2 : Rat).den = 1 := rfl
    have hnum : (2 : Rat).num.toNat = 2 := rfl
    rw [hden, hnum, pow_one]
    have h1 : 36 * n ≤ 18 * (n * n) := by
      have : 2 * n ≤ n * n := Nat.mul_le_mul_right n hn
      omega
    have h2 : 30 ≤ 8 * (n * n) := by
      have : 4 ≤ n * n := Nat.mul_le_mul hn hn
      omega
    have hsq : n ^ 2 = n * n := sq n
    omega
  · intro n x _hx
    let tBits : Fin n → Bool := x.1
    let wBits : Fin n → Fin n → Bool := x.2
    let S : Nat := hornerBits 0 (List.ofFn tBits)
    let K : Nat := 3 * n + 6
    let B : Nat := 2 ^ K
    let W : Nat := K * (S + 1)
    have hW_ge_b : W ≥ 3 * (Nat.log2 n + 1) := by
      have hlog : Nat.log2 n ≤ n := nat_log2_le_self n
      have hK_ge : 3 * (Nat.log2 n + 1) ≤ K := by dsimp [K]; omega
      calc
        3 * (Nat.log2 n + 1) ≤ K := hK_ge
        _ = K * 1 := (Nat.mul_one K).symm
        _ ≤ K * (S + 1) := Nat.mul_le_mul_left K (by omega)
    refine ⟨W, hW_ge_b, ?_⟩
    have hW_ge_K : K ≤ W := by
      calc K = K * 1 := (Nat.mul_one K).symm
        _ ≤ K * (S + 1) := Nat.mul_le_mul_left K (by omega)
    have hW2 : 2 ≤ W := by dsimp [K] at hW_ge_K; omega
    have hB1 : 1 ≤ B := Nat.one_le_two_pow
    have hAddr : 1 + n + n * n + 3 * n < 2 ^ (W - 1) := by
      have h1 : 1 + n + n * n + 3 * n < 2 ^ (3 * n + 5) := addr_bound_lt_two_pow n
      have h2 : 2 ^ (3 * n + 5) ≤ 2 ^ (W - 1) :=
        Nat.pow_le_pow_right (by decide) (by dsimp [K] at hW_ge_K; omega)
      exact lt_of_lt_of_le h1 h2
    let m0 : Int → BitVec W := loadWords W ((n : Int) :: BinarySubsetSum.input x)
    have hinput : BinarySubsetSum.input x =
        (List.ofFn fun j => if tBits j then (1 : Int) else 0) ++
        (List.ofFn fun i => List.ofFn fun j => if wBits i j then (1 : Int) else 0).flatten := rfl
    have hm0_zero : m0 0 = BitVec.ofNat W n := by
      have h0 := loadWords_natCast W ((n : Int) :: BinarySubsetSum.input x) 0
      simpa [m0] using h0
    let tList : List Bool := List.ofFn tBits
    let items : List (List Bool) := List.ofFn (fun i : Fin n => List.ofFn (wBits i))
    have htList_len : tList.length = n := List.length_ofFn
    have hitems_len : items.length = n := List.length_ofFn
    have hitems_rows : ∀ row ∈ items, row.length = n := by
      intro row hrow
      rw [List.mem_ofFn] at hrow
      rcases hrow with ⟨i, rfl⟩
      exact List.length_ofFn
    have hitems_flat_len : items.flatten.length = n * n := by
      have hmap_rep : items.map List.length = List.replicate n n := by
        dsimp [items]
        rw [List.map_ofFn]
        have hfn : (List.length ∘ fun i : Fin n => List.ofFn (wBits i)) = fun _ : Fin n => n := by
          funext i; exact List.length_ofFn
        rw [hfn, List.ofFn_const]
      rw [List.length_flatten, hmap_rep, sum_replicate_nat]
    have hm0_target : ∀ (r : Nat) (hr : r < tList.length),
        m0 ((1 + r : Nat) : Int) = BitVec.ofNat W (if tList[r]'hr then 1 else 0) := by
      intro r hr
      dsimp only [m0]
      rw [loadWords_natCast, hinput, show 1 + r = r + 1 by omega, List.getD_cons_succ]
      have hr_lt : r < (List.ofFn fun j => if tBits j then (1 : Int) else 0).length := by
        rw [List.length_ofFn]; omega
      have hr_app : r < ((List.ofFn fun j => if tBits j then (1 : Int) else 0) ++
          (List.ofFn fun i => List.ofFn fun j => if wBits i j then (1 : Int) else 0).flatten).length := by
        rw [List.length_append]; omega
      have hr_fin : r < n := by omega
      rw [List.getD_eq_getElem _ _ hr_app, List.getElem_append_left hr_lt, List.getElem_ofFn]
      have hbit : tList[r]'hr = tBits ⟨r, hr_fin⟩ := by simp [tList]
      rw [hbit]
      cases tBits ⟨r, hr_fin⟩ <;> simp
    have hm0_items : ∀ (r : Nat) (hr : r < items.flatten.length),
        m0 ((1 + n + r : Nat) : Int) = BitVec.ofNat W (if items.flatten[r]'hr then 1 else 0) := by
      intro r hr
      dsimp only [m0]
      rw [loadWords_natCast, hinput, show 1 + n + r = (n + r) + 1 by omega, List.getD_cons_succ]
      let leftInts : List Int := List.ofFn fun j => if tBits j then (1 : Int) else 0
      let rightInts : List Int := items.flatten.map (fun b => if b then (1 : Int) else 0)
      have hmap_flat :
          (List.ofFn fun i => List.ofFn fun j => if wBits i j then (1 : Int) else 0).flatten =
            rightInts := by
        dsimp only [rightInts, items]
        rw [List.map_flatten, List.map_ofFn]
        apply congrArg List.flatten
        apply congrArg List.ofFn
        funext i
        dsimp only [Function.comp]
        apply List.ext_getElem
        · simp
        · intro j hj1 hj2; simp
      rw [hmap_flat]
      change BitVec.ofInt W ((leftInts ++ rightInts).getD (n + r) 0) = _
      have hleft_len : leftInts.length = n := List.length_ofFn
      have hright_len : rightInts.length = items.flatten.length := by
        dsimp only [rightInts]
        exact List.length_map _
      have htot_lt : n + r < (leftInts ++ rightInts).length := by
        rw [List.length_append, hleft_len, hright_len]; omega
      rw [List.getD_eq_getElem _ _ htot_lt,
        List.getElem_append_right (by rw [hleft_len]; omega)]
      have hIdx : ∀ (k : Nat) (hk : k = r) (hlt : k < rightInts.length),
          rightInts[k]'hlt = (if items.flatten[r]'hr then (1 : Int) else 0) := by
        rintro k rfl hlt
        dsimp only [rightInts]
        exact List.getElem_map _
      rw [hIdx _ (by rw [hleft_len]; omega) _]
      cases items.flatten[r]'hr <;> simp
    let tRem1 : Nat := 15 * n + 3 + (4 + (10 * n + 3 + (2 + ((10 * n + 11) * n + 3 + 3))))
    have hTotalTime : subsetSumSteps n = tRem1 + 12 := by
      dsimp [subsetSumSteps, tRem1]; ring
    let s1 : Int → BitVec W := updMem m0 (-3) (BitVec.ofNat W 1)
    let s2 : Int → BitVec W := updMem s1 (-2) (BitVec.ofNat W 0)
    let s3 : Int → BitVec W := updMem s2 (-1) (BitVec.ofNat W 0 - BitVec.ofNat W 1)
    let s4 : Int → BitVec W := updMem s3 (-4) (BitVec.ofNat W n)
    let s5 : Int → BitVec W := updMem s4 (-5) (BitVec.ofNat W 64)
    let mInit12 : Int → BitVec W := updMem s5 (-7) (BitVec.ofNat W (3 * n))
    have hStage1 : exec subsetSumProg (subsetSumSteps n) 0 m0 =
        exec subsetSumProg tRem1 12 mInit12 := by
      rw [hTotalTime, show tRem1 + 12 =
          (((((((((((tRem1 + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by omega]
      -- 0: one (-3)
      rw [exec_step_one _ _ _ _ m0 (by rfl)]
      change exec subsetSumProg _ 1 s1 = _
      -- 1: sub (-2) (-3) (-3)
      rw [exec_step_sub _ _ _ _ _ _ s1 (by rfl)]
      have hs1_3 : s1 (-3) = BitVec.ofNat W 1 := by dsimp only [s1]; exact updMem_same _ _ _
      rw [hs1_3, ofNat_sub_ofNat_of_le W (le_refl 1), show 1 - 1 = 0 by rfl]
      change exec subsetSumProg _ 2 s2 = _
      -- 2: sub (-1) (-2) (-3)
      rw [exec_step_sub _ _ _ _ _ _ s2 (by rfl)]
      have hs2_2 : s2 (-2) = BitVec.ofNat W 0 := by dsimp only [s2]; exact updMem_same _ _ _
      have hs2_3 : s2 (-3) = BitVec.ofNat W 1 := by
        dsimp only [s2]; rw [updMem_ne _ (-2) (-3) _ (by decide), hs1_3]
      rw [hs2_2, hs2_3]
      change exec subsetSumProg _ 3 s3 = _
      -- 3: load (-4) (-2)
      rw [exec_step_load _ _ _ _ _ s3 (by rfl)]
      have hs3_2 : s3 (-2) = BitVec.ofNat W 0 := by
        dsimp only [s3]; rw [updMem_ne _ (-1) (-2) _ (by decide), hs2_2]
      have h0_toInt : (BitVec.ofNat W 0).toInt = 0 :=
        ofNat_toInt_eq_natCast (by omega) (by omega)
      have hs3_0 : s3 0 = BitVec.ofNat W n := by
        dsimp only [s3, s2, s1]
        rw [updMem_ne _ (-1) 0 _ (by decide),
            updMem_ne _ (-2) 0 _ (by decide),
            updMem_ne _ (-3) 0 _ (by decide), hm0_zero]
      rw [hs3_2, h0_toInt, hs3_0]
      change exec subsetSumProg _ 4 s4 = _
      -- 4: add (-5) (-3) (-3)
      rw [exec_step_add _ _ _ _ _ _ s4 (by rfl)]
      have hs4_3 : s4 (-3) = BitVec.ofNat W 1 := by
        dsimp only [s4, s3]
        rw [updMem_ne _ (-4) (-3) _ (by decide),
            updMem_ne _ (-1) (-3) _ (by decide), hs2_3]
      rw [hs4_3, ofNat_add_ofNat, show 1 + 1 = 2 by rfl]
      -- 5: add (-5) (-5) (-5) -> 4
      rw [exec_step_add _ _ _ _ _ _ _ (by rfl), updMem_same, ofNat_add_ofNat,
          updMem_overwrite, show 2 + 2 = 4 by rfl]
      -- 6: add (-5) (-5) (-5) -> 8
      rw [exec_step_add _ _ _ _ _ _ _ (by rfl), updMem_same, ofNat_add_ofNat,
          updMem_overwrite, show 4 + 4 = 8 by rfl]
      -- 7: add (-5) (-5) (-5) -> 16
      rw [exec_step_add _ _ _ _ _ _ _ (by rfl), updMem_same, ofNat_add_ofNat,
          updMem_overwrite, show 8 + 8 = 16 by rfl]
      -- 8: add (-5) (-5) (-5) -> 32
      rw [exec_step_add _ _ _ _ _ _ _ (by rfl), updMem_same, ofNat_add_ofNat,
          updMem_overwrite, show 16 + 16 = 32 by rfl]
      -- 9: add (-5) (-5) (-5) -> 64
      rw [exec_step_add _ _ _ _ _ _ _ (by rfl), updMem_same, ofNat_add_ofNat,
          updMem_overwrite, show 32 + 32 = 64 by rfl]
      change exec subsetSumProg _ 10 s5 = _
      -- 10: add (-7) (-4) (-4) -> n + n
      rw [exec_step_add _ _ _ _ _ _ s5 (by rfl)]
      have hs5_4 : s5 (-4) = BitVec.ofNat W n := by
        dsimp only [s5, s4]; rw [updMem_ne _ (-5) (-4) _ (by decide), updMem_same]
      rw [hs5_4, ofNat_add_ofNat]
      -- 11: add (-7) (-7) (-4) -> 3 * n
      rw [exec_step_add _ _ _ _ _ _ _ (by rfl), updMem_same,
          updMem_ne _ (-7) (-4) _ (by decide), hs5_4, ofNat_add_ofNat,
          updMem_overwrite, show n + n + n = 3 * n by omega]
    let tRem2 : Nat := 4 + (10 * n + 3 + (2 + ((10 * n + 11) * n + 3 + 3)))
    have hRem1 : tRem1 = 5 * (3 * n) + 3 + tRem2 := by dsimp [tRem1, tRem2]; omega
    have hmInit_1 : mInit12 (-1) = BitVec.ofNat W 0 - BitVec.ofNat W 1 := by
      dsimp only [mInit12, s5, s4, s3]
      rw [updMem_ne _ (-7) (-1) _ (by decide),
          updMem_ne _ (-5) (-1) _ (by decide),
          updMem_ne _ (-4) (-1) _ (by decide), updMem_same]
    have hmInit_2 : mInit12 (-2) = BitVec.ofNat W 0 := by
      dsimp only [mInit12, s5, s4, s3, s2]
      rw [updMem_ne _ (-7) (-2) _ (by decide),
          updMem_ne _ (-5) (-2) _ (by decide),
          updMem_ne _ (-4) (-2) _ (by decide),
          updMem_ne _ (-1) (-2) _ (by decide), updMem_same]
    have hmInit_3 : mInit12 (-3) = BitVec.ofNat W 1 := by
      dsimp only [mInit12, s5, s4, s3, s2, s1]
      rw [updMem_ne _ (-7) (-3) _ (by decide),
          updMem_ne _ (-5) (-3) _ (by decide),
          updMem_ne _ (-4) (-3) _ (by decide),
          updMem_ne _ (-1) (-3) _ (by decide),
          updMem_ne _ (-2) (-3) _ (by decide), updMem_same]
    have hmInit_4 : mInit12 (-4) = BitVec.ofNat W n := by
      dsimp only [mInit12, s5, s4]
      rw [updMem_ne _ (-7) (-4) _ (by decide),
          updMem_ne _ (-5) (-4) _ (by decide), updMem_same]
    have hmInit_5 : mInit12 (-5) = BitVec.ofNat W 64 := by
      dsimp only [mInit12, s5]
      rw [updMem_ne _ (-7) (-5) _ (by decide), updMem_same]
    obtain ⟨mAfterB, hexecB, hmB5, hmB_keep⟩ :=
      exec_loop_B hW2 (3 * n) 64 tRem2 mInit12 (by omega)
        hmInit_1 hmInit_2 hmInit_3 hmInit_5 (by dsimp only [mInit12]; exact updMem_same _ _ _)
    have h64_pow : 64 * 2 ^ (3 * n) = B := by
      dsimp [B, K]
      rw [show 3 * n + 6 = 6 + 3 * n by omega, Nat.pow_add]
    rw [h64_pow] at hmB5
    let tRem3 : Nat := 2 + ((10 * n + 11) * n + 3 + 3)
    let p1 : Int → BitVec W := updMem mAfterB (-6) (BitVec.ofNat W (B - 1))
    let p2 : Int → BitVec W := updMem p1 (-8) (BitVec.ofNat W 1)
    let p3 : Int → BitVec W := updMem p2 (-10) (BitVec.ofNat W 1)
    let mPreS : Int → BitVec W := updMem p3 (-13) (BitVec.ofNat W n)
    have hmB_3 : mAfterB (-3) = BitVec.ofNat W 1 := by
      rw [hmB_keep (-3) (by decide) (by decide) (by decide), hmInit_3]
    have hmB_2 : mAfterB (-2) = BitVec.ofNat W 0 := by
      rw [hmB_keep (-2) (by decide) (by decide) (by decide), hmInit_2]
    have hmB_4 : mAfterB (-4) = BitVec.ofNat W n := by
      rw [hmB_keep (-4) (by decide) (by decide) (by decide), hmInit_4]
    have hmB_1 : mAfterB (-1) = BitVec.ofNat W 0 - BitVec.ofNat W 1 := by
      rw [hmB_keep (-1) (by decide) (by decide) (by decide), hmInit_1]
    have hStage3 : exec subsetSumProg tRem2 18 mAfterB =
        exec subsetSumProg (10 * tList.length + 3 + tRem3) 22 mPreS := by
      let tNext := 10 * tList.length + 3 + tRem3
      have htime3 : tRem2 = (((tNext + 1) + 1) + 1) + 1 := by
        dsimp [tRem2, tNext]; rw [htList_len]; omega
      rw [htime3]
      -- 18: sub (-6) (-5) (-3)
      rw [exec_step_sub _ _ _ _ _ _ mAfterB (by rfl), hmB5, hmB_3,
          ofNat_sub_ofNat_of_le W hB1]
      change exec subsetSumProg (((tNext + 1) + 1) + 1) 19 p1 = _
      -- 19: add (-8) (-3) (-2)
      rw [exec_step_add _ _ _ _ _ _ p1 (by rfl)]
      have hp1_3 : p1 (-3) = BitVec.ofNat W 1 := by
        dsimp only [p1]; rw [updMem_ne _ (-6) (-3) _ (by decide), hmB_3]
      have hp1_2 : p1 (-2) = BitVec.ofNat W 0 := by
        dsimp only [p1]; rw [updMem_ne _ (-6) (-2) _ (by decide), hmB_2]
      rw [hp1_3, hp1_2, ofNat_add_ofNat, show 1 + 0 = 1 by rfl]
      change exec subsetSumProg ((tNext + 1) + 1) 20 p2 = _
      -- 20: add (-10) (-3) (-2)
      rw [exec_step_add _ _ _ _ _ _ p2 (by rfl)]
      have hp2_3 : p2 (-3) = BitVec.ofNat W 1 := by
        dsimp only [p2]; rw [updMem_ne _ (-8) (-3) _ (by decide), hp1_3]
      have hp2_2 : p2 (-2) = BitVec.ofNat W 0 := by
        dsimp only [p2]; rw [updMem_ne _ (-8) (-2) _ (by decide), hp1_2]
      rw [hp2_3, hp2_2, ofNat_add_ofNat, show 1 + 0 = 1 by rfl]
      change exec subsetSumProg (tNext + 1) 21 p3 = _
      -- 21: add (-13) (-4) (-2)
      rw [exec_step_add _ _ _ _ _ _ p3 (by rfl)]
      have hp3_4 : p3 (-4) = BitVec.ofNat W n := by
        dsimp only [p3, p2, p1]
        rw [updMem_ne _ (-10) (-4) _ (by decide),
            updMem_ne _ (-8) (-4) _ (by decide),
            updMem_ne _ (-6) (-4) _ (by decide), hmB_4]
      have hp3_2 : p3 (-2) = BitVec.ofNat W 0 := by
        dsimp only [p3]; rw [updMem_ne _ (-10) (-2) _ (by decide), hp2_2]
      rw [hp3_4, hp3_2, ofNat_add_ofNat, Nat.add_zero]
      rfl
    have hCode22 :
        subsetSumProg.getD 22 .reject = .sub (-9) (-2) (-13) ∧
        subsetSumProg.getD (22 + 1) .reject = .bltz (-9) (22 + 3) ∧
        subsetSumProg.getD (22 + 2) .reject = .bltz (-1) (22 + 11) ∧
        subsetSumProg.getD (22 + 3) .reject = .mul (-10) (-10) (-10) ∧
        subsetSumProg.getD (22 + 4) .reject = .load (-9) (-8) ∧
        subsetSumProg.getD (22 + 5) .reject = .add (-8) (-8) (-3) ∧
        subsetSumProg.getD (22 + 6) .reject = .mul (-9) (-9) (-6) ∧
        subsetSumProg.getD (22 + 7) .reject = .add (-9) (-9) (-3) ∧
        subsetSumProg.getD (22 + 8) .reject = .mul (-10) (-10) (-9) ∧
        subsetSumProg.getD (22 + 9) .reject = .sub (-13) (-13) (-3) ∧
        subsetSumProg.getD (22 + 10) .reject = .bltz (-1) 22 := by
      decide
    have hmPreS_other : ∀ a : Int, a ≠ -13 → a ≠ -10 → a ≠ -8 → a ≠ -6 → mPreS a = mAfterB a := by
      intro a h13 h10 h8 h6
      dsimp only [mPreS, p3, p2, p1]
      rw [updMem_ne _ (-13) a _ h13,
          updMem_ne _ (-10) a _ h10,
          updMem_ne _ (-8) a _ h8,
          updMem_ne _ (-6) a _ h6]
    have hmPreS_pos : ∀ p : Nat, mPreS (p : Int) = m0 (p : Int) := by
      intro p
      rw [hmPreS_other (p : Int) (by omega) (by omega) (by omega) (by omega),
          hmB_keep (p : Int) (by omega) (by omega) (by omega)]
      dsimp only [mInit12, s5, s4, s3, s2, s1]
      rw [updMem_ne _ (-7) _ _ (by omega),
          updMem_ne _ (-5) _ _ (by omega),
          updMem_ne _ (-4) _ _ (by omega),
          updMem_ne _ (-1) _ _ (by omega),
          updMem_ne _ (-2) _ _ (by omega),
          updMem_ne _ (-3) _ _ (by omega)]
    obtain ⟨mAfterS, hexecS, hmS10, hmS8, hmS_keep⟩ :=
      exec_horner_loop hW2 B hB1 (-10) 22 (by decide)
        ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
        hCode22 tList 0 1 tRem3 mPreS (by rw [htList_len]; omega)
        (fun r hr => by rw [hmPreS_pos]; exact hm0_target r hr)
        (by rw [hmPreS_other (-1) (by decide) (by decide) (by decide) (by decide), hmB_1])
        (by rw [hmPreS_other (-2) (by decide) (by decide) (by decide) (by decide), hmB_2])
        (by rw [hmPreS_other (-3) (by decide) (by decide) (by decide) (by decide), hmB_3])
        (by
          dsimp only [mPreS, p3, p2, p1]
          rw [updMem_ne _ (-13) (-6) _ (by decide),
              updMem_ne _ (-10) (-6) _ (by decide),
              updMem_ne _ (-8) (-6) _ (by decide), updMem_same])
        (by
          dsimp only [mPreS, p3, p2]
          rw [updMem_ne _ (-13) (-8) _ (by decide),
              updMem_ne _ (-10) (-8) _ (by decide), updMem_same])
        (by dsimp only [mPreS]; rw [updMem_same, htList_len])
        (by
          dsimp only [mPreS, p3]
          rw [updMem_ne _ (-13) (-10) _ (by decide), updMem_same]; simp)
    let q1 : Int → BitVec W := updMem mAfterS (-11) (BitVec.ofNat W 1)
    let mPreI : Int → BitVec W := updMem q1 (-12) (BitVec.ofNat W items.length)
    have hmS_3 : mAfterS (-3) = BitVec.ofNat W 1 := by
      rw [hmS_keep (-3) (by decide) (by decide) (by decide) (by decide),
          hmPreS_other (-3) (by decide) (by decide) (by decide) (by decide), hmB_3]
    have hmS_2 : mAfterS (-2) = BitVec.ofNat W 0 := by
      rw [hmS_keep (-2) (by decide) (by decide) (by decide) (by decide),
          hmPreS_other (-2) (by decide) (by decide) (by decide) (by decide), hmB_2]
    have hmS_4 : mAfterS (-4) = BitVec.ofNat W n := by
      rw [hmS_keep (-4) (by decide) (by decide) (by decide) (by decide),
          hmPreS_other (-4) (by decide) (by decide) (by decide) (by decide), hmB_4]
    have hmS_1 : mAfterS (-1) = BitVec.ofNat W 0 - BitVec.ofNat W 1 := by
      rw [hmS_keep (-1) (by decide) (by decide) (by decide) (by decide),
          hmPreS_other (-1) (by decide) (by decide) (by decide) (by decide), hmB_1]
    have hmS_6 : mAfterS (-6) = BitVec.ofNat W (B - 1) := by
      rw [hmS_keep (-6) (by decide) (by decide) (by decide) (by decide)]
      dsimp only [mPreS, p3, p2, p1]
      rw [updMem_ne _ (-13) (-6) _ (by decide),
          updMem_ne _ (-10) (-6) _ (by decide),
          updMem_ne _ (-8) (-6) _ (by decide), updMem_same]
    have hStage5 : exec subsetSumProg tRem3 33 mAfterS =
        exec subsetSumProg ((10 * n + 11) * items.length + 3 + 3) 35 mPreI := by
      let tNext := (10 * n + 11) * items.length + 3 + 3
      have htime5 : tRem3 = (tNext + 1) + 1 := by
        dsimp [tRem3, tNext]; rw [hitems_len]; omega
      rw [htime5]
      -- 33: add (-11) (-3) (-2)
      rw [exec_step_add _ _ _ _ _ _ mAfterS (by rfl), hmS_3, hmS_2,
          ofNat_add_ofNat, show 1 + 0 = 1 by rfl]
      change exec subsetSumProg (tNext + 1) 34 q1 = _
      -- 34: add (-12) (-4) (-2)
      rw [exec_step_add _ _ _ _ _ _ q1 (by rfl)]
      have hq1_4 : q1 (-4) = BitVec.ofNat W n := by
        dsimp only [q1]; rw [updMem_ne _ (-11) (-4) _ (by decide), hmS_4]
      have hq1_2 : q1 (-2) = BitVec.ofNat W 0 := by
        dsimp only [q1]; rw [updMem_ne _ (-11) (-2) _ (by decide), hmS_2]
      have hbv_len : BitVec.ofNat W (n + 0) = BitVec.ofNat W items.length :=
        congrArg (BitVec.ofNat W) hitems_len.symm
      rw [hq1_4, hq1_2, ofNat_add_ofNat, hbv_len]
    have hmPreI_pos : ∀ p : Nat, mPreI (p : Int) = m0 (p : Int) := by
      intro p
      dsimp only [mPreI, q1]
      rw [updMem_ne _ (-12) (p : Int) _ (by omega),
          updMem_ne _ (-11) (p : Int) _ (by omega),
          hmS_keep (p : Int) (by omega) (by omega) (by omega) (by omega)]
      exact hmPreS_pos p
    obtain ⟨mEnd, hexecI, hmEnd11, hmEnd_keep⟩ :=
      exec_outer_loop hW2 B n hB1 items 1 (1 + n) 3 mPreI
        hitems_rows (by rw [hitems_len]; omega)
        (by rw [hitems_flat_len]; omega)
        (fun r hr => by rw [hmPreI_pos]; exact hm0_items r hr)
        (by
          dsimp only [mPreI, q1]
          rw [updMem_ne _ (-12) (-1) _ (by decide),
              updMem_ne _ (-11) (-1) _ (by decide), hmS_1])
        (by
          dsimp only [mPreI, q1]
          rw [updMem_ne _ (-12) (-2) _ (by decide),
              updMem_ne _ (-11) (-2) _ (by decide), hmS_2])
        (by
          dsimp only [mPreI, q1]
          rw [updMem_ne _ (-12) (-3) _ (by decide),
              updMem_ne _ (-11) (-3) _ (by decide), hmS_3])
        (by
          dsimp only [mPreI, q1]
          rw [updMem_ne _ (-12) (-4) _ (by decide),
              updMem_ne _ (-11) (-4) _ (by decide), hmS_4])
        (by
          dsimp only [mPreI, q1]
          rw [updMem_ne _ (-12) (-6) _ (by decide),
              updMem_ne _ (-11) (-6) _ (by decide), hmS_6])
        (by
          dsimp only [mPreI, q1]
          rw [updMem_ne _ (-12) (-8) _ (by decide),
              updMem_ne _ (-11) (-8) _ (by decide), hmS8, htList_len])
        (by dsimp only [mPreI, q1]; rw [updMem_ne _ (-12) (-11) _ (by decide), updMem_same])
        (by dsimp only [mPreI]; exact updMem_same _ _ _)
    have hTo55 : exec subsetSumProg (subsetSumSteps n) 0 m0 =
        exec subsetSumProg 3 55 mEnd := by
      rw [hStage1, hRem1, hexecB, hStage3, hexecS, show 22 + 11 = 33 by rfl, hStage5, hexecI]
    have hmEnd10 : mEnd (-10) = BitVec.ofNat W (B ^ S) := by
      rw [hmEnd_keep (-10) (Or.inr rfl)]
      dsimp only [mPreI, q1]
      rw [updMem_ne _ (-12) (-10) _ (by decide),
          updMem_ne _ (-11) (-10) _ (by decide), hmS10]
    let ws : List Nat := List.ofFn fun i : Fin n => hornerBits 0 (List.ofFn (wBits i))
    have hitems_map : items.map (fun row => 1 + B ^ hornerBits 0 row) =
        ws.map (fun w => 1 + B ^ w) := by
      apply List.ext_getElem
      · simp [items, ws]
      · intro i hi1 hi2
        simp [items, ws]
    rw [one_mul, hitems_map] at hmEnd11
    let bvG : BitVec W := BitVec.ofNat W ((ws.map (fun w => 1 + B ^ w)).prod)
    let bvBS : BitVec W := BitVec.ofNat W (B ^ S)
    let mFinal : Int → BitVec W := updMem mEnd (-9) (bvG - bvBS)
    have hWrapIff : ¬ ((bvG - bvBS).toInt < 0) ↔ (∃ sub ∈ sublists ws, sub.sum = S) :=
      subsetSum_twoComplement_wrap_iff ws S K (by dsimp [ws, K]; rw [List.length_ofFn]; omega)
    have hyes_eq : BinarySubsetSum.yes x ↔ (∃ sub ∈ sublists ws, sub.sum = S) := Iff.rfl
    by_cases hneg : (bvG - bvBS).toInt < 0
    · refine ⟨false, mFinal, ?_, ?_, trivial⟩
      · change exec subsetSumProg (subsetSumSteps n) 0 m0 = some (false, mFinal)
        rw [hTo55, show (3 : Nat) = ((0 + 1) + 1) + 1 by rfl]
        rw [exec_step_sub _ _ _ _ _ _ mEnd (by rfl), hmEnd11, hmEnd10]
        change exec subsetSumProg ((0 + 1) + 1) 56 mFinal = _
        rw [exec_step_bltz_true _ _ _ _ _ mFinal (by rfl)
          (by dsimp only [mFinal]; rw [updMem_same]; exact hneg)]
        exact exec_step_reject _ 0 58 mFinal (by rfl)
      · rw [hyes_eq]
        simp only [Bool.false_eq_true, false_iff]
        intro hyes
        exact (hWrapIff.mpr hyes) hneg
    · refine ⟨true, mFinal, ?_, ?_, trivial⟩
      · change exec subsetSumProg (subsetSumSteps n) 0 m0 = some (true, mFinal)
        rw [hTo55, show (3 : Nat) = ((0 + 1) + 1) + 1 by rfl]
        rw [exec_step_sub _ _ _ _ _ _ mEnd (by rfl), hmEnd11, hmEnd10]
        change exec subsetSumProg ((0 + 1) + 1) 56 mFinal = _
        rw [exec_step_bltz_false _ _ _ _ _ mFinal (by rfl)
          (by dsimp only [mFinal]; rw [updMem_same]; exact hneg)]
        exact exec_step_accept _ 0 57 mFinal (by rfl)
      · rw [hyes_eq]
        simp only [true_iff]
        exact hWrapIff.mp hneg

end AnthropicWordRAM

#print axioms AnthropicVpVnp.vp_eq_textbookVP
#print axioms AnthropicVpVnp.separationClosure_imp_separation
#print axioms AnthropicETH.ethIsFalse_iff_forall_pos_inTime
#print axioms AnthropicETH.dedup_isKCNF_and_satisfiable
#print axioms AnthropicWordRAM.wordRam_unit_cost_mul_arbitrary_width
#print axioms AnthropicWordRAM.solvedInTime_imp_solvedInExactLogWidth
#print axioms AnthropicWordRAM.solvedInTime_imp_wordBoundedStaticAddresses
#print axioms AnthropicWordRAM.subsetSum_twoComplement_wrap_iff
#print axioms AnthropicWordRAM.binarySubsetSum_yes_iff_exists_mask
#print axioms AnthropicWordRAM.binarySubsetSum_solvedInTimeExistsW
