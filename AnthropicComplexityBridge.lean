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

end AnthropicWordRAM

#print axioms AnthropicVpVnp.vp_eq_textbookVP
#print axioms AnthropicVpVnp.separationClosure_imp_separation
#print axioms AnthropicETH.ethIsFalse_iff_forall_pos_inTime
#print axioms AnthropicETH.dedup_isKCNF_and_satisfiable
#print axioms AnthropicWordRAM.wordRam_unit_cost_mul_arbitrary_width
