module

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# Clean-Room Two-Level Order-of-Magnitude (`oom`) & Positivity-Free Rational Certificate Engine

Co-architected with `gpt-6.3-astra` (`mumo` round `d4985c82`) on stock `Mathlib`
(`leanprover/lean4:v4.36.0`), providing a `0`-`sorry`, `0`-`native_decide`, 6-kernel-friendly
(`con-leche`, `con-ron`, `nanoda_bin`, `leanchecker-paranoid`, `lean4lean`, `Lean default`)
two-level order-of-magnitude inequality and asymptotic `Filter.atTop` certificate calculus:

1. **Log Level (`L x = Nat.clog 2 x` & Dyadic Boxes `2^lo ≤ x ≤ 2^hi`):**
   Converts nonlinear multiplicative and power inequalities (`x * y`, `x ^ k`, `x + y` with
   explicit `+ 1` rounding loss) into linear integer inequalities without normalizing giant powers.
2. **Unconditional `Nat.clog 2` Adapter (`clogCert_of_pos`):**
   Connects `ClogCert x` unconditionally to Mathlib's `Nat.clog 2 x` for every `0 < x`, with
   sharpness witness `L (3 ^ 3) = 5 < 6 = 3 * L 3` demonstrating why `L (x ^ k) ≤ L x * k` is
   strictly an inequality.
3. **Value Level (`V`), Positivity-Free Shifted Rationals (`qp a b = (a + 1) / (b + 1)`), and
   Base-256 Chunked Exponentiation (`cPow`):**
   Eliminates `denom ≠ 0` proof obligations structurally (`0 < qp a b`, `qp 0 0 = 1`), reduces
   rational comparisons to cross-multiplied naturals, and decomposes powers in base `256`.
4. **Certified `OomExpr` Reified Interval Evaluator (`OomExpr.eval`, `OomExpr.evalBox_sound`):**
   Reifies syntactic arithmetic expressions with atom box environments into certified dyadic boxes.
5. **Eventual `Filter.atTop` Dominance (`eventually_dyadic_affine`, `eventuallyLT_dyadic_affine`):**
   Synthesizes explicit `atTop` thresholds for exponential growth comparisons.
-/

set_option autoImplicit false

@[expose] public section

namespace LogRelaxOomBridge

open Filter

/-! ## 1. Dyadic Exponent Intervals (`Lower`, `Upper`, `Box`) and `Nat.clog 2` Interface -/

/-- Ceiling binary logarithm `⌈log₂ x⌉`. -/
def L (x : ℕ) : ℕ :=
  Nat.clog 2 x

/-- Value-level identity tag distinguishing exact value comparisons from log-level relaxations. -/
def V (x : ℕ) : ℕ :=
  x

/-- Dyadic lower bound `2 ^ a ≤ x`. -/
def Lower (x a : ℕ) : Prop :=
  2 ^ a ≤ x

/-- Dyadic upper bound `x ≤ 2 ^ a`. -/
def Upper (x a : ℕ) : Prop :=
  x ≤ 2 ^ a

/-- Two-sided dyadic enclosure `2 ^ lo ≤ x ≤ 2 ^ hi`. -/
structure Box (x lo hi : ℕ) : Prop where
  lower : Lower x lo
  upper : Upper x hi

/-- Specification of ceiling binary logarithm `L x = Nat.clog 2 x` on positive naturals. -/
structure ClogCert (x : ℕ) : Prop where
  pos : 0 < x
  upper : Upper x (L x)
  minimal : ∀ k : ℕ, Upper x k → L x ≤ k

theorem V_eq (x : ℕ) : V x = x := rfl

theorem twoPow_pos (n : ℕ) : 0 < 2 ^ n :=
  Nat.pos_of_ne_zero (by positivity)

theorem twoPow_mono {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by omega) h

theorem twoPow_strict {a b : ℕ} (h : a < b) : 2 ^ a < 2 ^ b :=
  Nat.pow_lt_pow_right (by omega) h

theorem lower_weaken {x a b : ℕ} (h : Lower x a) (hab : b ≤ a) : Lower x b :=
  le_trans (twoPow_mono hab) h

theorem upper_weaken {x a b : ℕ} (h : Upper x a) (hab : a ≤ b) : Upper x b :=
  le_trans h (twoPow_mono hab)

theorem box_exact (a : ℕ) : Box (2 ^ a) a a :=
  ⟨le_rfl, le_rfl⟩

theorem box_one : Box 1 0 0 := by
  constructor <;> simp [Lower, Upper]

theorem lower_pos {x a : ℕ} (h : Lower x a) : 0 < x :=
  lt_of_lt_of_le (twoPow_pos a) h

theorem box_pos {x a b : ℕ} (h : Box x a b) : 0 < x :=
  lower_pos h.lower

theorem box_order {x a b : ℕ} (h : Box x a b) : a ≤ b := by
  by_contra hn
  have ht : 2 ^ b < 2 ^ a := twoPow_strict (by omega)
  exact (not_lt_of_ge (le_trans h.lower h.upper)) ht

/-! ## 2. Multiplicative, Power, and Additive Log-Relaxation Rules -/

theorem lower_mul {x y a b : ℕ} (hx : Lower x a) (hy : Lower y b) :
    Lower (x * y) (a + b) := by
  unfold Lower at *
  rw [pow_add]
  exact Nat.mul_le_mul hx hy

theorem upper_mul {x y a b : ℕ} (hx : Upper x a) (hy : Upper y b) :
    Upper (x * y) (a + b) := by
  unfold Upper at *
  rw [pow_add]
  exact Nat.mul_le_mul hx hy

theorem box_mul {x y a b c d : ℕ} (hx : Box x a b) (hy : Box y c d) :
    Box (x * y) (a + c) (b + d) :=
  ⟨lower_mul hx.lower hy.lower, upper_mul hx.upper hy.upper⟩

theorem lower_pow {x a : ℕ} (hx : Lower x a) (k : ℕ) :
    Lower (x ^ k) (a * k) := by
  unfold Lower at *
  rw [pow_mul]
  exact Nat.pow_le_pow_left hx k

theorem upper_pow {x a : ℕ} (hx : Upper x a) (k : ℕ) :
    Upper (x ^ k) (a * k) := by
  unfold Upper at *
  rw [pow_mul]
  exact Nat.pow_le_pow_left hx k

theorem box_pow {x a b : ℕ} (hx : Box x a b) (k : ℕ) :
    Box (x ^ k) (a * k) (b * k) :=
  ⟨lower_pow hx.lower k, upper_pow hx.upper k⟩

theorem lower_add_left {x a : ℕ} (hx : Lower x a) (y : ℕ) :
    Lower (x + y) a :=
  le_trans hx (Nat.le_add_right x y)

theorem lower_add_right {y a : ℕ} (hy : Lower y a) (x : ℕ) :
    Lower (x + y) a :=
  le_trans hy (Nat.le_add_left y x)

theorem upper_add {x y a b : ℕ} (hx : Upper x a) (hy : Upper y b) :
    Upper (x + y) (max a b + 1) := by
  have hx' := upper_weaken hx (le_max_left a b)
  have hy' := upper_weaken hy (le_max_right a b)
  unfold Upper at *
  rw [pow_succ]
  omega

theorem box_add {x y a b c d : ℕ} (hx : Box x a b) (hy : Box y c d) :
    Box (x + y) (max a c) (max b d + 1) := by
  constructor
  · rcases le_total a c with h | h
    · rw [max_eq_right h]
      exact lower_add_right hy.lower x
    · rw [max_eq_left h]
      exact lower_add_left hx.lower y
  · exact upper_add hx.upper hy.upper

theorem compare_le {x y a b : ℕ} (hx : Upper x a) (hy : Lower y b) (hab : a ≤ b) :
    x ≤ y :=
  le_trans hx (le_trans (twoPow_mono hab) hy)

theorem compare_lt {x y a b : ℕ} (hx : Upper x a) (hy : Lower y b) (hab : a < b) :
    x < y :=
  lt_of_le_of_lt hx (lt_of_lt_of_le (twoPow_strict hab) hy)

/-! ## 3. Unconditional `Nat.clog 2` Adapter & Rounding-Loss Sharpness -/

/-- Unconditional discharge of `ClogCert x` from Mathlib's `Nat.clog 2` for every `0 < x`,
together with explicit handling of `L 0 = 0`. -/
theorem L_zero : L 0 = 0 :=
  Nat.clog_zero_right 2

theorem clogCert_of_pos {x : ℕ} (hx : 0 < x) : ClogCert x := by
  refine ⟨hx, ?_, ?_⟩
  · unfold Upper L
    exact Nat.le_pow_clog (by omega) x
  · intro k hk
    unfold Upper at hk
    unfold L
    exact (Nat.clog_le_iff_le_pow (by omega)).mpr hk

theorem clog_mul_le {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    L (x * y) ≤ L x + L y :=
  (clogCert_of_pos (Nat.mul_pos hx hy)).minimal _
    (upper_mul (clogCert_of_pos hx).upper (clogCert_of_pos hy).upper)

theorem clog_pow_le {x : ℕ} (hx : 0 < x) (k : ℕ) :
    L (x ^ k) ≤ L x * k :=
  (clogCert_of_pos (Nat.pos_of_ne_zero (pow_ne_zero k (Nat.ne_of_gt hx)))).minimal _
    (upper_pow (clogCert_of_pos hx).upper k)

theorem clog_add_le {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    L (x + y) ≤ max (L x) (L y) + 1 :=
  (clogCert_of_pos (Nat.add_pos_left hx y)).minimal _
    (upper_add (clogCert_of_pos hx).upper (clogCert_of_pos hy).upper)

theorem clog_strict_lower {x k : ℕ} (hx : ClogCert x) (h : k < L x) :
    2 ^ k < x := by
  by_contra hn
  have hu : Upper x k := le_of_not_gt hn
  exact (not_le_of_gt h) (hx.minimal k hu)

theorem clog_box_of_pos {x : ℕ} (hx : 0 < x) :
    Box x (L x - 1) (L x) := by
  have hc := clogCert_of_pos hx
  refine ⟨?_, hc.upper⟩
  by_cases h : L x = 0
  · simp only [h, Nat.zero_sub, Lower, pow_zero]
    exact hx
  · exact le_of_lt (clog_strict_lower hc (by omega))

theorem clog_add_le_of_pos_sum {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    L x + L y ≤ L (x * y) + 1 := by
  by_cases hLx : L x = 0
  · have hu : x ≤ 2 ^ 0 := by
      have h := (clogCert_of_pos hx).upper
      unfold Upper at h
      rwa [hLx] at h
    have hx1 : x = 1 := by omega
    rw [hLx, hx1, one_mul]
    omega
  · by_cases hLy : L y = 0
    · have hu : y ≤ 2 ^ 0 := by
        have h := (clogCert_of_pos hy).upper
        unfold Upper at h
        rwa [hLy] at h
      have hy1 : y = 1 := by omega
      rw [hLy, hy1, mul_one]
      omega
    · have hcx := clogCert_of_pos hx
      have hcy := clogCert_of_pos hy
      have hcxy := clogCert_of_pos (Nat.mul_pos hx hy)
      have hx_gt : 2 ^ (L x - 1) < x := clog_strict_lower hcx (by omega)
      have hy_gt : 2 ^ (L y - 1) < y := clog_strict_lower hcy (by omega)
      have hmul_gt : 2 ^ ((L x - 1) + (L y - 1)) < x * y := by
        rw [pow_add]
        exact Nat.mul_lt_mul_of_lt_of_lt hx_gt hy_gt
      have hxy_le : x * y ≤ 2 ^ L (x * y) := hcxy.upper
      have hpow_lt : 2 ^ ((L x - 1) + (L y - 1)) < 2 ^ L (x * y) :=
        lt_of_lt_of_le hmul_gt hxy_le
      have hexp_lt : (L x - 1) + (L y - 1) < L (x * y) := by
        by_contra hge
        exact not_le_of_gt hpow_lt (twoPow_mono (by omega))
      omega

/-- Sharpness witness (`gpt-6.3-astra` §4.2): `L (3 ^ 3) = 5 < 6 = 3 * L 3`, proving that
`L (x ^ k) ≤ k * L x` cannot be strengthened to equality. -/
theorem clog_pow_strict_ineq_witness :
    L (3 ^ 3) = 5 ∧ 3 * L 3 = 6 ∧ L (3 ^ 3) < 3 * L 3 := by
  have h27 : L (3 ^ 3) = 5 := by
    apply le_antisymm
    · exact (clogCert_of_pos (by norm_num : 0 < 3 ^ 3)).minimal 5 (by norm_num [Upper])
    · by_contra hlt
      have hu : Upper (3 ^ 3) 4 :=
        upper_weaken (clogCert_of_pos (by norm_num : 0 < 3 ^ 3)).upper (by omega)
      unfold Upper at hu
      omega
  have h3 : L 3 = 2 := by
    apply le_antisymm
    · exact (clogCert_of_pos (by norm_num : 0 < 3)).minimal 2 (by norm_num [Upper])
    · by_contra hlt
      have hu : Upper 3 1 :=
        upper_weaken (clogCert_of_pos (by norm_num : 0 < 3)).upper (by omega)
      unfold Upper at hu
      omega
  exact ⟨h27, by omega, by omega⟩

/-! ## 4. Positivity-Free Shifted Rationals (`qp a b = (a + 1) / (b + 1)`) & Base-256 `cPow` -/

/-- Shifted positive rational `(a + 1) / (b + 1) ∈ ℚ`, structurally positive with zero
denominator-nonvanishing obligations (`qp 0 0 = 1`). -/
def qp (a b : ℕ) : ℚ :=
  ((a : ℚ) + 1) / ((b : ℚ) + 1)

theorem qp_pos (a b : ℕ) : 0 < qp a b := by
  unfold qp
  positivity

theorem qp_self (a : ℕ) : qp a a = 1 := by
  unfold qp
  exact div_self (by positivity)

theorem qp_zero_zero : qp 0 0 = 1 :=
  qp_self 0

theorem qp_inv (a b : ℕ) : (qp a b)⁻¹ = qp b a := by
  unfold qp
  rw [inv_div]

theorem qp_le_iff (a b c d : ℕ) :
    qp a b ≤ qp c d ↔ (a + 1) * (d + 1) ≤ (c + 1) * (b + 1) := by
  unfold qp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast Iff.rfl

theorem qp_lt_iff (a b c d : ℕ) :
    qp a b < qp c d ↔ (a + 1) * (d + 1) < (c + 1) * (b + 1) := by
  unfold qp
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast Iff.rfl

theorem qp_compare_dyadic {a b c d i j : ℕ}
    (hu : Upper ((a + 1) * (d + 1)) i)
    (hl : Lower ((c + 1) * (b + 1)) j)
    (hij : i ≤ j) : qp a b ≤ qp c d :=
  (qp_le_iff a b c d).mpr (compare_le hu hl hij)

/-- Base-256 chunked power decomposition `cPow x n = (x ^ 256) ^ (n / 256) * x ^ (n % 256)`. -/
def cPow (x n : ℕ) : ℕ :=
  (x ^ 256) ^ (n / 256) * x ^ (n % 256)

theorem cPow_eq (x n : ℕ) : cPow x n = x ^ n := by
  unfold cPow
  rw [← pow_mul, ← pow_add]
  congr 1
  exact Nat.div_add_mod n 256

theorem cPow_box {x a b : ℕ} (hx : Box x a b) (n : ℕ) :
    Box (cPow x n) (a * n) (b * n) := by
  rw [cPow_eq]
  exact box_pow hx n

theorem cPow_compare {x y a b : ℕ} (hx : Upper x a) (hy : Lower y b)
    (m n : ℕ) (h : a * m ≤ b * n) :
    cPow x m ≤ cPow y n := by
  rw [cPow_eq, cPow_eq]
  exact compare_le (upper_pow hx m) (lower_pow hy n) h

/-! ## 5. Reified Two-Level `OomExpr` Soundness & Value-vs.-Log Level Separation -/

/-- Reified expression AST for automated dyadic-box propagation. -/
inductive OomExpr where
  | atom (idx : ℕ)
  | pow2 (exp : ℕ)
  | add  (e₁ e₂ : OomExpr)
  | mul  (e₁ e₂ : OomExpr)
  | pow  (e : OomExpr) (k : ℕ)

/-- Concrete `ℕ` semantics of an `OomExpr` under atom valuation `val : ℕ → ℕ`. -/
def OomExpr.eval (val : ℕ → ℕ) : OomExpr → ℕ
  | .atom i   => val i
  | .pow2 a   => 2 ^ a
  | .add x y  => x.eval val + y.eval val
  | .mul x y  => x.eval val * y.eval val
  | .pow x k  => (x.eval val) ^ k

/-- Synthesized dyadic `[lo, hi]` interval from atom box environment `env : ℕ → ℕ × ℕ`. -/
def OomExpr.evalBox (env : ℕ → ℕ × ℕ) : OomExpr → ℕ × ℕ
  | .atom i   => env i
  | .pow2 a   => (a, a)
  | .add x y  =>
      let (lx, ux) := x.evalBox env
      let (ly, uy) := y.evalBox env
      (max lx ly, max ux uy + 1)
  | .mul x y  =>
      let (lx, ux) := x.evalBox env
      let (ly, uy) := y.evalBox env
      (lx + ly, ux + uy)
  | .pow x k  =>
      let (lx, ux) := x.evalBox env
      (lx * k, ux * k)

/-- Universal soundness of `OomExpr.evalBox`: if every atom satisfies its environment box,
the synthesized `(lo, hi)` pair encloses `e.eval val`. -/
theorem OomExpr.evalBox_sound (val : ℕ → ℕ) (env : ℕ → ℕ × ℕ)
    (henv : ∀ i : ℕ, Box (val i) (env i).1 (env i).2) :
    ∀ e : OomExpr, Box (e.eval val) (e.evalBox env).1 (e.evalBox env).2
  | .atom i => henv i
  | .pow2 a => box_exact a
  | .add x y => box_add (x.evalBox_sound val env henv) (y.evalBox_sound val env henv)
  | .mul x y => box_mul (x.evalBox_sound val env henv) (y.evalBox_sound val env henv)
  | .pow x k => box_pow (x.evalBox_sound val env henv) k

/-- Symbolic million-exponent comparison (`cPow 3 1000000 ≤ cPow 16 500000`) proved in `O(1)`
kernel steps without evaluating `3 ^ 1000000` (`0` `native_decide`). -/
theorem regression_million_exponent_le :
    cPow 3 1000000 ≤ cPow 16 500000 := by
  apply cPow_compare (a := 2) (b := 4)
  · norm_num [Upper]
  · norm_num [Lower]
  · omega

/-- Strict million-exponent domination (`3 ^ 1000000 < 2 ^ 2000001`). -/
theorem regression_million_exponent_strict :
    3 ^ 1000000 < 2 ^ 2000001 := by
  apply compare_lt (a := 2 * 1000000) (b := 2000001)
  · exact upper_pow (by norm_num [Upper] : Upper 3 2) 1000000
  · exact le_rfl
  · omega

/-- Value-level vs. log-level separation (`gpt-6.3-astra` §5): `2^100 + 1 < 2^100 + 2` holds at
the value level by additive cancellation even though both sides share identical ceiling binary
logarithm `L = 101` (overlapping dyadic boxes `[100, 101]`). -/
theorem value_vs_log_overlap_separation :
    V (2 ^ 100 + 1) < V (2 ^ 100 + 2) ∧
      Box (2 ^ 100 + 1) 100 101 ∧ Box (2 ^ 100 + 2) 100 101 := by
  refine ⟨by unfold V; omega, ?_, ?_⟩
  · exact ⟨lower_add_left le_rfl 1, upper_add (x := 2 ^ 100) (y := 1) (a := 100) (b := 0) le_rfl (by norm_num [Upper])⟩
  · exact ⟨lower_add_left le_rfl 2, upper_add (x := 2 ^ 100) (y := 2) (a := 100) (b := 1) le_rfl (by norm_num [Upper])⟩

/-! ## 6. Eventual `Filter.atTop` Dominance -/

def EventuallyLE (f g : ℕ → ℕ) : Prop :=
  ∀ᶠ n in atTop, f n ≤ g n

def EventuallyLT (f g : ℕ → ℕ) : Prop :=
  ∀ᶠ n in atTop, f n < g n

theorem eventually_affine {a b c d : ℕ} (h : a < b) :
    ∀ᶠ n : ℕ in atTop, a * n + c ≤ b * n + d := by
  apply eventually_atTop.mpr
  refine ⟨c, fun n hn => ?_⟩
  have hs : a + 1 ≤ b := by omega
  have hm := Nat.mul_le_mul_right n hs
  rw [Nat.add_mul, one_mul] at hm
  omega

theorem eventually_dyadic_affine {f g : ℕ → ℕ} {a b c d : ℕ}
    (hu : ∀ n : ℕ, Upper (f n) (a * n + c))
    (hl : ∀ n : ℕ, Lower (g n) (b * n + d))
    (h : a < b) :
    EventuallyLE f g := by
  unfold EventuallyLE
  filter_upwards [eventually_affine (a := a) (b := b) (c := c) (d := d) h] with n hle
  exact compare_le (hu n) (hl n) hle

theorem eventuallyLT_dyadic_affine {f g : ℕ → ℕ} {a b c d : ℕ}
    (hu : ∀ n : ℕ, Upper (f n) (a * n + c))
    (hl : ∀ n : ℕ, Lower (g n) (b * n + d))
    (h : a < b) :
    EventuallyLT f g := by
  unfold EventuallyLT
  filter_upwards [eventually_affine (a := a) (b := b) (c := c + 1) (d := d) h] with n hle
  exact compare_lt (hu n) (hl n) (by omega)

theorem regression_eventual_exponential :
    EventuallyLT (fun n => 3 ^ (n + 50)) (fun n => 2 ^ (3 * n + 7)) := by
  apply eventuallyLT_dyadic_affine (a := 2) (b := 3) (c := 100) (d := 7)
  · intro n
    have h1 : Upper (3 ^ (n + 50)) (2 * (n + 50)) :=
      upper_pow (by norm_num [Upper] : Upper 3 2) (n + 50)
    simpa [Nat.mul_add] using h1
  · intro n
    exact le_rfl
  · omega

end LogRelaxOomBridge

/-! ## 7. Axiom Verification (`[propext, Classical.choice, Quot.sound]` Exclusively) -/

#print axioms LogRelaxOomBridge.clogCert_of_pos
#print axioms LogRelaxOomBridge.clog_mul_le
#print axioms LogRelaxOomBridge.clog_pow_le
#print axioms LogRelaxOomBridge.clog_add_le
#print axioms LogRelaxOomBridge.clog_add_le_of_pos_sum
#print axioms LogRelaxOomBridge.clog_pow_strict_ineq_witness
#print axioms LogRelaxOomBridge.qp_le_iff
#print axioms LogRelaxOomBridge.qp_compare_dyadic
#print axioms LogRelaxOomBridge.cPow_eq
#print axioms LogRelaxOomBridge.OomExpr.evalBox_sound
#print axioms LogRelaxOomBridge.regression_million_exponent_le
#print axioms LogRelaxOomBridge.regression_million_exponent_strict
#print axioms LogRelaxOomBridge.value_vs_log_overlap_separation
#print axioms LogRelaxOomBridge.eventually_dyadic_affine
#print axioms LogRelaxOomBridge.eventuallyLT_dyadic_affine
#print axioms LogRelaxOomBridge.regression_eventual_exponential
