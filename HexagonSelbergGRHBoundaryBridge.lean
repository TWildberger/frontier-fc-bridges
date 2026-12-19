module

public import CrossLabGRHBridge
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.PSeriesComplex
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Mathlib.NumberTheory.LSeries.Convolution
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.HardyZ
public import Mathlib.NumberTheory.LSeries.HurwitzZeta
public import Mathlib.NumberTheory.LSeries.Injectivity
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Hexagon Selberg-Class GRH Counterexample ↔ Arithmetic Dirichlet/Dedekind GRH Boundary Bridge

Bridges `CrossLabGRHBridge` (the six-way cross-lab equivalence for **arithmetic Dirichlet GRH** and
abelian/cyclotomic **Dedekind ERH**) to Adam Henriksson's December 2026 landmark theorem
(*"A counterexample to the generalized Riemann hypothesis for the full Selberg class"*, Hexagon
`2612.03876v1`, December 2026 — discharging Case 1 via `ζ(s)^25` and adapting Qiyuan (Alex) Gu's
radial Fourier method in Case 2), in stock `Mathlib` (`v4.36.0`, `< 600 MB` RAM targeted imports,
`0` `sorry`, `0` `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`).

## Mathematical Architecture

1. **Group I — Entire Dirichlet Eta Continuation, Real Critical-Interval Negativity of `ζ(σ)`, and
   Hardy `Z(0) < 0` (missing from stock Mathlib `v4.36.0`):**
   - Defines `dirichletEta (s : ℂ) := 2^(-s) * (hurwitzZeta (1/2) s - hurwitzZeta 0 s)`, which is
     entire (`Differentiable ℂ dirichletEta`) via `HurwitzZeta.differentiable_hurwitzZeta_sub_hurwitzZeta`.
   - Proves `dirichletEta_eq_one_sub_two_cpow_mul_riemannZeta` (`η(s) = (1 - 2^(1 - s)) ζ(s)` for
     all `s ≠ 1`) and `dirichletEta_eq_paired_tsum_of_re_pos` (`η(s) = ∑' n, ((2n+1)^(-s) - (2n+2)^(-s))`
     for all `0 < s.re`) by Weierstrass locally uniform convergence + segment mean-value bounds.
   - Proves unconditionally that on the entire open real critical interval `σ ∈ (0, 1)`,
     `(riemannZeta σ).im = 0 ∧ (riemannZeta σ).re < 0` (`riemannZeta_im_eq_zero_and_re_neg_of_mem_Ioo`),
     hence `riemannZeta (1 / 2)` is real and strictly negative, `hardyZ 0 < 0` (`hardyZ_zero_neg`),
     every `t` with `0 < hardyZ t` produces a critical-line zero of `riemannZeta`
     (`exists_criticalLine_zero_of_hardyZ_pos`), and **every** zero `ρ` of `riemannZeta` in the open
     critical strip `0 < ρ.re < 1` is strictly nonreal (`ρ.im ≠ 0`,
     `im_ne_zero_of_riemannZeta_eq_zero_in_strip`).
2. **Group II — Axiomatic Selberg Class `𝒮`, Monoid Closure, Coefficient Uniqueness & Degree-1
   Primitive Dirichlet Embedding:**
   - Formalizes `SelbergClassWitness F` capturing Selberg's four axioms: convergent `LSeries` on
     `1 < s.re` with `a(1) = 1`, Ramanujan growth `‖a(n)‖ ≤ C_ε n^ε`, pole-removed entire
     continuation `(s - 1)^m F(s) = G(s)`, self-conjugate Gamma functional equation
     `Φ(s) = ω conj(Φ(1 - conj s))` of degree `d_F = 2 ∑_j λ_j` with `‖ω‖ = 1`, and reciprocal
     polynomial local Euler factors with `‖α_{p,j}‖ ≤ 1` everywhere and `‖α_{p,j}‖ = 1` at all
     sufficiently large primes.
   - Proves the multiplicative divisor bound `d(n) ≤ C_δ n^δ` (`card_divisors_le_const_mul_rpow`)
     via `Nat.recOnPosPrimePosCoprime`, establishing full monoid closure (`SelbergClassWitness.one`,
     `SelbergClassWitness.mul`, `SelbergClassWitness.pow`) with degree additivity
     (`selbergDegree_mul`, `selbergDegree_pow`) and `LSeries` coefficient uniqueness
     (`SelbergClassWitness.coeff_unique`).
   - Proves unconditionally (`primitiveDirichletSelbergWitness`) that **every** primitive Dirichlet
     character `χ : DirichletCharacter ℂ q` (`[NeZero q]`) defines a **degree-1** Selberg-class
     element (`Q = √(q / π)`, `λ₀ = 1 / 2`, `μ₀ = 0` or `1 / 2`, `ω = χ.rootNumber`).
3. **Group III — Degree-25 `ζ(s)^25` Membership & Hexagon's Case-1 Nonreal Off-Line Pair:**
   - Constructs `zetaPow25SelbergWitness : SelbergClassWitness (fun s => (riemannZeta s) ^ 25)` of
     degree `25`, real Dirichlet coefficients (`im = 0`), root number `ω = 1`, and everywhere
     unramified degree-25 unit-circle local Euler roots (`‖α_{p,j}‖ = 1` at **every** prime `p`).
   - Proves `not_riemannHypothesis_imp_zetaPow25_nonreal_offline_pair`: `¬ _root_.RiemannHypothesis`
     unconditionally yields a nonreal off-line zero `ρ` with `1 / 2 < ρ.re < 1`, `0 < ρ.im`,
     `ρ ≠ conj ρ`, and `(riemannZeta ρ)^25 = 0 = (riemannZeta (conj ρ))^25` — using Group I to rule
     out real critical-interval Siegel zeros without extra hypotheses.
4. **Group IV — Selberg–Dirichlet GRH Boundary, Consistency & Non-Abelian Non-Factorizability:**
   - Connects `SelbergClassGRHAtDegree 1` directly to all six cross-lab Dirichlet GRH formulations
     and cyclotomic ERH in `CrossLabGRHBridge` (`selbergClassGRHAtDegree_one_imp_all_crossLab_dirichletGRH`).
   - Isolates Hexagon's exact Case-1/Case-2 dichotomy (`hexagonSelberg25Case2_imp_unconditional`)
     and proves `dirichletGRH_and_selbergOffLineZero_imp_not_dirichletProduct` and
     `dirichletGRH_and_hexagonSelberg25_imp_not_dirichletProduct`: under arithmetic Dirichlet GRH
     (`FormalConjecturesFullPlaneGRH`), `SelbergClassGRHAtDegree 1` holds on all primitive Dirichlet
     `L`-functions while `¬ SelbergClassGRHAtDegree 25`, and **no** Selberg off-line counterexample
     `F` can agree even on `1 < s.re` with any finite product `∏ i, (χ i).LFunction s` of Dirichlet
     `L`-functions (or abelian Dedekind zeta factors).
-/

@[expose] public section

namespace HexagonSelbergGRHBoundaryBridge

open Complex Filter Set
open scoped Topology BigOperators ComplexConjugate LSeries.notation

/-! ### 1. Group I: Entire Dirichlet Eta Continuation, Real Negativity of `ζ` on `(0, 1)` & Hardy `Z(0) < 0` -/

/-- Paired alternating Dirichlet-eta term `(2n + 1)^(-s) - (2n + 2)^(-s)`. -/
noncomputable def dirichletEtaPairTerm (n : ℕ) (s : ℂ) : ℂ :=
  (2 * (n : ℂ) + 1) ^ (-s) - (2 * (n : ℂ) + 2) ^ (-s)

/-- Entire analytic definition of the Dirichlet eta function
`η(s) = 2^(-s) (ζ(s, 1/2) - ζ(s, 0))`, defined for all `s : ℂ` via the pole-cancelling difference
of Hurwitz zeta functions. -/
noncomputable def dirichletEta (s : ℂ) : ℂ :=
  (2 : ℂ) ^ (-s) *
    (HurwitzZeta.hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle) s - HurwitzZeta.hurwitzZeta 0 s)

/-- `dirichletEta` is entire (`Differentiable ℂ` on all of `ℂ`). -/
theorem dirichletEta_differentiable : Differentiable ℂ dirichletEta := by
  have h2 : Differentiable ℂ (fun s : ℂ => (2 : ℂ) ^ (-s)) :=
    differentiable_id.neg.const_cpow (Or.inl (by norm_num : (2 : ℂ) ≠ 0))
  exact h2.mul (HurwitzZeta.differentiable_hurwitzZeta_sub_hurwitzZeta _ _)

private theorem two_neg_cpow_mul_half_shift {n : ℕ} {s : ℂ} :
    (2 : ℂ) ^ (-s) * (1 / ((n : ℂ) + ((1 / 2 : ℝ) : ℂ)) ^ s) =
      1 / (2 * (n : ℂ) + 1) ^ s := by
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) + 1 / 2 := by positivity
  have hmul : (2 : ℂ) ^ s * ((n : ℂ) + ((1 / 2 : ℝ) : ℂ)) ^ s = (2 * (n : ℂ) + 1) ^ s := by
    have h := (Complex.mul_cpow_ofReal_nonneg (by norm_num : (0 : ℝ) ≤ 2) hn_nonneg s).symm
    have hc1 : ((2 : ℝ) : ℂ) = (2 : ℂ) := by norm_num
    have hc2 : (((n : ℝ) + 1 / 2 : ℝ) : ℂ) = (n : ℂ) + ((1 / 2 : ℝ) : ℂ) := by
      push_cast
      ring
    have hc3 : (2 : ℂ) * ((n : ℂ) + ((1 / 2 : ℝ) : ℂ)) = 2 * (n : ℂ) + 1 := by
      push_cast
      ring
    rw [hc1, hc2] at h
    rwa [hc3] at h
  have h2_ne : (2 : ℂ) ^ s ≠ 0 := by
    rw [cpow_ne_zero_iff]
    exact Or.inl (by norm_num)
  have hsh_ne : ((n : ℂ) + ((1 / 2 : ℝ) : ℂ)) ^ s ≠ 0 := by
    rw [cpow_ne_zero_iff]
    refine Or.inl ?_
    intro h0
    have hre := congrArg Complex.re h0
    simp only [add_re, natCast_re, zero_re] at hre
    have hhalf_re : (((1 / 2 : ℝ) : ℂ)).re = 1 / 2 := ofReal_re (1 / 2 : ℝ)
    rw [hhalf_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [cpow_neg, ← hmul]
  field_simp [h2_ne, hsh_ne]

private theorem two_neg_cpow_mul_one_shift {n : ℕ} {s : ℂ} :
    (2 : ℂ) ^ (-s) * (1 / ((n : ℂ) + 1) ^ s) =
      1 / (2 * (n : ℂ) + 2) ^ s := by
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  have hmul : (2 : ℂ) ^ s * ((n : ℂ) + 1) ^ s = (2 * (n : ℂ) + 2) ^ s := by
    have h := (Complex.mul_cpow_ofReal_nonneg (by norm_num : (0 : ℝ) ≤ 2) hn_nonneg s).symm
    have hc1 : ((2 : ℝ) : ℂ) = (2 : ℂ) := by norm_num
    have hc2 : (((n : ℝ) + 1 : ℝ) : ℂ) = (n : ℂ) + 1 := by
      push_cast
      ring
    have hc3 : (2 : ℂ) * ((n : ℂ) + 1) = 2 * (n : ℂ) + 2 := by ring
    rw [hc1, hc2] at h
    rwa [hc3] at h
  have h2_ne : (2 : ℂ) ^ s ≠ 0 := by
    rw [cpow_ne_zero_iff]
    exact Or.inl (by norm_num)
  have hsh_ne : ((n : ℂ) + 1) ^ s ≠ 0 := by
    rw [cpow_ne_zero_iff]
    exact Or.inl (by exact_mod_cast Nat.succ_ne_zero n)
  rw [cpow_neg, ← hmul]
  field_simp [h2_ne, hsh_ne]

private theorem hasSum_zeta_terms_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ s) (riemannZeta s) := by
  have hbase : Summable (fun n : ℕ => 1 / (n : ℂ) ^ s) :=
    Complex.summable_one_div_nat_cpow.mpr hs
  have hshift : Summable (fun n : ℕ => 1 / (((n + 1 : ℕ) : ℂ)) ^ s) :=
    (summable_nat_add_iff 1).mpr hbase
  have hsum_shift : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ s) :=
    hshift.congr fun n => by push_cast; rfl
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  exact hsum_shift.hasSum

/-- On `1 < s.re`, the paired alternating series `∑ ((2n+1)^(-s) - (2n+2)^(-s))` converges to
`dirichletEta s`. -/
theorem hasSum_dirichletEtaPairTerm_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ => dirichletEtaPairTerm n s) (dirichletEta s) := by
  have hhalf_mem : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have h1 := (HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re hhalf_mem hs).mul_left ((2 : ℂ) ^ (-s))
  have h2_raw := (hasSum_zeta_terms_of_one_lt_re hs).mul_left ((2 : ℂ) ^ (-s))
  have hzero_eq : HurwitzZeta.hurwitzZeta 0 s = riemannZeta s :=
    congrFun HurwitzZeta.hurwitzZeta_zero s
  rw [← hzero_eq] at h2_raw
  have hsub := h1.sub h2_raw
  rw [← mul_sub] at hsub
  refine hsub.congr_fun fun n => ?_
  dsimp [dirichletEtaPairTerm]
  rw [two_neg_cpow_mul_half_shift, two_neg_cpow_mul_one_shift, cpow_neg, cpow_neg, one_div, one_div]

/-- For every `s ≠ 1`, `dirichletEta s = (1 - 2^(1 - s)) * riemannZeta s`. -/
theorem dirichletEta_eq_one_sub_two_cpow_mul_riemannZeta {s : ℂ} (hs : s ≠ 1) :
    dirichletEta s = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s := by
  have h_gt1 : ∀ {w : ℂ}, 1 < w.re →
      dirichletEta w = (1 - (2 : ℂ) ^ (1 - w)) * riemannZeta w := by
    intro w hw
    have hhalf_mem : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
    have heven :
        HasSum (fun k : ℕ => 1 / (((2 * k : ℕ) : ℂ) + 1) ^ w)
          ((2 : ℂ) ^ (-w) * HurwitzZeta.hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle) w) := by
      refine ((HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re hhalf_mem hw).mul_left
        ((2 : ℂ) ^ (-w))).congr_fun fun k => ?_
      rw [two_neg_cpow_mul_half_shift]
      congr 2
      push_cast
      ring
    have hodd :
        HasSum (fun k : ℕ => 1 / (((2 * k + 1 : ℕ) : ℂ) + 1) ^ w)
          ((2 : ℂ) ^ (-w) * riemannZeta w) := by
      refine ((hasSum_zeta_terms_of_one_lt_re hw).mul_left
        ((2 : ℂ) ^ (-w))).congr_fun fun k => ?_
      rw [two_neg_cpow_mul_one_shift]
      congr 2
      push_cast
      ring
    have htotal :=
      HasSum.even_add_odd (f := fun n : ℕ => 1 / ((n : ℂ) + 1) ^ w) heven hodd
    have hzeta := hasSum_zeta_terms_of_one_lt_re hw
    have hsum_eq :
        (2 : ℂ) ^ (-w) * HurwitzZeta.hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle) w +
          (2 : ℂ) ^ (-w) * riemannZeta w = riemannZeta w :=
      htotal.unique hzeta
    have hzero_eq : HurwitzZeta.hurwitzZeta 0 w = riemannZeta w :=
      congrFun HurwitzZeta.hurwitzZeta_zero w
    have hpow_split : (2 : ℂ) ^ (1 - w) = 2 * (2 : ℂ) ^ (-w) := by
      rw [sub_eq_add_neg, cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0), cpow_one]
    dsimp [dirichletEta]
    rw [hzero_eq, hpow_split]
    generalize HurwitzZeta.hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle) w = H at hsum_eq ⊢
    generalize riemannZeta w = Z at hsum_eq ⊢
    generalize (2 : ℂ) ^ (-w) = t at hsum_eq ⊢
    linear_combination hsum_eq
  have hpc : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank
      (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) (1 : ℂ)).isPreconnected
  have h2_mem : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by simp
  have h_an1 : AnalyticOnNhd ℂ dirichletEta ({1}ᶜ : Set ℂ) :=
    dirichletEta_differentiable.differentiableOn.analyticOnNhd isOpen_compl_singleton
  have h_an2 : AnalyticOnNhd ℂ (fun z : ℂ => (1 - (2 : ℂ) ^ (1 - z)) * riemannZeta z)
      ({1}ᶜ : Set ℂ) := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) isOpen_compl_singleton
    have hfactor : DifferentiableAt ℂ (fun w : ℂ => 1 - (2 : ℂ) ^ (1 - w)) z :=
      (differentiableAt_const (1 : ℂ)).sub
        (((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).const_cpow
          (Or.inl (by norm_num : (2 : ℂ) ≠ 0)))
    exact (hfactor.mul (differentiableAt_riemannZeta hz)).differentiableWithinAt
  have hev : dirichletEta =ᶠ[𝓝 (2 : ℂ)]
      fun z : ℂ => (1 - (2 : ℂ) ^ (1 - z)) * riemannZeta z := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by simp : 1 < (2 : ℂ).re)] with z hz
    exact h_gt1 hz
  exact h_an1.eqOn_of_preconnected_of_eventuallyEq h_an2 hpc h2_mem hev hs

private theorem norm_dirichletEtaPairTerm_le_of_re_gt {η0 R : ℝ} (hη0 : 0 < η0)
    {w : ℂ} (hw_re : η0 < w.re) (hw_norm : ‖w‖ < R) (n : ℕ) :
    ‖dirichletEtaPairTerm n w‖ ≤ R * ((n : ℝ) + 1) ^ (-(1 + η0)) := by
  have hw_ne0 : w ≠ 0 := by
    intro h0
    rw [h0, zero_re] at hw_re
    exact lt_irrefl 0 (hη0.trans hw_re)
  have hneg_w_ne0 : -w ≠ 0 := neg_ne_zero.mpr hw_ne0
  let a : ℝ := 2 * (n : ℝ) + 1
  let b : ℝ := 2 * (n : ℝ) + 2
  let φ : ℝ → ℂ := fun t => (t : ℂ) ^ (-w)
  let φ' : ℝ → ℂ := fun t => (-w) * (t : ℂ) ^ (-w - 1)
  have ha_pos : 0 < a := by
    dsimp [a]
    positivity
  have hab : a ≤ b := by
    dsimp [a, b]
    linarith
  have hderiv : ∀ t ∈ Icc a b, HasDerivWithinAt φ (φ' t) (Icc a b) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ha_pos ht.1
    exact (hasDerivAt_ofReal_cpow_const ht_pos.ne' hneg_w_ne0).hasDerivWithinAt
  have hbound : ∀ t ∈ Ico a b, ‖φ' t‖ ≤ R * ((n : ℝ) + 1) ^ (-(1 + η0)) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ha_pos ht.1
    have ht_ge1 : (1 : ℝ) ≤ t := by
      dsimp [a] at ht
      linarith [Nat.cast_nonneg (α := ℝ) n, ht.1]
    have ht_ge_n1 : (n : ℝ) + 1 ≤ t := by
      dsimp [a] at ht
      linarith [Nat.cast_nonneg (α := ℝ) n, ht.1]
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hpow_norm : ‖(t : ℂ) ^ (-w - 1)‖ = t ^ (-w.re - 1) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht_pos (-w - 1)]
      simp only [sub_re, neg_re, one_re]
    have hexp_le : -w.re - 1 ≤ -(1 + η0) := by linarith
    have hrpow1 : t ^ (-w.re - 1) ≤ t ^ (-(1 + η0)) :=
      Real.rpow_le_rpow_of_exponent_le ht_ge1 hexp_le
    have hrpow2 : t ^ (-(1 + η0)) ≤ ((n : ℝ) + 1) ^ (-(1 + η0)) :=
      Real.rpow_le_rpow_of_nonpos hn1_pos ht_ge_n1 (by linarith)
    have hrpow_nonneg : 0 ≤ ((n : ℝ) + 1) ^ (-(1 + η0)) := Real.rpow_nonneg hn1_pos.le _
    dsimp [φ']
    rw [norm_mul, norm_neg, hpow_norm]
    calc
      ‖w‖ * t ^ (-w.re - 1) ≤ ‖w‖ * ((n : ℝ) + 1) ^ (-(1 + η0)) :=
        mul_le_mul_of_nonneg_left (hrpow1.trans hrpow2) (norm_nonneg w)
      _ ≤ R * ((n : ℝ) + 1) ^ (-(1 + η0)) :=
        mul_le_mul_of_nonneg_right hw_norm.le hrpow_nonneg
  have hmvt :=
    norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound b ⟨hab, le_rfl⟩
  have hba : b - a = 1 := by
    dsimp [a, b]
    ring
  rw [hba, mul_one] at hmvt
  have hcast_a : (a : ℂ) = 2 * (n : ℂ) + 1 := by
    dsimp [a]
    push_cast
    ring
  have hcast_b : (b : ℂ) = 2 * (n : ℂ) + 2 := by
    dsimp [b]
    push_cast
    ring
  have hterm_eq : ‖dirichletEtaPairTerm n w‖ = ‖φ b - φ a‖ := by
    dsimp [dirichletEtaPairTerm, φ]
    rw [← hcast_a, ← hcast_b, norm_sub_rev]
  rwa [hterm_eq]

/-- On the entire open right half-plane `0 < s.re`, the paired alternating series is norm-summable
and converges to `dirichletEta s`. -/
theorem dirichletEta_eq_paired_tsum_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    Summable (fun n : ℕ => dirichletEtaPairTerm n s) ∧
      dirichletEta s = ∑' n : ℕ, dirichletEtaPairTerm n s := by
  let η0 : ℝ := min (s.re / 2) (1 / 2)
  let R : ℝ := max 3 (‖s‖ + 1)
  have hη0_pos : 0 < η0 := lt_min (half_pos hs) (by norm_num)
  have hR_pos : 0 < R := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) (le_max_left _ _)
  let U : Set ℂ := {w : ℂ | η0 < w.re} ∩ Metric.ball (0 : ℂ) R
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
  have hU_conv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    refine ⟨?_, ?_⟩
    · simp only [mem_ofPred_eq, add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul,
        sub_zero] at hx hy ⊢
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1
        simpa using hy.1
      · have h1 : a * η0 < a * x.re := mul_lt_mul_of_pos_left hx.1 ha_pos
        have h2 : b * η0 ≤ b * y.re := mul_le_mul_of_nonneg_left hy.1.le hb
        have hab_η : a * η0 + b * η0 = η0 := by linear_combination η0 * hab
        linarith
    · exact (convex_ball (0 : ℂ) R) hx.2 hy.2 ha hb hab
  have hs_mem : s ∈ U := by
    refine ⟨?_, ?_⟩
    · simp only [mem_ofPred_eq]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hs)
    · simp only [Metric.mem_ball, dist_zero_right]
      exact lt_of_lt_of_le (lt_add_one ‖s‖) (le_max_right _ _)
  have h2_mem : (2 : ℂ) ∈ U := by
    refine ⟨?_, ?_⟩
    · simp only [mem_ofPred_eq]
      have : η0 ≤ 1 / 2 := min_le_right _ _
      norm_num
      linarith
    · simp only [Metric.mem_ball, dist_zero_right]
      have : (3 : ℝ) ≤ R := le_max_left _ _
      norm_num
      linarith
  let u : ℕ → ℝ := fun n => R * ((n : ℝ) + 1) ^ (-(1 + η0))
  have hu_sum : Summable u := by
    have hbase : Summable (fun n : ℕ => (n : ℝ) ^ (-(1 + η0))) :=
      Real.summable_nat_rpow.mpr (by linarith)
    have hshift1 : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ)) ^ (-(1 + η0))) :=
      (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-(1 + η0))) 1).mpr hbase
    have hshift : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-(1 + η0))) :=
      hshift1.congr fun n => by push_cast; rfl
    exact hshift.mul_left R
  have hF_diff : ∀ n : ℕ, DifferentiableOn ℂ (fun w : ℂ => dirichletEtaPairTerm n w) U := by
    intro n
    have hc1 : (2 * (n : ℂ) + 1 : ℂ) ≠ 0 := by
      exact_mod_cast (by omega : 2 * n + 1 ≠ 0)
    have hc2 : (2 * (n : ℂ) + 2 : ℂ) ≠ 0 := by
      exact_mod_cast (by omega : 2 * n + 2 ≠ 0)
    exact ((differentiable_id.neg.const_cpow (Or.inl hc1)).sub
      (differentiable_id.neg.const_cpow (Or.inl hc2))).differentiableOn
  have hF_le : ∀ (n : ℕ) (w : ℂ), w ∈ U → ‖dirichletEtaPairTerm n w‖ ≤ u n :=
    fun n w hw => norm_dirichletEtaPairTerm_le_of_re_gt hη0_pos hw.1
      (by simpa [Metric.mem_ball, dist_zero_right] using hw.2) n
  have htsum_diff : DifferentiableOn ℂ (fun w : ℂ => ∑' n : ℕ, dirichletEtaPairTerm n w) U :=
    differentiableOn_tsum_of_summable_norm hu_sum hF_diff hU_open hF_le
  have hsummable_s : Summable (fun n : ℕ => dirichletEtaPairTerm n s) :=
    Summable.of_norm_bounded hu_sum (fun n => hF_le n s hs_mem)
  have hev : dirichletEta =ᶠ[𝓝 (2 : ℂ)] fun w : ℂ => ∑' n : ℕ, dirichletEtaPairTerm n w := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by simp : 1 < (2 : ℂ).re)] with z hz
    exact (hasSum_dirichletEtaPairTerm_of_one_lt_re hz).tsum_eq.symm
  have heq : dirichletEta s = ∑' n : ℕ, dirichletEtaPairTerm n s :=
    (dirichletEta_differentiable.differentiableOn.analyticOnNhd hU_open).eqOn_of_preconnected_of_eventuallyEq
      (htsum_diff.analyticOnNhd hU_open) hU_conv.isPreconnected h2_mem hev hs_mem
  exact ⟨hsummable_s, heq⟩

/-- **Unconditional Real Critical-Interval Negativity of `ζ(σ)` (`0 < σ < 1`):**
For every real `σ ∈ (0, 1)`, `riemannZeta (σ : ℂ)` is purely real and strictly negative. -/
theorem riemannZeta_im_eq_zero_and_re_neg_of_mem_Ioo {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    (riemannZeta (σ : ℂ)).im = 0 ∧ (riemannZeta (σ : ℂ)).re < 0 := by
  have hs_re : 0 < (σ : ℂ).re := by simpa using hσ0
  obtain ⟨hsum_c, heta_tsum⟩ := dirichletEta_eq_paired_tsum_of_re_pos hs_re
  let d : ℕ → ℝ := fun n => (2 * (n : ℝ) + 1) ^ (-σ) - (2 * (n : ℝ) + 2) ^ (-σ)
  have hd_cast : ∀ n : ℕ, ((d n : ℝ) : ℂ) = dirichletEtaPairTerm n (σ : ℂ) := by
    intro n
    dsimp [d, dirichletEtaPairTerm]
    have h1_nn : (0 : ℝ) ≤ 2 * (n : ℝ) + 1 := by positivity
    have h2_nn : (0 : ℝ) ≤ 2 * (n : ℝ) + 2 := by positivity
    rw [Complex.ofReal_sub, Complex.ofReal_cpow h1_nn, Complex.ofReal_cpow h2_nn]
    push_cast
    rfl
  have hd_sum : Summable d := by
    have hre : Summable (fun n : ℕ => (dirichletEtaPairTerm n (σ : ℂ)).re) :=
      Complex.reCLM.summable hsum_c
    refine hre.congr fun n => ?_
    rw [← hd_cast n, ofReal_re]
  have hd_pos : ∀ n : ℕ, 0 < d n := by
    intro n
    dsimp [d]
    have hbase1 : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
    have hlt : 2 * (n : ℝ) + 1 < 2 * (n : ℝ) + 2 := by linarith
    have hrpow_lt : (2 * (n : ℝ) + 2) ^ (-σ) < (2 * (n : ℝ) + 1) ^ (-σ) :=
      Real.rpow_lt_rpow_of_neg hbase1 hlt (by linarith)
    linarith
  have htsum_pos : 0 < ∑' n : ℕ, d n :=
    lt_of_lt_of_le (hd_pos 0) (hd_sum.le_tsum 0 (fun k _ => (hd_pos k).le))
  have heta_real : dirichletEta (σ : ℂ) = ((∑' n : ℕ, d n : ℝ) : ℂ) := by
    rw [heta_tsum, Complex.ofReal_tsum]
    exact tsum_congr fun n => (hd_cast n).symm
  have hs_ne1 : (σ : ℂ) ≠ 1 := by
    intro h1
    have : σ = 1 := by simpa using congrArg Complex.re h1
    linarith
  have heta_zeta := dirichletEta_eq_one_sub_two_cpow_mul_riemannZeta hs_ne1
  let c : ℝ := 1 - (2 : ℝ) ^ (1 - σ)
  have hc_neg : c < 0 := by
    dsimp [c]
    have hgt1 : (1 : ℝ) < (2 : ℝ) ^ (1 - σ) :=
      Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (by linarith)
    linarith
  have hc_cast : ((c : ℝ) : ℂ) = 1 - (2 : ℂ) ^ (1 - (σ : ℂ)) := by
    dsimp [c]
    rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast
    rfl
  have hc_ne0 : ((c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_neg.ne
  have hzeta_eq : riemannZeta (σ : ℂ) = ((((∑' n : ℕ, d n) / c : ℝ)) : ℂ) := by
    rw [heta_real, ← hc_cast] at heta_zeta
    rw [Complex.ofReal_div]
    exact eq_div_of_mul_eq hc_ne0 (by linear_combination -heta_zeta)
  rw [hzeta_eq, ofReal_im, ofReal_re]
  exact ⟨rfl, div_neg_of_pos_of_neg htsum_pos hc_neg⟩

/-- `riemannZeta (1 / 2)` is real and strictly negative. -/
theorem riemannZeta_half_re_neg :
    (riemannZeta (1 / 2 : ℂ)).im = 0 ∧ (riemannZeta (1 / 2 : ℂ)).re < 0 := by
  have h := riemannZeta_im_eq_zero_and_re_neg_of_mem_Ioo
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hcast : (((1 / 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by push_cast; ring
  rwa [hcast] at h

/-- `riemannZeta` has **no** zeros anywhere on the real critical interval `(0, 1)` (in particular,
no real Siegel zero on `(1 / 2, 1)` and no zero at `s = 1 / 2`). -/
theorem riemannZeta_ne_zero_of_mem_Ioo {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    riemannZeta (σ : ℂ) ≠ 0 := by
  intro hzero
  have hneg := (riemannZeta_im_eq_zero_and_re_neg_of_mem_Ioo hσ0 hσ1).2
  rw [hzero, zero_re] at hneg
  exact lt_irrefl 0 hneg

/-- Every zero `ρ` of `riemannZeta` inside the open critical strip `0 < ρ.re < 1` is strictly
nonreal (`ρ.im ≠ 0`), hence automatically generates a distinct conjugate zero `conj ρ ≠ ρ`. -/
theorem im_ne_zero_of_riemannZeta_eq_zero_in_strip {ρ : ℂ}
    (hρ0 : 0 < ρ.re) (hρ1 : ρ.re < 1) (hζ : riemannZeta ρ = 0) :
    ρ.im ≠ 0 := by
  intro him
  have hρ_real : ((ρ.re : ℝ) : ℂ) = ρ := Complex.ext rfl (by simpa using him.symm)
  apply riemannZeta_ne_zero_of_mem_Ioo hρ0 hρ1
  rwa [hρ_real]

/-- Hardy's real critical-line function `hardyZ` satisfies `hardyZ 0 < 0`. -/
theorem hardyZ_zero_neg : hardyZ 0 < 0 := by
  have hhalf_ne0 : (1 / 2 : ℂ) ≠ 0 := by norm_num
  have hγ_real :
      Gammaℝ (1 / 2 : ℂ) =
        (((Real.pi ^ (-1 / 4 : ℝ) * Real.Gamma (1 / 4 : ℝ) : ℝ)) : ℂ) := by
    rw [Gammaℝ_def, Complex.ofReal_mul, Complex.ofReal_cpow Real.pi_pos.le]
    have h1 : (-(1 / 2 : ℂ)) / 2 = ((-1 / 4 : ℝ) : ℂ) := by push_cast; ring
    have h2 : (1 / 2 : ℂ) / 2 = ((1 / 4 : ℝ) : ℂ) := by push_cast; ring
    rw [h1, h2, Complex.Gamma_ofReal]
  have hγ_pos : 0 < Real.pi ^ (-1 / 4 : ℝ) * Real.Gamma (1 / 4 : ℝ) :=
    mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by norm_num))
  have hγ_norm_pos : 0 < ‖Gammaℝ (1 / 2 + (0 : ℝ) * I)‖ := by
    have h0 : (1 / 2 : ℂ) + (0 : ℝ) * I = (1 / 2 : ℂ) := by simp
    rw [h0, hγ_real, Complex.norm_real, Real.norm_of_nonneg hγ_pos.le]
    exact hγ_pos
  have hcomp_eq :
      completedRiemannZeta (1 / 2 + (0 : ℝ) * I) =
        riemannZeta (1 / 2 : ℂ) * Gammaℝ (1 / 2 : ℂ) := by
    have h0 : (1 / 2 : ℂ) + (0 : ℝ) * I = (1 / 2 : ℂ) := by simp
    rw [h0, riemannZeta_def_of_ne_zero hhalf_ne0,
      div_mul_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos (by norm_num))]
  have hcomp_re_neg : (completedRiemannZeta (1 / 2 + (0 : ℝ) * I)).re < 0 := by
    rw [hcomp_eq, hγ_real]
    simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    exact mul_neg_of_neg_of_pos riemannZeta_half_re_neg.2 hγ_pos
  rw [hardyZ]
  exact div_neg_of_neg_of_pos hcomp_re_neg hγ_norm_pos

/-- **Sign-change corollary for `hardyZ`:** Any `t : ℝ` with `0 < hardyZ t` witnesses a critical-line
zero `riemannZeta (1 / 2 + τ * I) = 0` with `0 < τ` and `τ < |t|`. -/
theorem exists_criticalLine_zero_of_hardyZ_pos {t : ℝ} (ht : 0 < hardyZ t) :
    ∃ τ : ℝ, 0 < τ ∧ τ < |t| ∧ riemannZeta (1 / 2 + τ * I) = 0 := by
  have ht_ne0 : t ≠ 0 := by
    intro h0
    subst h0
    linarith [hardyZ_zero_neg]
  have habs_pos : 0 < |t| := abs_pos.mpr ht_ne0
  have hpos_abs : 0 < hardyZ |t| := by
    rcases le_or_gt 0 t with hnn | hneg
    · rwa [abs_of_nonneg hnn]
    · rwa [abs_of_neg hneg, hardyZ_neg]
  have h0_mem : (0 : ℝ) ∈ Icc (hardyZ 0) (hardyZ |t|) :=
    ⟨hardyZ_zero_neg.le, hpos_abs.le⟩
  obtain ⟨τ, hτ_mem, hZτ⟩ :=
    intermediate_value_Icc habs_pos.le continuous_hardyZ.continuousOn h0_mem
  have hτ_ne0 : τ ≠ 0 := by
    intro h0
    subst h0
    linarith [hardyZ_zero_neg]
  have hτ_ne_abs : τ ≠ |t| := by
    intro heq
    subst heq
    linarith [hpos_abs]
  exact ⟨τ, lt_of_le_of_ne hτ_mem.1 hτ_ne0.symm, lt_of_le_of_ne hτ_mem.2 hτ_ne_abs,
    (hardyZ_eq_zero_iff τ).mp hZτ⟩

/-! ### 2. Group II: Axiomatic Selberg Class `𝒮`, Monoid Closure, Coefficient Uniqueness & Degree-1 Dirichlet Embedding -/

/-- **Divisor-count Ramanujan bound (`d(n) = O_ε(n^ε)`):**
For every `ε > 0`, there exists `C > 0` such that `(n.divisors.card : ℝ) ≤ C * n^ε` for all
`n ≥ 1`. Proved via multiplicative prime-power coprime induction (`Nat.recOnPosPrimePosCoprime`). -/
theorem card_divisors_le_const_mul_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  let M : ℕ := ⌊Real.exp (1 / ε)⌋₊ + 1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hεlog2_pos : 0 < ε * Real.log 2 := mul_pos hε hlog2_pos
  let B : ℝ := 1 + 1 / (ε * Real.log 2)
  have hB_ge1 : 1 ≤ B := by
    dsimp [B]
    have : 0 ≤ 1 / (ε * Real.log 2) := by positivity
    linarith
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB_ge1
  let smallCount : ℕ → ℕ := fun n => (n.primeFactors.filter (· < M)).card
  have hind : ∀ n : ℕ, 1 ≤ n →
      (n.divisors.card : ℝ) ≤ B ^ (smallCount n) * (n : ℝ) ^ ε := by
    intro n
    induction n using Nat.recOnPosPrimePosCoprime with
    | zero =>
        intro h1
        omega
    | one =>
        intro _
        dsimp [smallCount]
        simp
    | prime_pow p k hp hk =>
        intro _
        have hdiv : (p ^ k).divisors.card = k + 1 := by
          rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
        have hpf : (p ^ k).primeFactors = {p} := Nat.primeFactors_prime_pow hk.ne' hp
        have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
        have hrpow_eq : (((p ^ k : ℕ) : ℝ)) ^ ε = Real.exp ((k : ℝ) * (ε * Real.log (p : ℝ))) := by
          rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le,
            Real.rpow_def_of_pos hp_pos]
          ring_nf
        have hexp_ge : (k : ℝ) * (ε * Real.log (p : ℝ)) + 1 ≤ (((p ^ k : ℕ) : ℝ)) ^ ε := by
          rw [hrpow_eq]
          exact Real.add_one_le_exp _
        rw [hdiv, Nat.cast_add, Nat.cast_one]
        by_cases hpM : p < M
        · have hsc : smallCount (p ^ k) = 1 := by
            dsimp [smallCount]
            rw [hpf, Finset.filter_singleton]
            simp only [hpM, ↓reduceIte, Finset.card_singleton]
          rw [hsc, pow_one]
          have hlog_le : Real.log 2 ≤ Real.log (p : ℝ) :=
            Real.log_le_log (by norm_num) hp_ge2
          have hmul_le :
              (k : ℝ) * (ε * Real.log 2) + 1 ≤ (k : ℝ) * (ε * Real.log (p : ℝ)) + 1 := by
            have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
            have h1 : ε * Real.log 2 ≤ ε * Real.log (p : ℝ) :=
              mul_le_mul_of_nonneg_left hlog_le hε.le
            have h2 : (k : ℝ) * (ε * Real.log 2) ≤ (k : ℝ) * (ε * Real.log (p : ℝ)) :=
              mul_le_mul_of_nonneg_left h1 hk_nn
            linarith
          have hB_step : (k : ℝ) + 1 ≤ B * ((k : ℝ) * (ε * Real.log 2) + 1) := by
            dsimp [B]
            have hcancel : (1 / (ε * Real.log 2)) * (ε * Real.log 2) = 1 :=
              one_div_mul_cancel hεlog2_pos.ne'
            have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
            have hexpand :
                (1 + 1 / (ε * Real.log 2)) * ((k : ℝ) * (ε * Real.log 2) + 1) =
                  (k : ℝ) * (ε * Real.log 2) + 1 +
                    (k : ℝ) * ((1 / (ε * Real.log 2)) * (ε * Real.log 2)) +
                      1 / (ε * Real.log 2) := by ring
            rw [hexpand, hcancel]
            have hprod_nn : 0 ≤ (k : ℝ) * (ε * Real.log 2) := mul_nonneg hk_nn hεlog2_pos.le
            have hinv_nn : 0 ≤ 1 / (ε * Real.log 2) := by positivity
            linarith
          exact hB_step.trans (mul_le_mul_of_nonneg_left (hmul_le.trans hexp_ge) hB_pos.le)
        · have hsc : smallCount (p ^ k) = 0 := by
            dsimp [smallCount]
            rw [hpf, Finset.filter_singleton]
            simp only [hpM, ↓reduceIte, Finset.card_empty]
          rw [hsc, pow_zero, one_mul]
          have hM_le : M ≤ p := Nat.le_of_not_lt hpM
          have hexp_lt_p : Real.exp (1 / ε) < (p : ℝ) := by
            have hlt_M : Real.exp (1 / ε) < (M : ℝ) := by
              dsimp [M]
              push_cast
              exact Nat.lt_floor_add_one (Real.exp (1 / ε))
            exact lt_of_lt_of_le hlt_M (by exact_mod_cast hM_le)
          have h1_lt_log : 1 / ε < Real.log (p : ℝ) := by
            rw [← Real.log_exp (1 / ε)]
            exact Real.log_lt_log (Real.exp_pos _) hexp_lt_p
          have h1_le_elog : 1 ≤ ε * Real.log (p : ℝ) := by
            have := (div_lt_iff₀ hε).mp h1_lt_log
            linarith
          have hk_le : (k : ℝ) + 1 ≤ (k : ℝ) * (ε * Real.log (p : ℝ)) + 1 := by
            have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
            nlinarith
          exact hk_le.trans hexp_ge
    | coprime a b ha hb hcop iha ihb =>
        intro _
        have ha1 : 1 ≤ a := ha.le
        have hb1 : 1 ≤ b := hb.le
        have hsc_add : smallCount (a * b) = smallCount a + smallCount b := by
          dsimp [smallCount]
          rw [hcop.primeFactors_mul, Finset.filter_union]
          exact Finset.card_union_of_disjoint
            (hcop.disjoint_primeFactors.mono
              (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        rw [hcop.card_divisors_mul, Nat.cast_mul, hsc_add, pow_add, Nat.cast_mul,
          Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)]
        calc
          (a.divisors.card : ℝ) * (b.divisors.card : ℝ)
              ≤ (B ^ smallCount a * (a : ℝ) ^ ε) * (B ^ smallCount b * (b : ℝ) ^ ε) :=
                mul_le_mul (iha ha1) (ihb hb1) (Nat.cast_nonneg _) (by positivity)
          _ = B ^ smallCount a * B ^ smallCount b * ((a : ℝ) ^ ε * (b : ℝ) ^ ε) := by ring
  refine ⟨B ^ M, pow_pos hB_pos M, fun n hn => ?_⟩
  have hsc_le : smallCount n ≤ M := by
    have hsub : n.primeFactors.filter (· < M) ⊆ Finset.range M := by
      intro p hp
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    simpa [smallCount] using Finset.card_le_card hsub
  have hpow_le : B ^ smallCount n ≤ B ^ M := pow_le_pow_right₀ hB_ge1 hsc_le
  exact (hind n hn).trans
    (mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg (Nat.cast_nonneg n) ε))

/-- Witness packaging Selberg's four axioms (1992) for `F : ℂ → ℂ` in the polynomial-Euler-factor
subclass `𝒮^poly ⊆ 𝒮` with reciprocal polynomial local Euler factors (covering all primitive
Dirichlet `L`-functions, all powers `ζ(s)^d`, and Adam Henriksson's Hexagon `2612.03876v1`
degree-25 Selberg-class counterexample). Because `𝒮^poly ⊆ 𝒮`, an existential counterexample in
`𝒮^poly` a fortiori refutes GRH on the full Selberg class `𝒮`, while universal degree-1 GRH on
`𝒮^poly` already entails all six arithmetic Dirichlet GRH specifications in `CrossLabGRHBridge`. -/
structure SelbergClassWitness (F : ℂ → ℂ) : Type where
  coeff : ℕ → ℂ
  coeff_zero : coeff 0 = 0
  coeff_one : coeff 1 = 1
  lseries_eq : ∀ {s : ℂ}, 1 < s.re → LSeries coeff s = F s
  lseries_summable : ∀ {s : ℂ}, 1 < s.re → LSeriesSummable coeff s
  ramanujan : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ‖coeff n‖ ≤ C * (n : ℝ) ^ ε
  poleOrder : ℕ
  entireExt : ℂ → ℂ
  entireExt_differentiable : Differentiable ℂ entireExt
  pole_removed_eq : ∀ {s : ℂ}, s ≠ 1 → (s - 1) ^ poleOrder * F s = entireExt s
  Q : ℝ
  Q_pos : 0 < Q
  numGamma : ℕ
  lambda : Fin numGamma → ℝ
  lambda_pos : ∀ j : Fin numGamma, 0 < lambda j
  mu : Fin numGamma → ℂ
  mu_re_nonneg : ∀ j : Fin numGamma, 0 ≤ (mu j).re
  omega : ℂ
  norm_omega : ‖omega‖ = 1
  functional_eq :
    ∀ {s : ℂ}, 0 < s.re → s.re < 1 →
      (Q : ℂ) ^ s * (∏ j : Fin numGamma, Complex.Gamma ((lambda j : ℂ) * s + mu j)) * F s =
        omega *
          conj ((Q : ℂ) ^ (1 - conj s) *
            (∏ j : Fin numGamma, Complex.Gamma ((lambda j : ℂ) * (1 - conj s) + mu j)) *
              F (1 - conj s))
  eulerDeg : Nat.Primes → ℕ
  eulerRoot : (p : Nat.Primes) → Fin (eulerDeg p) → ℂ
  norm_eulerRoot_le_one : ∀ (p : Nat.Primes) (j : Fin (eulerDeg p)), ‖eulerRoot p j‖ ≤ 1
  eventually_unramified_unitCircle :
    ∃ N₀ : ℕ, ∀ p : Nat.Primes, N₀ < (p : ℕ) → ∀ j : Fin (eulerDeg p), ‖eulerRoot p j‖ = 1
  eulerProduct_hasProd :
    ∀ {s : ℂ}, 1 < s.re →
      HasProd
        (fun p : Nat.Primes =>
          (∏ j : Fin (eulerDeg p), (1 - eulerRoot p j * (p : ℂ) ^ (-s)))⁻¹)
        (F s)

namespace SelbergClassWitness

/-- Selberg degree `d_F = 2 ∑_{j < k} λ_j`. -/
noncomputable def selbergDegree {F : ℂ → ℂ} (W : SelbergClassWitness F) : ℝ :=
  2 * ∑ j : Fin W.numGamma, W.lambda j

/-- Completed Selberg `Φ`-function `Φ(s) = Q^s (∏_j Γ(λ_j s + μ_j)) F(s)`. -/
noncomputable def completed {F : ℂ → ℂ} (W : SelbergClassWitness F) (s : ℂ) : ℂ :=
  (W.Q : ℂ) ^ s * (∏ j : Fin W.numGamma, Complex.Gamma ((W.lambda j : ℂ) * s + W.mu j)) * F s

/-- Every Selberg-class function `F` is complex-differentiable on the punctured plane `{1}ᶜ`. -/
theorem differentiableOn_compl_one {F : ℂ → ℂ} (W : SelbergClassWitness F) :
    DifferentiableOn ℂ F ({1}ᶜ : Set ℂ) := by
  intro z hz
  have hne : z ≠ 1 := mem_compl_singleton_iff.mp hz
  have hpow_ne : (z - 1) ^ W.poleOrder ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hne)
  have hdiv : DifferentiableAt ℂ (fun w : ℂ => W.entireExt w / (w - 1) ^ W.poleOrder) z :=
    (W.entireExt_differentiable z).div
      ((differentiableAt_id.sub (differentiableAt_const (1 : ℂ))).pow W.poleOrder) hpow_ne
  have hev : (fun w : ℂ => W.entireExt w / (w - 1) ^ W.poleOrder) =ᶠ[𝓝 z] F := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hz] with w hw
    have hw_ne : w ≠ 1 := mem_compl_singleton_iff.mp hw
    have hw_pow_ne : (w - 1) ^ W.poleOrder ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hw_ne)
    rw [← W.pole_removed_eq hw_ne, mul_comm, mul_div_cancel_right₀ _ hw_pow_ne]
  exact (hdiv.congr_of_eventuallyEq hev.symm).differentiableWithinAt

/-- Every Selberg-class coefficient sequence has abscissa of absolute convergence `≤ 1 < ⊤`. -/
theorem abscissaOfAbsConv_lt_top {F : ℂ → ℂ} (W : SelbergClassWitness F) :
    LSeries.abscissaOfAbsConv W.coeff < ⊤ :=
  lt_of_le_of_lt
    (LSeriesSummable.abscissaOfAbsConv_le (W.lseries_summable (s := (2 : ℂ)) (by norm_num)))
    (EReal.coe_lt_top _)

/-- **Dirichlet-coefficient uniqueness (`coeff_unique`):**
If two Selberg-class functions agree on `1 < s.re`, their Dirichlet coefficients are identical
everywhere on `ℕ` (and `F₁ s = F₂ s` for every `s ≠ 1`). -/
theorem coeff_unique {F₁ F₂ : ℂ → ℂ}
    (W₁ : SelbergClassWitness F₁) (W₂ : SelbergClassWitness F₂)
    (heq : ∀ {s : ℂ}, 1 < s.re → F₁ s = F₂ s) :
    W₁.coeff = W₂.coeff ∧ ∀ {s : ℂ}, s ≠ 1 → F₁ s = F₂ s := by
  have hev_real :
      (fun x : ℝ => LSeries W₁.coeff x) =ᶠ[atTop] fun x : ℝ => LSeries W₂.coeff x := by
    filter_upwards [mem_atTop (2 : ℝ)] with x hx
    have hx_re : 1 < (x : ℂ).re := by
      simp only [ofReal_re]
      linarith
    rw [W₁.lseries_eq hx_re, W₂.lseries_eq hx_re, heq hx_re]
  have hcoeff : W₁.coeff = W₂.coeff := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · exact W₁.coeff_zero.trans W₂.coeff_zero.symm
    · exact LSeries.eq_of_LSeries_eventually_eq
        W₁.abscissaOfAbsConv_lt_top W₂.abscissaOfAbsConv_lt_top hev_real hn
  refine ⟨hcoeff, fun {s} hs => ?_⟩
  have hpc : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank
      (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) (1 : ℂ)).isPreconnected
  have hev_c : F₁ =ᶠ[𝓝 (2 : ℂ)] F₂ := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by simp : 1 < (2 : ℂ).re)] with z hz
    exact heq hz
  exact (W₁.differentiableOn_compl_one.analyticOnNhd isOpen_compl_singleton).eqOn_of_preconnected_of_eventuallyEq
    (W₂.differentiableOn_compl_one.analyticOnNhd isOpen_compl_singleton) hpc (by simp) hev_c hs

/-- Degree-0 identity element `F(s) = 1` of the Selberg class `𝒮`. -/
noncomputable def one : SelbergClassWitness (fun _ : ℂ => (1 : ℂ)) where
  coeff := fun n => if n = 1 then 1 else 0
  coeff_zero := by simp
  coeff_one := by simp
  lseries_eq := fun {s} _ => by
    rw [LSeries, tsum_eq_single 1]
    · simp
    · intro n hn
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · simp [LSeries.term_of_ne_zero hn0, hn]
  lseries_summable := fun {s} _ => by
    refine summable_of_ne_finset_zero (s := {1}) fun n hn => ?_
    have hn1 : n ≠ 1 := by simpa using hn
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · simp [LSeries.term_of_ne_zero hn0, hn1]
  ramanujan := fun ε hε => ⟨1, zero_lt_one, fun n hn => by
    have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ ε :=
      Real.one_le_rpow (by exact_mod_cast hn) hε.le
    by_cases h : n = 1
    · simp [h]
    · simp only [h, ↓reduceIte, norm_zero]
      positivity⟩
  poleOrder := 0
  entireExt := fun _ => 1
  entireExt_differentiable := differentiable_const 1
  pole_removed_eq := fun {_} _ => by simp
  Q := 1
  Q_pos := zero_lt_one
  numGamma := 0
  lambda := Fin.elim0
  lambda_pos := fun j => Fin.elim0 j
  mu := Fin.elim0
  mu_re_nonneg := fun j => Fin.elim0 j
  omega := 1
  norm_omega := norm_one
  functional_eq := fun {_} _ _ => by simp
  eulerDeg := fun _ => 0
  eulerRoot := fun _ j => Fin.elim0 j
  norm_eulerRoot_le_one := fun _ j => Fin.elim0 j
  eventually_unramified_unitCircle := ⟨0, fun _ _ j => Fin.elim0 j⟩
  eulerProduct_hasProd := fun {_} _ => by simp [hasProd_one]

@[simp]
theorem selbergDegree_one : one.selbergDegree = 0 := by
  dsimp [selbergDegree, one]
  simp

private theorem card_divisorsAntidiagonal_eq_card_divisors (n : ℕ) :
    n.divisorsAntidiagonal.card = n.divisors.card := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      exact Nat.mem_divisors.mpr ⟨⟨p.2, (Nat.mem_divisorsAntidiagonal.mp hp).1.symm⟩, hn⟩
    · intro p₁ hp₁ p₂ hp₂ hfst
      have h1 := (Nat.mem_divisorsAntidiagonal.mp hp₁).1
      have h2 := (Nat.mem_divisorsAntidiagonal.mp hp₂).1
      have hp1_pos : 0 < p₁.1 := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisorsAntidiagonal hp₁).1
      rw [← hfst] at h2
      have hsnd : p₁.2 = p₂.2 := Nat.eq_of_mul_eq_mul_left hp1_pos (h1.trans h2.symm)
      exact Prod.ext hfst hsnd
    · intro d hd
      obtain ⟨⟨e, rfl⟩, hde_ne0⟩ := Nat.mem_divisors.mp hd
      exact ⟨(d, e), Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, hde_ne0⟩, rfl⟩

/-- **Multiplicative closure of the Selberg class `𝒮` (`SelbergClassWitness.mul`):**
Pointwise product `F₁ * F₂` of any two Selberg-class witnesses is again in `𝒮`, with Dirichlet
convolution coefficients `W₁.coeff ⍟ W₂.coeff` and additive Selberg degree `d₁ + d₂`. -/
noncomputable def mul {F₁ F₂ : ℂ → ℂ}
    (W₁ : SelbergClassWitness F₁) (W₂ : SelbergClassWitness F₂) :
    SelbergClassWitness (fun s => F₁ s * F₂ s) where
  coeff := W₁.coeff ⍟ W₂.coeff
  coeff_zero := LSeries.convolution_map_zero _ _
  coeff_one := by
    rw [LSeries.convolution_def]
    simp [W₁.coeff_one, W₂.coeff_one]
  lseries_eq := fun {s} hs => by
    rw [LSeries_convolution' (W₁.lseries_summable hs) (W₂.lseries_summable hs),
      W₁.lseries_eq hs, W₂.lseries_eq hs]
  lseries_summable := fun {s} hs =>
    ((W₁.lseries_summable hs).LSeriesHasSum.convolution
      (W₂.lseries_summable hs).LSeriesHasSum).LSeriesSummable
  ramanujan := fun ε hε => by
    have hε2 : 0 < ε / 2 := half_pos hε
    obtain ⟨C₁, hC₁_pos, hC₁⟩ := W₁.ramanujan (ε / 2) hε2
    obtain ⟨C₂, hC₂_pos, hC₂⟩ := W₂.ramanujan (ε / 2) hε2
    obtain ⟨Cd, hCd_pos, hCd⟩ := card_divisors_le_const_mul_rpow hε2
    refine ⟨C₁ * C₂ * Cd, by positivity, fun n hn => ?_⟩
    rw [LSeries.convolution_def]
    dsimp only
    have hterm_le : ∀ p ∈ n.divisorsAntidiagonal,
        ‖W₁.coeff p.1 * W₂.coeff p.2‖ ≤ C₁ * C₂ * (n : ℝ) ^ (ε / 2) := by
      intro p hp
      obtain ⟨hprod, _⟩ := Nat.mem_divisorsAntidiagonal.mp hp
      obtain ⟨hp1_ne0, hp2_ne0⟩ := Nat.ne_zero_of_mem_divisorsAntidiagonal hp
      have hp1 : 1 ≤ p.1 := Nat.one_le_iff_ne_zero.mpr hp1_ne0
      have hp2 : 1 ≤ p.2 := Nat.one_le_iff_ne_zero.mpr hp2_ne0
      rw [norm_mul]
      calc
        ‖W₁.coeff p.1‖ * ‖W₂.coeff p.2‖
            ≤ (C₁ * (p.1 : ℝ) ^ (ε / 2)) * (C₂ * (p.2 : ℝ) ^ (ε / 2)) :=
              mul_le_mul (hC₁ p.1 hp1) (hC₂ p.2 hp2) (norm_nonneg _) (by positivity)
        _ = C₁ * C₂ * ((p.1 : ℝ) ^ (ε / 2) * (p.2 : ℝ) ^ (ε / 2)) := by ring
        _ = C₁ * C₂ * (n : ℝ) ^ (ε / 2) := by
              rw [← Real.mul_rpow (Nat.cast_nonneg p.1) (Nat.cast_nonneg p.2),
                ← Nat.cast_mul, hprod]
    calc
      ‖∑ p ∈ n.divisorsAntidiagonal, W₁.coeff p.1 * W₂.coeff p.2‖
          ≤ ∑ p ∈ n.divisorsAntidiagonal, ‖W₁.coeff p.1 * W₂.coeff p.2‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ n.divisorsAntidiagonal, (C₁ * C₂ * (n : ℝ) ^ (ε / 2)) :=
            Finset.sum_le_sum hterm_le
      _ = (n.divisorsAntidiagonal.card : ℝ) * (C₁ * C₂ * (n : ℝ) ^ (ε / 2)) := by simp
      _ = (n.divisors.card : ℝ) * (C₁ * C₂ * (n : ℝ) ^ (ε / 2)) := by
            rw [card_divisorsAntidiagonal_eq_card_divisors]
      _ ≤ (Cd * (n : ℝ) ^ (ε / 2)) * (C₁ * C₂ * (n : ℝ) ^ (ε / 2)) :=
            mul_le_mul_of_nonneg_right (hCd n hn) (by positivity)
      _ = C₁ * C₂ * Cd * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) := by ring
      _ = C₁ * C₂ * Cd * (n : ℝ) ^ ε := by
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
            rw [← Real.rpow_add hn_pos, add_halves]
  poleOrder := W₁.poleOrder + W₂.poleOrder
  entireExt := fun s => W₁.entireExt s * W₂.entireExt s
  entireExt_differentiable := W₁.entireExt_differentiable.mul W₂.entireExt_differentiable
  pole_removed_eq := fun {s} hs => by
    calc
      (s - 1) ^ (W₁.poleOrder + W₂.poleOrder) * (F₁ s * F₂ s)
          = ((s - 1) ^ W₁.poleOrder * F₁ s) * ((s - 1) ^ W₂.poleOrder * F₂ s) := by
              rw [pow_add]
              ring
      _ = W₁.entireExt s * W₂.entireExt s := by
            rw [W₁.pole_removed_eq hs, W₂.pole_removed_eq hs]
  Q := W₁.Q * W₂.Q
  Q_pos := mul_pos W₁.Q_pos W₂.Q_pos
  numGamma := W₁.numGamma + W₂.numGamma
  lambda := Fin.addCases W₁.lambda W₂.lambda
  lambda_pos := fun j =>
    j.addCases
      (fun i => by simpa [Fin.addCases_left] using W₁.lambda_pos i)
      (fun i => by simpa [Fin.addCases_right] using W₂.lambda_pos i)
  mu := Fin.addCases W₁.mu W₂.mu
  mu_re_nonneg := fun j =>
    j.addCases
      (fun i => by simpa [Fin.addCases_left] using W₁.mu_re_nonneg i)
      (fun i => by simpa [Fin.addCases_right] using W₂.mu_re_nonneg i)
  omega := W₁.omega * W₂.omega
  norm_omega := by rw [norm_mul, W₁.norm_omega, W₂.norm_omega, mul_one]
  functional_eq := fun {s} hs0 hs1 => by
    have hQ_split : ∀ z : ℂ, (((W₁.Q * W₂.Q : ℝ) : ℂ)) ^ z = (W₁.Q : ℂ) ^ z * (W₂.Q : ℂ) ^ z := by
      intro z
      simpa using Complex.mul_cpow_ofReal_nonneg W₁.Q_pos.le W₂.Q_pos.le z
    have hΓ_split : ∀ z : ℂ,
        (∏ j : Fin (W₁.numGamma + W₂.numGamma),
          Complex.Gamma (((Fin.addCases W₁.lambda W₂.lambda j : ℝ) : ℂ) * z +
            Fin.addCases W₁.mu W₂.mu j)) =
          (∏ j₁ : Fin W₁.numGamma, Complex.Gamma ((W₁.lambda j₁ : ℂ) * z + W₁.mu j₁)) *
            (∏ j₂ : Fin W₂.numGamma, Complex.Gamma ((W₂.lambda j₂ : ℂ) * z + W₂.mu j₂)) := by
      intro z
      rw [Fin.prod_univ_add]
      simp [Fin.addCases_left, Fin.addCases_right]
    rw [hQ_split s, hQ_split (1 - conj s), hΓ_split s, hΓ_split (1 - conj s)]
    have h1 := W₁.functional_eq hs0 hs1
    have h2 := W₂.functional_eq hs0 hs1
    calc
      (W₁.Q : ℂ) ^ s * (W₂.Q : ℂ) ^ s *
          ((∏ j₁, Complex.Gamma ((W₁.lambda j₁ : ℂ) * s + W₁.mu j₁)) *
            (∏ j₂, Complex.Gamma ((W₂.lambda j₂ : ℂ) * s + W₂.mu j₂))) *
          (F₁ s * F₂ s)
          = ((W₁.Q : ℂ) ^ s * (∏ j₁, Complex.Gamma ((W₁.lambda j₁ : ℂ) * s + W₁.mu j₁)) * F₁ s) *
              ((W₂.Q : ℂ) ^ s * (∏ j₂, Complex.Gamma ((W₂.lambda j₂ : ℂ) * s + W₂.mu j₂)) * F₂ s) := by
                ring
      _ = (W₁.omega *
            conj ((W₁.Q : ℂ) ^ (1 - conj s) *
              (∏ j₁, Complex.Gamma ((W₁.lambda j₁ : ℂ) * (1 - conj s) + W₁.mu j₁)) *
                F₁ (1 - conj s))) *
          (W₂.omega *
            conj ((W₂.Q : ℂ) ^ (1 - conj s) *
              (∏ j₂, Complex.Gamma ((W₂.lambda j₂ : ℂ) * (1 - conj s) + W₂.mu j₂)) *
                F₂ (1 - conj s))) := by rw [h1, h2]
      _ = W₁.omega * W₂.omega *
            conj ((W₁.Q : ℂ) ^ (1 - conj s) * (W₂.Q : ℂ) ^ (1 - conj s) *
              ((∏ j₁, Complex.Gamma ((W₁.lambda j₁ : ℂ) * (1 - conj s) + W₁.mu j₁)) *
                (∏ j₂, Complex.Gamma ((W₂.lambda j₂ : ℂ) * (1 - conj s) + W₂.mu j₂))) *
              (F₁ (1 - conj s) * F₂ (1 - conj s))) := by
            simp only [map_mul]
            ring
  eulerDeg := fun p => W₁.eulerDeg p + W₂.eulerDeg p
  eulerRoot := fun p => Fin.addCases (W₁.eulerRoot p) (W₂.eulerRoot p)
  norm_eulerRoot_le_one := fun p j =>
    j.addCases
      (fun i => by simpa [Fin.addCases_left] using W₁.norm_eulerRoot_le_one p i)
      (fun i => by simpa [Fin.addCases_right] using W₂.norm_eulerRoot_le_one p i)
  eventually_unramified_unitCircle := by
    obtain ⟨N₁, hN₁⟩ := W₁.eventually_unramified_unitCircle
    obtain ⟨N₂, hN₂⟩ := W₂.eventually_unramified_unitCircle
    refine ⟨max N₁ N₂, fun p hp j => ?_⟩
    have hp1 : N₁ < (p : ℕ) := lt_of_le_of_lt (le_max_left _ _) hp
    have hp2 : N₂ < (p : ℕ) := lt_of_le_of_lt (le_max_right _ _) hp
    exact j.addCases
      (fun i => by simpa [Fin.addCases_left] using hN₁ p hp1 i)
      (fun i => by simpa [Fin.addCases_right] using hN₂ p hp2 i)
  eulerProduct_hasProd := fun {s} hs => by
    refine ((W₁.eulerProduct_hasProd hs).mul (W₂.eulerProduct_hasProd hs)).congr_fun fun p => ?_
    rw [Fin.prod_univ_add, mul_inv]
    simp [Fin.addCases_left, Fin.addCases_right]

@[simp]
theorem selbergDegree_mul {F₁ F₂ : ℂ → ℂ}
    (W₁ : SelbergClassWitness F₁) (W₂ : SelbergClassWitness F₂) :
    (W₁.mul W₂).selbergDegree = W₁.selbergDegree + W₂.selbergDegree := by
  dsimp [selbergDegree, mul]
  rw [Fin.sum_univ_add]
  simp [Fin.addCases_left, Fin.addCases_right, mul_add]

/-- `d`-th power `F(s)^d` of any Selberg-class witness `W` is again in `𝒮`, of degree `d * d_F`. -/
noncomputable def pow {F : ℂ → ℂ} (W : SelbergClassWitness F) :
    (d : ℕ) → SelbergClassWitness (fun s => (F s) ^ d)
  | 0 => one
  | d + 1 => (W.pow d).mul W

@[simp]
theorem selbergDegree_pow {F : ℂ → ℂ} (W : SelbergClassWitness F) (d : ℕ) :
    (W.pow d).selbergDegree = (d : ℝ) * W.selbergDegree := by
  induction d with
  | zero =>
      change one.selbergDegree = (0 : ℕ) * W.selbergDegree
      rw [selbergDegree_one]
      simp
  | succ d ih =>
      change ((W.pow d).mul W).selbergDegree = ((d + 1 : ℕ) : ℝ) * W.selbergDegree
      rw [selbergDegree_mul, ih]
      push_cast
      ring

theorem coeff_im_eq_zero_mul {F₁ F₂ : ℂ → ℂ}
    {W₁ : SelbergClassWitness F₁} {W₂ : SelbergClassWitness F₂}
    (h₁ : ∀ n : ℕ, (W₁.coeff n).im = 0) (h₂ : ∀ n : ℕ, (W₂.coeff n).im = 0) :
    ∀ n : ℕ, ((W₁.mul W₂).coeff n).im = 0 := by
  intro n
  change ((W₁.coeff ⍟ W₂.coeff) n).im = 0
  rw [LSeries.convolution_def, Complex.im_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  simp [mul_im, h₁ p.1, h₂ p.2]

theorem coeff_im_eq_zero_pow {F : ℂ → ℂ} {W : SelbergClassWitness F}
    (h : ∀ n : ℕ, (W.coeff n).im = 0) (d : ℕ) :
    ∀ n : ℕ, ((W.pow d).coeff n).im = 0 := by
  induction d with
  | zero =>
      intro n
      dsimp [pow, one]
      split_ifs <;> simp
  | succ d ih =>
      exact coeff_im_eq_zero_mul ih h

theorem eulerDeg_pow {F : ℂ → ℂ} (W : SelbergClassWitness F) (d : ℕ) (p : Nat.Primes) :
    (W.pow d).eulerDeg p = d * W.eulerDeg p := by
  induction d with
  | zero => simp [pow, one]
  | succ d ih =>
      change (W.pow d).eulerDeg p + W.eulerDeg p = (d + 1) * W.eulerDeg p
      rw [ih]
      ring

theorem norm_eulerRoot_eq_one_mul {F₁ F₂ : ℂ → ℂ}
    {W₁ : SelbergClassWitness F₁} {W₂ : SelbergClassWitness F₂}
    (h₁ : ∀ (p : Nat.Primes) (j : Fin (W₁.eulerDeg p)), ‖W₁.eulerRoot p j‖ = 1)
    (h₂ : ∀ (p : Nat.Primes) (j : Fin (W₂.eulerDeg p)), ‖W₂.eulerRoot p j‖ = 1) :
    ∀ (p : Nat.Primes) (j : Fin ((W₁.mul W₂).eulerDeg p)),
      ‖(W₁.mul W₂).eulerRoot p j‖ = 1 := by
  intro p j
  dsimp [mul] at j ⊢
  exact j.addCases
    (fun i => by simpa [Fin.addCases_left] using h₁ p i)
    (fun i => by simpa [Fin.addCases_right] using h₂ p i)

theorem norm_eulerRoot_eq_one_pow {F : ℂ → ℂ} {W : SelbergClassWitness F}
    (h : ∀ (p : Nat.Primes) (j : Fin (W.eulerDeg p)), ‖W.eulerRoot p j‖ = 1) (d : ℕ) :
    ∀ (p : Nat.Primes) (j : Fin ((W.pow d).eulerDeg p)), ‖(W.pow d).eulerRoot p j‖ = 1 := by
  induction d with
  | zero =>
      intro p j
      exact Fin.elim0 j
  | succ d ih =>
      exact norm_eulerRoot_eq_one_mul ih h

end SelbergClassWitness

private theorem sqrt_div_pi_cpow_eq {q : ℕ} [NeZero q] (z : ℂ) :
    ((Real.sqrt ((q : ℝ) / Real.pi) : ℝ) : ℂ) ^ z =
      (q : ℂ) ^ (z / 2) * (Real.pi : ℂ) ^ (-z / 2) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hdiv_nn : (0 : ℝ) ≤ (q : ℝ) / Real.pi := div_nonneg hq_pos.le Real.pi_pos.le
  rw [Real.sqrt_eq_rpow, ← Complex.cpow_mul_ofReal_nonneg hdiv_nn (1 / 2 : ℝ) z]
  have hexp : (((1 / 2 : ℝ) : ℂ) * z) = z / 2 := by push_cast; ring
  have hdiv_cast : (((q : ℝ) / Real.pi : ℝ) : ℂ) = ((q : ℝ) : ℂ) * ((Real.pi⁻¹ : ℝ) : ℂ) := by
    rw [div_eq_mul_inv, Complex.ofReal_mul]
  rw [hexp, hdiv_cast,
    Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg q) (inv_nonneg.mpr Real.pi_pos.le),
    Complex.ofReal_natCast]
  congr 1
  rw [← Real.rpow_neg_one Real.pi,
    ← Complex.cpow_mul_ofReal_nonneg Real.pi_pos.le (-1 : ℝ) (z / 2)]
  congr 1
  push_cast
  ring

/-- **Self-conjugate Selberg functional equation for primitive Dirichlet `L`-functions:**
For every primitive `χ : DirichletCharacter ℂ q` (`[NeZero q]`) and every `s` in the open critical
strip `0 < s.re < 1`, setting `Q = √(q / π)`, `λ₀ = 1 / 2`, and `μ₀ = 0` (if `χ.Even`) or `1 / 2`
(if `χ.Odd`) gives `Φ_χ(s) = χ.rootNumber * conj (Φ_χ(1 - conj s))`. -/
theorem primitive_dirichlet_selfConjugate_functionalEq {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {s : ℂ}
    (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    let Q : ℝ := Real.sqrt ((q : ℝ) / Real.pi)
    let μ : ℂ := open scoped Classical in if χ.Even then 0 else (1 / 2 : ℂ)
    (Q : ℂ) ^ s * Complex.Gamma ((1 / 2 : ℂ) * s + μ) * χ.LFunction s =
      χ.rootNumber *
        conj ((Q : ℂ) ^ (1 - conj s) *
          Complex.Gamma ((1 / 2 : ℂ) * (1 - conj s) + μ) *
            χ.LFunction (1 - conj s)) := by
  classical
  dsimp only
  have hs_ne0 : s ≠ 0 := by
    intro h0
    rw [h0, zero_re] at hs0
    exact lt_irrefl 0 hs0
  have h1s_re : 0 < (1 - s).re := by
    simp only [sub_re, one_re]
    linarith
  have h1s_ne0 : 1 - s ≠ 0 := by
    intro h0
    rw [h0, zero_re] at h1s_re
    exact lt_irrefl 0 h1s_re
  have h1s_ne1 : 1 - s ≠ 1 := by
    intro h1
    have : s.re = 0 := by
      have := congrArg Complex.re h1
      simp only [sub_re, one_re] at this
      linarith
    linarith
  have hw_ne1 : 1 - conj s ≠ 1 := by
    intro h1
    have : s.re = 0 := by
      have := congrArg Complex.re h1
      simp only [sub_re, one_re, conj_re] at this
      linarith
    linarith
  have hL_conj : conj (χ.LFunction (1 - conj s)) = χ⁻¹.LFunction (1 - s) := by
    have h := CrossLabGRHBridge.LFunction_conj_inv_eq χ⁻¹ (s := 1 - s) (Or.inl h1s_ne1)
    have harg : conj (1 - s) = 1 - conj s := by simp
    simpa [inv_inv, harg] using h
  have hQ_pos : 0 < Real.sqrt ((q : ℝ) / Real.pi) :=
    Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr (NeZero.pos q)) Real.pi_pos)
  have hQ_arg : ((Real.sqrt ((q : ℝ) / Real.pi) : ℝ) : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hQ_pos.le]
    exact Real.pi_pos.ne
  have hQ_conj :
      conj (((Real.sqrt ((q : ℝ) / Real.pi) : ℝ) : ℂ) ^ (1 - conj s)) =
        ((Real.sqrt ((q : ℝ) / Real.pi) : ℝ) : ℂ) ^ (1 - s) := by
    have h := Complex.cpow_conj (((Real.sqrt ((q : ℝ) / Real.pi) : ℝ) : ℂ)) (1 - conj s) hQ_arg
    rw [Complex.conj_ofReal] at h
    simpa using h.symm
  have hfeq := hχ.completedLFunction_one_sub (1 - s)
  rw [sub_sub_cancel] at hfeq
  have hq_ne0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hpi_ne0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hq_power :
      (q : ℂ) ^ (s / 2) * (q : ℂ) ^ (1 - s - 1 / 2) = (q : ℂ) ^ ((1 - s) / 2) := by
    rw [← cpow_add _ _ hq_ne0]
    congr 1
    ring
  rcases χ.even_or_odd with hEven | hOdd
  · have hEven_inv : χ⁻¹.Even := by
      change χ⁻¹ (-1) = 1
      have hmul_neg1 : χ (-1) * χ⁻¹ (-1) = 1 := by
        rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply isUnit_one.neg]
      rw [hEven.to_fun, map_one, one_mul] at hmul_neg1
      exact hmul_neg1
    have hγs_ne : χ.gammaFactor s ≠ 0 := by
      rw [hEven.gammaFactor_def]
      exact Gammaℝ_ne_zero_of_re_pos hs0
    have hγ1s_ne : χ⁻¹.gammaFactor (1 - s) ≠ 0 := by
      rw [hEven_inv.gammaFactor_def]
      exact Gammaℝ_ne_zero_of_re_pos h1s_re
    have hLs : χ.completedLFunction s = Gammaℝ s * χ.LFunction s := by
      have hdiv := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inl hs_ne0)
      rw [hdiv, ← hEven.gammaFactor_def]
      exact (mul_div_cancel₀ _ hγs_ne).symm
    have hL1s : χ⁻¹.completedLFunction (1 - s) = Gammaℝ (1 - s) * χ⁻¹.LFunction (1 - s) := by
      have hdiv :=
        DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ (1 - s) (Or.inl h1s_ne0)
      rw [hdiv, ← hEven_inv.gammaFactor_def]
      exact (mul_div_cancel₀ _ hγ1s_ne).symm
    simp only [hEven, ↓reduceIte, add_zero, map_mul, hQ_conj, hL_conj]
    have hΓ_conj :
        conj (Complex.Gamma ((1 / 2 : ℂ) * (1 - conj s))) =
          Complex.Gamma ((1 - s) / 2) := by
      rw [← Complex.Gamma_conj]
      congr 1
      simp only [map_mul, map_div₀, map_one, map_ofNat, map_sub, conj_conj]
      ring
    rw [hΓ_conj, sqrt_div_pi_cpow_eq s, sqrt_div_pi_cpow_eq (1 - s)]
    have hhalf_s : (1 / 2 : ℂ) * s = s / 2 := by ring
    rw [hhalf_s]
    have hLHS :
        (q : ℂ) ^ (s / 2) * (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) * χ.LFunction s =
          (q : ℂ) ^ (s / 2) * χ.completedLFunction s := by
      rw [hLs, Gammaℝ_def]
      ring
    have hRHS :
        (q : ℂ) ^ ((1 - s) / 2) * (Real.pi : ℂ) ^ (-(1 - s) / 2) *
            Complex.Gamma ((1 - s) / 2) * χ⁻¹.LFunction (1 - s) =
          (q : ℂ) ^ ((1 - s) / 2) * χ⁻¹.completedLFunction (1 - s) := by
      rw [hL1s, Gammaℝ_def]
      ring
    rw [hLHS, hRHS, hfeq]
    calc
      (q : ℂ) ^ (s / 2) * ((q : ℂ) ^ (1 - s - 1 / 2) * χ.rootNumber *
          χ⁻¹.completedLFunction (1 - s))
          = ((q : ℂ) ^ (s / 2) * (q : ℂ) ^ (1 - s - 1 / 2)) * χ.rootNumber *
              χ⁻¹.completedLFunction (1 - s) := by ring
      _ = χ.rootNumber * ((q : ℂ) ^ ((1 - s) / 2) * χ⁻¹.completedLFunction (1 - s)) := by
            rw [hq_power]
            ring
  · have hnotEven : ¬ χ.Even := hOdd.not_even
    have hOdd_inv : χ⁻¹.Odd := by
      change χ⁻¹ (-1) = -1
      have hmul_neg1 : χ (-1) * χ⁻¹ (-1) = 1 := by
        rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply isUnit_one.neg]
      rw [hOdd.to_fun, map_one] at hmul_neg1
      linear_combination -hmul_neg1
    have hs1_re : 0 < (s + 1).re := by
      simp only [add_re, one_re]
      linarith
    have h1s1_re : 0 < (1 - s + 1).re := by
      simp only [add_re, sub_re, one_re]
      linarith
    have hγs_ne : χ.gammaFactor s ≠ 0 := by
      rw [hOdd.gammaFactor_def]
      exact Gammaℝ_ne_zero_of_re_pos hs1_re
    have hγ1s_ne : χ⁻¹.gammaFactor (1 - s) ≠ 0 := by
      rw [hOdd_inv.gammaFactor_def]
      exact Gammaℝ_ne_zero_of_re_pos h1s1_re
    have hLs : χ.completedLFunction s = Gammaℝ (s + 1) * χ.LFunction s := by
      have hdiv := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inl hs_ne0)
      rw [hdiv, ← hOdd.gammaFactor_def]
      exact (mul_div_cancel₀ _ hγs_ne).symm
    have hL1s : χ⁻¹.completedLFunction (1 - s) = Gammaℝ (1 - s + 1) * χ⁻¹.LFunction (1 - s) := by
      have hdiv :=
        DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ (1 - s) (Or.inl h1s_ne0)
      rw [hdiv, ← hOdd_inv.gammaFactor_def]
      exact (mul_div_cancel₀ _ hγ1s_ne).symm
    simp only [hnotEven, ↓reduceIte, map_mul, hQ_conj, hL_conj]
    have hΓ_conj :
        conj (Complex.Gamma ((1 / 2 : ℂ) * (1 - conj s) + (1 / 2 : ℂ))) =
          Complex.Gamma ((1 - s + 1) / 2) := by
      rw [← Complex.Gamma_conj]
      congr 1
      simp only [map_add, map_mul, map_div₀, map_one, map_ofNat, map_sub, conj_conj]
      ring
    rw [hΓ_conj, sqrt_div_pi_cpow_eq s, sqrt_div_pi_cpow_eq (1 - s)]
    have harg_s : (1 / 2 : ℂ) * s + (1 / 2 : ℂ) = (s + 1) / 2 := by ring
    rw [harg_s]
    have hpi_split : ∀ z : ℂ,
        (Real.pi : ℂ) ^ (-z / 2) = (Real.pi : ℂ) ^ (1 / 2 : ℂ) * (Real.pi : ℂ) ^ (-(z + 1) / 2) := by
      intro z
      rw [← cpow_add _ _ hpi_ne0]
      congr 1
      ring
    rw [hpi_split s, hpi_split (1 - s)]
    have hLHS :
        (q : ℂ) ^ (s / 2) * ((Real.pi : ℂ) ^ (1 / 2 : ℂ) * (Real.pi : ℂ) ^ (-(s + 1) / 2)) *
            Complex.Gamma ((s + 1) / 2) * χ.LFunction s =
          (Real.pi : ℂ) ^ (1 / 2 : ℂ) * ((q : ℂ) ^ (s / 2) * χ.completedLFunction s) := by
      rw [hLs, Gammaℝ_def]
      ring
    have hRHS :
        (q : ℂ) ^ ((1 - s) / 2) *
            ((Real.pi : ℂ) ^ (1 / 2 : ℂ) * (Real.pi : ℂ) ^ (-(1 - s + 1) / 2)) *
            Complex.Gamma ((1 - s + 1) / 2) * χ⁻¹.LFunction (1 - s) =
          (Real.pi : ℂ) ^ (1 / 2 : ℂ) *
            ((q : ℂ) ^ ((1 - s) / 2) * χ⁻¹.completedLFunction (1 - s)) := by
      rw [hL1s, Gammaℝ_def]
      ring
    rw [hLHS, hRHS, hfeq]
    calc
      (Real.pi : ℂ) ^ (1 / 2 : ℂ) *
          ((q : ℂ) ^ (s / 2) * ((q : ℂ) ^ (1 - s - 1 / 2) * χ.rootNumber *
            χ⁻¹.completedLFunction (1 - s)))
          = (Real.pi : ℂ) ^ (1 / 2 : ℂ) *
              (((q : ℂ) ^ (s / 2) * (q : ℂ) ^ (1 - s - 1 / 2)) * χ.rootNumber *
                χ⁻¹.completedLFunction (1 - s)) := by ring
      _ = χ.rootNumber *
            ((Real.pi : ℂ) ^ (1 / 2 : ℂ) *
              ((q : ℂ) ^ ((1 - s) / 2) * χ⁻¹.completedLFunction (1 - s))) := by
            rw [hq_power]
            ring

/-- **Unconditional Degree-1 Selberg-Class Embedding of Every Primitive Dirichlet `L`-Function:**
Every primitive Dirichlet character `χ : DirichletCharacter ℂ q` (`[NeZero q]`) defines a genuine
degree-1 Selberg-class witness for `χ.LFunction`. -/
noncomputable def primitiveDirichletSelbergWitness {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) :
    SelbergClassWitness χ.LFunction where
  coeff := fun n => if n = 0 then 0 else χ n
  coeff_zero := by simp
  coeff_one := by simp
  lseries_eq := fun {s} hs => by
    rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
    exact LSeries_congr (fun {n} hn => by simp [hn]) s
  lseries_summable := fun {s} hs => by
    refine (DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs).congr' s ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    simp [hn]
  ramanujan := fun ε hε => ⟨1, zero_lt_one, fun n hn => by
    have hn_ne0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
    simp only [hn_ne0, ↓reduceIte, one_mul]
    exact (χ.norm_le_one n).trans (Real.one_le_rpow (by exact_mod_cast hn) hε.le)⟩
  poleOrder := open scoped Classical in if q = 1 then 1 else 0
  entireExt := open scoped Classical in
    if h : q = 1 then
      DirichletCharacter.LFunctionTrivChar₁ 1
    else
      χ.LFunction
  entireExt_differentiable := by
    classical
    split_ifs with hq1
    · exact DirichletCharacter.differentiable_LFunctionTrivChar₁ 1
    · have hχ_ne1 : χ ≠ 1 := by
        intro h1
        apply hq1
        have hc : χ.conductor = q := hχ
        rw [h1, DirichletCharacter.conductor_one] at hc
        exact hc.symm
      exact DirichletCharacter.differentiable_LFunction hχ_ne1
  pole_removed_eq := fun {s} hs => by
    classical
    split_ifs with hq1
    · subst hq1
      have hχ1 : χ = 1 := Subsingleton.elim χ 1
      subst hχ1
      simp only [pow_one, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs,
        DirichletCharacter.LFunctionTrivChar]
    · simp
  Q := Real.sqrt ((q : ℝ) / Real.pi)
  Q_pos := Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr (NeZero.pos q)) Real.pi_pos)
  numGamma := 1
  lambda := fun _ => 1 / 2
  lambda_pos := fun _ => by norm_num
  mu := fun _ => open scoped Classical in if χ.Even then 0 else (1 / 2 : ℂ)
  mu_re_nonneg := fun _ => by
    classical
    split_ifs <;> norm_num
  omega := χ.rootNumber
  norm_omega := DirichletCharacter.norm_rootNumber hχ
  functional_eq := fun {s} hs0 hs1 => by
    simpa [Fin.prod_univ_one] using primitive_dirichlet_selfConjugate_functionalEq hχ hs0 hs1
  eulerDeg := fun _ => 1
  eulerRoot := fun p _ => χ (p : ℕ)
  norm_eulerRoot_le_one := fun p _ => χ.norm_le_one (p : ℕ)
  eventually_unramified_unitCircle := ⟨q, fun p hp _ => by
    have hcop : Nat.Coprime (p : ℕ) q :=
      p.prop.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (NeZero.pos q) hp)
    have hunit : IsUnit ((p : ℕ) : ZMod q) := (ZMod.isUnit_iff_coprime (p : ℕ) q).mpr hcop
    have hmul_one : χ (p : ℕ) * χ⁻¹ (p : ℕ) = 1 := by
      rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply hunit]
    have hnorm_mul : ‖χ (p : ℕ)‖ * ‖χ⁻¹ (p : ℕ)‖ = 1 := by
      rw [← norm_mul, hmul_one, norm_one]
    have hle1 : ‖χ (p : ℕ)‖ ≤ 1 := χ.norm_le_one (p : ℕ)
    have hle2 : ‖χ⁻¹ (p : ℕ)‖ ≤ 1 := χ⁻¹.norm_le_one (p : ℕ)
    have hnn1 : 0 ≤ ‖χ (p : ℕ)‖ := norm_nonneg _
    have hnn2 : 0 ≤ ‖χ⁻¹ (p : ℕ)‖ := norm_nonneg _
    nlinarith⟩
  eulerProduct_hasProd := fun {s} hs => by
    rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
    refine (DirichletCharacter.LSeries_eulerProduct_hasProd χ hs).congr_fun fun p => ?_
    simp

@[simp]
theorem selbergDegree_primitiveDirichlet {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) :
    (primitiveDirichletSelbergWitness hχ).selbergDegree = 1 := by
  dsimp [SelbergClassWitness.selbergDegree, primitiveDirichletSelbergWitness]
  norm_num

/-! ### 3. Group III: Degree-25 `ζ(s)^25` Membership & Hexagon's Case-1 Nonreal Off-Line Conjugate Pair -/

/-- Explicit degree-1 everywhere-unramified real-coefficient Selberg-class witness for
`riemannZeta`. -/
noncomputable def riemannZetaSelbergWitness : SelbergClassWitness riemannZeta where
  coeff := fun n => if n = 0 then 0 else 1
  coeff_zero := by simp
  coeff_one := by simp
  lseries_eq := fun {s} hs => by
    have h := DirichletCharacter.LFunction_eq_LSeries (1 : DirichletCharacter ℂ 1) hs
    rw [DirichletCharacter.LFunction_modOne_eq] at h
    refine (LSeries_congr (fun {n} hn => ?_) s).trans h.symm
    simp [hn, MulChar.one_apply (isUnit_of_subsingleton _)]
  lseries_summable := fun {s} hs => by
    refine (DirichletCharacter.LSeriesSummable_of_one_lt_re (1 : DirichletCharacter ℂ 1) hs).congr' s ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    simp [hn, MulChar.one_apply (isUnit_of_subsingleton _)]
  ramanujan := fun ε hε => ⟨1, zero_lt_one, fun n hn => by
    have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
    simp only [hn0, ↓reduceIte, norm_one, one_mul]
    exact Real.one_le_rpow (by exact_mod_cast hn) hε.le⟩
  poleOrder := 1
  entireExt := DirichletCharacter.LFunctionTrivChar₁ 1
  entireExt_differentiable := DirichletCharacter.differentiable_LFunctionTrivChar₁ 1
  pole_removed_eq := fun {s} hs => by
    simp [pow_one, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs,
      DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq]
  Q := Real.sqrt ((1 : ℝ) / Real.pi)
  Q_pos := Real.sqrt_pos.mpr (div_pos zero_lt_one Real.pi_pos)
  numGamma := 1
  lambda := fun _ => 1 / 2
  lambda_pos := fun _ => by norm_num
  mu := fun _ => 0
  mu_re_nonneg := fun _ => by norm_num
  omega := 1
  norm_omega := norm_one
  functional_eq := fun {s} hs0 hs1 => by
    have hprim : (1 : DirichletCharacter ℂ 1).IsPrimitive := by
      rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_one]
    have hfe := primitive_dirichlet_selfConjugate_functionalEq hprim hs0 hs1
    have heven1 : (1 : DirichletCharacter ℂ 1).Even := map_one _
    have hroot1 : (1 : DirichletCharacter ℂ 1).rootNumber = 1 :=
      DirichletCharacter.rootNumber_modOne 1
    simpa [Fin.prod_univ_one, DirichletCharacter.LFunction_modOne_eq, heven1, hroot1] using hfe
  eulerDeg := fun _ => 1
  eulerRoot := fun _ _ => 1
  norm_eulerRoot_le_one := fun _ _ => by simp
  eventually_unramified_unitCircle := ⟨0, fun _ _ _ => norm_one⟩
  eulerProduct_hasProd := fun {s} hs => by
    refine (riemannZeta_eulerProduct_hasProd hs).congr_fun fun p => ?_
    simp

@[simp]
theorem selbergDegree_riemannZeta : riemannZetaSelbergWitness.selbergDegree = 1 := by
  dsimp [SelbergClassWitness.selbergDegree, riemannZetaSelbergWitness]
  norm_num

/-- `ζ(s)^25` as an explicit degree-25 real-coefficient everywhere-unramified Selberg-class
element (the Case-1 object of Hexagon's December 2026 degree-25 dichotomy). -/
noncomputable def zetaPow25SelbergWitness :
    SelbergClassWitness (fun s : ℂ => (riemannZeta s) ^ 25) :=
  riemannZetaSelbergWitness.pow 25

/-- Structural profile of `ζ(s)^25` in the Selberg class `𝒮`: degree `25`, purely real Dirichlet
coefficients `τ_25(n)`, root number `ω = 1`, and everywhere-unramified degree-25 unit-circle local
Euler roots (`‖α_{p,j}‖ = 1` at **every** prime `p`). -/
theorem zetaPow25_mem_selbergClass_deg25 :
    zetaPow25SelbergWitness.selbergDegree = 25 ∧
      (∀ n : ℕ, (zetaPow25SelbergWitness.coeff n).im = 0) ∧
      (∀ p : Nat.Primes,
        zetaPow25SelbergWitness.eulerDeg p = 25 ∧
          ∀ j : Fin (zetaPow25SelbergWitness.eulerDeg p),
            ‖zetaPow25SelbergWitness.eulerRoot p j‖ = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [zetaPow25SelbergWitness]
  · exact SelbergClassWitness.coeff_im_eq_zero_pow
      (fun n => by
        dsimp [riemannZetaSelbergWitness]
        split_ifs <;> simp) 25
  · intro p
    refine ⟨?_, ?_⟩
    · simpa [zetaPow25SelbergWitness, riemannZetaSelbergWitness] using
        SelbergClassWitness.eulerDeg_pow riemannZetaSelbergWitness 25 p
    · exact SelbergClassWitness.norm_eulerRoot_eq_one_pow
        (fun _ _ => by simp [riemannZetaSelbergWitness]) 25 p

/-- **Hexagon's Case-1 Branch (`not_riemannHypothesis_imp_zetaPow25_nonreal_offline_pair`):**
If `_root_.RiemannHypothesis` fails, then `ζ(s)^25` unconditionally possesses a **distinct nonreal
conjugate pair** `{ρ, conj ρ}` of off-line zeros in the right half of the critical strip
`1 / 2 < ρ.re < 1` with `0 < ρ.im`. (Uses Group I `im_ne_zero_of_riemannZeta_eq_zero_in_strip` to
exclude real Siegel zeros on `(1 / 2, 1)` unconditionally!) -/
theorem not_riemannHypothesis_imp_zetaPow25_nonreal_offline_pair
    (hnotRH : ¬ _root_.RiemannHypothesis) :
    ∃ ρ : ℂ,
      1 / 2 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ ≠ conj ρ ∧
        (riemannZeta ρ) ^ 25 = 0 ∧ (riemannZeta (conj ρ)) ^ 25 = 0 := by
  dsimp [_root_.RiemannHypothesis] at hnotRH
  push Not at hnotRH
  obtain ⟨s, hζs, hnot_triv, hs_ne1, hs_ne_half⟩ := hnotRH
  have hs_lt1 : s.re < 1 := by
    by_contra hge1
    exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hge1) hζs
  have hs_gt0 : 0 < s.re := by
    by_contra hle0
    have hre_le0 : s.re ≤ 0 := not_lt.mp hle0
    have hprim1 : (1 : DirichletCharacter ℂ 1).IsPrimitive := by
      rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_one]
    have hL1 : (1 : DirichletCharacter ℂ 1).LFunction s = 0 := by
      simpa [DirichletCharacter.LFunction_modOne_eq] using hζs
    have hmem_triv :=
      (CrossLabGRHBridge.trivialZeros_iff_LFunction_eq_zero_of_re_nonpos hprim1 hre_le0).mp hL1
    obtain ⟨z, hz_mem, rfl⟩ := hmem_triv
    simp only [CrossLabGRHBridge.FCTrivialZeros, ↓reduceIte, mem_ofPred_eq] at hz_mem
    obtain ⟨n, rfl⟩ := hz_mem
    refine hnot_triv n ?_
    push_cast
    ring
  -- Reflect into the supercritical right half `1 / 2 < w.re < 1` if `s.re < 1 / 2`
  have hex_super : ∃ w : ℂ, 1 / 2 < w.re ∧ w.re < 1 ∧ riemannZeta w = 0 := by
    rcases lt_or_gt_of_ne hs_ne_half with hlt_half | hgt_half
    · refine ⟨1 - conj s, ?_, ?_, ?_⟩
      · simp only [sub_re, one_re, conj_re]
        linarith
      · simp only [sub_re, one_re, conj_re]
        linarith
      · have hprim1 : (1 : DirichletCharacter ℂ 1).IsPrimitive := by
          rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_one]
        have hL1 : (1 : DirichletCharacter ℂ 1).LFunction s = 0 := by
          simpa [DirichletCharacter.LFunction_modOne_eq] using hζs
        have hsymm :=
          (CrossLabGRHBridge.primitive_LFunction_zero_iff_one_sub_conj hprim1 hs_gt0 hs_lt1).mp hL1
        simpa [DirichletCharacter.LFunction_modOne_eq] using hsymm
    · exact ⟨s, hgt_half, hs_lt1, hζs⟩
  obtain ⟨w, hw_gt_half, hw_lt1, hζw⟩ := hex_super
  have hw_gt0 : 0 < w.re := lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hw_gt_half
  -- Group I unconditionally rules out `w.im = 0`!
  have hw_im_ne0 : w.im ≠ 0 := im_ne_zero_of_riemannZeta_eq_zero_in_strip hw_gt0 hw_lt1 hζw
  let ρ : ℂ := if 0 < w.im then w else conj w
  have hρ_re : ρ.re = w.re := by
    dsimp [ρ]
    split_ifs <;> simp
  have hρ_im_pos : 0 < ρ.im := by
    dsimp [ρ]
    split_ifs with hpos
    · exact hpos
    · simp only [conj_im]
      have hlt : w.im < 0 := lt_of_le_of_ne (not_lt.mp hpos) hw_im_ne0
      linarith
  have hζρ : riemannZeta ρ = 0 := by
    dsimp [ρ]
    split_ifs
    · exact hζw
    · rw [riemannZeta_conj, hζw, map_zero]
  have hζρ_conj : riemannZeta (conj ρ) = 0 := by
    rw [riemannZeta_conj, hζρ, map_zero]
  have hρ_ne_conj : ρ ≠ conj ρ := by
    intro heq
    have := congrArg Complex.im heq
    simp only [conj_im] at this
    linarith
  exact ⟨ρ, by linarith [hρ_re], by linarith [hρ_re], hρ_im_pos, hρ_ne_conj,
    by simp [hζρ], by simp [hζρ_conj]⟩

/-! ### 4. Group IV: Selberg–Dirichlet GRH Boundary, Consistency & Non-Abelian Non-Factorizability -/

/-- The Generalized Riemann Hypothesis for the Selberg class restricted to degree `d`:
every `F` carrying a `SelbergClassWitness` of Selberg degree `d` has all open-critical-strip zeros
on `s.re = 1 / 2`. -/
def SelbergClassGRHAtDegree (d : ℝ) : Prop :=
  ∀ (F : ℂ → ℂ) (W : SelbergClassWitness F),
    W.selbergDegree = d → ∀ s : ℂ, 0 < s.re → s.re < 1 → F s = 0 → s.re = 1 / 2

/-- The Generalized Riemann Hypothesis for the **full** Selberg class `𝒮` across all degrees. -/
def FullSelbergClassGRH : Prop :=
  ∀ d : ℝ, SelbergClassGRHAtDegree d

/-- Exact formal predicate matching Adam Henriksson's December 2026 degree-25 Selberg-class
counterexample theorem (Hexagon `2612.03876v1`): degree `25`, purely real Dirichlet coefficients,
everywhere-unramified degree-25 unit-circle local Euler roots, and a distinct nonreal conjugate
pair `{ρ, conj ρ}` of off-line zeros in `1 / 2 < Re s < 1`. -/
def IsHexagonSelberg25Counterexample (F : ℂ → ℂ) (W : SelbergClassWitness F) : Prop :=
  W.selbergDegree = 25 ∧
    (∀ n : ℕ, (W.coeff n).im = 0) ∧
    (∀ p : Nat.Primes,
      W.eulerDeg p = 25 ∧ ∀ j : Fin (W.eulerDeg p), ‖W.eulerRoot p j‖ = 1) ∧
    ∃ ρ : ℂ,
      1 / 2 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ ≠ conj ρ ∧ F ρ = 0 ∧ F (conj ρ) = 0

/-- Existential statement of Adam Henriksson's December 2026 degree-25 Selberg-class theorem
(Hexagon `2612.03876v1`). -/
def HexagonSelberg25Theorem : Prop :=
  ∃ (F : ℂ → ℂ) (W : SelbergClassWitness F), IsHexagonSelberg25Counterexample F W

/-- **Case-1 unconditional discharge (`not_riemannHypothesis_imp_hexagonSelberg25Theorem`):**
`¬ _root_.RiemannHypothesis` unconditionally proves `HexagonSelberg25Theorem` via `ζ(s)^25`. -/
theorem not_riemannHypothesis_imp_hexagonSelberg25Theorem
    (hnotRH : ¬ _root_.RiemannHypothesis) : HexagonSelberg25Theorem := by
  obtain ⟨hdeg, hreal, heuler⟩ := zetaPow25_mem_selbergClass_deg25
  exact ⟨fun s => (riemannZeta s) ^ 25, zetaPow25SelbergWitness,
    hdeg, hreal, heuler, not_riemannHypothesis_imp_zetaPow25_nonreal_offline_pair hnotRH⟩

/-- **Exact Case-1 / Case-2 Dichotomy Reduction (`hexagonSelberg25Case2_imp_unconditional`):**
Because Case 1 (`¬ RH → HexagonSelberg25Theorem`) is already proved unconditionally above, proving
Hexagon's Case-2 degree-25 twist construction *assuming* `_root_.RiemannHypothesis` suffices to
establish `HexagonSelberg25Theorem` **unconditionally**. -/
theorem hexagonSelberg25Case2_imp_unconditional
    (hCase2 : _root_.RiemannHypothesis → HexagonSelberg25Theorem) :
    HexagonSelberg25Theorem := by
  rcases Classical.em _root_.RiemannHypothesis with hRH | hnotRH
  · exact hCase2 hRH
  · exact not_riemannHypothesis_imp_hexagonSelberg25Theorem hnotRH

/-- `HexagonSelberg25Theorem` refutes `SelbergClassGRHAtDegree 25` and `FullSelbergClassGRH`. -/
theorem hexagonSelberg25Theorem_imp_not_selbergClassGRH
    (hHex : HexagonSelberg25Theorem) :
    ¬ SelbergClassGRHAtDegree 25 ∧ ¬ FullSelbergClassGRH := by
  obtain ⟨F, W, hdeg, _, _, ρ, hρ_half, hρ_lt1, _, _, hFρ, _⟩ := hHex
  have hnot25 : ¬ SelbergClassGRHAtDegree 25 := by
    intro h25
    have hρ_pos : 0 < ρ.re := lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hρ_half
    have hre := h25 F W hdeg ρ hρ_pos hρ_lt1 hFρ
    linarith
  exact ⟨hnot25, fun hfull => hnot25 (hfull 25)⟩

/-- **Degree-1 Selberg GRH implies all six Cross-Lab Dirichlet GRH specifications and Cyclotomic ERH:**
Connects `SelbergClassGRHAtDegree 1` directly to `CrossLabGRHBridge`'s six equivalent Dirichlet GRH
formulations (`SernauHalfPlaneGRH`, `SernauPaperLibStripAllGRH`, `SernauStripPrimitiveGRH`,
`FormalConjecturesFullPlaneGRH`, `CompletedLFunctionGRH`, `LiCayleyUnitDiskGRH`), rational `ERH(ℚ)`,
and cyclotomic `ERH(ℚ(ζ_q))`. -/
theorem selbergClassGRHAtDegree_one_imp_all_crossLab_dirichletGRH
    (hS1 : SelbergClassGRHAtDegree 1) :
    CrossLabGRHBridge.SernauHalfPlaneGRH ∧
      CrossLabGRHBridge.SernauPaperLibStripAllGRH ∧
      CrossLabGRHBridge.SernauStripPrimitiveGRH ∧
      CrossLabGRHBridge.FormalConjecturesFullPlaneGRH ∧
      CrossLabGRHBridge.CompletedLFunctionGRH ∧
      CrossLabGRHBridge.LiCayleyUnitDiskGRH ∧
      CrossLabGRHBridge.FCExtendedRiemannHypothesis ℚ ∧
      (CrossLabGRHBridge.CyclotomicArtinFactorizationHypothesis →
        ∀ (q : ℕ) [NeZero q],
          CrossLabGRHBridge.FCExtendedRiemannHypothesis (CyclotomicField q ℚ)) := by
  have hStripPrim : CrossLabGRHBridge.SernauStripPrimitiveGRH := by
    intro q _ χ hχ s hs0 hs1 hLs
    exact hS1 χ.LFunction (primitiveDirichletSelbergWitness hχ)
      (selbergDegree_primitiveDirichlet hχ) s hs0 hs1 hLs
  have hHalf : CrossLabGRHBridge.SernauHalfPlaneGRH :=
    CrossLabGRHBridge.sernauHalfPlane_iff_sernauStripPrimitive.mpr hStripPrim
  have hAll : CrossLabGRHBridge.SernauPaperLibStripAllGRH :=
    CrossLabGRHBridge.sernauStripPrimitive_iff_sernauPaperLibStripAll.mp hStripPrim
  have hFC : CrossLabGRHBridge.FormalConjecturesFullPlaneGRH :=
    CrossLabGRHBridge.formalConjecturesFullPlane_iff_sernauStripPrimitive.mpr hStripPrim
  have hComp : CrossLabGRHBridge.CompletedLFunctionGRH :=
    CrossLabGRHBridge.completedLFunctionGRH_iff_sernauStripPrimitive.mpr hStripPrim
  have hLi : CrossLabGRHBridge.LiCayleyUnitDiskGRH :=
    CrossLabGRHBridge.sernauStripPrimitiveGRH_iff_liCayley_unitDisk.mp hStripPrim
  have hERHQ : CrossLabGRHBridge.FCExtendedRiemannHypothesis ℚ :=
    CrossLabGRHBridge.fcExtendedRiemannHypothesis_rat_iff_riemannHypothesis.mpr
      (CrossLabGRHBridge.formalConjecturesFullPlaneGRH_imp_riemannHypothesis hFC)
  have hCyc : CrossLabGRHBridge.CyclotomicArtinFactorizationHypothesis →
      ∀ (q : ℕ) [NeZero q],
        CrossLabGRHBridge.FCExtendedRiemannHypothesis (CyclotomicField q ℚ) :=
    fun hArt q _ =>
      (CrossLabGRHBridge.cyclotomicFC_ERH_iff_formalConjecturesFullPlaneGRH hArt).mpr hFC q
  exact ⟨hHalf, hAll, hStripPrim, hFC, hComp, hLi, hERHQ, hCyc⟩

/-- `F` agrees on the convergence half-plane `1 < s.re` with a finite product of Dirichlet
`L`-functions `∏_{i < k} L(s, χ_i)` (covering `riemannZeta^r`, all primitive and imprimitive
Dirichlet `L`-functions, and every abelian number-field Dedekind zeta function
`CrossLabGRHBridge.HasAbelianDirichletFactorization K`). -/
def AgreesOnRightHalfPlaneWithDirichletProduct (F : ℂ → ℂ) : Prop :=
  ∃ (k : ℕ) (q : Fin k → ℕ) (_ : ∀ i : Fin k, NeZero (q i))
    (χ : (i : Fin k) → DirichletCharacter ℂ (q i)),
    ∀ {s : ℂ}, 1 < s.re → F s = ∏ i : Fin k, (χ i).LFunction s

/-- **General Selberg–Dirichlet Non-Factorizability Theorem:**
Under arithmetic Dirichlet GRH (`CrossLabGRHBridge.FormalConjecturesFullPlaneGRH`), **no**
Selberg-class function `F` possessing an off-line zero `ρ` in `0 < ρ.re < 1` with `ρ.re ≠ 1 / 2`
can agree even on `1 < s.re` with any finite product `∏_{i < k} L(s, χ_i)` of Dirichlet
`L`-functions. -/
theorem dirichletGRH_and_selbergOffLineZero_imp_not_dirichletProduct
    (hGRH : CrossLabGRHBridge.FormalConjecturesFullPlaneGRH)
    {F : ℂ → ℂ} (W : SelbergClassWitness F)
    {ρ : ℂ} (hρ0 : 0 < ρ.re) (hρ1 : ρ.re < 1) (hρ_ne_half : ρ.re ≠ 1 / 2) (hFρ : F ρ = 0) :
    ¬ AgreesOnRightHalfPlaneWithDirichletProduct F := by
  rintro ⟨k, q, hq_nz, χ, hagree⟩
  let _ : ∀ i : Fin k, NeZero (q i) := hq_nz
  let P : ℂ → ℂ := fun z => ∏ i : Fin k, (χ i).LFunction z
  have hP_diff : DifferentiableOn ℂ P ({1}ᶜ : Set ℂ) := by
    intro z hz
    have hne : z ≠ 1 := mem_compl_singleton_iff.mp hz
    exact (DifferentiableAt.fun_finsetProd (u := Finset.univ) fun i _ =>
      DirichletCharacter.differentiableAt_LFunction (χ i) z (Or.inl hne)).differentiableWithinAt
  have hpc : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank
      (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) (1 : ℂ)).isPreconnected
  have hev : F =ᶠ[𝓝 (2 : ℂ)] P := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by simp : 1 < (2 : ℂ).re)] with z hz
    exact hagree hz
  have hρ_ne1 : ρ ≠ 1 := by
    intro h1
    rw [h1, one_re] at hρ1
    exact lt_irrefl 1 hρ1
  have hFP_ρ : F ρ = P ρ :=
    (W.differentiableOn_compl_one.analyticOnNhd isOpen_compl_singleton).eqOn_of_preconnected_of_eventuallyEq
      (hP_diff.analyticOnNhd isOpen_compl_singleton) hpc (by simp) hev hρ_ne1
  rw [hFρ] at hFP_ρ
  obtain ⟨i, _, hLi_zero⟩ := Finset.prod_eq_zero_iff.mp hFP_ρ.symm
  have hAll : CrossLabGRHBridge.SernauPaperLibStripAllGRH :=
    CrossLabGRHBridge.formalConjecturesFullPlane_iff_sernauPaperLibStripAll.mp hGRH
  exact hρ_ne_half (hAll (q i) (χ i) ρ hρ0 hρ1 hLi_zero)

/-- **Master Boundary Theorem (Arithmetic Dirichlet GRH vs. Hexagon Degree-25 Selberg Counterexample):**
Assuming arithmetic Dirichlet GRH (`CrossLabGRHBridge.FormalConjecturesFullPlaneGRH`) together with
any Hexagon degree-25 Selberg-class counterexample `(F, W)`:
1. Every primitive Dirichlet `L`-function is a degree-1 Selberg-class element whose open-strip zeros
   lie on `Re s = 1 / 2` (`CrossLabGRHBridge.SernauStripPrimitiveGRH` & `_root_.RiemannHypothesis`),
2. `¬ SelbergClassGRHAtDegree 25` and `¬ FullSelbergClassGRH`, and
3. `F` is provably non-abelian / non-Dirichlet-factorizable (`¬ AgreesOnRightHalfPlaneWithDirichletProduct F`,
   and in particular `F` cannot agree on `1 < s.re` with `ζ(s)^25` or any Dedekind zeta product of
   abelian extensions of `ℚ`). -/
theorem dirichletGRH_and_hexagonSelberg25_imp_not_dirichletProduct
    (hGRH : CrossLabGRHBridge.FormalConjecturesFullPlaneGRH)
    {F : ℂ → ℂ} {W : SelbergClassWitness F}
    (hHex : IsHexagonSelberg25Counterexample F W) :
    _root_.RiemannHypothesis ∧
      CrossLabGRHBridge.SernauStripPrimitiveGRH ∧
      ¬ SelbergClassGRHAtDegree 25 ∧
      ¬ FullSelbergClassGRH ∧
      ¬ AgreesOnRightHalfPlaneWithDirichletProduct F := by
  have hRH : _root_.RiemannHypothesis :=
    CrossLabGRHBridge.formalConjecturesFullPlaneGRH_imp_riemannHypothesis hGRH
  have hPrim : CrossLabGRHBridge.SernauStripPrimitiveGRH :=
    CrossLabGRHBridge.formalConjecturesFullPlane_iff_sernauStripPrimitive.mp hGRH
  obtain ⟨hnot25, hnotFull⟩ :=
    hexagonSelberg25Theorem_imp_not_selbergClassGRH ⟨F, W, hHex⟩
  obtain ⟨_, _, _, ρ, hρ_half, hρ_lt1, _, _, hFρ, _⟩ := hHex
  have hρ0 : 0 < ρ.re := lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hρ_half
  have hnotProd :=
    dirichletGRH_and_selbergOffLineZero_imp_not_dirichletProduct
      hGRH W hρ0 hρ_lt1 hρ_half.ne' hFρ
  exact ⟨hRH, hPrim, hnot25, hnotFull, hnotProd⟩

end HexagonSelbergGRHBoundaryBridge

#print axioms HexagonSelbergGRHBoundaryBridge.dirichletEta_differentiable
#print axioms HexagonSelbergGRHBoundaryBridge.hasSum_dirichletEtaPairTerm_of_one_lt_re
#print axioms HexagonSelbergGRHBoundaryBridge.dirichletEta_eq_one_sub_two_cpow_mul_riemannZeta
#print axioms HexagonSelbergGRHBoundaryBridge.dirichletEta_eq_paired_tsum_of_re_pos
#print axioms HexagonSelbergGRHBoundaryBridge.riemannZeta_im_eq_zero_and_re_neg_of_mem_Ioo
#print axioms HexagonSelbergGRHBoundaryBridge.riemannZeta_half_re_neg
#print axioms HexagonSelbergGRHBoundaryBridge.riemannZeta_ne_zero_of_mem_Ioo
#print axioms HexagonSelbergGRHBoundaryBridge.im_ne_zero_of_riemannZeta_eq_zero_in_strip
#print axioms HexagonSelbergGRHBoundaryBridge.hardyZ_zero_neg
#print axioms HexagonSelbergGRHBoundaryBridge.exists_criticalLine_zero_of_hardyZ_pos
#print axioms HexagonSelbergGRHBoundaryBridge.card_divisors_le_const_mul_rpow
#print axioms HexagonSelbergGRHBoundaryBridge.SelbergClassWitness.differentiableOn_compl_one
#print axioms HexagonSelbergGRHBoundaryBridge.SelbergClassWitness.abscissaOfAbsConv_lt_top
#print axioms HexagonSelbergGRHBoundaryBridge.SelbergClassWitness.coeff_unique
#print axioms HexagonSelbergGRHBoundaryBridge.SelbergClassWitness.selbergDegree_one
#print axioms HexagonSelbergGRHBoundaryBridge.SelbergClassWitness.selbergDegree_mul
#print axioms HexagonSelbergGRHBoundaryBridge.SelbergClassWitness.selbergDegree_pow
#print axioms HexagonSelbergGRHBoundaryBridge.primitive_dirichlet_selfConjugate_functionalEq
#print axioms HexagonSelbergGRHBoundaryBridge.selbergDegree_primitiveDirichlet
#print axioms HexagonSelbergGRHBoundaryBridge.selbergDegree_riemannZeta
#print axioms HexagonSelbergGRHBoundaryBridge.zetaPow25_mem_selbergClass_deg25
#print axioms HexagonSelbergGRHBoundaryBridge.not_riemannHypothesis_imp_zetaPow25_nonreal_offline_pair
#print axioms HexagonSelbergGRHBoundaryBridge.not_riemannHypothesis_imp_hexagonSelberg25Theorem
#print axioms HexagonSelbergGRHBoundaryBridge.hexagonSelberg25Case2_imp_unconditional
#print axioms HexagonSelbergGRHBoundaryBridge.hexagonSelberg25Theorem_imp_not_selbergClassGRH
#print axioms HexagonSelbergGRHBoundaryBridge.selbergClassGRHAtDegree_one_imp_all_crossLab_dirichletGRH
#print axioms HexagonSelbergGRHBoundaryBridge.dirichletGRH_and_selbergOffLineZero_imp_not_dirichletProduct
#print axioms HexagonSelbergGRHBoundaryBridge.dirichletGRH_and_hexagonSelberg25_imp_not_dirichletProduct
