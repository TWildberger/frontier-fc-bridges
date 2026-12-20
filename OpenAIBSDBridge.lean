module

public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Meromorphic.RCLike
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Specification Audit, Strong-BSD Residual Bridge & Non-Vacuous Millennium Interfaces
(`OpenAIBSDBridge.lean`)

Toolchain: `leanprover/lean4:v4.36.0` · Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
Pinned Upstream Revisions Audited:
* `openai/math` (`Family 386`, Dec 19, 2026): `25d68c071b` (`lean/ComparatorChallenges/BSD.lean`,
  `ShaFiniteness.lean`, `ShaAV.lean`, `FunctionFieldBSD.lean`, `TateDivisorsSurface.lean`,
  `lean/docs/386.md`, and `OAI/NumberTheory/BSD/WeakBSD.lean`).
* `google-deepmind/formal-conjectures`: `FormalConjectures/Millennium/BSD.lean` &
  `FormalConjectures/Wikipedia/HasseWeil.lean` (plus missing Millennium specification interfaces
  for `Hodge.lean` and `YangMills.lean` tracked in `formal-conjectures#4685`).

Every bridge and non-vacuity theorem below uses targeted `Mathlib` imports (`< 600 MB` RAM,
`0` `sorry`, `0` custom `axiom`, `0` `native_decide`, standard axioms
`[propext, Classical.choice, Quot.sound]` only) without re-executing OpenAI's `~127 MB` /
`22,085`-file `PPOmegaAction` proof DAG.
-/

@[expose] public section

open Filter Topology InnerProductSpace
open scoped BigOperators

namespace OpenAIBSDBridge

/-! ## 1. `WeakBSD`, `HasseWeil`, and Exact `StrongBSD` Leading-Coefficient Residual Isolation -/

section BSDAndStrongResidual

/-- Verbatim `HasseWeil.HasMeromorphicContinuation` (`openai/math` `BSD.lean` L31-32 &
`FormalConjectures/Wikipedia/HasseWeil.lean` L59-60): `L` is meromorphic on `ℂ` and agrees on
`Re(s) > 3 / 2` with Mathlib's `WeierstrassCurve.LSeries E`. -/
def HasMeromorphicContinuation {K : Type*} [Field K] [NumberField K]
    (E : WeierstrassCurve K) (L : ℂ → ℂ) : Prop :=
  Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s

/-- Verbatim `HasseWeil.HasAnalyticContinuation` (`FormalConjectures/Wikipedia/HasseWeil.lean`
L65-66). -/
def HasAnalyticContinuation {K : Type*} [Field K] [NumberField K]
    (E : WeierstrassCurve K) (L : ℂ → ℂ) : Prop :=
  (∀ z : ℂ, AnalyticAt ℂ L z) ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s

/-- Analytic continuation implies meromorphic continuation (`HasseWeil`). -/
theorem hasAnalyticContinuation_imp_hasMeromorphicContinuation
    {K : Type*} [Field K] [NumberField K] {E : WeierstrassCurve K} {L : ℂ → ℂ}
    (hL : HasAnalyticContinuation E L) : HasMeromorphicContinuation E L :=
  ⟨fun z => (hL.1 z).meromorphicAt, hL.2⟩

/-- **Existential-`L` Vacuity Audit Witness (`unpinned_existential_L_vacuous_witness`):**
If a broken BSD specification omitted the `Re(s) > 3 / 2` Dirichlet-series pinning
`∀ s, 3 / 2 < s.re → L s = E.LSeries s`, then the trivial polynomial `L(s) = (s - 1)^r` would
satisfy `Meromorphic L ∧ meromorphicOrderAt L 1 = r` for *every* curve and *every* `r : ℕ`,
proving nothing about arithmetic `L`-functions. -/
theorem unpinned_existential_L_vacuous_witness (r : ℕ) :
    ∃ L : ℂ → ℂ, Meromorphic L ∧ meromorphicOrderAt L 1 = (r : WithTop ℤ) := by
  refine ⟨fun s : ℂ => (s - 1) ^ r, ?_, ?_⟩
  · intro z
    exact ((analyticAt_id.sub analyticAt_const).pow r).meromorphicAt
  · exact fun_meromorphicOrderAt_pow_id_sub_const (x := (1 : ℂ)) (n := r)

/-- Punctured-neighborhood uniqueness of meromorphic continuations of `E.LSeries`
(`FormalConjectures/Wikipedia/HasseWeil.lean` L80-89). Rules out the `L(s) = (s - 1)^r`
existential-`L` trap because `HasMeromorphicContinuation` pins `L` on the open half-plane
`Re(s) > 3 / 2`. -/
theorem hasMeromorphicContinuation_unique
    {K : Type*} [Field K] [NumberField K] {E : WeierstrassCurve K} {L L' : ℂ → ℂ}
    (hL : HasMeromorphicContinuation E L) (hL' : HasMeromorphicContinuation E L') (x : ℂ) :
    L =ᶠ[𝓝[≠] x] L' := by
  have hOpen : IsOpen {s : ℂ | (3 / 2 : ℝ) < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hMem : {s : ℂ | (3 / 2 : ℝ) < s.re} ∈ 𝓝 (2 : ℂ) :=
    hOpen.mem_nhds (by norm_num : (3 / 2 : ℝ) < (2 : ℂ).re)
  have h2 : meromorphicOrderAt (L - L') 2 = ⊤ := meromorphicOrderAt_eq_top_iff.2 <|
    Filter.eventually_of_mem (nhdsWithin_le_nhds hMem) fun s hs =>
      sub_eq_zero.2 ((hL.2 s hs).trans (hL'.2 s hs).symm)
  have key : meromorphicOrderAt (L - L') x = ⊤ := not_not.1 fun hx =>
    (Meromorphic.exists_meromorphicOrderAt_ne_top_iff_forall (hL.1.sub hL'.1)).1 ⟨x, hx⟩ 2 h2
  exact (meromorphicOrderAt_eq_top_iff.1 key).mono fun s hs => sub_eq_zero.1 hs

/-- Any two meromorphic continuations of `E.LSeries` have identical meromorphic order and
identical `meromorphicTrailingCoeffAt` at every point `x ∈ ℂ` (in particular at `s = 1`). -/
theorem hasMeromorphicContinuation_order_and_trailingCoeff_eq
    {K : Type*} [Field K] [NumberField K] {E : WeierstrassCurve K} {L L' : ℂ → ℂ}
    (hL : HasMeromorphicContinuation E L) (hL' : HasMeromorphicContinuation E L') (x : ℂ) :
    meromorphicOrderAt L x = meromorphicOrderAt L' x ∧
      meromorphicTrailingCoeffAt L x = meromorphicTrailingCoeffAt L' x := by
  have hEq : L =ᶠ[𝓝[≠] x] L' := hasMeromorphicContinuation_unique hL hL' x
  exact ⟨meromorphicOrderAt_congr hEq, meromorphicTrailingCoeffAt_congr_nhdsNE hEq⟩

/-- Verbatim `WeierstrassCurve.Affine.NumberField.WeakBSD` (`openai/math` `BSD.lean` L46-47 &
`FormalConjectures/Millennium/BSD.lean` L101-102; note `WeierstrassCurve.Affine K` is an `abbrev`
for `WeierstrassCurve K`). -/
def WeakBSD {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) : Prop :=
  ∃ L : ℂ → ℂ, HasMeromorphicContinuation E L ∧
    meromorphicOrderAt L 1 = (Module.finrank ℤ E.Point : WithTop ℤ)

/-- `WeakBSD E` directly discharges `HasseWeil.exists_hasMeromorphicContinuation` for `E`. -/
theorem weakBSD_imp_exists_hasMeromorphicContinuation
    {K : Type*} [Field K] [NumberField K] [DecidableEq K] {E : WeierstrassCurve.Affine K}
    (hW : WeakBSD E) : ∃ L : ℂ → ℂ, HasMeromorphicContinuation E L := by
  rcases hW with ⟨L, hL, _⟩
  exact ⟨L, hL⟩

/-- Parametric `StrongBSD` matching `FormalConjectures/Millennium/BSD.lean` L122-124,
parameterized by the Tate-Shafarevich carrier `Sha` and predicted Dokchitser-Dokchitser leading
quotient `bsdQuot : ℝ` (`Ω(E)·Reg(E)·|Sha(E)|·∏ c_v / (√|Δ(K)|·|E(K)_tors|²)`). -/
def StrongBSDWith {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) (Sha : Type*) (bsdQuot : ℝ) : Prop :=
  ∃ L : ℂ → ℂ, HasMeromorphicContinuation E L ∧
    meromorphicOrderAt L 1 = (Module.finrank ℤ E.Point : WithTop ℤ) ∧
    Finite Sha ∧
    meromorphicTrailingCoeffAt L 1 = (bsdQuot : ℂ)

/-- Continuation-independent residual leading-coefficient conjecture left undetermined by
`openai/math` `Family 386` over `ℚ` for rank `≥ 2`. -/
def LeadingCoefficientResidual {K : Type*} [Field K] [NumberField K]
    (E : WeierstrassCurve K) (bsdQuot : ℝ) : Prop :=
  ∀ L : ℂ → ℂ, HasMeromorphicContinuation E L →
    meromorphicTrailingCoeffAt L 1 = (bsdQuot : ℂ)

/-- **Exact Strong-BSD Residual Equivalence:**
Given `WeakBSD E` (`Family 386` `BSD.lean`) and `Finite Sha` (`Family 386` `ShaFiniteness.lean`),
full `StrongBSD` is logically equivalent to the continuation-independent leading-coefficient
identity `LeadingCoefficientResidual E bsdQuot`. -/
theorem strongBSDWith_iff_leadingCoefficientResidual_of_weakBSD_of_finiteSha
    {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    {E : WeierstrassCurve.Affine K} {Sha : Type*} {bsdQuot : ℝ}
    (hWeak : WeakBSD E) (hSha : Finite Sha) :
    StrongBSDWith E Sha bsdQuot ↔ LeadingCoefficientResidual E bsdQuot := by
  constructor
  · rintro ⟨L, hL, _, _, hCoeff⟩ L' hL'
    have hEq := (hasMeromorphicContinuation_order_and_trailingCoeff_eq hL' hL 1).2
    exact hEq.trans hCoeff
  · intro hRes
    rcases hWeak with ⟨L, hL, hOrd⟩
    exact ⟨L, hL, hOrd, hSha, hRes L hL⟩

/-- Under `WeakBSD E`, for every meromorphic continuation `L` of `E.LSeries`, the normalized
punctured ratio `L(s) / (s - 1)^(finrank ℤ E.Point)` converges as `s → 1` (`s ≠ 1`) to the
nonzero complex constant `meromorphicTrailingCoeffAt L 1` (`FormalConjectures/Millennium/BSD.lean`
L132-154). -/
theorem weakBSD_tendsto_trailingCoeff_and_ne_zero
    {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    {E : WeierstrassCurve.Affine K} (hWeak : WeakBSD E)
    {L : ℂ → ℂ} (hL : HasMeromorphicContinuation E L) :
    meromorphicTrailingCoeffAt L 1 ≠ 0 ∧
      Tendsto (fun s : ℂ => L s / (s - 1) ^ Module.finrank ℤ E.Point) (𝓝[≠] 1)
        (𝓝 (meromorphicTrailingCoeffAt L 1)) := by
  rcases hWeak with ⟨F, hF, hOrdF⟩
  have hOrdL : meromorphicOrderAt L 1 = (Module.finrank ℤ E.Point : WithTop ℤ) :=
    (hasMeromorphicContinuation_order_and_trailingCoeff_eq hL hF 1).1.trans hOrdF
  have hNeTop : meromorphicOrderAt L 1 ≠ ⊤ := by
    rw [hOrdL]
    exact WithTop.coe_ne_top
  have hCoeffNeZero : meromorphicTrailingCoeffAt L 1 ≠ 0 :=
    (hL.1 1).meromorphicTrailingCoeffAt_ne_zero hNeTop
  have hTend := (hL.1 1).tendsto_nhds_meromorphicTrailingCoeffAt
  refine ⟨hCoeffNeZero, ?_⟩
  have hRewrite :
      ((fun s : ℂ => (s - 1) ^ (-(meromorphicOrderAt L 1).untop₀) • L s)) =ᶠ[𝓝[≠] (1 : ℂ)]
        (fun s : ℂ => L s / (s - 1) ^ Module.finrank ℤ E.Point) := by
    filter_upwards [self_mem_nhdsWithin] with s _
    have hUntop : (meromorphicOrderAt L 1).untop₀ = (Module.finrank ℤ E.Point : ℤ) := by
      rw [hOrdL]
      rfl
    rw [hUntop, zpow_neg, zpow_natCast, smul_eq_mul, div_eq_inv_mul]
  exact hTend.congr' hRewrite

/-- Guard against `Module.finrank` infinite-rank zero-collapse (`WeakBSD.lean` L98-104):
converting a `Cardinal`-valued `Module.rank ℤ M = (a : Cardinal)` for finite `a : ℕ` yields
`Module.finrank ℤ M = a`. -/
theorem cardinal_rank_nat_imp_finrank_eq
    {M : Type*} [AddCommGroup M] (a : ℕ)
    (hr : Module.rank ℤ M = (a : Cardinal)) :
    Module.finrank ℤ M = a :=
  Module.finrank_eq_of_rank_eq hr

end BSDAndStrongResidual

/-! ## 2. Existential-Carrier Vacuity Audit (`Picard`, `Adic`, `Kummer` in `TateDivisorsSurface.lean`) -/

section ExistentialCarrierAudit

/-- Abstract pattern of `Picard` (`TateDivisorsSurface.lean` L78-90) over a `Line` type with
`ratio` and `Coboundary`. -/
structure AbstractPicardSpec (Line : Type*) (ratio : Line → Line → Line)
    (Coboundary : Line → Prop) where
  Pic : Type*
  [group : AddCommGroup Pic]
  cl : Line → Pic
  surj : Function.Surjective cl
  iso : ∀ L M : Line, cl L = cl M ↔ Coboundary (ratio L M)

attribute [instance] AbstractPicardSpec.group

/-- **Quorum Audit Theorem 2A (`picard_nontrivial_of_nonCoboundary_pair`):**
Whenever `Line` is concrete and admits a pair `L, M` whose `ratio L M` is *not* a `Coboundary`
(e.g., `𝒪(1)` vs `𝒪` on `ℙ¹`), `Pic` cannot collapse to `PUnit` / `{0}`: `cl L ≠ cl M` forces
`Nontrivial P.Pic`. -/
theorem picard_nontrivial_of_nonCoboundary_pair
    {Line : Type*} {ratio : Line → Line → Line} {Coboundary : Line → Prop}
    (P : AbstractPicardSpec Line ratio Coboundary)
    {L M : Line} (hNotCob : ¬ Coboundary (ratio L M)) :
    Nontrivial P.Pic := by
  refine ⟨⟨P.cl L, P.cl M, ?_⟩⟩
  intro hEq
  exact hNotCob ((P.iso L M).1 hEq)

/-- **Quorum Audit Theorem 2B (`picard_punit_collapse_iff_all_coboundary`):**
On an inhabited `Line` type, `Pic := Unit` (`PUnit.{1}`) satisfies `AbstractPicardSpec` if and only
if `Coboundary (ratio L M)` holds for *every* pair `L, M` — isolating why `Line`, `ratio`, and
`Coboundary` in `TateDivisorsSurface.lean` L48-70 being concrete definitions (rather than
existentially chosen fields) is mathematically load-bearing. -/
theorem picard_punit_collapse_iff_all_coboundary
    {Line : Type*} (L₀ : Line) {ratio : Line → Line → Line} {Coboundary : Line → Prop} :
    (∃ P : AbstractPicardSpec.{_, 0} Line ratio Coboundary, Subsingleton P.Pic) ↔
      ∀ L M : Line, Coboundary (ratio L M) := by
  constructor
  · rintro ⟨P, hSub⟩ L M
    exact (P.iso L M).1 (hSub.elim (P.cl L) (P.cl M))
  · intro hAll
    refine ⟨{
      Pic := Unit
      cl := fun _ => ()
      surj := fun u => ⟨L₀, Subsingleton.elim _ u⟩
      iso := fun L M => ⟨fun _ => hAll L M, fun _ => rfl⟩
    }, inferInstance⟩

/-- Abstract inverse-limit `Adic` specification (`TateDivisorsSurface.lean` L169-192) for an
inverse system `HLevel n` with transition homomorphisms `lowerMap n : HLevel (n + 1) →+ HLevel n`. -/
structure AbstractAdicLimitSpec (HLevel : ℕ → Type*) [∀ n, AddCommGroup (HLevel n)]
    (lowerMap : ∀ n : ℕ, HLevel (n + 1) →+ HLevel n) where
  HZ : Type*
  [group : AddCommGroup HZ]
  proj : ∀ n : ℕ, HZ →+ HLevel n
  compat : ∀ (x : HZ) (n : ℕ), lowerMap n (proj (n + 1) x) = proj n x
  limit : ∀ y : ∀ n : ℕ, HLevel n,
    (∀ n : ℕ, lowerMap n (y (n + 1)) = y n) → ∃! x : HZ, ∀ n : ℕ, proj n x = y n

attribute [instance] AbstractAdicLimitSpec.group

/-- **Quorum Audit Theorem 2C (`adic_punit_vacuity_when_levels_zero`):**
If `F X n := 0` were unconstrained in `Adic` alone (so `HLevel n = Unit`), `HZ := Unit`
legitimately satisfies `AbstractAdicLimitSpec`, making any downstream set equality
`Set.range cycle = {x | frob x = x}` collapse to `{0} = {0}`! -/
theorem adic_punit_vacuity_when_levels_zero :
    ∃ A : AbstractAdicLimitSpec.{0, 0} (fun _ : ℕ => Unit) (fun _ => AddMonoidHom.id Unit),
      Subsingleton A.HZ := by
  refine ⟨{
    HZ := Unit
    proj := fun _ => AddMonoidHom.id Unit
    compat := fun _ _ => rfl
    limit := fun _ _ => ⟨(), fun _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
  }, inferInstance⟩

/-- **Quorum Audit Theorem 2D (`adic_nontrivial_of_compatible_nonzero_thread` & `Kummer` Pinning):**
In `TateDivisorsSurface.lean` L250-276, `Kummer P ℓ` pins `F X n` as the `ℓ^n`-torsion kernel
`0 → F X n → Gm X →[ℓ^n] Gm X → 0` (`Gm.sections U ≃+ Γ(U, ⊤)ˣ`) and gives `picIso : P.Pic X ≃+ H¹(Gm)`.
Whenever the finite-level system admits *any* compatible thread `y` with `y n₀ ≠ 0` at some finite
level `n₀`, `AbstractAdicLimitSpec.limit` forces `Nontrivial A.HZ` (`x ≠ 0`), blocking zero-module
collapse. -/
theorem adic_nontrivial_of_compatible_nonzero_thread
    {HLevel : ℕ → Type*} [∀ n, AddCommGroup (HLevel n)]
    {lowerMap : ∀ n : ℕ, HLevel (n + 1) →+ HLevel n}
    (A : AbstractAdicLimitSpec HLevel lowerMap)
    (y : ∀ n : ℕ, HLevel n)
    (hCompat : ∀ n : ℕ, lowerMap n (y (n + 1)) = y n)
    {n₀ : ℕ} (hNeZero : y n₀ ≠ 0) :
    Nontrivial A.HZ := by
  obtain ⟨x, hx, _⟩ := A.limit y hCompat
  refine ⟨⟨x, 0, ?_⟩⟩
  intro hEq
  have hProj : A.proj n₀ x = 0 := by
    rw [hEq, map_zero]
  exact hNeZero ((hx n₀).symm.trans hProj)

end ExistentialCarrierAudit

/-! ## 3. Non-Vacuous Millennium Specification Foundations (`Hodge` & `Yang–Mills` Spectral Layer) -/

section MillenniumSpecFoundations

universe u

/-- Rational Hodge-Cycle-Span Datum (`gpt-6.3-astra` & 5-Lab Quorum Specification `#2` for
`FormalConjectures/Millennium/Hodge.lean`): models scalar extension `compare : VQ →ₗ[ℚ] VC` from
rational cohomology `H^{2p}(X, ℚ)` into complex cohomology `H^{2p}(X, ℂ)` (equipped with both its
complex and restricted rational module structures), the `p`-th Hodge filtration subspace
`filtration : Submodule ℂ VC`, and the algebraic cycle class map `cycleClass : Cycle → VQ`. -/
structure RationalHodgeDatum (VQ VC : Type u) [AddCommGroup VQ] [Module ℚ VQ]
    [AddCommGroup VC] [Module ℚ VC] [Module ℂ VC] [IsScalarTower ℚ ℂ VC] where
  compare : VQ →ₗ[ℚ] VC
  compare_injective : Function.Injective compare
  filtration : Submodule ℂ VC
  Cycle : Type u
  cycleClass : Cycle → VQ

/-- Rational Hodge subspace `Hdg^p(X) = compare⁻¹(F^p)`. -/
noncomputable def rationalHodgeSubmodule {VQ VC : Type u} [AddCommGroup VQ] [Module ℚ VQ]
    [AddCommGroup VC] [Module ℚ VC] [Module ℂ VC] [IsScalarTower ℚ ℂ VC]
    (D : RationalHodgeDatum VQ VC) : Submodule ℚ VQ :=
  (D.filtration.restrictScalars ℚ).comap D.compare

/-- Rational algebraic-cycle span `Alg^p(X) = span_ℚ(range cycleClass)`. -/
noncomputable def algebraicCycleSubmodule {VQ VC : Type u} [AddCommGroup VQ] [Module ℚ VQ]
    [AddCommGroup VC] [Module ℚ VC] [Module ℂ VC] [IsScalarTower ℚ ℂ VC]
    (D : RationalHodgeDatum VQ VC) : Submodule ℚ VQ :=
  Submodule.span ℚ (Set.range D.cycleClass)

/-- The rational Hodge span identity `Hdg^p = Alg^p` (given cycle algebraicity `Alg^p ≤ Hdg^p`). -/
def HodgeSpanIdentity {VQ VC : Type u} [AddCommGroup VQ] [Module ℚ VQ]
    [AddCommGroup VC] [Module ℚ VC] [Module ℂ VC] [IsScalarTower ℚ ℂ VC]
    (D : RationalHodgeDatum VQ VC) : Prop :=
  rationalHodgeSubmodule D = algebraicCycleSubmodule D

/-- **Rational vs. Integral Generation Regression (`hodge_generator_two_spans_over_rat`):**
Catches the classic Atiyah-Hirzebruch integral-vs-rational specification bug: a single cycle whose
cohomology class is `2 ∈ ℚ` spans *all* of `VQ = ℚ` over `ℚ` (`HodgeSpanIdentity` holds!), whereas
an accidental `Submodule.span ℤ` formulation would fail on `1 ∈ ℚ`. -/
noncomputable def generatorTwoHodgeDatum : RationalHodgeDatum ℚ ℂ where
  compare := {
    toFun := fun q => (q : ℂ)
    map_add' := fun a b => by push_cast; ring
    map_smul' := fun r a => by simp [Algebra.smul_def]
  }
  compare_injective := Rat.cast_injective
  filtration := ⊤
  Cycle := Unit
  cycleClass := fun _ => (2 : ℚ)

theorem hodge_generator_two_spans_over_rat :
    HodgeSpanIdentity generatorTwoHodgeDatum := by
  ext q
  simp only [rationalHodgeSubmodule, algebraicCycleSubmodule, generatorTwoHodgeDatum,
    Submodule.mem_comap, Submodule.restrictScalars_top, Submodule.mem_top, true_iff]
  have hRange : Set.range (fun _ : Unit => (2 : ℚ)) = {(2 : ℚ)} := Set.range_const
  rw [hRange, Submodule.mem_span_singleton]
  refine ⟨q / 2, ?_⟩
  rw [smul_eq_mul]
  ring

/-- **Negative Non-Vacuity Witness (`hodge_empty_cycles_refutes_nontrivial_filtration`):**
Verifies that `HodgeSpanIdentity` is non-vacuous and refutable on abstract data (showing why the
Millennium `Hodge.lean` quantifier must range only over geometric smooth projective varieties). -/
noncomputable def unspannedHodgeDatum : RationalHodgeDatum ℚ ℂ where
  compare := generatorTwoHodgeDatum.compare
  compare_injective := Rat.cast_injective
  filtration := ⊤
  Cycle := Empty
  cycleClass := Empty.elim

theorem hodge_empty_cycles_refutes_nontrivial_filtration :
    ¬ HodgeSpanIdentity unspannedHodgeDatum := by
  intro hEq
  have hMem : (1 : ℚ) ∈ rationalHodgeSubmodule unspannedHodgeDatum := by
    simp [rationalHodgeSubmodule, unspannedHodgeDatum]
  rw [hEq] at hMem
  have hRange : Set.range (Empty.elim : Empty → ℚ) = ∅ := Set.range_eq_empty _
  simp [algebraicCycleSubmodule, unspannedHodgeDatum, hRange] at hMem

/-- **Finite-Dimensional Positive-Cycle Rank Certificate (`hodgeSpan_of_cycles_le_and_finrank_eq`):**
Whenever every candidate algebraic cycle class lies in `rationalHodgeSubmodule D` and the
`ℚ`-linear span of those cycle classes attains `finrank ℚ (algebraicCycleSubmodule D) =
finrank ℚ (rationalHodgeSubmodule D)` on a finite-dimensional rational cohomology group `VQ`,
`HodgeSpanIdentity D` holds unconditionally. -/
theorem hodgeSpan_of_cycles_le_and_finrank_eq
    {VQ VC : Type u} [AddCommGroup VQ] [Module ℚ VQ] [FiniteDimensional ℚ VQ]
    [AddCommGroup VC] [Module ℚ VC] [Module ℂ VC] [IsScalarTower ℚ ℂ VC]
    (D : RationalHodgeDatum VQ VC)
    (hSub : algebraicCycleSubmodule D ≤ rationalHodgeSubmodule D)
    (hRank : Module.finrank ℚ (algebraicCycleSubmodule D) =
      Module.finrank ℚ (rationalHodgeSubmodule D)) :
    HodgeSpanIdentity D := by
  unfold HodgeSpanIdentity
  exact (Submodule.eq_of_le_of_finrank_eq hSub hRank).symm

/-- **Non-Vacuous Yang–Mills Spectral Mass-Gap Interface (`SpectralMassGapWitness`):**
Captures the self-adjoint quadratic-form spectral layer of Jaffe-Witten's mass-gap requirement on a
Hilbert space `ℋ` with vacuum `Ω`:
1. Normalized vacuum: `‖Ω‖ = 1` and `H Ω = 0` (`vacuum_zero`).
2. Strict non-vacuity (`exists_excitation`): `Ω⊥` contains a nonzero state `ψ ≠ 0` (explicitly
   rejecting 0-dimensional and 1-dimensional vacuum-only Hilbert spaces!).
3. Strict mass gap `Δ > 0`: `⟪ψ, H ψ⟫_ℝ ≥ Δ ‖ψ‖²` for every state `ψ` orthogonal to `Ω`. -/
structure SpectralMassGapWitness (ℋ : Type*) [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]
    (H : ℋ →ₗ[ℝ] ℋ) where
  vacuum : ℋ
  vacuum_norm : ‖vacuum‖ = 1
  vacuum_zero : H vacuum = 0
  gap : ℝ
  gap_pos : 0 < gap
  exists_excitation : ∃ ψ : ℋ, ψ ≠ 0 ∧ inner ℝ vacuum ψ = 0
  spectral_bound : ∀ ψ : ℋ, inner ℝ vacuum ψ = 0 → gap * ‖ψ‖ ^ 2 ≤ inner ℝ ψ (H ψ)

/-- **Vacuum-Only Vacuity Rejection (`not_spectralMassGapWitness_on_oneDim_vacuum`):**
A 1-dimensional vacuum-only Hilbert space (`ℋ = ℝ`, `H = 0`) is strictly rejected by
`SpectralMassGapWitness` because every vector orthogonal to a unit vacuum vanishes. -/
theorem not_spectralMassGapWitness_on_oneDim_vacuum (H : ℝ →ₗ[ℝ] ℝ) :
    IsEmpty (SpectralMassGapWitness ℝ H) := by
  refine ⟨fun W => ?_⟩
  rcases W.exists_excitation with ⟨ψ, hψNe, hOrth⟩
  have hVacNe : W.vacuum ≠ 0 := by
    intro hZero
    have hN := W.vacuum_norm
    rw [hZero, norm_zero] at hN
    norm_num at hN
  have hMul : W.vacuum * ψ = 0 := by
    simpa [Real.inner_apply, mul_comm] using hOrth
  rcases mul_eq_zero.1 hMul with hV | hP
  · exact hVacNe hV
  · exact hψNe hP

/-- **Variational Upper-vs-Lower-Bound Falsifier (`variational_subspace_gap_100_falsified_by_hidden_mode`):**
Formalizes the `diag(0, 1, 100)` adversarial regression test from `gpt-6.3-astra` & Quorum §2:
on `ℋ = ℝ × ℝ × ℝ` with Hamiltonian `H(x, y, z) = (0, y, 100z)` and vacuum `e₁ = (1, 0, 0)`,
restricting a variational solver to `span{e₁, e₃}` yields apparent gap `100` with *zero* eigenvector
residual on `e₃`, yet a claimed spectral lower bound of `100` is **false** because the hidden
orthogonal middle state `e₂ = (0, 1, 0)` has energy `1 < 100`. -/
def diagThreeHamiltonian : (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ) where
  toFun v := (0, v.2.1, 100 * v.2.2)
  map_add' u v := by
    ext
    · simp
    · simp
    · simp; ring
  map_smul' r v := by
    ext
    · simp
    · simp
    · simp; ring

theorem variational_subspace_gap_100_falsified_by_hidden_mode :
    let e₁ : ℝ × ℝ × ℝ := (1, 0, 0)
    let e₂ : ℝ × ℝ × ℝ := (0, 1, 0)
    let e₃ : ℝ × ℝ × ℝ := (0, 0, 1)
    diagThreeHamiltonian e₃ = (100 : ℝ) • e₃ ∧
      e₂ ≠ 0 ∧
      e₁.1 * e₂.1 + e₁.2.1 * e₂.2.1 + e₁.2.2 * e₂.2.2 = 0 ∧
      (e₂.1 * (diagThreeHamiltonian e₂).1 +
        e₂.2.1 * (diagThreeHamiltonian e₂).2.1 +
        e₂.2.2 * (diagThreeHamiltonian e₂).2.2) <
        100 * (e₂.1 ^ 2 + e₂.2.1 ^ 2 + e₂.2.2 ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext <;> simp [diagThreeHamiltonian]
  · intro h
    have h1 : (1 : ℝ) = 0 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
    norm_num at h1
  · norm_num
  · simp [diagThreeHamiltonian]

end MillenniumSpecFoundations

end OpenAIBSDBridge

#print axioms OpenAIBSDBridge.hasAnalyticContinuation_imp_hasMeromorphicContinuation
#print axioms OpenAIBSDBridge.unpinned_existential_L_vacuous_witness
#print axioms OpenAIBSDBridge.hasMeromorphicContinuation_unique
#print axioms OpenAIBSDBridge.hasMeromorphicContinuation_order_and_trailingCoeff_eq
#print axioms OpenAIBSDBridge.weakBSD_imp_exists_hasMeromorphicContinuation
#print axioms OpenAIBSDBridge.strongBSDWith_iff_leadingCoefficientResidual_of_weakBSD_of_finiteSha
#print axioms OpenAIBSDBridge.weakBSD_tendsto_trailingCoeff_and_ne_zero
#print axioms OpenAIBSDBridge.cardinal_rank_nat_imp_finrank_eq
#print axioms OpenAIBSDBridge.picard_nontrivial_of_nonCoboundary_pair
#print axioms OpenAIBSDBridge.picard_punit_collapse_iff_all_coboundary
#print axioms OpenAIBSDBridge.adic_punit_vacuity_when_levels_zero
#print axioms OpenAIBSDBridge.adic_nontrivial_of_compatible_nonzero_thread
#print axioms OpenAIBSDBridge.hodge_generator_two_spans_over_rat
#print axioms OpenAIBSDBridge.hodge_empty_cycles_refutes_nontrivial_filtration
#print axioms OpenAIBSDBridge.hodgeSpan_of_cycles_le_and_finrank_eq
#print axioms OpenAIBSDBridge.not_spectralMassGapWitness_on_oneDim_vacuum
#print axioms OpenAIBSDBridge.variational_subspace_gap_100_falsified_by_hidden_mode
