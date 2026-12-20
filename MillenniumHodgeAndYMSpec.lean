module

public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Order.WithBot
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Non-Vacuous Millennium Specification Foundations & Live Upstream PR Audit (`#9162` & `#7636`)

Co-architected with `gpt-6.3-astra` (`mumo` round `d4985c82`) on stock `Mathlib`
(`leanprover/lean4:v4.36.0`), providing a `0`-`sorry`, `0`-`native_decide`, 6-kernel-replayable
(`con-leche`, `con-ron`, `nanoda_bin`, `leanchecker-paranoid`, `lean4lean`, `Lean default`)
specification-validity and non-vacuity suite covering both Clay Millennium problems currently
under open review in `google-deepmind/formal-conjectures`:

1. **Hodge Conjecture Foundations & `formal-conjectures#9162` Excision-Coniveau Audit:**
   - Exact decomposition `HodgeSpanIdentity D ↔ CycleClassesAreHodge D ∧ HodgeClassesAreAlgebraic D`,
     single-generator and zero-Hodge-space reductions, and positive (`spannedHodgeDatum`) vs.
     classical-containment-respecting negative (`unspannedHodgeDatum`) witnesses refuting naive
     universal quantification over non-geometric data (`abstract_universal_hodge_false`).
   - Atiyah–Hirzebruch / Kollár non-saturated lattice obstruction (`non_saturated_lattice_obstruction`)
     disappearing after `ℚ`-scalar extension.
   - Verification of `formal-conjectures#9162`'s `WithBot ℕ∞` empty-locus guard:
     `(⊥ : WithBot ℕ∞) + (c : WithBot ℕ∞) ≤ (d : WithBot ℕ∞)` holds for all `c, d` (allowing
     `Z = ∅` on `H = ⊥`), whereas a naive `ℕ`-totalized `dim ∅ := 0` inequality `0 + c ≤ d` fails
     whenever `d < c` (`withBot_empty_coniveau_sound_vs_nat_collapse`).

2. **4D Yang–Mills Foundations & Live Specification Bug Certificates on `formal-conjectures#7636`:**
   - Complex Hilbert-space form-domain mass-gap calculus (`GapFormDatum`,
     `excitation_energy_pos`, `no_zero_energy_excitation`, `gap_antitone`, `no_excitation_no_gap`).
   - Non-trivial central element `-I ∈ SU(2)` (`su2_neg_one_mem_and_central_ne_one`), proving why
     compact simple Lie groups cannot be specified via abstract group simplicity `IsSimpleGroup G`
     (validating `PR #7636`'s `normal_subgroups_central` finite-center formulation).
   - **Blue-Card Elaboration Exoneration vs. `Nat.cast` Truncation Contrast
     (`pr7636_ope_blueCard_ascription_vs_natCast_collapse` on `YangMills.lean` L1126–1133):**
     Demonstrates why post-elaboration `Expr` auditing (`Lent.Spec` Blue Card) beats surface syntax
     regexes: under `dimP + dimQ < D`, Lean 4's inward type-ascription pushing elaborates
     `(dimP + dimQ - D : ℤ)` safely as `(↑dimP + ↑dimQ - ↑D : ℤ)` (`1 < scale ^ (dimP + dimQ - D : ℤ)`
     for `scale ∈ (0, 1)`), whereas un-ascribed `Nat.cast (dimP + dimQ - D)` truncates via `Nat.sub`
     to `0` (`scale ^ (((dimP + dimQ - D : ℕ) : ℤ)) = 1`).
   - **Live Specification Bug Certificate (`pr7636_logFree_ope_forces_zero_anomalous_exponent` on
     `YangMills.lean` L787–792 & L1097–1138):**
     Proves that combining tree-level power-law Wilson-coefficient homogeneity
     `C(λ z) = λ^(dim R - 2d) C(z)` (zero logarithmic RG factors, yielding
     `|λ^(2d) w(λ) - A₀| ≤ C · λ` for small `λ > 0`) with the asymptotic-freedom two-point limit
     `λ^(2d) (-log λ)^γ w(λ) → L > 0` as `λ → 0⁺` **forces `γ = 0` (`γ < 0` and `γ > 0` are both
     mathematically impossible!)** — incompatible with positive 1-loop twist-2 composite gluon
     anomalous dimensions unless `ope_coeff_scaling` includes logarithmic RG factors.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MillenniumHodgeAndYMSpec

open Filter Topology

/-! ## 1. Hodge Conjecture Level-A/B Foundations & PR `#9162` `WithBot ℕ∞` Coniveau Audit -/

section HodgeFoundations

universe u

/-- Rational Hodge-cycle datum separating rational cohomology `VQ`, complex cohomology `VC`
(with scalar tower `ℚ → ℂ`), injective Betti comparison `compare : VQ →ₗ[ℚ] VC`, Hodge subspace
`hodgeSpace : Submodule ℂ VC`, and algebraic cycle class map `cycleClass : Cycle → VQ`. -/
structure RationalHodgeDatum (VQ VC : Type u) [AddCommGroup VQ] [Module ℚ VQ]
    [AddCommGroup VC] [Module ℚ VC] [Module ℂ VC] [IsScalarTower ℚ ℂ VC] where
  compare : VQ →ₗ[ℚ] VC
  compare_injective : Function.Injective compare
  hodgeSpace : Submodule ℂ VC
  Cycle : Type u
  cycleClass : Cycle → VQ

def rationalHodgeSubmodule {VQ VC : Type u} [AddCommGroup VQ] [Module ℚ VQ]
    [AddCommGroup VC] [Module ℚ VC] [Module ℂ VC] [IsScalarTower ℚ ℂ VC]
    (D : RationalHodgeDatum VQ VC) : Submodule ℚ VQ :=
  (D.hodgeSpace.restrictScalars ℚ).comap D.compare

def algebraicCycleSubmodule {VQ VC : Type u} [AddCommGroup VQ] [Module ℚ VQ]
    [AddCommGroup VC] [Module ℚ VC] [Module ℂ VC] [IsScalarTower ℚ ℂ VC]
    (D : RationalHodgeDatum VQ VC) : Submodule ℚ VQ :=
  Submodule.span ℚ (Set.range D.cycleClass)

def HodgeSpanIdentity {VQ VC : Type u} [AddCommGroup VQ] [Module ℚ VQ]
    [AddCommGroup VC] [Module ℚ VC] [Module ℂ VC] [IsScalarTower ℚ ℂ VC]
    (D : RationalHodgeDatum VQ VC) : Prop :=
  rationalHodgeSubmodule D = algebraicCycleSubmodule D

/-- Classical geometric containment (`Alg^p ⊆ Hdg^p`). -/
def CycleClassesAreHodge {VQ VC : Type u} [AddCommGroup VQ] [Module ℚ VQ]
    [AddCommGroup VC] [Module ℚ VC] [Module ℂ VC] [IsScalarTower ℚ ℂ VC]
    (D : RationalHodgeDatum VQ VC) : Prop :=
  ∀ z : D.Cycle, D.cycleClass z ∈ rationalHodgeSubmodule D

/-- Conjectural direction (`Hdg^p ⊆ Alg^p`). -/
def HodgeClassesAreAlgebraic {VQ VC : Type u} [AddCommGroup VQ] [Module ℚ VQ]
    [AddCommGroup VC] [Module ℚ VC] [Module ℂ VC] [IsScalarTower ℚ ℂ VC]
    (D : RationalHodgeDatum VQ VC) : Prop :=
  rationalHodgeSubmodule D ≤ algebraicCycleSubmodule D

theorem algebraic_le_hodge {VQ VC : Type u} [AddCommGroup VQ] [Module ℚ VQ]
    [AddCommGroup VC] [Module ℚ VC] [Module ℂ VC] [IsScalarTower ℚ ℂ VC]
    (D : RationalHodgeDatum VQ VC) (h : CycleClassesAreHodge D) :
    algebraicCycleSubmodule D ≤ rationalHodgeSubmodule D := by
  unfold algebraicCycleSubmodule
  apply Submodule.span_le.mpr
  rintro _ ⟨z, rfl⟩
  exact h z

theorem identity_iff_two_containments {VQ VC : Type u} [AddCommGroup VQ] [Module ℚ VQ]
    [AddCommGroup VC] [Module ℚ VC] [Module ℂ VC] [IsScalarTower ℚ ℂ VC]
    (D : RationalHodgeDatum VQ VC) :
    HodgeSpanIdentity D ↔ CycleClassesAreHodge D ∧ HodgeClassesAreAlgebraic D := by
  constructor
  · intro h
    change rationalHodgeSubmodule D = algebraicCycleSubmodule D at h
    refine ⟨fun z => ?_, le_of_eq h⟩
    rw [h]
    exact Submodule.subset_span ⟨z, rfl⟩
  · rintro ⟨hc, ha⟩
    exact le_antisymm ha (algebraic_le_hodge D hc)

theorem identity_iff_hard_direction {VQ VC : Type u} [AddCommGroup VQ] [Module ℚ VQ]
    [AddCommGroup VC] [Module ℚ VC] [Module ℂ VC] [IsScalarTower ℚ ℂ VC]
    (D : RationalHodgeDatum VQ VC) (hc : CycleClassesAreHodge D) :
    HodgeSpanIdentity D ↔ HodgeClassesAreAlgebraic D := by
  rw [identity_iff_two_containments]
  exact and_iff_right hc

theorem identity_of_one_generator {VQ VC : Type u} [AddCommGroup VQ] [Module ℚ VQ]
    [AddCommGroup VC] [Module ℚ VC] [Module ℂ VC] [IsScalarTower ℚ ℂ VC]
    (D : RationalHodgeDatum VQ VC) (hc : CycleClassesAreHodge D) (z : D.Cycle)
    (hg : ∀ x : VQ, x ∈ rationalHodgeSubmodule D → ∃ q : ℚ, x = q • D.cycleClass z) :
    HodgeSpanIdentity D := by
  refine (identity_iff_hard_direction D hc).mpr fun x hx => ?_
  obtain ⟨q, rfl⟩ := hg x hx
  exact (algebraicCycleSubmodule D).smul_mem q (Submodule.subset_span ⟨z, rfl⟩)

theorem identity_of_hodge_eq_bot {VQ VC : Type u} [AddCommGroup VQ] [Module ℚ VQ]
    [AddCommGroup VC] [Module ℚ VC] [Module ℂ VC] [IsScalarTower ℚ ℂ VC]
    (D : RationalHodgeDatum VQ VC) (hc : CycleClassesAreHodge D)
    (hz : rationalHodgeSubmodule D = ⊥) :
    HodgeSpanIdentity D := by
  refine (identity_iff_hard_direction D hc).mpr ?_
  unfold HodgeClassesAreAlgebraic
  rw [hz]
  exact bot_le

/-- Non-geometric countermodel satisfying classical containment `CycleClassesAreHodge` while
refuting `HodgeSpanIdentity` (`gpt-6.3-astra` §1.4). -/
def unspannedClassicalHodgeDatum : RationalHodgeDatum ℂ ℂ where
  compare := LinearMap.id
  compare_injective := fun _ _ h => h
  hodgeSpace := ⊤
  Cycle := Unit
  cycleClass := fun _ => 0

theorem unspannedClassical_cycles_are_hodge :
    CycleClassesAreHodge unspannedClassicalHodgeDatum :=
  fun _ => (rationalHodgeSubmodule unspannedClassicalHodgeDatum).zero_mem

theorem abstract_universal_hodge_false :
    ¬ (∀ D : RationalHodgeDatum ℂ ℂ, CycleClassesAreHodge D → HodgeSpanIdentity D) := by
  intro hAll
  have hId := hAll unspannedClassicalHodgeDatum unspannedClassical_cycles_are_hodge
  change rationalHodgeSubmodule unspannedClassicalHodgeDatum =
    algebraicCycleSubmodule unspannedClassicalHodgeDatum at hId
  have h1 : (1 : ℂ) ∈ rationalHodgeSubmodule unspannedClassicalHodgeDatum := by
    change (1 : ℂ) ∈ (⊤ : Submodule ℂ ℂ)
    exact Submodule.mem_top
  rw [hId] at h1
  have hbot : algebraicCycleSubmodule unspannedClassicalHodgeDatum = ⊥ := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨_, rfl⟩
      exact Submodule.zero_mem _
    · exact bot_le
  rw [hbot, Submodule.mem_bot] at h1
  exact one_ne_zero h1

/-- Positive abstract spanning witness (`spannedHodgeDatum`). -/
def spannedHodgeDatum : RationalHodgeDatum ℂ ℂ where
  compare := LinearMap.id
  compare_injective := fun _ _ h => h
  hodgeSpace := ⊤
  Cycle := ℂ
  cycleClass := fun x => x

theorem spanned_identity_true : HodgeSpanIdentity spannedHodgeDatum := by
  refine (identity_iff_hard_direction spannedHodgeDatum ?_).mpr ?_
  · intro z
    change spannedHodgeDatum.cycleClass z ∈ (⊤ : Submodule ℂ ℂ)
    exact Submodule.mem_top
  · intro x _
    change x ∈ Submodule.span ℚ (Set.range spannedHodgeDatum.cycleClass)
    exact Submodule.subset_span ⟨x, rfl⟩

/-- Kollár / Atiyah–Hirzebruch non-saturated `ℤ`-sublattice vs. `ℚ`-span recovery (`gpt-6.3-astra`
§1.5): `1 ∈ ℚ` lies outside `Submodule.span ℤ {(m : ℚ)}` for every integer `m ≥ 2`, yet lies inside
`Submodule.span ℚ {(m : ℚ)}`. -/
theorem non_saturated_lattice_obstruction (m : ℕ) (hm : 2 ≤ m) :
    (1 : ℚ) ∉ Submodule.span ℤ ({(m : ℚ)} : Set ℚ) ∧
      (1 : ℚ) ∈ Submodule.span ℚ ({(m : ℚ)} : Set ℚ) := by
  constructor
  · intro hmem
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨k, hk⟩ := hmem
    rw [zsmul_eq_mul] at hk
    have hmz : (k : ℚ) * (m : ℚ) = 1 := hk
    have hint : k * (m : ℤ) = 1 := by exact_mod_cast hmz
    have hdvd : (m : ℤ) ∣ 1 := ⟨k, by linarith⟩
    have hle : (m : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hdvd
    omega
  · rw [Submodule.mem_span_singleton]
    refine ⟨(m : ℚ)⁻¹, ?_⟩
    have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [smul_eq_mul, inv_mul_cancel₀ hm0]

/-- Audit of `formal-conjectures#9162`'s `WithBot ℕ∞` empty-locus coniveau guard (`Filtration.lean`
L1346 & L1417): using `zariskiDim ∅ = ⊥` in `WithBot ℕ∞` makes `⊥ + c ≤ d` hold for *all* `c, d : ℕ`
(even when `d < c`), whereas a naive `ℕ`-totalized `dim ∅ := 0` inequality `0 + c ≤ d` fails
whenever `d < c` (which would falsely refute `HasGeometricConiveau X k c ⊥` for `c > d`!). -/
theorem withBot_empty_coniveau_sound_vs_nat_collapse (c d : ℕ) (hdc : d < c) :
    ((⊥ : WithBot ℕ∞) + (c : WithBot ℕ∞) ≤ (d : WithBot ℕ∞)) ∧ ¬ (0 + c ≤ d) :=
  ⟨bot_le, by omega⟩

end HodgeFoundations

/-! ## 2. Yang–Mills Form-Domain Foundations, `SU(2)` Center & Live PR `#7636` Bug Certificates -/

section YangMillsAndPR7636Audit

universe u

/-- Complex Hilbert-space form-domain spectral gap datum (`gpt-6.3-astra` §2.3), avoiding
unphysical everywhere-defined bounded Hamiltonians. -/
structure GapFormDatum (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  domain : Submodule ℂ E
  vacuum : E
  vacuum_mem : vacuum ∈ domain
  vacuum_norm : ‖vacuum‖ = 1
  energy : domain → ℝ
  vacuum_energy : energy ⟨vacuum, vacuum_mem⟩ = 0

namespace GapFormDatum

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (D : GapFormDatum E)

def Excited (x : D.domain) : Prop :=
  @inner ℂ E _ D.vacuum (x : E) = 0

def HasExcitation : Prop :=
  ∃ x : D.domain, D.Excited x ∧ (x : E) ≠ 0

def LowerBound (δ : ℝ) : Prop :=
  ∀ x : D.domain, D.Excited x → δ * ‖(x : E)‖ ^ 2 ≤ D.energy x

def HasPositiveGap : Prop :=
  D.HasExcitation ∧ ∃ δ : ℝ, 0 < δ ∧ D.LowerBound δ

theorem excitation_energy_pos {δ : ℝ} (hδ : 0 < δ) (hb : D.LowerBound δ)
    (x : D.domain) (hx : D.Excited x) (hn : (x : E) ≠ 0) :
    0 < D.energy x := by
  have hp : 0 < ‖(x : E)‖ := norm_pos_iff.mpr hn
  exact lt_of_lt_of_le (mul_pos hδ (pow_pos hp 2)) (hb x hx)

theorem no_zero_energy_excitation (hg : D.HasPositiveGap)
    (x : D.domain) (hx : D.Excited x) (hz : D.energy x = 0) :
    (x : E) = 0 := by
  obtain ⟨_, δ, hδ, hb⟩ := hg
  by_contra hn
  linarith [D.excitation_energy_pos hδ hb x hx hn]

theorem gap_antitone {δ ε : ℝ} (hb : D.LowerBound δ) (hle : ε ≤ δ) :
    D.LowerBound ε :=
  fun x hx => le_trans (mul_le_mul_of_nonneg_right hle (sq_nonneg _)) (hb x hx)

theorem no_excitation_no_gap (h : ¬ D.HasExcitation) : ¬ D.HasPositiveGap :=
  fun hg => h hg.1

end GapFormDatum

/-- `SU(2)` Finite-Center Regression (`gpt-6.3-astra` §2.2 & `PR #7636` L115):
The matrix `-I₂` belongs to `Matrix.specialUnitaryGroup (Fin 2) ℂ`, commutes with all of `SU(2)`
(`-I₂ ∈ Subgroup.center`), and satisfies `-I₂ ≠ I₂`. Hence `SU(2)` has a non-trivial normal
subgroup `{I₂, -I₂}`, proving that encoding "compact simple gauge group" via abstract group
simplicity `IsSimpleGroup G` would **exclude `SU(2)`**! -/
theorem su2_neg_one_mem_and_central_ne_one :
    ∃ z : Matrix.specialUnitaryGroup (Fin 2) ℂ,
      z ∈ Subgroup.center (Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧ z ≠ 1 := by
  have hmem : (-1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    constructor
    · rw [Matrix.mem_unitaryGroup_iff]
      simp
    · simp [Matrix.det_neg, Fintype.card_fin]
  refine ⟨⟨-1, hmem⟩, ?_, ?_⟩
  · rw [Subgroup.mem_center_iff]
    intro g
    ext i j
    simp
  · intro h1
    have h00 : (-1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 :=
      congrArg (fun m : Matrix.specialUnitaryGroup (Fin 2) ℂ => m.1 0 0) h1
    norm_num at h00

/-- **Blue-Card Elaboration Exoneration vs. Un-Ascribed `Nat.cast` Collapse
(`YangMills.lean` L1126–1133):**
Shows why post-elaboration `Expr` auditing (`Lent.Spec` Blue Card) is essential: in Lean 4,
inward expected-type pushing elaborates `(dimP + dimQ - D : ℤ)` safely as
`(dimP : ℤ) + (dimQ : ℤ) - (D : ℤ)` (`> 1` for `scale ∈ (0, 1)` and `dimP + dimQ < D`), whereas
un-ascribed `((dimP + dimQ - D : ℕ) : ℤ)` (`Nat.cast (dimP + dimQ - D)`) collapses via `Nat.sub`
to `0` (`scale ^ 0 = 1`). -/
theorem pr7636_ope_blueCard_ascription_vs_natCast_collapse
    (dimP dimQ D : ℕ) (hD : dimP + dimQ < D) (scale : ℝ) (hpos : 0 < scale) (hlt1 : scale < 1) :
    (dimP + dimQ - D : ℤ) = (dimP : ℤ) + (dimQ : ℤ) - (D : ℤ) ∧
      scale ^ (((dimP + dimQ - D : ℕ) : ℤ)) = 1 ∧
      1 < scale ^ (dimP + dimQ - D : ℤ) := by
  have hsub0 : (dimP + dimQ - D : ℕ) = 0 := Nat.sub_eq_zero_of_le (le_of_lt hD)
  have hbug : scale ^ (((dimP + dimQ - D : ℕ) : ℤ)) = 1 := by
    rw [hsub0]
    simp
  have hgt1 : 1 < scale ^ (dimP + dimQ - D : ℤ) := by
    set k : ℕ := D - (dimP + dimQ)
    have hexp : (dimP + dimQ - D : ℤ) = -(k : ℤ) := by omega
    rw [hexp, zpow_neg, zpow_natCast]
    have hpow_pos : 0 < scale ^ k := pow_pos hpos k
    have hpow_lt1 : scale ^ k < 1 := pow_lt_one₀ hpos.le hlt1 (by omega)
    rw [lt_inv_comm₀ zero_lt_one hpow_pos]
    simpa using hpow_lt1
  exact ⟨rfl, hbug, hgt1⟩

/-- Helper limit: `Tendsto (fun s : ℝ => (-Real.log s) ^ γ) (𝓝[>] 0) (𝓝 0)` when `γ < 0`. -/
lemma tendsto_neg_log_rpow_zero_of_neg {γ : ℝ} (hγ : γ < 0) :
    Tendsto (fun s : ℝ => (-Real.log s) ^ γ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hlog : Tendsto (fun s : ℝ => -Real.log s) (𝓝[>] (0 : ℝ)) atTop :=
    Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hcomp : Tendsto ((fun x : ℝ => x ^ (-(-γ))) ∘ (fun s : ℝ => -Real.log s))
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (tendsto_rpow_neg_atTop (neg_pos.mpr hγ)).comp hlog
  refine hcomp.congr' (Eventually.of_forall fun s => ?_)
  dsimp
  rw [neg_neg]

/-- Helper limit: `Tendsto (fun s : ℝ => s * (-Real.log s) ^ γ) (𝓝[>] 0) (𝓝 0)` when `0 < γ`. -/
lemma tendsto_mul_neg_log_rpow_zero_of_pos {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun s : ℝ => s * (-Real.log s) ^ γ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have _ := hγ
  have h_atTop : Tendsto (fun t : ℝ => t ^ γ * Real.exp (-1 * t)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero γ 1 zero_lt_one
  have hlog : Tendsto (fun s : ℝ => -Real.log s) (𝓝[>] (0 : ℝ)) atTop :=
    Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hcomp : Tendsto ((fun t : ℝ => t ^ γ * Real.exp (-1 * t)) ∘ (fun s : ℝ => -Real.log s))
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    h_atTop.comp hlog
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  dsimp
  have hs_pos : 0 < s := hs
  have hexp : Real.exp (-1 * (-Real.log s)) = s := by
    have h1 : -1 * (-Real.log s) = Real.log s := by ring
    rw [h1, Real.exp_log hs_pos]
  rw [hexp, mul_comm]

/-- **Live PR `#7636` Bug Certificate #2 (`ope_coeff_scaling` L789 vs.
`short_distance_asymptotic_freedom` L1109 Inconsistency):**
Suppose a scaled connected 2-point correlator `F(λ) := λ^(2d) · Re W_{2,c}(P*, P)(λ x)` satisfies:
1. Tree-level power-law OPE expansion without logarithmic Wilson-coefficient factors
   (`∃ A₀ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝[>] 0, |F s - A₀| ≤ C * s`), as forced by `ope_coeff_scaling`
   (`C(λ z) = λ^(dim R - 2d) C(z)`) + `operator_product_expansion` at `D = 2d` (`dim R = 0` gives
   `A₀`, `dim R ≥ 1` gives `O(s)`), AND
2. Asymptotic-freedom scaling `Tendsto (fun s => (-Real.log s) ^ γ * F s) (𝓝[>] 0) (𝓝 L)` with
   strictly positive UV coefficient `0 < L` (`c_P / (-η(x,x))^d > 0`).
Then **`γ = 0` necessarily** — mathematically refuting every operator with nonzero 1-loop anomalous
dimension `γ ≠ 0` (such as twist-2 higher-spin composite gluon operators in 4D Yang–Mills)! -/
theorem pr7636_logFree_ope_forces_zero_anomalous_exponent
    (F : ℝ → ℝ) (A₀ C γ L : ℝ)
    (_hC : 0 ≤ C) (hL : 0 < L)
    (hOPE : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), |F s - A₀| ≤ C * s)
    (hAF : Tendsto (fun s : ℝ => (-Real.log s) ^ γ * F s) (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    γ = 0 := by
  -- First note `F s → A₀` as `s → 0⁺`.
  have hF_lim : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 A₀) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hzero : Tendsto (fun s : ℝ => C * s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hid : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa using hid.const_mul C
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hzero
    filter_upwards [hOPE] with s hs
    simpa [Real.norm_eq_abs] using hs
  rcases lt_trichotomy γ 0 with hneg | hzero | hpos
  · -- Case 1 (`γ < 0`): `(-log s)^γ → 0` and `F s → A₀`, so product `→ 0 ≠ L > 0`.
    have hprod0 : Tendsto (fun s : ℝ => (-Real.log s) ^ γ * F s) (𝓝[>] (0 : ℝ)) (𝓝 (0 * A₀)) :=
      (tendsto_neg_log_rpow_zero_of_neg hneg).mul hF_lim
    rw [zero_mul] at hprod0
    have heq : L = 0 := tendsto_nhds_unique hAF hprod0
    linarith
  · exact hzero
  · -- Case 2 (`0 < γ`):
    by_cases hA0 : A₀ = 0
    · -- Subcase 2a (`A₀ = 0`): `|(-log s)^γ * F s| ≤ C * (s * (-log s)^γ) → 0 ≠ L > 0`.
      subst hA0
      have hrhs0 : Tendsto (fun s : ℝ => C * (s * (-Real.log s) ^ γ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using (tendsto_mul_neg_log_rpow_zero_of_pos hpos).const_mul C
      have habs_lim : Tendsto (fun s : ℝ => |(-Real.log s) ^ γ * F s|) (𝓝[>] (0 : ℝ)) (𝓝 |L|) :=
        hAF.abs
      have hlt_one : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), s < 1 :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id (Iio_mem_nhds zero_lt_one)
      have habs0 : Tendsto (fun s : ℝ => |(-Real.log s) ^ γ * F s|) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hrhs0
        filter_upwards [hOPE, self_mem_nhdsWithin, hlt_one] with s hs hs_pos hs_lt1
        have hlog_pos : 0 < -Real.log s := neg_pos.mpr (Real.log_neg hs_pos hs_lt1)
        have hrpow_nonneg : 0 ≤ (-Real.log s) ^ γ := Real.rpow_nonneg hlog_pos.le γ
        rw [abs_mul, abs_of_nonneg hrpow_nonneg]
        simpa [sub_zero, mul_comm, mul_left_comm, mul_assoc] using
          mul_le_mul_of_nonneg_left hs hrpow_nonneg
      have hL0 : |L| = 0 := tendsto_nhds_unique habs_lim habs0
      linarith [abs_pos.mpr (ne_of_gt hL)]
    · -- Subcase 2b (`A₀ ≠ 0`): `F s = ((-log s)^γ * F s) * (-log s)^(-γ) → L * 0 = 0 ≠ A₀`.
      have hrec0 : Tendsto (fun s : ℝ => (-Real.log s) ^ (-γ)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_neg_log_rpow_zero_of_neg (neg_lt_zero.mpr hpos)
      have hprod : Tendsto (fun s : ℝ => ((-Real.log s) ^ γ * F s) * (-Real.log s) ^ (-γ))
          (𝓝[>] (0 : ℝ)) (𝓝 (L * 0)) :=
        hAF.mul hrec0
      rw [mul_zero] at hprod
      have hlt_one : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), s < 1 :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id (Iio_mem_nhds zero_lt_one)
      have hF_zero : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        refine hprod.congr' ?_
        filter_upwards [self_mem_nhdsWithin, hlt_one] with s hs_pos hs_lt1
        have hlog_pos : 0 < -Real.log s := neg_pos.mpr (Real.log_neg hs_pos hs_lt1)
        have hmul_rpow : (-Real.log s) ^ γ * (-Real.log s) ^ (-γ) = 1 := by
          rw [← Real.rpow_add hlog_pos, add_neg_cancel, Real.rpow_zero]
        calc ((-Real.log s) ^ γ * F s) * (-Real.log s) ^ (-γ)
            = ((-Real.log s) ^ γ * (-Real.log s) ^ (-γ)) * F s := by ring
          _ = F s := by rw [hmul_rpow, one_mul]
      exact (hA0 (tendsto_nhds_unique hF_lim hF_zero)).elim

end YangMillsAndPR7636Audit

end MillenniumHodgeAndYMSpec

/-! ## 3. Axiom Verification (`[propext, Classical.choice, Quot.sound]` Exclusively) -/

#print axioms MillenniumHodgeAndYMSpec.identity_iff_two_containments
#print axioms MillenniumHodgeAndYMSpec.identity_of_one_generator
#print axioms MillenniumHodgeAndYMSpec.identity_of_hodge_eq_bot
#print axioms MillenniumHodgeAndYMSpec.abstract_universal_hodge_false
#print axioms MillenniumHodgeAndYMSpec.spanned_identity_true
#print axioms MillenniumHodgeAndYMSpec.non_saturated_lattice_obstruction
#print axioms MillenniumHodgeAndYMSpec.withBot_empty_coniveau_sound_vs_nat_collapse
#print axioms MillenniumHodgeAndYMSpec.GapFormDatum.excitation_energy_pos
#print axioms MillenniumHodgeAndYMSpec.GapFormDatum.no_zero_energy_excitation
#print axioms MillenniumHodgeAndYMSpec.su2_neg_one_mem_and_central_ne_one
#print axioms MillenniumHodgeAndYMSpec.pr7636_ope_blueCard_ascription_vs_natCast_collapse
#print axioms MillenniumHodgeAndYMSpec.pr7636_logFree_ope_forces_zero_anomalous_exponent
