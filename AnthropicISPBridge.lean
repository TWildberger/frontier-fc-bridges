module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.SetTheory.Cardinal.SchroederBernstein
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.UniformSpace.UniformEmbedding

/-!
# Kernel Implication Bridge: `anthropics/formal-math/isp-hilbert-spaces` ↔ `FormalConjectures` (`JSP-000024`)

Connects Anthropic's December 2026 Invariant Subspace Problem specification
(`anthropics/formal-math/isp-hilbert-spaces/Statement.lean`) to Google DeepMind's
`FormalConjectures/Wikipedia/InvariantSubspaceProblem.lean` (`TheJustinSunPrize` `JSP-000024`).
-/

@[expose] public section

open scoped Cardinal ENNReal

namespace AnthropicISP

abbrev L2 : Type := ↥(lp (fun _ : ℕ => ℂ) 2)

def OnL2 : Prop := ∃ T : L2 →L[ℂ] L2, ∀ M : Submodule ℂ L2,
    IsClosed (M : Set L2) → (∀ x ∈ M, T x ∈ M) → M = ⊥ ∨ M = ⊤

def ISP : Prop := ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H], ¬ FiniteDimensional ℂ H → ∀ T : H →L[ℂ] H,
  ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧ ∀ x ∈ M, T x ∈ M

def HilbertSpaceForm : Prop :=
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H),
      TopologicalSpace.SeparableSpace H ∧ ¬ FiniteDimensional ℂ H ∧
      ∃ T : H →L[ℂ] H, ∀ M : Submodule ℂ H,
        IsClosed (M : Set H) → (∀ x ∈ M, T x ∈ M) → M = ⊥ ∨ M = ⊤

end AnthropicISP

namespace FCISP

universe u

structure ClosedInvariantSubspace {H : Type u} [NormedAddCommGroup H] [Module ℂ H]
    (T : H →L[ℂ] H) where
  toSubspace : Submodule ℂ H
  ne_bot : toSubspace ≠ ⊥
  ne_top : toSubspace ≠ ⊤
  is_closed : IsClosed (toSubspace : Set H)
  is_fixed : toSubspace.map T.toLinearMap ≤ toSubspace

def InvariantSubspaceProblemUniv : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [TopologicalSpace.SeparableSpace H] [CompleteSpace H],
    (2 : Cardinal.{u}) ≤ Module.rank ℂ H → ∀ T : H →L[ℂ] H,
      Nonempty (ClosedInvariantSubspace T)

end FCISP

namespace AnthropicISPBridge

open AnthropicISP FCISP

private instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
private instance : Fact ((2 : ℝ≥0∞) ≠ 0) := ⟨by norm_num⟩

lemma closedInvariantSubspace_nonempty_iff {H : Type*} [NormedAddCommGroup H] [Module ℂ H]
    (T : H →L[ℂ] H) :
    Nonempty (ClosedInvariantSubspace T) ↔
      ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧ ∀ x ∈ M, T x ∈ M := by
  constructor
  · rintro ⟨⟨M, hbot, htop, hcl, hfix⟩⟩
    refine ⟨M, hcl, hbot, htop, fun x hx => hfix (Submodule.mem_map_of_mem hx)⟩
  · rintro ⟨M, hcl, hbot, htop, hinv⟩
    refine ⟨⟨M, hbot, htop, hcl, ?_⟩⟩
    rw [Submodule.map_le_iff_le_comap]
    exact fun x hx => hinv x hx

/-- **Bridge 1:** `AnthropicISP.OnL2` unconditionally yields the `FormalConjectures`-style
`IsEmpty (ClosedInvariantSubspace T)` counterexample on `ℓ²(ℕ, ℂ)`. -/
theorem onL2_imp_fc_l2_counterexample (h : OnL2) :
    ∃ T : L2 →L[ℂ] L2, IsEmpty (ClosedInvariantSubspace T) := by
  rcases h with ⟨T, hT⟩
  refine ⟨T, ⟨fun W => ?_⟩⟩
  have hinv : ∀ x ∈ W.toSubspace, T x ∈ W.toSubspace :=
    fun x hx => W.is_fixed (Submodule.mem_map_of_mem hx)
  rcases hT W.toSubspace W.is_closed hinv with hbot | htop
  · exact W.ne_bot hbot
  · exact W.ne_top htop

/-- Standard basis vectors `e_n = lp.single 2 n 1` in `ℓ²(ℕ, ℂ)` are `ℂ`-linearly independent. -/
lemma linearIndependent_l2_basis :
    LinearIndependent ℂ (fun n : ℕ => (lp.single 2 n (1 : ℂ) : L2)) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  have hval : ((∑ j ∈ s, g j • (lp.single 2 j (1 : ℂ) : L2) : L2) : ℕ → ℂ) i = 0 := by
    rw [hg]; rfl
  rw [lp.coeFn_sum, Finset.sum_apply] at hval
  have hterm : ∀ j ∈ s, ((g j • (lp.single 2 j (1 : ℂ) : L2) : L2) : ℕ → ℂ) i =
      if j = i then g i else 0 := by
    intro j _
    change g j * (lp.single 2 j (1 : ℂ) : ℕ → ℂ) i = if j = i then g i else 0
    rw [lp.single_apply, Pi.single_apply]
    by_cases hji : j = i
    · subst hji; simp
    · have hij : i ≠ j := Ne.symm hji
      simp [hji, hij]
  rw [Finset.sum_congr rfl hterm] at hval
  simpa [hi] using hval

/-- `ℓ²(ℕ, ℂ)` is not finite-dimensional over `ℂ`. -/
theorem not_finiteDimensional_l2 : ¬ FiniteDimensional ℂ L2 := by
  intro hfin
  exact not_lt_of_ge linearIndependent_l2_basis.aleph0_le_rank (Module.rank_lt_aleph0 ℂ L2)

/-- `ℓ²(ℕ, ℂ)` has `ℂ`-rank at least `2`. -/
theorem two_le_rank_l2 : (2 : Cardinal.{0}) ≤ Module.rank ℂ L2 :=
  le_trans (by norm_num) linearIndependent_l2_basis.aleph0_le_rank

/-- `ℓ²(ℕ, ℂ)` is separable (closure of the `ℂ`-span of `{lp.single 2 n 1 | n ∈ ℕ}`). -/
theorem separableSpace_l2 : TopologicalSpace.SeparableSpace L2 := by
  let S : Set L2 := Set.range (fun n : ℕ => lp.single 2 n (1 : ℂ))
  have hsep : TopologicalSpace.IsSeparable ((Submodule.span ℂ S).topologicalClosure : Set L2) :=
    ((Set.countable_range _).isSeparable).span.closure
  rw [← TopologicalSpace.isSeparable_univ_iff]
  refine hsep.mono fun f _ => ?_
  have hsum : HasSum (fun i : ℕ => lp.single 2 i ((f : ℕ → ℂ) i)) f :=
    lp.hasSum_single (by norm_num) f
  exact mem_closure_of_tendsto hsum (Filter.Eventually.of_forall fun s =>
    Submodule.sum_mem _ fun i _ => by
      have hsmul : (lp.single 2 i ((f : ℕ → ℂ) i) : L2) =
          ((f : ℕ → ℂ) i) • lp.single 2 i (1 : ℂ) := by
        ext j
        change (lp.single 2 i ((f : ℕ → ℂ) i) : ℕ → ℂ) j =
          ((f : ℕ → ℂ) i) * (lp.single 2 i (1 : ℂ) : ℕ → ℂ) j
        simp [lp.single_apply, Pi.single_apply]
      rw [hsmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

/-- `ℓ²(ℕ, ℂ)` is complete. -/
theorem completeSpace_l2 : CompleteSpace L2 := inferInstance

/-- **Bridge 2:** `AnthropicISP.OnL2` unconditionally implies `AnthropicISP.HilbertSpaceForm` and
`¬ AnthropicISP.ISP`. -/
theorem onL2_imp_hilbertSpaceForm_and_not_isp (h : OnL2) :
    HilbertSpaceForm ∧ ¬ ISP := by
  refine ⟨⟨L2, inferInstance, inferInstance, completeSpace_l2,
    separableSpace_l2, not_finiteDimensional_l2, h⟩, ?_⟩
  intro hisp
  rcases h with ⟨T, hT⟩
  have hex := @hisp L2 inferInstance inferInstance completeSpace_l2 separableSpace_l2
    not_finiteDimensional_l2 T
  rcases hex with ⟨M, hcl, hbot, htop, hinv⟩
  rcases hT M hcl hinv with rfl | rfl
  · exact hbot rfl
  · exact htop rfl

/-- **Bridge 3:** `AnthropicISP.OnL2` unconditionally refutes `FormalConjectures`'s
`Invariant_subspace_problem` (`Type 0`). -/
theorem onL2_refutes_fc_isp_type0 (h : OnL2) :
    ¬ InvariantSubspaceProblemUniv.{0} := by
  intro hfc
  rcases onL2_imp_fc_l2_counterexample h with ⟨T, hEmpty⟩
  have hNonempty := @hfc L2 inferInstance inferInstance separableSpace_l2 completeSpace_l2
    two_le_rank_l2 T
  exact hEmpty.false hNonempty.some

/-- Finite-dimensional complex normed spaces of rank `≥ 2` always have a closed nontrivial
invariant subspace (eigenvector span). -/
lemma finiteDimensional_has_closedInvariantSubspace {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] [FiniteDimensional ℂ H] (hdim : (2 : Cardinal) ≤ Module.rank ℂ H)
    (T : H →L[ℂ] H) :
    Nonempty (ClosedInvariantSubspace T) := by
  have hnt : Nontrivial H := by
    rw [← rank_pos_iff_nontrivial (R := ℂ)]
    exact lt_of_lt_of_le (by norm_num) hdim
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (T : H →ₗ[ℂ] H)
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  have hv0 : v ≠ 0 := hv.2
  have h2 : 2 ≤ Module.finrank ℂ H := by
    have hr := hdim
    rw [← Module.finrank_eq_rank] at hr
    exact_mod_cast hr
  refine ⟨⟨Submodule.span ℂ {v}, ?_, ?_, Submodule.isClosed_of_finiteDimensional _, ?_⟩⟩
  · rw [Ne, Submodule.span_singleton_eq_bot]
    exact hv0
  · intro htop
    have h1 := finrank_span_singleton (K := ℂ) hv0
    rw [htop, finrank_top] at h1
    omega
  · rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx]
    show T v ∈ Submodule.span ℂ {v}
    rw [show T v = c • v from hv.apply_eq_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)

/-- **Bridge 4 (Two-Way Specification Equivalence):** Anthropic's `ISP` (`¬ FiniteDimensional ℂ H`)
is logically equivalent to `FormalConjectures`'s `InvariantSubspaceProblemUniv.{0}` (`2 ≤ Module.rank ℂ H`). -/
theorem anthropic_isp_iff_fc_isp_type0 :
    ISP ↔ InvariantSubspaceProblemUniv.{0} := by
  constructor
  · intro hisp H _ _ _ _ hdim T
    by_cases hfin : FiniteDimensional ℂ H
    · exact finiteDimensional_has_closedInvariantSubspace hdim T
    · exact (closedInvariantSubspace_nonempty_iff T).mpr (hisp H hfin T)
  · intro hfc H _ _ _ _ hinf T
    have hinf_rank : Cardinal.aleph0 ≤ Module.rank ℂ H := by
      by_contra hlt
      have b := Module.Basis.ofVectorSpace ℂ H
      have : Finite _ := b.finite_index_of_rank_lt_aleph0 (not_le.mp hlt)
      exact hinf (Module.Finite.of_basis b)
    have hrank : (2 : Cardinal.{0}) ≤ Module.rank ℂ H := le_trans (by norm_num) hinf_rank
    exact (closedInvariantSubspace_nonempty_iff T).mp (hfc H hrank T)

/-!
## Arbitrary-Universe (`Type u`) Transport via `ULift.{u}` & Hilbert-Basis Isometry (`JSP-000024`)
-/

section UniverseTransport

universe u v

/-- Diamond-free `Inner ℂ` instance on `ULift.{u} E` matching `ULift`'s induced norm `‖x‖ = ‖x.down‖`. -/
noncomputable instance uliftInner {E : Type v} [Inner ℂ E] : Inner ℂ (ULift.{u} E) where
  inner x y := inner ℂ x.down y.down

/-- Diamond-free `InnerProductSpace ℂ` instance on `ULift.{u} E` extending `ULift.normedSpace`. -/
noncomputable instance uliftInnerProductSpace {E : Type v}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    InnerProductSpace ℂ (ULift.{u} E) where
  norm_sq_eq_re_inner x := InnerProductSpace.norm_sq_eq_re_inner x.down
  conj_inner_symm x y := InnerProductSpace.conj_inner_symm x.down y.down
  add_left x y z := InnerProductSpace.add_left x.down y.down z.down
  smul_left x y r := InnerProductSpace.smul_left x.down y.down r

/-- `ULift.{u} E` inherits separability from `E` via `ULift.up`. -/
lemma separableSpace_ulift {E : Type v} [TopologicalSpace E]
    [TopologicalSpace.SeparableSpace E] :
    TopologicalSpace.SeparableSpace (ULift.{u} E) :=
  ULift.up_surjective.denseRange.separableSpace continuous_uliftUp

/-- `ULift.{u} L2` has `ℂ`-rank at least `2` in universe `u`. -/
theorem two_le_rank_ulift_l2 : (2 : Cardinal.{u}) ≤ Module.rank ℂ (ULift.{u} L2) := by
  rw [rank_ulift]
  have hlift : Cardinal.lift.{u, 0} (2 : Cardinal.{0}) ≤ Cardinal.lift.{u, 0} (Module.rank ℂ L2) :=
    Cardinal.lift_le.mpr two_le_rank_l2
  simpa using hlift

/-- Canonical `ℂ`-linear isometric equivalence between `ULift.{u} E` and `E`. -/
noncomputable def uliftLinearIsometryEquiv (E : Type v)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    ULift.{u} E ≃ₗᵢ[ℂ] E :=
  { ULift.moduleEquiv with
    norm_map' _ := rfl }

/-- Pullback of a `ClosedInvariantSubspace` along a `ℂ`-linear isometric equivalence `e : E ≃ₗᵢ[ℂ] F`
for the conjugated operator `e.symm ∘L T ∘L e`. -/
def ClosedInvariantSubspace.comapIsometry {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [Module ℂ E] [NormedAddCommGroup F] [Module ℂ F]
    (e : E ≃ₗᵢ[ℂ] F) (T : F →L[ℂ] F) (W : ClosedInvariantSubspace T) :
    ClosedInvariantSubspace
      (e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (T.comp e.toContinuousLinearEquiv.toContinuousLinearMap)) where
  toSubspace := W.toSubspace.comap e.toLinearEquiv.toLinearMap
  ne_bot := by
    intro hbot
    apply W.ne_bot
    rw [eq_bot_iff]
    intro y hy
    have hmem : e.symm y ∈ W.toSubspace.comap e.toLinearEquiv.toLinearMap := by
      change e (e.symm y) ∈ W.toSubspace
      simpa using hy
    rw [hbot, Submodule.mem_bot] at hmem
    have hy0 : e (e.symm y) = 0 := by rw [hmem, map_zero]
    simpa using hy0
  ne_top := by
    intro htop
    apply W.ne_top
    rw [eq_top_iff]
    intro y _
    have hmem : e.symm y ∈ W.toSubspace.comap e.toLinearEquiv.toLinearMap := by
      rw [htop]; trivial
    change e (e.symm y) ∈ W.toSubspace at hmem
    simpa using hmem
  is_closed := W.is_closed.preimage e.continuous
  is_fixed := by
    rw [Submodule.map_le_iff_le_comap]
    intro x hx
    change e (e.symm (T (e x))) ∈ W.toSubspace
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact W.is_fixed (Submodule.mem_map_of_mem hx)

/-- Conjugation by a `ℂ`-linear isometric equivalence preserves nonemptiness of
`ClosedInvariantSubspace`. -/
theorem closedInvariantSubspace_conj_nonempty_iff {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [Module ℂ E] [NormedAddCommGroup F] [Module ℂ F]
    (e : E ≃ₗᵢ[ℂ] F) (T : F →L[ℂ] F) :
    Nonempty (ClosedInvariantSubspace
      (e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (T.comp e.toContinuousLinearEquiv.toContinuousLinearMap))) ↔
      Nonempty (ClosedInvariantSubspace T) := by
  constructor
  · rintro ⟨W'⟩
    let T' := e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (T.comp e.toContinuousLinearEquiv.toContinuousLinearMap)
    have hW := ClosedInvariantSubspace.comapIsometry e.symm T' W'
    have heq : (e.symm.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (T'.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap)) = T := by
      ext y
      change e (e.symm (T (e (e.symm y)))) = T y
      simp
    rw [heq] at hW
    exact ⟨hW⟩
  · rintro ⟨W⟩
    exact ⟨ClosedInvariantSubspace.comapIsometry e T W⟩

/-- **Bridge 5:** `AnthropicISP.OnL2` unconditionally yields a `FormalConjectures`
counterexample on `ULift.{u} L2` in every universe `u`. -/
theorem onL2_imp_fc_ulift_counterexample (h : OnL2) :
    ∃ T : ULift.{u} L2 →L[ℂ] ULift.{u} L2, IsEmpty (ClosedInvariantSubspace T) := by
  rcases onL2_imp_fc_l2_counterexample h with ⟨T0, hEmpty⟩
  let e := uliftLinearIsometryEquiv.{u, 0} L2
  refine ⟨e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (T0.comp e.toContinuousLinearEquiv.toContinuousLinearMap), ⟨fun W => ?_⟩⟩
  have hne : Nonempty (ClosedInvariantSubspace T0) :=
    (closedInvariantSubspace_conj_nonempty_iff e T0).mp ⟨W⟩
  exact hEmpty.false hne.some

/-- **Bridge 6 (Arbitrary-Universe Refutation):** `AnthropicISP.OnL2` unconditionally refutes
`FormalConjectures`'s `InvariantSubspaceProblemUniv.{u}` across every universe `u`. -/
theorem onL2_refutes_fc_isp_univ (h : OnL2) :
    ¬ InvariantSubspaceProblemUniv.{u} := by
  intro hfc
  rcases onL2_imp_fc_ulift_counterexample.{u} h with ⟨T, hEmpty⟩
  have hsep : TopologicalSpace.SeparableSpace (ULift.{u} L2) :=
    @separableSpace_ulift.{u, 0} L2 _ separableSpace_l2
  have hNonempty := @hfc (ULift.{u} L2) inferInstance inferInstance hsep inferInstance
    two_le_rank_ulift_l2.{u} T
  exact hEmpty.false hNonempty.some

/-- Reindexing `ℓ²(ι, ℂ)` along an equivalence `e : ι ≃ ι'` yields a `ℂ`-linear isometric
equivalence. -/
noncomputable def lpCongrLeft2 {ι : Type u} {ι' : Type v} (e : ι ≃ ι') :
    ↥(lp (fun _ : ι => ℂ) 2) ≃ₗᵢ[ℂ] ↥(lp (fun _ : ι' => ℂ) 2) where
  toFun f := ⟨fun j => (f : ι → ℂ) (e.symm j), by
    change Memℓp (fun j : ι' => (f : ι → ℂ) (e.symm j)) 2
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    exact e.symm.summable_iff.mpr ((lp.memℓp f).summable (by norm_num))⟩
  invFun g := ⟨fun i => (g : ι' → ℂ) (e i), by
    change Memℓp (fun i : ι => (g : ι' → ℂ) (e i)) 2
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    exact e.summable_iff.mpr ((lp.memℓp g).summable (by norm_num))⟩
  map_add' f₁ f₂ := by ext j; rfl
  map_smul' c f := by ext j; rfl
  left_inv f := by ext i; simp
  right_inv g := by ext j; simp
  norm_map' f := by
    have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    let g : ↥(lp (fun _ : ι' => ℂ) 2) := ⟨fun j => (f : ι → ℂ) (e.symm j), by
      change Memℓp (fun j : ι' => (f : ι → ℂ) (e.symm j)) 2
      rw [memℓp_gen_iff hp]
      exact e.symm.summable_iff.mpr ((lp.memℓp f).summable hp)⟩
    show ‖g‖ = ‖f‖
    have hg := lp.hasSum_norm hp g
    have hf : HasSum (fun j : ι' => ‖(f : ι → ℂ) (e.symm j)‖ ^ (2 : ℝ≥0∞).toReal)
        (‖f‖ ^ (2 : ℝ≥0∞).toReal) :=
      e.symm.hasSum_iff.mpr (lp.hasSum_norm hp f)
    have hpow : ‖g‖ ^ (2 : ℝ≥0∞).toReal = ‖f‖ ^ (2 : ℝ≥0∞).toReal := hg.unique hf
    exact (Real.rpow_left_inj (norm_nonneg g) (norm_nonneg f) hp.ne').mp hpow

/-- Every infinite-dimensional separable complex Hilbert space `H : Type u` is `ℂ`-linearly
isometric to `L2 = ℓ²(ℕ, ℂ) : Type 0`. -/
theorem separable_infinite_hilbert_isometric_l2 (H : Type u)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional ℂ H) :
    Nonempty (H ≃ₗᵢ[ℂ] L2) := by
  classical
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℂ H
  have hdisj : Pairwise (Function.onFun Disjoint fun i : w => Metric.ball (b i) (1 / 2)) := by
    intro i j hij
    refine Metric.ball_disjoint_ball ?_
    have horth : inner ℂ (b i) (b j) = 0 := by
      have h := b.orthonormal
      rw [orthonormal_iff_ite] at h
      simpa [hij] using h i j
    have hnorm_sub : ‖b i - b j‖ ^ 2 = 2 := by
      rw [@norm_sub_sq ℂ, horth, map_zero, b.orthonormal.1 i, b.orthonormal.1 j]
      norm_num
    have hgt : (1 : ℝ) < ‖b i - b j‖ := by
      nlinarith [norm_nonneg (b i - b j)]
    rw [dist_eq_norm]
    linarith
  have hcount : Countable w :=
    Pairwise.countable_of_isOpen_disjoint hdisj (fun _ => Metric.isOpen_ball)
      (fun i => ⟨b i, Metric.mem_ball_self (by norm_num)⟩)
  have hinf_w : Infinite w := by
    by_contra hfin_w
    rw [not_infinite_iff_finite] at hfin_w
    cases nonempty_fintype w
    exact hinf (b.toOrthonormalBasis.toBasis.finiteDimensional_of_finite)
  obtain ⟨f_inj, hf_inj⟩ := exists_injective_nat w
  obtain ⟨e_wnat⟩ := Function.Embedding.antisymm ⟨f_inj, hf_inj⟩ (Infinite.natEmbedding w)
  exact ⟨b.repr.trans (lpCongrLeft2 e_wnat)⟩

/-- **Bridge 7 (Full Cross-Universe Equivalence):** Anthropic's `Type 0` `ISP` is logically
equivalent to `FormalConjectures`'s `InvariantSubspaceProblemUniv.{u}` in every universe `u`. -/
theorem anthropic_isp_iff_fc_isp_univ :
    ISP ↔ InvariantSubspaceProblemUniv.{u} := by
  constructor
  · intro hisp H _ _ _ _ hdim T
    by_cases hfin : FiniteDimensional ℂ H
    · exact finiteDimensional_has_closedInvariantSubspace hdim T
    · obtain ⟨e⟩ := separable_infinite_hilbert_isometric_l2 H hfin
      let T0 : L2 →L[ℂ] L2 :=
        e.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (T.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap)
      have hL2 : Nonempty (ClosedInvariantSubspace T0) :=
        (closedInvariantSubspace_nonempty_iff T0).mpr
          (@hisp L2 inferInstance inferInstance completeSpace_l2 separableSpace_l2
            not_finiteDimensional_l2 T0)
      have hH := (closedInvariantSubspace_conj_nonempty_iff e.symm T).mp hL2
      exact hH
  · intro hfc H _ _ _ _ hinf T
    have hinf_rank : (Cardinal.aleph0 : Cardinal.{0}) ≤ Module.rank ℂ H := by
      by_contra hlt
      have b := Module.Basis.ofVectorSpace ℂ H
      have : Finite _ := b.finite_index_of_rank_lt_aleph0 (not_le.mp hlt)
      exact hinf (Module.Finite.of_basis b)
    have hrank_u : (2 : Cardinal.{u}) ≤ Module.rank ℂ (ULift.{u} H) := by
      rw [rank_ulift]
      have h20 : (2 : Cardinal.{0}) ≤ Module.rank ℂ H := le_trans (by norm_num) hinf_rank
      have hlift : Cardinal.lift.{u, 0} (2 : Cardinal.{0}) ≤ Cardinal.lift.{u, 0} (Module.rank ℂ H) :=
        Cardinal.lift_le.mpr h20
      simpa using hlift
    let e := uliftLinearIsometryEquiv.{u, 0} H
    let Tu : ULift.{u} H →L[ℂ] ULift.{u} H :=
      e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (T.comp e.toContinuousLinearEquiv.toContinuousLinearMap)
    have hsep : TopologicalSpace.SeparableSpace (ULift.{u} H) := separableSpace_ulift
    have hU : Nonempty (ClosedInvariantSubspace Tu) :=
      @hfc (ULift.{u} H) inferInstance inferInstance hsep inferInstance hrank_u Tu
    have hH : Nonempty (ClosedInvariantSubspace T) :=
      (closedInvariantSubspace_conj_nonempty_iff e T).mp hU
    exact (closedInvariantSubspace_nonempty_iff T).mp hH

/-- **Bridge 8 (Universe Invariance of `FormalConjectures` ISP):**
`InvariantSubspaceProblemUniv.{u}` is logically equivalent to `InvariantSubspaceProblemUniv.{0}`
for every universe `u`. -/
theorem fc_isp_univ_iff_type0 :
    InvariantSubspaceProblemUniv.{u} ↔ InvariantSubspaceProblemUniv.{0} :=
  anthropic_isp_iff_fc_isp_univ.{u}.symm.trans anthropic_isp_iff_fc_isp_type0

end UniverseTransport

end AnthropicISPBridge

#print axioms AnthropicISPBridge.onL2_imp_fc_l2_counterexample
#print axioms AnthropicISPBridge.onL2_refutes_fc_isp_type0
#print axioms AnthropicISPBridge.anthropic_isp_iff_fc_isp_type0
#print axioms AnthropicISPBridge.onL2_imp_fc_ulift_counterexample
#print axioms AnthropicISPBridge.onL2_refutes_fc_isp_univ
#print axioms AnthropicISPBridge.anthropic_isp_iff_fc_isp_univ
#print axioms AnthropicISPBridge.fc_isp_univ_iff_type0
