module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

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

end AnthropicISPBridge

#print axioms AnthropicISPBridge.onL2_imp_fc_l2_counterexample
#print axioms AnthropicISPBridge.onL2_refutes_fc_isp_type0
#print axioms AnthropicISPBridge.anthropic_isp_iff_fc_isp_type0
