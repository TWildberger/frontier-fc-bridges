module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.ZetaZeros
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Kernel Implication Bridge: `anthropics/formal-math/zeta23` → `FormalConjectures/Paper/RiemannZetaZeros.lean`

Connects Anthropic's Palomar-formatted `zeta23/Challenge.lean` (`arXiv:2608.13637`, Theorems B, C, D, E)
to all eight solved dyadic proportion theorems in Google DeepMind's
`FormalConjectures/Paper/RiemannZetaZeros.lean` (`riemannZeta` and `DirichletCharacter`).
-/

@[expose] public section

open scoped BigOperators
open Complex Filter Set Asymptotics

namespace AnthropicZeta23

noncomputable section

def IsNontrivialZero (ρ : ℂ) : Prop := riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1

def zeroMult (ρ : ℂ) : ℕ := (analyticOrderAt riemannZeta ρ).toNat

def zerosIn (T₁ T₂ : ℝ) : Set ℂ := {ρ | IsNontrivialZero ρ ∧ T₁ < ρ.im ∧ ρ.im ≤ T₂}

def Ncount (T₁ T₂ : ℝ) : ℕ := ∑ᶠ ρ ∈ zerosIn T₁ T₂, zeroMult ρ

def Ndist (T₁ T₂ : ℝ) : ℕ := (zerosIn T₁ T₂).ncard

def N0simple (T₁ T₂ : ℝ) : ℕ := (zerosIn T₁ T₂ ∩ {ρ | ρ.re = 1 / 2} ∩ {ρ | zeroMult ρ = 1}).ncard

def IsNontrivialZeroL {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (ρ : ℂ) : Prop :=
  χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1

def zeroMultL {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (ρ : ℂ) : ℕ :=
  (analyticOrderAt χ.LFunction ρ).toNat

def zerosInL {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T₁ T₂ : ℝ) : Set ℂ :=
  {ρ | IsNontrivialZeroL χ ρ ∧ T₁ < ρ.im ∧ ρ.im ≤ T₂}

def NcountL {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T₁ T₂ : ℝ) : ℕ :=
  ∑ᶠ ρ ∈ zerosInL χ T₁ T₂, zeroMultL χ ρ

def NdistL {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T₁ T₂ : ℝ) : ℕ :=
  (zerosInL χ T₁ T₂).ncard

def N0simpleL {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T₁ T₂ : ℝ) : ℕ :=
  (zerosInL χ T₁ T₂ ∩ {ρ | ρ.re = 1 / 2} ∩ {ρ | zeroMultL χ ρ = 1}).ncard

def cMT : ℝ :=
  Real.sqrt 2 * Real.tan (1 / Real.sqrt 2) / (1 + 1 / Real.sqrt 2 * Real.tan (1 / Real.sqrt 2))

/-- Package of the eight dyadic theorem statements proved in `anthropics/formal-math/zeta23/Challenge.lean`. -/
structure ChallengeStatements : Prop where
  two_thirds_simple_on_critical_line :
    ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, (2 / 3 - ε) * (Ncount T (2 * T) : ℝ) ≤ N0simple T (2 * T)
  five_sixths_distinct :
    ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, (5 / 6 - ε) * (Ncount T (2 * T) : ℝ) ≤ Ndist T (2 * T)
  montgomery_taylor_simple_on_critical_line_mult :
    ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, (2 - 1 / cMT - ε) * (Ncount T (2 * T) : ℝ) ≤ N0simple T (2 * T)
  montgomery_taylor_distinct_mult :
    ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, (3 / 2 - cMT⁻¹ / 2 - ε) * (Ncount T (2 * T) : ℝ) ≤ Ndist T (2 * T)
  dirichlet_two_thirds_simple_on_critical_line :
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), 1 < q → χ.IsPrimitive →
      ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, (2 / 3 - ε) * (NcountL χ T (2 * T) : ℝ) ≤ N0simpleL χ T (2 * T)
  dirichlet_five_sixths_distinct :
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), 1 < q → χ.IsPrimitive →
      ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, (5 / 6 - ε) * (NcountL χ T (2 * T) : ℝ) ≤ NdistL χ T (2 * T)
  dirichlet_montgomery_taylor_simple_on_critical_line_mult :
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), 1 < q → χ.IsPrimitive →
      ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, (2 - 1 / cMT - ε) * (NcountL χ T (2 * T) : ℝ) ≤ N0simpleL χ T (2 * T)
  dirichlet_montgomery_taylor_distinct_mult :
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), 1 < q → χ.IsPrimitive →
      ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, (3 / 2 - cMT⁻¹ / 2 - ε) * (NcountL χ T (2 * T) : ℝ) ≤ NdistL χ T (2 * T)

end

end AnthropicZeta23

namespace FCZetaZeros

noncomputable section

def zeroCountOn (f : ℂ → ℂ) (S : Set ℂ) : ℕ :=
  ∑ᶠ s ∈ S, analyticOrderNatAt f s

def nontrivialZeros (f : ℂ → ℂ) (T₁ T₂ : ℝ) : Set ℂ :=
  {s | f s = 0 ∧ 0 < s.re ∧ s.re < 1 ∧ T₁ < s.im ∧ s.im ≤ T₂}

def N (f : ℂ → ℂ) (T₁ T₂ : ℝ) : ℕ :=
  zeroCountOn f (nontrivialZeros f T₁ T₂)

def Nd (f : ℂ → ℂ) (T₁ T₂ : ℝ) : ℕ := (nontrivialZeros f T₁ T₂).ncard

def Ns (f : ℂ → ℂ) (T₁ T₂ : ℝ) : ℕ :=
  {s ∈ nontrivialZeros f T₁ T₂ | s.re = 1 / 2 ∧ analyticOrderAt f s = 1}.ncard

def montgomeryTaylorConst : ℝ := √2 * (1 / √2).tan / (1 + (1 / √2).tan / √2)

end

end FCZetaZeros

namespace AnthropicZeta23Bridge

open AnthropicZeta23 FCZetaZeros

lemma cMT_eq_montgomeryTaylorConst : cMT = montgomeryTaylorConst := by
  unfold cMT montgomeryTaylorConst
  ring

lemma toNat_eq_one_iff_enat_eq_one (n : ℕ∞) : n.toNat = 1 ↔ n = 1 := by
  cases n with
  | top => simp
  | coe m =>
    simp only [ENat.toNat_natCast]
    norm_cast

lemma zerosIn_eq_nontrivialZeros (T₁ T₂ : ℝ) :
    zerosIn T₁ T₂ = nontrivialZeros riemannZeta T₁ T₂ := by
  ext s
  simp only [zerosIn, IsNontrivialZero, nontrivialZeros, mem_ofPred_eq]
  tauto

lemma ncount_eq_N (T₁ T₂ : ℝ) : Ncount T₁ T₂ = N riemannZeta T₁ T₂ := by
  unfold Ncount N zeroCountOn zeroMult analyticOrderNatAt
  rw [zerosIn_eq_nontrivialZeros]

lemma ndist_eq_Nd (T₁ T₂ : ℝ) : Ndist T₁ T₂ = Nd riemannZeta T₁ T₂ := by
  unfold Ndist Nd
  rw [zerosIn_eq_nontrivialZeros]

lemma n0simple_eq_Ns (T₁ T₂ : ℝ) : N0simple T₁ T₂ = Ns riemannZeta T₁ T₂ := by
  unfold N0simple Ns
  congr 1
  ext s
  simp only [mem_inter_iff, mem_ofPred_eq, zerosIn_eq_nontrivialZeros, zeroMult,
    toNat_eq_one_iff_enat_eq_one]
  tauto

lemma zerosInL_eq_nontrivialZeros {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T₁ T₂ : ℝ) :
    zerosInL χ T₁ T₂ = nontrivialZeros (DirichletCharacter.LFunction χ) T₁ T₂ := by
  ext s
  simp only [zerosInL, IsNontrivialZeroL, nontrivialZeros, mem_ofPred_eq]
  tauto

lemma ncountL_eq_N {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T₁ T₂ : ℝ) :
    NcountL χ T₁ T₂ = N (DirichletCharacter.LFunction χ) T₁ T₂ := by
  unfold NcountL N zeroCountOn zeroMultL analyticOrderNatAt
  rw [zerosInL_eq_nontrivialZeros]

lemma ndistL_eq_Nd {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T₁ T₂ : ℝ) :
    NdistL χ T₁ T₂ = Nd (DirichletCharacter.LFunction χ) T₁ T₂ := by
  unfold NdistL Nd
  rw [zerosInL_eq_nontrivialZeros]

lemma n0simpleL_eq_Ns {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T₁ T₂ : ℝ) :
    N0simpleL χ T₁ T₂ = Ns (DirichletCharacter.LFunction χ) T₁ T₂ := by
  unfold N0simpleL Ns
  congr 1
  ext s
  simp only [mem_inter_iff, mem_ofPred_eq, zerosInL_eq_nontrivialZeros, zeroMultL,
    toNat_eq_one_iff_enat_eq_one]
  tauto

/-- **Core Analytic Bridge (`ε-T₀` Liminf → Global `=o[atTop] 1` for all `T > 0`):** -/
theorem exists_littleO_of_eps_liminf (c : ℝ) (a b : ℝ → ℕ)
    (h : ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, (c - ε) * (a T : ℝ) ≤ (b T : ℝ)) :
    ∃ o : ℝ → ℝ, o =o[atTop] (1 : ℝ → ℝ) ∧
      ∀ T > 0, (c - o T) * (a T : ℝ) ≤ (b T : ℝ) := by
  let o : ℝ → ℝ := fun T =>
    if a T = 0 then 0 else max 0 (c - (b T : ℝ) / (a T : ℝ))
  refine ⟨o, ?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro ε hε
    rcases h ε hε with ⟨T₀, hT₀⟩
    filter_upwards [Filter.eventually_ge_atTop T₀] with T hT
    have ho_nonneg : 0 ≤ o T := by
      dsimp [o]
      split_ifs
      · exact le_rfl
      · exact le_max_left 0 _
    have ho_le : o T ≤ ε := by
      dsimp [o]
      split_ifs with ha0
      · exact hε.le
      · apply max_le hε.le
        have ha_pos : (0 : ℝ) < (a T : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha0)
        have hineq := hT₀ T hT
        have hcb : c * (a T : ℝ) - (b T : ℝ) ≤ ε * (a T : ℝ) := by linarith
        have hsplit : c - (b T : ℝ) / (a T : ℝ) = (c * (a T : ℝ) - (b T : ℝ)) / (a T : ℝ) := by
          field_simp [ha_pos.ne']
        rw [hsplit, div_le_iff₀ ha_pos]
        exact hcb
    simp only [Real.norm_eq_abs, Pi.one_apply, norm_one, mul_one, abs_of_nonneg ho_nonneg]
    exact ho_le
  · intro T _hT
    dsimp [o]
    split_ifs with ha0
    · simp [ha0]
    · have ha_pos : (0 : ℝ) < (a T : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha0)
      have hmax : c - (b T : ℝ) / (a T : ℝ) ≤ max 0 (c - (b T : ℝ) / (a T : ℝ)) :=
        le_max_right 0 _
      have hsub : c - max 0 (c - (b T : ℝ) / (a T : ℝ)) ≤ (b T : ℝ) / (a T : ℝ) := by linarith
      calc
        (c - max 0 (c - (b T : ℝ) / (a T : ℝ))) * (a T : ℝ)
            ≤ ((b T : ℝ) / (a T : ℝ)) * (a T : ℝ) :=
          mul_le_mul_of_nonneg_right hsub ha_pos.le
        _ = (b T : ℝ) := div_mul_cancel₀ _ ha_pos.ne'

theorem fc_riemannZeta_simple_prop_two_thirds (H : ChallengeStatements) :
    ∃ o : ℝ → ℝ, o =o[atTop] (1 : ℝ → ℝ) ∧
      ∀ T > 0, (2 / 3 - o T) * N riemannZeta T (2 * T) ≤ Ns riemannZeta T (2 * T) := by
  apply exists_littleO_of_eps_liminf (2 / 3) (fun T => N riemannZeta T (2 * T))
    (fun T => Ns riemannZeta T (2 * T))
  intro ε hε
  rcases H.two_thirds_simple_on_critical_line ε hε with ⟨T₀, hT₀⟩
  exact ⟨T₀, fun T hT => by simpa only [ncount_eq_N, n0simple_eq_Ns] using hT₀ T hT⟩

theorem fc_riemannZeta_distinct_prop_five_sixths (H : ChallengeStatements) :
    ∃ o : ℝ → ℝ, o =o[atTop] (1 : ℝ → ℝ) ∧
      ∀ T > 0, (5 / 6 - o T) * N riemannZeta T (2 * T) ≤ Nd riemannZeta T (2 * T) := by
  apply exists_littleO_of_eps_liminf (5 / 6) (fun T => N riemannZeta T (2 * T))
    (fun T => Nd riemannZeta T (2 * T))
  intro ε hε
  rcases H.five_sixths_distinct ε hε with ⟨T₀, hT₀⟩
  exact ⟨T₀, fun T hT => by simpa only [ncount_eq_N, ndist_eq_Nd] using hT₀ T hT⟩

theorem fc_riemannZeta_simple_prop_montgomeryTaylor (H : ChallengeStatements) :
    ∃ o : ℝ → ℝ, o =o[atTop] (1 : ℝ → ℝ) ∧
      ∀ T > 0, (2 - montgomeryTaylorConst⁻¹ - o T) * N riemannZeta T (2 * T) ≤
        Ns riemannZeta T (2 * T) := by
  apply exists_littleO_of_eps_liminf (2 - montgomeryTaylorConst⁻¹)
    (fun T => N riemannZeta T (2 * T)) (fun T => Ns riemannZeta T (2 * T))
  intro ε hε
  rcases H.montgomery_taylor_simple_on_critical_line_mult ε hε with ⟨T₀, hT₀⟩
  refine ⟨T₀, fun T hT => ?_⟩
  have h1 := hT₀ T hT
  rw [cMT_eq_montgomeryTaylorConst, one_div] at h1
  simpa only [ncount_eq_N, n0simple_eq_Ns] using h1

theorem fc_riemannZeta_distinct_prop_montgomeryTaylor (H : ChallengeStatements) :
    ∃ o : ℝ → ℝ, o =o[atTop] (1 : ℝ → ℝ) ∧
      ∀ T > 0, ((3 - montgomeryTaylorConst⁻¹) / 2 - o T) * N riemannZeta T (2 * T) ≤
        Nd riemannZeta T (2 * T) := by
  apply exists_littleO_of_eps_liminf ((3 - montgomeryTaylorConst⁻¹) / 2)
    (fun T => N riemannZeta T (2 * T)) (fun T => Nd riemannZeta T (2 * T))
  intro ε hε
  rcases H.montgomery_taylor_distinct_mult ε hε with ⟨T₀, hT₀⟩
  refine ⟨T₀, fun T hT => ?_⟩
  have h1 := hT₀ T hT
  rw [cMT_eq_montgomeryTaylorConst, ncount_eq_N, ndist_eq_Nd] at h1
  have hconst : (3 - montgomeryTaylorConst⁻¹) / 2 = 3 / 2 - montgomeryTaylorConst⁻¹ / 2 := by ring
  rw [hconst]
  exact h1

/-- Modulus `M = 1` bridge: every character `χ : DirichletCharacter ℂ 1` has `χ.LFunction = riemannZeta`. -/
lemma dirichlet_LFunction_modOne_eq_riemannZeta (χ : DirichletCharacter ℂ 1) :
    DirichletCharacter.LFunction χ = riemannZeta := by
  rw [Subsingleton.elim χ 1]
  exact DirichletCharacter.LFunction_modOne_eq

theorem fc_dirichlet_simple_prop_two_thirds (H : ChallengeStatements)
    {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) (hχ : χ.IsPrimitive) :
    ∃ o : ℝ → ℝ, o =o[atTop] (1 : ℝ → ℝ) ∧
      ∀ T > 0, (2 / 3 - o T) * N (DirichletCharacter.LFunction χ) T (2 * T) ≤
        Ns (DirichletCharacter.LFunction χ) T (2 * T) := by
  have hM : M = 1 ∨ 1 < M := by
    have hpos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
    omega
  rcases hM with rfl | hgt
  · rw [dirichlet_LFunction_modOne_eq_riemannZeta χ]
    exact fc_riemannZeta_simple_prop_two_thirds H
  · apply exists_littleO_of_eps_liminf (2 / 3)
      (fun T => N (DirichletCharacter.LFunction χ) T (2 * T))
      (fun T => Ns (DirichletCharacter.LFunction χ) T (2 * T))
    intro ε hε
    rcases H.dirichlet_two_thirds_simple_on_critical_line χ hgt hχ ε hε with ⟨T₀, hT₀⟩
    exact ⟨T₀, fun T hT => by simpa only [ncountL_eq_N, n0simpleL_eq_Ns] using hT₀ T hT⟩

theorem fc_dirichlet_distinct_prop_five_sixths (H : ChallengeStatements)
    {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) (hχ : χ.IsPrimitive) :
    ∃ o : ℝ → ℝ, o =o[atTop] (1 : ℝ → ℝ) ∧
      ∀ T > 0, (5 / 6 - o T) * N (DirichletCharacter.LFunction χ) T (2 * T) ≤
        Nd (DirichletCharacter.LFunction χ) T (2 * T) := by
  have hM : M = 1 ∨ 1 < M := by
    have hpos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
    omega
  rcases hM with rfl | hgt
  · rw [dirichlet_LFunction_modOne_eq_riemannZeta χ]
    exact fc_riemannZeta_distinct_prop_five_sixths H
  · apply exists_littleO_of_eps_liminf (5 / 6)
      (fun T => N (DirichletCharacter.LFunction χ) T (2 * T))
      (fun T => Nd (DirichletCharacter.LFunction χ) T (2 * T))
    intro ε hε
    rcases H.dirichlet_five_sixths_distinct χ hgt hχ ε hε with ⟨T₀, hT₀⟩
    exact ⟨T₀, fun T hT => by simpa only [ncountL_eq_N, ndistL_eq_Nd] using hT₀ T hT⟩

theorem fc_dirichlet_simple_prop_montgomeryTaylor (H : ChallengeStatements)
    {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) (hχ : χ.IsPrimitive) :
    ∃ o : ℝ → ℝ, o =o[atTop] (1 : ℝ → ℝ) ∧
      ∀ T > 0, (2 - montgomeryTaylorConst⁻¹ - o T) * N (DirichletCharacter.LFunction χ) T (2 * T) ≤
        Ns (DirichletCharacter.LFunction χ) T (2 * T) := by
  have hM : M = 1 ∨ 1 < M := by
    have hpos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
    omega
  rcases hM with rfl | hgt
  · rw [dirichlet_LFunction_modOne_eq_riemannZeta χ]
    exact fc_riemannZeta_simple_prop_montgomeryTaylor H
  · apply exists_littleO_of_eps_liminf (2 - montgomeryTaylorConst⁻¹)
      (fun T => N (DirichletCharacter.LFunction χ) T (2 * T))
      (fun T => Ns (DirichletCharacter.LFunction χ) T (2 * T))
    intro ε hε
    rcases H.dirichlet_montgomery_taylor_simple_on_critical_line_mult χ hgt hχ ε hε with ⟨T₀, hT₀⟩
    refine ⟨T₀, fun T hT => ?_⟩
    have h1 := hT₀ T hT
    rw [cMT_eq_montgomeryTaylorConst, one_div] at h1
    simpa only [ncountL_eq_N, n0simpleL_eq_Ns] using h1

theorem fc_dirichlet_distinct_prop_montgomeryTaylor (H : ChallengeStatements)
    {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) (hχ : χ.IsPrimitive) :
    ∃ o : ℝ → ℝ, o =o[atTop] (1 : ℝ → ℝ) ∧
      ∀ T > 0, ((3 - montgomeryTaylorConst⁻¹) / 2 - o T) *
        N (DirichletCharacter.LFunction χ) T (2 * T) ≤
        Nd (DirichletCharacter.LFunction χ) T (2 * T) := by
  have hM : M = 1 ∨ 1 < M := by
    have hpos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
    omega
  rcases hM with rfl | hgt
  · rw [dirichlet_LFunction_modOne_eq_riemannZeta χ]
    exact fc_riemannZeta_distinct_prop_montgomeryTaylor H
  · apply exists_littleO_of_eps_liminf ((3 - montgomeryTaylorConst⁻¹) / 2)
      (fun T => N (DirichletCharacter.LFunction χ) T (2 * T))
      (fun T => Nd (DirichletCharacter.LFunction χ) T (2 * T))
    intro ε hε
    rcases H.dirichlet_montgomery_taylor_distinct_mult χ hgt hχ ε hε with ⟨T₀, hT₀⟩
    refine ⟨T₀, fun T hT => ?_⟩
    have h1 := hT₀ T hT
    rw [cMT_eq_montgomeryTaylorConst, ncountL_eq_N, ndistL_eq_Nd] at h1
    have hconst : (3 - montgomeryTaylorConst⁻¹) / 2 = 3 / 2 - montgomeryTaylorConst⁻¹ / 2 := by ring
    rw [hconst]
    exact h1

end AnthropicZeta23Bridge

#print axioms AnthropicZeta23Bridge.fc_riemannZeta_simple_prop_two_thirds
#print axioms AnthropicZeta23Bridge.fc_riemannZeta_distinct_prop_montgomeryTaylor
#print axioms AnthropicZeta23Bridge.fc_dirichlet_simple_prop_two_thirds
#print axioms AnthropicZeta23Bridge.fc_dirichlet_distinct_prop_montgomeryTaylor
