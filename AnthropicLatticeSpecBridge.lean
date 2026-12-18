module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs

/-!
# Kernel Specification Audit & Counterexample Bridges: `anthropics/formal-math/lattices`

Formalizes three `mumo`-vetted semantic specification obligations for the November 2026
structured-lattice formalizations (`anthropics/formal-math/lattices`, `P01/Cases.lean`,
and `CryptoDefs/`):

1. **Parameter-Regime Non-Instantiation & Vacuous Probability Bounds:**
   Distinguishes ring degree `n`, module rank `k`, and ambient module dimension `n * k`,
   proving the exact `2^29 / 256 = 2^21 = 2,097,152` ring-degree factor gap and certifying
   that none of the deployed NIST FIPS 203 (`ML-KEM-512/768/1024`), FIPS 204
   (`ML-DSA-44/65/87`), or `FALCON-512/1024` parameter tuples satisfy `2^29 ≤ n` or
   `2^29 ≤ n * k`, while any failure-probability upper bound `B ≥ 1` holds vacuously for
   every `p ∈ [0, 1]`.
2. **Distinguishing-Advantage Symmetry & Post-Truncation Cast Trap (`CryptoDefs/`):**
   Proves at concrete witness `(p = 1/10, q = 9/10)` vs. `(9/10, 1/10)` that unsigned
   truncated subtraction (`ℝ≥0`) coerced to `ℝ` *after* subtraction collapses to `0` in one
   orientation (`0 ≠ 4/5`), satisfying `≤ ε` vacuously for all `ε ≥ 0`, whereas signed
   `|(p : ℝ) - (q : ℝ)|` is symmetric and non-vacuous; and formalizes unitary norm
   preservation vs. postselected sub-normalization.
3. **Cyclotomic Splitting vs. `IsDomain` Contradiction on Deployed `ML-KEM` Ring `R_3329`:**
   Uses the exact factorization `(X^128 - 1600)(X^128 + 1600) = X^256 + 1` in
   `(ZMod 3329)[X]` (`1600^2 + 1 = 769 * 3329 ≡ 0`) to construct non-zero zero-divisors
   and refute `IsDomain ((ZMod 3329)[X] ⧸ Ideal.span {X^256 + 1})`.
-/

@[expose] public section

open Polynomial
open scoped NNReal

namespace AnthropicLatticeSpec

/-! ## 1. Parameter-Regime Non-Instantiation (`2^29` vs. Deployed NIST `n = 256`) -/

structure ModuleLatticeParams where
  ringDegree : ℕ
  moduleRank : ℕ
  modulus : ℕ
  deriving DecidableEq

def ModuleLatticeParams.ambientDim (P : ModuleLatticeParams) : ℕ :=
  P.ringDegree * P.moduleRank

def GalacticRingThreshold (P : ModuleLatticeParams) : Prop :=
  2 ^ 29 ≤ P.ringDegree

def GalacticAmbientThreshold (P : ModuleLatticeParams) : Prop :=
  2 ^ 29 ≤ P.ambientDim

def mlKem512 : ModuleLatticeParams := ⟨256, 2, 3329⟩
def mlKem768 : ModuleLatticeParams := ⟨256, 3, 3329⟩
def mlKem1024 : ModuleLatticeParams := ⟨256, 4, 3329⟩
def mlDsa44 : ModuleLatticeParams := ⟨256, 4, 8380417⟩
def mlDsa65 : ModuleLatticeParams := ⟨256, 6, 8380417⟩
def mlDsa87 : ModuleLatticeParams := ⟨256, 8, 8380417⟩
def falcon512 : ModuleLatticeParams := ⟨512, 1, 12289⟩
def falcon1024 : ModuleLatticeParams := ⟨1024, 1, 12289⟩

def nistDeployedSuite : List ModuleLatticeParams :=
  [mlKem512, mlKem768, mlKem1024, mlDsa44, mlDsa65, mlDsa87, falcon512, falcon1024]

theorem ring_degree_gap_factor_2_pow_21 :
    2 ^ 29 / 256 = 2 ^ 21 ∧ 2 ^ 21 = 2097152 := by
  omega

theorem nist_suite_non_instantiation :
    ∀ P ∈ nistDeployedSuite, ¬ GalacticRingThreshold P ∧ ¬ GalacticAmbientThreshold P := by
  intro P hP
  simp only [nistDeployedSuite, List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [GalacticRingThreshold, GalacticAmbientThreshold, ModuleLatticeParams.ambientDim,
      mlKem512, mlKem768, mlKem1024, mlDsa44, mlDsa65, mlDsa87, falcon512, falcon1024]

theorem vacuous_probability_upper_bound {p B : ℝ} (hp1 : p ≤ 1) (hB : 1 ≤ B) :
    p ≤ B :=
  le_trans hp1 hB

/-! ## 2. Distinguishing-Advantage Truncation Trap & Postselected Sub-Normalization -/

noncomputable def truncatedAdvantageNNReal (p q : ℝ≥0) : ℝ :=
  ((p - q : ℝ≥0) : ℝ)

def signedAdvantageReal (p q : ℝ) : ℝ :=
  |p - q|

theorem post_truncation_cast_loses_sign_witness :
    truncatedAdvantageNNReal (1 / 10 : ℝ≥0) (9 / 10 : ℝ≥0) = 0 ∧
    truncatedAdvantageNNReal (9 / 10 : ℝ≥0) (1 / 10 : ℝ≥0) = (4 / 5 : ℝ) ∧
    truncatedAdvantageNNReal (1 / 10 : ℝ≥0) (9 / 10 : ℝ≥0) ≠
      truncatedAdvantageNNReal (9 / 10 : ℝ≥0) (1 / 10 : ℝ≥0) := by
  have hle : (1 / 10 : ℝ≥0) ≤ (9 / 10 : ℝ≥0) := by
    rw [← NNReal.coe_le_coe]
    norm_num
  have hsub0 : ((1 / 10 : ℝ≥0) - (9 / 10 : ℝ≥0)) = 0 := tsub_eq_zero_of_le hle
  have h0 : truncatedAdvantageNNReal (1 / 10 : ℝ≥0) (9 / 10 : ℝ≥0) = 0 := by
    unfold truncatedAdvantageNNReal
    rw [hsub0]
    exact NNReal.coe_zero
  have h1 : truncatedAdvantageNNReal (9 / 10 : ℝ≥0) (1 / 10 : ℝ≥0) = (4 / 5 : ℝ) := by
    unfold truncatedAdvantageNNReal
    rw [NNReal.coe_sub hle]
    norm_num
  refine ⟨h0, h1, ?_⟩
  rw [h0, h1]
  norm_num

theorem truncatedAdvantage_vacuous_below_any_nonneg_eps {ε : ℝ} (hε : 0 ≤ ε) :
    truncatedAdvantageNNReal (1 / 10 : ℝ≥0) (9 / 10 : ℝ≥0) ≤ ε ∧
    signedAdvantageReal (1 / 10 : ℝ) (9 / 10 : ℝ) = (4 / 5 : ℝ) := by
  refine ⟨?_, ?_⟩
  · rw [post_truncation_cast_loses_sign_witness.1]
    exact hε
  · unfold signedAdvantageReal
    norm_num

theorem signedAdvantageReal_symm (p q : ℝ) :
    signedAdvantageReal p q = signedAdvantageReal q p := by
  unfold signedAdvantageReal
  exact abs_sub_comm p q

def IsUnitNormState {n : ℕ} (ampsSq : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ ampsSq i) ∧ (∑ i, ampsSq i) = 1

theorem postselected_strict_drop_not_unit_norm {n : ℕ} (ampsSq : Fin n → ℝ)
    (keep : Fin n → Bool) (hunit : IsUnitNormState ampsSq)
    (i₀ : Fin n) (hdrop : keep i₀ = false) (hpos : 0 < ampsSq i₀) :
    ¬ IsUnitNormState (fun i => if keep i then ampsSq i else 0) := by
  intro hpost
  have hle : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      (if keep i then ampsSq i else 0) ≤ ampsSq i := by
    intro i _
    split_ifs
    · exact le_rfl
    · exact hunit.1 i
  have hlt_i0 : (if keep i₀ then ampsSq i₀ else 0) < ampsSq i₀ := by
    simp [hdrop, hpos]
  have hsum_lt :
      (∑ i : Fin n, if keep i then ampsSq i else 0) < ∑ i : Fin n, ampsSq i :=
    Finset.sum_lt_sum hle ⟨i₀, Finset.mem_univ i₀, hlt_i0⟩
  linarith [hunit.2, hpost.2]

/-! ## 3. Cyclotomic Splitting Refutes `IsDomain` on Deployed `ML-KEM` Ring `R_3329` -/

abbrev MlKemBaseRing := ZMod 3329

instance : Fact (1 < 3329) := ⟨by decide⟩

noncomputable abbrev MlKemCyclotomicModulus : Polynomial MlKemBaseRing :=
  X ^ 256 + 1

noncomputable abbrev MlKemCyclotomicRing :=
  Polynomial MlKemBaseRing ⧸ Ideal.span ({MlKemCyclotomicModulus} : Set (Polynomial MlKemBaseRing))

lemma zmod3329_1600_sq_add_one : ((1600 : MlKemBaseRing) ^ 2 + 1) = 0 := by
  decide

lemma mlkem_modulus_splits :
    (X ^ 128 - C (1600 : MlKemBaseRing)) * (X ^ 128 + C (1600 : MlKemBaseRing)) =
      MlKemCyclotomicModulus := by
  have h1600 : (1600 : MlKemBaseRing) ^ 2 = -1 := by
    have h := zmod3329_1600_sq_add_one
    linear_combination h
  calc
    (X ^ 128 - C (1600 : MlKemBaseRing)) * (X ^ 128 + C (1600 : MlKemBaseRing))
        = (X : Polynomial MlKemBaseRing) ^ (128 + 128) - C ((1600 : MlKemBaseRing) ^ 2) := by
          simp [sq]
          ring
    _ = X ^ 256 - C (-1 : MlKemBaseRing) := by rw [h1600]
    _ = MlKemCyclotomicModulus := by
          simp [MlKemCyclotomicModulus, map_neg, sub_neg_eq_add]

lemma mlkem_modulus_monic : MlKemCyclotomicModulus.Monic := by
  simpa [MlKemCyclotomicModulus] using (monic_X_pow_add_C (1 : MlKemBaseRing) (by omega : 256 ≠ 0))

lemma mlkem_modulus_natDegree : MlKemCyclotomicModulus.natDegree = 256 := by
  simp [MlKemCyclotomicModulus]

lemma not_mem_mlkem_span_of_natDegree_lt {f : Polynomial MlKemBaseRing}
    (hdeg : f.natDegree < 256) (hf0 : f ≠ 0) :
    f ∉ Ideal.span ({MlKemCyclotomicModulus} : Set (Polynomial MlKemBaseRing)) := by
  intro hmem
  rw [Ideal.mem_span_singleton] at hmem
  rcases hmem with ⟨q, hq⟩
  have hq0 : q ≠ 0 := by
    intro hqz
    rw [hqz, mul_zero] at hq
    exact hf0 hq
  have hmul_deg : (MlKemCyclotomicModulus * q).natDegree =
      MlKemCyclotomicModulus.natDegree + q.natDegree :=
    mlkem_modulus_monic.natDegree_mul' hq0
  rw [← hq, mlkem_modulus_natDegree] at hmul_deg
  omega

theorem mlkem_cyclotomic_ring_not_isDomain : ¬ IsDomain MlKemCyclotomicRing := by
  intro hdom
  let I := Ideal.span ({MlKemCyclotomicModulus} : Set (Polynomial MlKemBaseRing))
  let f : Polynomial MlKemBaseRing := X ^ 128 - C (1600 : MlKemBaseRing)
  let g : Polynomial MlKemBaseRing := X ^ 128 + C (1600 : MlKemBaseRing)
  have hf_deg : f.natDegree ≤ 128 := by
    dsimp [f]
    refine le_trans (natDegree_sub_le _ _) ?_
    simp [natDegree_X_pow, natDegree_C]
  have hg_deg : g.natDegree ≤ 128 := by
    dsimp [g]
    refine le_trans (natDegree_add_le _ _) ?_
    simp [natDegree_X_pow, natDegree_C]
  have hf_ne0 : f ≠ 0 := by
    intro h0
    have hc : f.coeff 128 = 0 := by rw [h0]; simp
    have hc1 : f.coeff 128 = 1 := by
      dsimp [f]
      simp [coeff_X_pow]
    exact one_ne_zero (hc1.symm.trans hc)
  have hg_ne0 : g ≠ 0 := by
    intro h0
    have hc : g.coeff 128 = 0 := by rw [h0]; simp
    have hc1 : g.coeff 128 = 1 := by
      dsimp [g]
      simp [coeff_X_pow]
    exact one_ne_zero (hc1.symm.trans hc)
  have hf_not_mem : f ∉ I := not_mem_mlkem_span_of_natDegree_lt (by omega) hf_ne0
  have hg_not_mem : g ∉ I := not_mem_mlkem_span_of_natDegree_lt (by omega) hg_ne0
  have hmk_f : (Ideal.Quotient.mk I f) ≠ 0 := by
    intro h0
    exact hf_not_mem (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hmk_g : (Ideal.Quotient.mk I g) ≠ 0 := by
    intro h0
    exact hg_not_mem (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hprod_mem : f * g ∈ I := by
    dsimp [I, f, g]
    rw [mlkem_modulus_splits]
    exact Ideal.subset_span (Set.mem_singleton MlKemCyclotomicModulus)
  have hprod_zero : (Ideal.Quotient.mk I f) * (Ideal.Quotient.mk I g) = 0 := by
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact hprod_mem
  have : IsDomain MlKemCyclotomicRing := hdom
  rcases mul_eq_zero.mp hprod_zero with hfz | hgz
  · exact hmk_f hfz
  · exact hmk_g hgz

end AnthropicLatticeSpec

#print axioms AnthropicLatticeSpec.ring_degree_gap_factor_2_pow_21
#print axioms AnthropicLatticeSpec.nist_suite_non_instantiation
#print axioms AnthropicLatticeSpec.vacuous_probability_upper_bound
#print axioms AnthropicLatticeSpec.post_truncation_cast_loses_sign_witness
#print axioms AnthropicLatticeSpec.truncatedAdvantage_vacuous_below_any_nonneg_eps
#print axioms AnthropicLatticeSpec.postselected_strict_drop_not_unit_norm
#print axioms AnthropicLatticeSpec.mlkem_cyclotomic_ring_not_isDomain
