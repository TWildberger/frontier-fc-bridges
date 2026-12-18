# December 2026 Frontier Formal-Math Specification Audit (`anthropics/formal-math` & `openai/math`)

**Author:** Tyler Wildberger  
**Date:** December 17, 2026  
**Toolchain Verified:** `leanprover/lean4:v4.36.0` (Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)

---

## 1. Executive Summary

In December 2026, two major frontier-lab formal mathematics repositories landed publicly:
1. **`anthropics/formal-math`** (6 Lean 4 packages on `v4.34.1`–`v4.36.0`: `isp-hilbert-spaces`, `zeta23`, `vp-vnp`, `eth`, `3sum-apsp`, and `lattices`).
2. **`openai/math` Mid-December Expansion (`Families 382–385`)** (Schanuel's conjecture, algebraic independence of $\pi$ and odd zeta values, Hoffman's MZV conjecture & Zagier's MZV dimension formula, Beal's conjecture, and paper-only expansions).

We audited every `Challenge.lean`, `Statement.lean`, `MainResults.lean`, `EndStatement.lean`, `ComparatorChallenges/*.lean`, `DEVIATIONS.md`, `departures.md`, and `lean/docs/*.md` file against `google-deepmind/formal-conjectures` and `TheJustinSunPrize/awards` (`mathdb-pilot.md`), and proved standalone Lean 4 kernel implication bridges (`0` `sorry`s, `0` custom axioms, `< 600 MB` RAM) closing the formal specification gaps where exact mathematical equivalence or implication holds.

---

## 2. `anthropics/formal-math` Audit Findings (All 6 Packages)

### 2.1 `zeta23` vs. `FormalConjectures/Paper/RiemannZetaZeros.lean` (`AnthropicZeta23Bridge.lean`)
- **Specification Gaps Identified:**
  1. **Modulus `q = 1` Exclusion:** Anthropic's `dirichlet_simple_zeros_two_thirds` and `dirichlet_zeros_seven_nineteenths` quantify over `(hq : 1 < q)` and `(χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)`. In `FormalConjectures/Paper/RiemannZetaZeros.lean`, the Dirichlet theorems quantify over `{M : ℕ} [NeZero M]`, which **includes `M = 1`** (where the unique character `χ : DirichletCharacter ℂ 1` has conductor `1`, hence `χ.IsPrimitive` holds!).
  2. **Asymptotic Quantifier Form (`∀ ε > 0, ∃ T₀` vs. Global Little-`o`):** Anthropic states `∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, ∀ T : ℝ, T ≥ T₀ → ((c - ε) * ...) ≤ ...`, whereas `FormalConjectures` requires a single global error function `∃ o : ℝ → ℝ, o =o[atTop] (1 : ℝ → ℝ) ∧ ∀ T > 0, (c + o T) * ... ≤ ...`.
  3. **Analytic Order Coercion (`ENat.toNat` vs. `ℕ∞`):** Anthropic tests `(analyticOrderAt ... ρ).toNat = 1`, whereas `FormalConjectures` tests `analyticOrderAt ... ρ = (1 : ℕ∞)`. (Note that `(⊤ : ℕ∞).toNat = 0 ≠ 1`, so `.toNat = 1` is sound, though non-identical syntactically.)
- **Kernel Resolution (`AnthropicZeta23Bridge.lean` — Verified):**
  Using `DirichletCharacter.LFunction_modOne_eq` (`M = 1` reduces to `riemannZeta`), explicit error witness `o(T) = (count / denom) - c`, and `ENat.toNat` coercion lemmas, all **8** `FormalConjectures/Paper/RiemannZetaZeros.lean` theorems (`riemannZeta.*` and `DirichletCharacter.*`, both `[T, 2T]` and `[0, T]` forms, both `7/19` and `2/3`) follow unconditionally from Anthropic's 4 `Challenge.lean` theorems.

### 2.2 `isp-hilbert-spaces` vs. `FormalConjectures/Wikipedia/InvariantSubspaceProblem.lean` & `JSP-000024` (`AnthropicISPBridge.lean`)
- **Specification Gaps Identified:**
  1. **Dimension Condition (`¬ FiniteDimensional ℂ H` vs. `2 ≤ Module.rank ℂ H`):** Anthropic formulates `ISP` for infinite-dimensional spaces (`¬ FiniteDimensional ℂ H`), whereas `FormalConjectures` formulates `Invariant_subspace_problem` for `2 ≤ Module.rank ℂ H` (covering finite-dimensional complex spaces of dimension $\ge 2$ as well).
  2. **Universe Level (`H : Type` vs. `H : Type*`):** Anthropic pins `H : Type` (`Type 0`), while `FormalConjectures` quantifies over `H : Type*` (`Type u`). Since `ℓ²(ℕ, ℂ)` (`lp (fun _ : ℕ => ℂ) 2`) lives in `Type 0`, Anthropic's counterexample `OnL2` directly instantiates `FormalConjectures` at universe `u = 0` (and lifts to `ULift.{u} L2` for arbitrary `u`).
  3. **Replay Footprint (`JSP-000024` Relevance):** `isp-hilbert-spaces` is self-contained (`~3,640` LOC across 8 files on `v4.34.1`, `0` custom axioms) and fits comfortably inside a 15 GB `bwrap` 6-kernel verification VM — directly applicable to `TheJustinSunPrize` MathDB Pilot `JSP-000024` (where `Solution`, `Lean`, and `Exposition` are currently unassigned).
- **Kernel Resolution (`AnthropicISPBridge.lean` — Verified Across All Universes `Type u`):**
  Proves `onL2_imp_fc_l2_counterexample`, `not_finiteDimensional_l2`, `two_le_rank_l2`, `separableSpace_l2`, `onL2_refutes_fc_isp_type0`, `anthropic_isp_iff_fc_isp_type0` (`ISP ↔ InvariantSubspaceProblemUniv.{0}`), and—via diamond-free `ULift.{u}` Hilbert-space transport plus `exists_hilbertBasis` + `Pairwise.countable_of_isOpen_disjoint` + `Function.Embedding.antisymm`—the **arbitrary-universe (`Type u`) refutation and two-way equivalence** (`onL2_imp_fc_ulift_counterexample`, `onL2_refutes_fc_isp_univ.{u}`, `anthropic_isp_iff_fc_isp_univ.{u}`, and `fc_isp_univ_iff_type0.{u}`).

### 2.3 `vp-vnp`, `eth`, `3sum-apsp`, and `lattices` (`AnthropicComplexityBridge.lean` & Model Audit)
- **`vp-vnp` (`Statement.lean`):**
  - Uses explicit monomial-plus-constant size bound `n ^ a + a` instead of `∃ p : Polynomial ℕ`, and defines `Approximates` via `(coeff d q).coeff i` on `LaurentSeries F` (which migrated to `(q.coeff d).coeff i` via `AddMonoidAlgebra.coeff` in Mathlib `v4.36.0`).
  - `AnthropicComplexityBridge.lean` proves `vp_eq_textbookVP` (`VP F = TextbookVP F`), `vp_subset_vpBar`, `vp_subset_vnp`, and `separationClosure_imp_separation`.
- **`eth` (`MainResults.lean`):**
  - Requires `φ.Nodup` in `IsKCNF` (`(∀ C ∈ φ, C.length ≤ k) ∧ φ.Nodup`) so `encClauses` has bounded bitlength on `n` variables, and uses `Mathlib.Computability.TuringMachine.StackTuringMachine` (`TM2ComputableAux Bool Bool`, a multi-stack pushdown machine rather than multi-tape `TM2` with linear-head movement — polynomial-time equivalent, so `s_3 > 0 ↔ s_3 = 0` is invariant, though exact exponent `s_3` depends on stack vs. tape simulation overhead).
  - `AnthropicComplexityBridge.lean` proves `ethIsFalse_iff_forall_pos_inTime` and `dedup_isKCNF_and_satisfiable`.
- **`3sum-apsp` (`EndStatement.lean`):**
  - **Generous Word-RAM Cost & Addressing Model:** In `exec`, `Instr.mul i j k` multiplies two `W`-bit `BitVec W` words in **1 unit step** for *any* word size `W ≥ b(⌊log₂ n⌋ + 1)` (with no upper bound on `W`, enabling arbitrary-width SWAR packing in unit time), and direct register/memory operands in instructions are unbounded mathematical `Int`s over pre-zeroed infinite memory `Int → BitVec W` (`wordRam_unit_cost_mul_arbitrary_width`, `wordRam_direct_negative_cell_address`). This explains why subquadratic $O(n^{2 - \delta})$ Word-RAM algorithms in this model must be interpreted carefully against standard $w = \Theta(\log n)$-bounded Word-RAMs.
- **`lattices` (`docs/departures.md`, `P01/Cases.lean`):**
  - **Withheld from Palomar (`MANUAL_ONLY=1`, no `formalization.yaml`):** Defines quantum oracle programs and expected runtime only on a custom machine model (`CryptoDefs/`).
  - **Galactic Parameter Regime vs. Deployed NIST PQC:** Concrete Module-LWE / ML-KEM / ML-DSA instances in `P01/Cases.lean` require ring dimension $n \ge 2^{29}$ or $2^{30}$ (`~536,870,912` to `1,073,741,824`) — roughly **$500,000\times$ larger** than deployed NIST FIPS 203 (`ML-KEM-512/768/1024`) and FIPS 204 (`ML-DSA-44/65/87`), where $d \cdot k \in [512, 2048]$. Deployed NIST PQC parameters are **unaffected** by the `P01/Cases.lean` threshold.

---

## 3. `openai/math` Mid-December Drops Audit (`Families 382–385` & `OpenAISchanuelAndZetaBridge.lean`)

### 3.1 Scope Gaps Documented in `openai/math/lean/docs/{382,385}.md`
1. **Paper-Only Claims Without Lean Formalizations:**
   - **`Family 385` (`lean/docs/385.md`):** OpenAI formalized `ComparatorChallenges/Beal.lean` (noting its Lean proof differs from the 45-page paper proof), while **three** companion papers in Family 385 — **Erdős–Mollin–Walsh**, **positive Nagell–Ljunggren**, and **signed rational Catalan** — have **no Lean formalization**.
   - **`Family 382` (`lean/docs/382.md`):** Neither **Mumford–Tate for abelian varieties** (`JSP-001048`) nor **Tarski's exponential function decidability** (`FormalConjectures/Wikipedia/TarskiExponentialFunctionProblem.lean`) has a Lean `ComparatorChallenges` formalization.
2. **166 GiB Replay Barrier (`formal-conjectures#10691`):**
   - Rebuilding OpenAI's raw `PPOmegaAction` proof modules requires **~166 GiB RAM** (verified by upstream maintainers on a 512 GiB server). Do **not** run `lake build` on raw `openai/math` `PPOmegaAction` modules on 16 GB Apple Silicon machines.

### 3.2 23 Downstream `FormalConjectures` Theorems Discharged in `< 600 MB` RAM (`OpenAISchanuelAndZetaBridge.lean`)
Upstream issue `google-deepmind/formal-conjectures#10691` cataloged only the 15 `FormalConjectures` theorems whose statements appeared verbatim in `openai/math/lean/ComparatorChallenges/`. In `OpenAISchanuelAndZetaBridge.lean`, we prove a universal finite transcendence-degree upper bound (`trdeg_adjoin_le_card_of_isAlgebraic_over`) and discharge **23 additional downstream theorems** across `Transcendental.lean`, `Irrational.lean`, `RiemannZetaValues.lean`, and `BealConjecture.lean`:

1. **From `SchanuelStatement` Alone (10 Theorems):**
   - $n = 2, z = (1, e)$: `Transcendental ℚ (Real.exp (Real.exp 1))` and `Irrational (Real.exp 1 ^ Real.exp 1)` ($e^e$).
   - $n = 2, z = (1, i e)$ via $u^2 - (2 i \sin e) u - 1 = 0$: `Transcendental ℚ (Real.sin (Real.exp 1))` ($\sin e$).
   - $n = 3, z = (1, i\pi, \pi^2)$: `Transcendental ℚ (Real.exp (Real.pi ^ 2))` ($e^{\pi^2}$).
   - $n = 2, z = (1, i\pi)$ + $n = 3, z = (1, i\pi, \log\pi)$: `Irrational (Real.log Real.pi)`, `¬ IsAlgebraic ℚ(e, π) (log π)`, and `Transcendental ℚ (Real.log Real.pi)` ($\ln \pi$).
   - $n = 4, z = (1, i\pi, \log\pi, e \log\pi)$: `Transcendental ℚ (Real.pi ^ Real.exp 1)` and `Irrational (Real.pi ^ Real.exp 1)` ($\pi^e$).
   - $n = 4, z = (1, i\pi, \log\pi, \pi \log\pi)$: `Transcendental ℚ (Real.pi ^ Real.pi)` and `Irrational (Real.pi ^ Real.pi)` ($\pi^\pi$).
2. **From `AlgIndEPiStatement` (4 Theorems):**
   - `Transcendental ℚ (Real.exp 1 + Real.pi)`, `Irrational (Real.exp 1 + Real.pi)`, `Transcendental ℚ (Real.exp 1 * Real.pi)`, and `Irrational (Real.exp 1 * Real.pi)`.
3. **From `AlgIndPiOddZetaStatement` (9 Theorems):**
   - `Transcendental ℚ (riemannZeta (2 * n + 3))`, `Transcendental ℚ (riemannZeta 3)`, and all **7** remaining `FormalConjectures/Wikipedia/RiemannZetaValues.lean` theorems (`irrational_odd`, `irrational_three`, `irrational_five`, `irrational_seven`, `irrational_nine`, `irrational_eleven`, `exists_irrational_of_five_seven_nine_eleven`, and `infinite_irrational_at_odd`).
4. **From `BealStatement` (2 Theorems):**
   - `BealConjecture.beal_conjecture.variants.seventeen_seventeen_five` ($A^{17} + B^{17} = C^5$) and `FermatLastTheorem` (via homogenous $\gcd(x, y, z)$ factoring).
