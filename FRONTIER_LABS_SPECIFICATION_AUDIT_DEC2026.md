# December 2026 Frontier Formal-Math Specification Audit (`anthropics/formal-math` & `openai/math`)

**Author:** Tyler Wildberger  
**Date:** December 18, 2026  
**Toolchain Verified:** `leanprover/lean4:v4.36.0` (Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)

---

## 1. Executive Summary

In December 2026, two major frontier-lab formal mathematics repositories landed publicly:
1. **`anthropics/formal-math`** (6 Lean 4 packages on `v4.34.1`–`v4.36.0`: `isp-hilbert-spaces`, `zeta23`, `vp-vnp`, `eth`, `3sum-apsp`, and `lattices`).
2. **`openai/math` (`253` Formalized Families Across `003.md..385.md` & `717` `ComparatorChallenges` `.lean` Files)** (culminating in the mid-December `Families 381–385` drops on exotic four-spheres, Schanuel's conjecture, algebraic independence of $\pi$ and odd zeta values, Hoffman's MZV conjecture & Zagier's MZV dimension formula, and Beal's conjecture).

We audited every `Challenge.lean`, `Statement.lean`, `MainResults.lean`, `EndStatement.lean`, `ComparatorChallenges/**/*.lean`, `DEVIATIONS.md`, `departures.md`, and all `253` `lean/docs/*.md` scope files against `google-deepmind/formal-conjectures` and `TheJustinSunPrize/awards` (`mathdb-pilot.md`), constructed a `1,307`-edge typed provenance census (`census/`), and proved five standalone Lean 4 kernel implication bridge modules (`0` `sorry`s, `0` custom axioms, `< 600 MB` RAM) closing the formal specification gaps where exact mathematical equivalence or conditional implication holds.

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
- **`lattices` (`docs/departures.md`, `P01/Cases.lean`, `AnthropicLatticeSpecBridge.lean`):**
  - **Withheld from Palomar (`MANUAL_ONLY=1`, no `formalization.yaml`):** Defines quantum oracle programs and expected runtime only on a custom machine model (`CryptoDefs/`).
  - **Galactic Parameter Regime vs. Deployed NIST PQC (`AnthropicLatticeSpecBridge.lean` — Verified):** Concrete Module-LWE / ML-KEM / ML-DSA instances in `P01/Cases.lean` require ring degree $n \ge 2^{29}$ or $2^{30}$ (`536,870,912` to `1,073,741,824`) — an exact **$2^{29} / 256 = 2^{21} = 2{,}097{,}152\times$** ring-degree gap above deployed NIST FIPS 203 (`ML-KEM-512/768/1024`, $n = 256, k \in \{2, 3, 4\}$) and FIPS 204 (`ML-DSA-44/65/87`, $n = 256, k \in \{4, 6, 8\}$), where ambient module dimension $n \cdot k \in [512, 2048] \ll 2^{29}$ (`ring_degree_gap_factor_2_pow_21`, `nist_suite_non_instantiation`), while any failure-probability upper bound $B \ge 1$ holds vacuously (`vacuous_probability_upper_bound`).
  - **Advantage Truncation, Oracle Norm & Cyclotomic Splitting Obligations (`AnthropicLatticeSpecBridge.lean`):** Proves at concrete witness $(p = 1/10, q = 9/10)$ that post-truncation `ℝ≥0 → ℝ` coercion collapses distinguishing advantage asymmetrically to `0` (`post_truncation_cast_loses_sign_witness`, `truncatedAdvantage_vacuous_below_any_nonneg_eps`), proves postselected amplitude dropping breaks unit quantum norm (`postselected_strict_drop_not_unit_norm`), and proves via $(X^{128} - 1600)(X^{128} + 1600) = X^{256} + 1$ in $(\mathbb{Z}/3329\mathbb{Z})[X]$ that the deployed `ML-KEM` cyclotomic ring is not an integral domain (`mlkem_cyclotomic_ring_not_isDomain`).

---

## 3. `openai/math` Specification Audit (`253` Formalized Families, `OpenAISchanuelAndZetaBridge.lean` & `OpenAISchanuelConditional.lean`)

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

### 3.3 Full 253-Family / 717-File `openai/math` Typed Provenance & Scope-Divergence Census (`census/`)

To extend our audit beyond `Families 382–385` across the entire `openai/math` repository (`census/openai_math_spec_census.py`, `census/openai_math_census_summary.json`, and `census/OPENAI_MATH_253_FAMILY_CENSUS_REPORT.md`), we scanned the pinned `openai/math` snapshot (Git tree SHA `d8a83e95f2784780115951f4e26343f0de305676`, `55,054` recursive entries; `lean/docs/*.md` composite manifest SHA-256 `066cb7b4d1074e7b80e2c07e8abcabab234841d2649fbd43a035e0bd5fc85574`), `google-deepmind/formal-conjectures` (`03130077df83b7682951510be104c24549272283`, `2,595` `.lean` files; `2,286` under `FormalConjectures/`), and `TheJustinSunPrize/awards` (`f6ef7124a8569d2549c2614c6cf64e8da9b32d5e`, `65` blob files):

1. **Exact `ComparatorChallenges` Structural Decomposition (`717 = 457 + 260`):**
   - `lean/ComparatorChallenges/` contains **`717`** `.lean` files: **`457`** top-level `<Name>.lean` challenge files and **`260`** files inside the multi-module Hodge-conjecture target `HodgeConjectureCMAbelianVarieties/` (`Challenge.lean` + `259` supporting modules adapted from `Paul-Lez/HodgeConjecture`, linked from `032.md`).
   - Together these form **`458`** logical challenge entrypoints, of which **`455`** are linked across the **`253`** `lean/docs/*.md` scope files (`003.md`..`385.md`, while **`132`** family IDs in `001..385` have no `lean/docs/*.md`), and **`3`** top-level files are **reverse orphan `ComparatorChallenges` targets** unlinked by any scope file: `MatrixFields.lean`, `SmoothPoincareClearing.lean`, and `YamabeFamily.lean`.
   - The `253` scope docs link **`377`** unique accompanying preprints (`381` `(Document, Preprint)` edges across `382` markdown links, including balanced-parenthesis URLs such as `337.md`'s `CAT(0)` slug and non-`paper.pdf` filenames) and yield a **`1,307`-edge typed provenance graph** (`11` `EXACT_IDENTIFIER`, `841` `EXPLICIT_MARKDOWN_LINK`, `43` `NORMALIZED_STEM_CANDIDATE`, and `412` `UNRESOLVED` edges).
2. **4-Way Scope Classification & Preprint Coverage Accounting (`253 = 2 + 36 + 215 + 0`):**
   - **`EXPLICIT_PROOF_PATH_DIVERGENCE` (`2` Families — `381.md` & `385.md`):**
     - `381.md` (*Exotic four-spheres and the smooth Poincaré conjecture*, 6 preprints → 1 Comparator target `SmoothPoincare.lean`): *"The formalized proof differs from the arguments in the accompanying papers."* Rules out diffeomorphism to $S^4$ directly without computing the Yamabe invariant, leaving `5` companion manuscripts without dedicated Comparator links in `381.md` (and `SmoothPoincareClearing.lean`, `YamabeFamily.lean` unlinked).
     - `385.md` (*Beal's conjecture and powerful progressions*, 4 preprints → 2 Comparator targets `Beal.lean`, `FermatLastTheorem.lean`): *"The Lean proof of Beal’s conjecture differs from the proof in the first paper, and the formalization does not cover the main results of the other three papers."*
   - **`PARTIAL_PREPRINT_COVERAGE` (`36` Non-Divergent Multi-Preprint Families):** `6` additional multi-preprint families with strict non-coverage or weaker-bound clauses (`222.md`, `237.md`, `266.md` — where the paper claims at most `3` mutually unbiased bases in $\mathbb{C}^6$ while the Lean comparator proves at most `5` — `360.md`, `379.md` with `7` `"remains unformalized"` bounds, and `382.md`) plus `30` multi-preprint families with bounded corollary selection. Across all `377` unique preprints in formalized families, **`197`** are full-scope covered, **`168`** are comparator-linked with explicit scope exclusions, and **`12` whole companion preprints** (`5` in `381.md`, `4` in `382.md`, `3` in `385.md`) have zero dedicated Comparator coverage.
   - **`FULL_STATED_SCOPE` (`215` Families) & `MISSING_COMPARATOR_LINK` (`0` Forward Failures):** `156` families carry zero scope exclusions, while `59` single-preprint families disclose omitted secondary corollaries or theorem-strength gaps (notably `195.md`: *"The candidate's ring properties alone do not establish the counterexample"*, `301.md`: *"This comparison does not establish that conclusion"*, `126.md`, and `261.md`).

### 3.4 Branch-Free Conditional Schanuel Exponential-Rank Deductions (`OpenAISchanuelConditional.lean`) & Negative Certificate on $\mu(\pi)=2$

In `OpenAISchanuelConditional.lean` (`5,000` Lean `v4.36.0` build jobs, `< 600 MB` RAM, `0` `sorry`s, `0` custom `axiom`s, `0` `native_decide`, `0` `Complex.log` calls, standard axioms `[propext, Classical.choice, Quot.sound]` only), we formalize `SchanuelStatement` as a pure `Prop` premise and prove a branch-cut-free conditional exponential-rank cascade:

| Exported Theorem | Mathematical Statement (`hS : SchanuelStatement ⊢ ...`) | Preimage Witness & Rank Argument | Discharged Target |
| :--- | :--- | :--- | :--- |
| `schanuel_preimage_not_all_isAlgebraic_over` | Arbitrary-preimage exponential-rank obstruction ($\#T \le m < n \implies \bot$) | Direct `∀ i, Complex.exp (z i) = α i` preimages (zero `Complex.log` branch-cut assumptions) | Core reusable rank engine |
| `schanuel_imp_algInd_e_pi` | `AlgIndEPiStatement` (`AlgebraicIndependent ℚ ![Real.exp 1, Real.pi]`) | $n = 1, z = ![1] \implies e \notin \overline{\mathbb{Q}}$; $n = 2, z = ![1, i\pi]$ over $T = \{e\}$ ($\#T = 1$) $\implies \pi \notin \overline{\mathbb{Q}(e)}$; lifted via `AlgebraicIndependent.option_iff` | `AlgebraicIndependenceEPi.lean`, `Irrational.algebraicIndependent_e_pi` |
| `schanuel_imp_exp_add_pi_transcendental`, `schanuel_imp_exp_mul_pi_transcendental`, `schanuel_imp_irrational_e_plus_pi`, `schanuel_imp_irrational_e_times_pi` | `Transcendental ℚ (e + π)`, `Transcendental ℚ (e * π)`, `Irrational (e + π)`, `Irrational (e * π)` | Derived directly from `schanuel_imp_algInd_e_pi hS` (eliminating §3.2's separate `AlgIndEPiStatement` premise) | `Transcendental.lean`, `Irrational.lean` |
| `schanuel_imp_rlog_two_transcendental`, `schanuel_imp_algInd_e_rlog_two` | `Transcendental ℚ (Real.log 2)` & `AlgebraicIndependent ℚ ![Real.exp 1, Real.log 2]` | $n = 1, z = ![\ln 2]$ ($\exp(\ln 2) = 2$); $n = 2, z = ![1, \ln 2]$ over $T = \{e\}$ ($\#T = 1$) | Exponential-logarithmic algebraic independence |
| `schanuel_imp_two_pow_e_transcendental`, `schanuel_imp_irrational_two_pow_e` | `Transcendental ℚ ((2 : ℝ) ^ Real.exp 1)` & `Irrational ((2 : ℝ) ^ Real.exp 1)` | $n = 3, z = ![1, \ln 2, e \ln 2]$ over $T = \{e, \ln 2\}$ ($\#T \le 2$) | `ExponentialPowers.transcendental_two_pow_e` |
| `schanuel_imp_four_exponentials`, `schanuel_imp_four_exponentials_conjecture` | Complex Four Exponentials Conjecture: $x, y : \mathrm{Fin}\,2 \to \mathbb{C}$ $\mathbb{Q}$-lin. indep. $\implies \exists i, j,\; \mathrm{Transcendental}\,\mathbb{Q}\,(\exp(x_i y_j))$ | $u = x_0 y_0 \ne 0, \sigma = y_1/y_0, \tau = x_1/x_0$: $n = 2$ on $![u, u\sigma]$ over $\{u\}$ forces $\sigma \notin \overline{\mathbb{Q}}$; rank-4 ($n = 4$ over $\{u,\sigma,\tau\}$) vs. rank-3 ($n = 3$ on $![u,u\sigma,u\tau]$ or $![u,u\sigma,u\tau\sigma]$ over $\{u,\sigma\}$) | `FourExponentials.lean`, `FormalConjectures/Wikipedia/Exponentials.lean` |
| `schanuel_imp_two_pow_three_pow_transcendental` | `Irrational t → Transcendental ℚ (2 ^ t : ℝ) ∨ Transcendental ℚ (3 ^ t : ℝ)` | Specializes `schanuel_imp_four_exponentials_conjecture` at $x = ![1, t], y = ![\ln 2, \ln 3]$ with 2-adic parity proof of $\mathbb{Q}$-linear independence of $\ln 2, \ln 3$ | `Exponentials.two_pow_three_pow_transcendental` |

#### Negative Mathematical Certificate (`SchanuelStatement ↛ μ(π) = 2` in `PiPolynomialApproximation.lean`)

In `openai/math` Family 382 (`lean/docs/382.md`), `ComparatorChallenges/PiPolynomialApproximation.lean` (alongside `Family 017`'s `PiExponent.lean` and `CurvePeriodApproximation.lean`) asserts a **quantitative Diophantine approximation** bound for $\pi$ — namely $\mu(\pi) = 2$ ($|\pi - p/q| \ge q^{-\nu}$ for every $\nu > 2$ and all sufficiently large $q \in \mathbb{N}^+$, and $\min_{|P| \le H, \deg P \le d} |P(\pi)| = H^{-d + o(1)}$). We deliberately exclude any claim of the form `SchanuelStatement → IrrationalityExponentPiEqTwo` because qualitative transcendence-degree bounds cannot imply metric irrationality exponents:

1. **Cardinal Algebraic Rank vs. Metric Height Lower Bounds:** `SchanuelStatement` asserts only $\operatorname{LinIndep}_{\mathbb{Q}}(z_1,\dots,z_n) \implies \operatorname{trdeg}_{\mathbb{Q}} \mathbb{Q}(z_1,\dots,z_n, e^{z_1},\dots,e^{z_n}) \ge n$. At $z = (i\pi)$ this yields $\operatorname{trdeg}_{\mathbb{Q}} \mathbb{Q}(i\pi, -1) \ge 1$ ($P(\pi) \ne 0$ for nonzero $P \in \mathbb{Z}[X]$, already unconditional by Lindemann 1882), with zero lower bound on $|P(\pi)|$ as a function of height $H(P)$.
2. **Invariance Under Field Isomorphisms to Liouville Extensions:** Irrationality measure $\mu(x)$ is a metric Euclidean invariant, whereas $\operatorname{trdeg}_{\mathbb{Q}}$ is purely algebraic. A Liouville number $L = \sum_{k=1}^\infty 10^{-k!}$ satisfies $\mu(L) = \infty$ yet generates a pure transcendental extension $\mathbb{Q}(L) \cong_{\mathbb{Q}} \mathbb{Q}(\pi)$ of transcendence degree $1$. Bounding $|p - q\pi|$ below by $q^{-\nu}$ requires an **effective height / linear-forms-in-logarithms inequality** (e.g., quantitative Baker–Feldman or period-height bounds), which explains why OpenAI listed `PiPolynomialApproximation.lean` as a separate curve-period height target rather than a corollary of `Schanuel.lean`.
