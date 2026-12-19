# Frontier Formal-Math Specification Audit & Kernel Implication Bridges (`frontier-fc-bridges`)

Lean `v4.36.0` / Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` verification package auditing the December 2026 frontier-lab formal mathematics releases (`anthropics/formal-math` and all `253` formalized families / `717` `ComparatorChallenges` `.lean` files in `openai/math`) against `google-deepmind/formal-conjectures` and `TheJustinSunPrize` (`mathdb-pilot`).

## Design Constraint (16 GB Unified-Memory Safe)

Every module uses Lean 4's `module` system with targeted `public import Mathlib.<Submodule>` headers (`5,000–7,400` modules, `< 600 MB` RSS per single-target build) rather than monolithic `import Mathlib` (`18,248` modules) or OpenAI's `~166 GiB` `PPOmegaAction` dependency graph.

## Kernel-Verified Bridge Modules (`0` `sorry`s, `0` `native_decide`, Standard Axioms Only)

| Module | Upstream Source(s) | Downstream `FormalConjectures` / Textbook Targets Bridged |
| :--- | :--- | :--- |
| `AnthropicZeta23Bridge.lean` | `anthropics/formal-math/zeta23/Challenge.lean` | All **8** `research solved` dyadic proportion theorems (`7/19` and `2/3`) in `FormalConjectures/Paper/RiemannZetaZeros.lean` (`riemannZeta.*` and `DirichletCharacter.*`), closing both the `M = 1` vs. `1 < q` primitive-character gap (`DirichletCharacter.LFunction_modOne_eq`) and the `∀ ε > 0, ∃ T₀` / `ENat.toNat` vs. global `∃ o =o[atTop] 1, ∀ T > 0` / `ℕ∞` order-of-vanishing gap. |
| `AnthropicISPBridge.lean` | `anthropics/formal-math/isp-hilbert-spaces/Statement.lean` | `FormalConjectures/Wikipedia/InvariantSubspaceProblem.lean` (`JSP-000024`): proves `onL2_imp_fc_l2_counterexample`, `onL2_imp_hilbertSpaceForm_and_not_isp`, `onL2_refutes_fc_isp_type0`, `anthropic_isp_iff_fc_isp_type0`, and full universe-polymorphic `Type u` closure via diamond-free `ULift.{u}` & Hilbert-basis Schröder–Bernstein transport (`onL2_imp_fc_ulift_counterexample`, `onL2_refutes_fc_isp_univ`, `anthropic_isp_iff_fc_isp_univ`, and `fc_isp_univ_iff_type0`). |
| `AnthropicComplexityBridge.lean` | `anthropics/formal-math/{vp-vnp, eth, 3sum-apsp}` | Proves `vp_eq_textbookVP` (`n^a + a` ↔ `Polynomial ℕ`), `vp_subset_vpBar`, `vp_subset_vnp`, `separationClosure_imp_separation`, `ethIsFalse_iff_forall_pos_inTime` (`¬(0 < s 3)` ↔ `∀ δ > 0, InTime 3 δ`), `dedup_isKCNF_and_satisfiable`, and exhibits the exact unit-cost arbitrary-width `BitVec W` multiplication and negative-`Int` direct cell addressing behaviors of `3sum-apsp`'s Word-RAM. |
| `AnthropicLatticeSpecBridge.lean` | `anthropics/formal-math/lattices` (`P01/Cases.lean`, `CryptoDefs/`) | Proves the exact `2^29 / 256 = 2^21 = 2,097,152×` ring-degree non-instantiation across deployed NIST `ML-KEM-{512,768,1024}`, `ML-DSA-{44,65,87}`, and `FALCON-{512,1024}` parameter sets (`nist_suite_non_instantiation`) plus vacuity of `B ≥ 1` failure bounds; exhibits `ℝ≥0 → ℝ` post-truncation distinguishing-advantage collapse (`post_truncation_cast_loses_sign_witness`) and postselected sub-normalization (`postselected_strict_drop_not_unit_norm`); and refutes `IsDomain` on the deployed `ML-KEM` cyclotomic ring `(ZMod 3329)[X] ⧸ (X^256 + 1)` (`mlkem_cyclotomic_ring_not_isDomain`). |
| `CrossLabGRHBridge.lean` | `lsernau/grh-lean` (`src/Main.lean`), `google-deepmind/formal-papers` (`PaperLib`), `google-deepmind/formal-conjectures` / `openai/math` (`Family 384`, `ExtendedRiemannHypothesis.lean`), & `AndrewVSutherland/alpoge-anon-claude` (Project 14) | Proves the **six-way `List.TFAE` master equivalence** (`crossLabDirichletGRH_tfae`) of cross-lab Dirichlet GRH formulations (`SernauHalfPlaneGRH`, `SernauPaperLibStripAllGRH`, `SernauStripPrimitiveGRH`, `FormalConjecturesFullPlaneGRH`, `CompletedLFunctionGRH`, `LiCayleyUnitDiskGRH`); proves Schwarz conjugation (`LFunction_conj_inv_eq`), single-character `ρ ↔ 1 - conj ρ` critical-strip zero symmetry (`primitive_LFunction_zero_iff_one_sub_conj`), Tychonoff compact-torus phase alignment (`exists_gt_forall_unitCircle_pow_re_gt_half`), and the end-to-end single-character Li–Cayley Ultimate Positivity equivalence (`primitive_LFunction_finite_zeroSet_re_eq_half_iff_liSum_eventually_nonneg`); exhibits the `q = 1, s = 1` pole-totalization witness (`fc_grh_omitted_pole_guard_refuted_under_zero_pole_update`) and universal number-field pole-vacuity (`not_exists_entire_dedekindZeta_continuation`); proves `NumberField.dedekindZeta ℚ s = LSeries 1 s` and 4-way `ERH(ℚ) ↔ RH`; and proves 4-way abelian/cyclotomic Dedekind-zeta factorization equivalences (`CyclotomicField q ℚ` `ERH ↔ FormalConjecturesFullPlaneGRH`). |
| `OpenAISchanuelAndZetaBridge.lean` | `openai/math` `Families 382 & 385` (`Schanuel.lean`, `AlgebraicIndependenceEPi.lean`, `HoffmanBasis.lean`, `Beal.lean`) | Discharges **23** downstream `FormalConjectures` theorems unbridged by `google-deepmind/formal-conjectures#10691`, including transcendence & irrationality of `e^e`, `sin(e)`, `e^(π²)`, `log π`, `π^e`, and `π^π` from `SchanuelStatement` alone; `e + π` and `e * π` from `AlgIndEPiStatement`; all **8** `RiemannZetaValues.lean` odd-zeta irrationality theorems plus transcendence of `ζ(2n+1)` from `AlgIndPiOddZetaStatement`; and `BealConjecture.lean` `(17, 17, 5)` + `FermatLastTheorem` from `BealStatement`. |
| `OpenAISchanuelConditional.lean` | `openai/math` `Family 382` (`Schanuel.lean`, `AlgebraicIndependenceEPi.lean`, `ExponentialPowers.lean`, `FourExponentials.lean`) | Branch-cut-free conditional Schanuel exponential-rank cascade (`0` `Complex.log` calls; `SchanuelStatement` as a pure `Prop` hypothesis): proves `schanuel_preimage_not_all_isAlgebraic_over`, derives `schanuel_imp_algInd_e_pi` (`AlgebraicIndependent ℚ ![Real.exp 1, Real.pi]`) directly from `SchanuelStatement` (discharging `e + π` and `e * π` transcendence/irrationality without a separate `AlgIndEPiStatement` premise), proves `schanuel_imp_algInd_e_rlog_two` and `schanuel_imp_two_pow_e_transcendental` ($2^e$), and discharges the complex `FourExponentialsStatement` (`schanuel_imp_four_exponentials_conjecture`) plus `schanuel_imp_two_pow_three_pow_transcendental` ($2^t$ or $3^t$ transcendental for irrational $t$). |

## 253-Family `openai/math` Typed Provenance & Scope-Divergence Census (`census/`)

The `census/` directory ships the deterministic corpus-wide specification census across all `253` formalized `lean/docs/*.md` scope files and `717` `lean/ComparatorChallenges/**/*.lean` files (`458` logical challenge targets) in `openai/math`:

- `census/OPENAI_MATH_253_FAMILY_CENSUS_REPORT.md`: Human-readable digest table, `1,307`-edge typed provenance breakdown (`EXACT_IDENTIFIER`, `EXPLICIT_MARKDOWN_LINK`, `NORMALIZED_STEM_CANDIDATE`, `UNRESOLVED`), verbatim proof-path divergence quotes (`381.md`, `385.md`), all `12` uncovered companion preprints, theorem-strength exclusions, and `FormalConjectures` cross-links.
- `census/openai_math_census_summary.json`: Committed machine-readable census artifact with SHA-256 snapshot digests, per-family scope classifications (`215` `FULL_STATED_SCOPE`, `36` `PARTIAL_PREPRINT_COVERAGE`, `2` `EXPLICIT_PROOF_PATH_DIVERGENCE`, `0` `MISSING_COMPARATOR_LINK`), and `3` reverse orphan `ComparatorChallenges` targets (`MatrixFields.lean`, `SmoothPoincareClearing.lean`, `YamabeFamily.lean`).
- `census/openai_math_spec_census.py`: Deterministic scanner & offline CI verifier (`python3 census/openai_math_spec_census.py --verify-committed` verifies the committed JSON conservation laws and Markdown report parity offline; `--scout-dir <DIR>` regenerates from local repository snapshots).
- `tests/test_frontier_census_and_bridges.py`: Standalone verification suite covering the 253-family census invariants, synthetic parser/classification fixtures, static axiom/`sorry`/`Complex.log` audits across all 5 `.lean` modules, and `bridges.sha256` integrity.

## Reproducible Single-Target Verification (`< 600 MB` RAM)

```bash
python3 census/openai_math_spec_census.py --verify-committed
python3 -m unittest -v tests/test_frontier_census_and_bridges.py

lake build AnthropicZeta23Bridge
lake build AnthropicISPBridge
lake build AnthropicComplexityBridge
lake build AnthropicLatticeSpecBridge
lake build CrossLabGRHBridge
lake build OpenAISchanuelAndZetaBridge
lake build OpenAISchanuelConditional
```

See `FRONTIER_LABS_SPECIFICATION_AUDIT_DEC2026.md` for the full cross-lab specification audit, 253-family scope-divergence census, machine-model deviations, and negative mathematical certificate on $\mu(\pi) = 2$.
