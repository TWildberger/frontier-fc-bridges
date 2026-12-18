# Frontier Formal-Math Specification Audit & Kernel Implication Bridges (`frontier-fc-bridges`)

Lean `v4.36.0` / Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` verification package auditing the December 2026 frontier-lab formal mathematics releases (`anthropics/formal-math` and `openai/math` `Families 382–385`) against `google-deepmind/formal-conjectures` and `TheJustinSunPrize` (`mathdb-pilot`).

## Design Constraint (16 GB Unified-Memory Safe)

Every module uses Lean 4's `module` system with targeted `public import Mathlib.<Submodule>` headers (`5,700–7,400` modules, `< 600 MB` RSS per single-target build) rather than monolithic `import Mathlib` (`18,248` modules) or OpenAI's `~166 GiB` `PPOmegaAction` dependency graph.

## Kernel-Verified Bridge Modules (`0` `sorry`s, `0` `native_decide`, Standard Axioms Only)

| Module | Upstream Source(s) | Downstream `FormalConjectures` / Textbook Targets Bridged |
| :--- | :--- | :--- |
| `AnthropicZeta23Bridge.lean` | `anthropics/formal-math/zeta23/Challenge.lean` | All **8** `research solved` dyadic proportion theorems (`7/19` and `2/3`) in `FormalConjectures/Paper/RiemannZetaZeros.lean` (`riemannZeta.*` and `DirichletCharacter.*`), closing both the `M = 1` vs. `1 < q` primitive-character gap (`DirichletCharacter.LFunction_modOne_eq`) and the `∀ ε > 0, ∃ T₀` / `ENat.toNat` vs. global `∃ o =o[atTop] 1, ∀ T > 0` / `ℕ∞` order-of-vanishing gap. |
| `AnthropicISPBridge.lean` | `anthropics/formal-math/isp-hilbert-spaces/Statement.lean` | `FormalConjectures/Wikipedia/InvariantSubspaceProblem.lean` (`JSP-000024`): proves `onL2_imp_fc_l2_counterexample`, `onL2_imp_hilbertSpaceForm_and_not_isp`, `onL2_refutes_fc_isp_type0`, `anthropic_isp_iff_fc_isp_type0`, and full universe-polymorphic `Type u` closure via diamond-free `ULift.{u}` & Hilbert-basis Schröder–Bernstein transport (`onL2_imp_fc_ulift_counterexample`, `onL2_refutes_fc_isp_univ`, `anthropic_isp_iff_fc_isp_univ`, and `fc_isp_univ_iff_type0`). |
| `AnthropicComplexityBridge.lean` | `anthropics/formal-math/{vp-vnp, eth, 3sum-apsp}` | Proves `vp_eq_textbookVP` (`n^a + a` ↔ `Polynomial ℕ`), `vp_subset_vpBar`, `vp_subset_vnp`, `separationClosure_imp_separation`, `ethIsFalse_iff_forall_pos_inTime` (`¬(0 < s 3)` ↔ `∀ δ > 0, InTime 3 δ`), `dedup_isKCNF_and_satisfiable`, and exhibits the exact unit-cost arbitrary-width `BitVec W` multiplication and negative-`Int` direct cell addressing behaviors of `3sum-apsp`'s Word-RAM. |
| `OpenAISchanuelAndZetaBridge.lean` | `openai/math` `Families 382 & 385` (`Schanuel.lean`, `AlgebraicIndependenceEPi.lean`, `HoffmanBasis.lean`, `Beal.lean`) | Discharges **23** downstream `FormalConjectures` theorems unbridged by `google-deepmind/formal-conjectures#10691`, including transcendence & irrationality of `e^e`, `sin(e)`, `e^(π²)`, `log π`, `π^e`, and `π^π` from `SchanuelStatement` alone; `e + π` and `e * π` from `AlgIndEPiStatement`; all **8** `RiemannZetaValues.lean` odd-zeta irrationality theorems plus transcendence of `ζ(2n+1)` from `AlgIndPiOddZetaStatement`; and `BealConjecture.lean` `(17, 17, 5)` + `FermatLastTheorem` from `BealStatement`. |

## Reproducible Single-Target Verification (`< 600 MB` RAM)

```bash
lake build AnthropicZeta23Bridge
lake build AnthropicISPBridge
lake build AnthropicComplexityBridge
lake build OpenAISchanuelAndZetaBridge
```

See `FRONTIER_LABS_SPECIFICATION_AUDIT_DEC2026.md` for the full cross-lab specification audit, scope omissions, and machine-model deviations.
