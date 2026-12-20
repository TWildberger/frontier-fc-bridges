"""Standalone CI test suite for `frontier-fc-bridges` (10 Lean v4.36.0 bridge modules + 253-family census).

Runs 100% offline in clean Ubuntu CI under both `pytest` and `python3 -m unittest` without
requiring external repository checkouts:
1. Parser and typed provenance graph unit tests (including balanced-parenthesis URLs such as `CAT(0)`).
2. Synthetic end-to-end fixture tests covering all 4 scope buckets (`MISSING_COMPARATOR_LINK`,
   `EXPLICIT_PROOF_PATH_DIVERGENCE`, `PARTIAL_PREPRINT_COVERAGE`, `FULL_STATED_SCOPE`), all 4
   evidence categories (`EXACT_IDENTIFIER`, `EXPLICIT_MARKDOWN_LINK`, `NORMALIZED_STEM_CANDIDATE`,
   `UNRESOLVED`), and `--scout-dir` / `--verify-committed` CLI execution.
3. Conservation-law and byte-for-byte Markdown rendering parity checks on the committed
   `census/openai_math_census_summary.json` and `census/OPENAI_MATH_253_FAMILY_CENSUS_REPORT.md`.
4. Static kernel-hygiene audits across all 10 `.lean` bridge modules (`0` `sorry`, `0` `admit`,
   `0` custom `axiom`, `0` `native_decide`, targeted `public import Mathlib.*` headers, `0`
   `Complex.log` calls in `OpenAISchanuelConditional.lean`, and exact `bridges.sha256` parity).
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from typing import Any, Dict, Tuple
import unittest

REPO_ROOT = Path(__file__).resolve().parents[1]
CENSUS_DIR = REPO_ROOT / "census"
sys.path.insert(0, str(CENSUS_DIR))

import openai_math_spec_census as census  # noqa: E402


EXPECTED_BRIDGE_MODULES: Tuple[str, ...] = (
    "AnthropicComplexityBridge.lean",
    "AnthropicISPBridge.lean",
    "AnthropicLatticeSpecBridge.lean",
    "AnthropicZeta23Bridge.lean",
    "CrossLabGRHBridge.lean",
    "HexagonDixmierJacobianPoissonBridge.lean",
    "HexagonSelbergGRHBoundaryBridge.lean",
    "LogRelaxOomBridge.lean",
    "MillenniumHodgeAndYMSpec.lean",
    "OpenAIBSDBridge.lean",
    "OpenAIErdosSpecBridges.lean",
    "OpenAISchanuelAndZetaBridge.lean",
    "OpenAISchanuelConditional.lean",
    "SernauAbcAndAlpogeFCBridge.lean",
    "Wave8DistributionAndFieldSpecBridge.lean",
)

SUMMARY_JSON_PATH = CENSUS_DIR / "openai_math_census_summary.json"
REPORT_MD_PATH = CENSUS_DIR / "OPENAI_MATH_253_FAMILY_CENSUS_REPORT.md"
CENSUS_SCRIPT_PATH = CENSUS_DIR / "openai_math_spec_census.py"
AUDIT_MD_PATH = REPO_ROOT / "FRONTIER_LABS_SPECIFICATION_AUDIT_DEC2026.md"
README_MD_PATH = REPO_ROOT / "README.md"
BRIDGES_SHA256_PATH = REPO_ROOT / "bridges.sha256"


def _strip_lean_comments(src: str) -> str:
    no_block = re.sub(r"/-.*?-/", "", src, flags=re.DOTALL)
    code_lines = [
        ln.split("--", 1)[0]
        for ln in no_block.splitlines()
        if not ln.strip().startswith("#print axioms")
    ]
    return "\n".join(code_lines)


class TestFrontierCensusAndBridges(unittest.TestCase):
    summary: Dict[str, Any]

    @classmethod
    def setUpClass(cls) -> None:
        assert SUMMARY_JSON_PATH.is_file(), f"Missing committed summary JSON: {SUMMARY_JSON_PATH}"
        cls.summary = json.loads(SUMMARY_JSON_PATH.read_text(encoding="utf-8"))

    # ------------------------------------------------------------------
    # 1. Parser & Typed Provenance Primitive Unit Tests
    # ------------------------------------------------------------------

    def test_parse_markdown_links_handles_balanced_parentheses_in_url(self) -> None:
        md = (
            "- [Sharp integral fillings in $\\mathrm{CAT}(0)$ spaces]"
            "(../../preprints/Sharp-integral-fillings-in-CAT(0)-spaces-September-23-2026/paper.pdf)\n"
            "- [Nested [bracket] label](../ComparatorChallenges/SharpCAT0Filling.lean#L10-L20)"
        )
        links = census.parse_markdown_links(md)
        self.assertEqual(len(links), 2)
        self.assertEqual(
            links[0][1],
            "../../preprints/Sharp-integral-fillings-in-CAT(0)-spaces-September-23-2026/paper.pdf",
        )
        self.assertEqual(
            census.extract_preprint_slug(links[0][1]),
            "Sharp-integral-fillings-in-CAT(0)-spaces-September-23-2026",
        )
        self.assertEqual(
            links[1],
            ("Nested [bracket] label", "../ComparatorChallenges/SharpCAT0Filling.lean#L10-L20"),
        )
        self.assertEqual(census.extract_comparator_relpath(links[1][1]), "SharpCAT0Filling.lean")

    def test_parse_markdown_links_handles_non_paper_pdf_filenames_and_github_urls(self) -> None:
        md = (
            "- [A](../../preprints/Slug-One/final.pdf)\n"
            "- [B](../../preprints/Slug-Two/manuscript.pdf)\n"
            "- [C](https://github.com/openai/math/blob/main/preprints/Slug-Three/paper.pdf)\n"
        )
        links = census.parse_markdown_links(md)
        slugs = [census.extract_preprint_slug(u) for _, u in links]
        self.assertEqual(slugs, ["Slug-One", "Slug-Two", "Slug-Three"])

    def test_provenance_edge_rejects_invalid_evidence_category(self) -> None:
        with self.assertRaisesRegex(ValueError, "Invalid evidence_category"):
            census.ProvenanceEdge(
                source="Document::001.md",
                target="Preprint::Foo",
                edge_type="Document->Preprint",
                evidence_category="FUZZY_GUESS",
                evidence_detail="invalid",
            )

    def test_camel_tokens_and_suffix_stripping_handle_conjecture_variants(self) -> None:
        self.assertEqual(
            census.strip_stem_suffixes("BealConjecture"),
            census.strip_stem_suffixes("Beal"),
        )
        self.assertEqual(
            census.strip_stem_suffixes("Brennanconjecture"),
            census.strip_stem_suffixes("Brennan"),
        )
        self.assertEqual(
            census.camel_tokens("ForcedNavierStokesComputation"),
            ("forced", "navier", "stokes", "computation"),
        )
        self.assertEqual(census.camel_tokens("EffectiveABC"), ("effective", "abc"))

    # ------------------------------------------------------------------
    # 2. Synthetic End-to-End Fixture & Standalone CLI Tests
    # ------------------------------------------------------------------

    def test_synthetic_census_covers_all_four_scope_buckets_and_all_four_evidence_categories(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp_root = Path(td)
            docs_dir = tmp_root / "openai_math" / "lean_docs"
            docs_dir.mkdir(parents=True)

            (docs_dir / "001.md").write_text(
                "# Synthetic Full Scope\n\n"
                "- [Paper A](../../preprints/Paper-A/paper.pdf)\n\n"
                "## Scope\n\nLean proves the main theorem of Paper A in full.\n\n"
                "## Comparator links\n\n"
                "| Result | Comparator statement |\n| --- | --- |\n"
                "| Main | [Schanuel.lean](../ComparatorChallenges/Schanuel.lean) |\n",
                encoding="utf-8",
            )
            (docs_dir / "002.md").write_text(
                "# Synthetic Divergent Proof\n\n"
                "- [Beal Paper](../../preprints/Beal-Paper/paper.pdf)\n"
                "- [Companion B](../../preprints/Companion-B/paper.pdf)\n"
                "- [Companion C](../../preprints/Companion-C/paper.pdf)\n\n"
                "## Scope\n\n"
                "The Lean proof of Beal's conjecture differs from the proof in the first paper, "
                "and the formalization does not cover the main results of the other two papers.\n\n"
                "## Comparator links\n\n"
                "| Result | Comparator statement |\n| --- | --- |\n"
                "| Beal | [Beal.lean](../ComparatorChallenges/Beal.lean) |\n",
                encoding="utf-8",
            )
            (docs_dir / "003.md").write_text(
                "# Synthetic Partial Multi-Paper\n\n"
                "- [Tensor Foundations](../../preprints/Tensor-Foundations/paper.pdf)\n"
                "- [Zeta Application](../../preprints/Zeta-Application/main.pdf)\n\n"
                "## Scope\n\n"
                "Lean proves the zeta application. The Comparator statements do not cover the "
                "papers' tensor foundations.\n\n"
                "## Comparator links\n\n"
                "| Result | Comparator statement |\n| --- | --- |\n"
                "| Zeta | [CustomZetaWidget.lean](../ComparatorChallenges/CustomZetaWidget.lean) |\n",
                encoding="utf-8",
            )
            (docs_dir / "004.md").write_text(
                "# Synthetic Missing Link\n\n"
                "- [Ghost Paper](../../preprints/Ghost-Paper/paper.pdf)\n\n"
                "## Scope\n\nLean proves the ghost statement.\n\n"
                "## Comparator links\n\n"
                "| Result | Comparator statement |\n| --- | --- |\n"
                "| Ghost | [NonExistentTarget.lean](../ComparatorChallenges/NonExistentTarget.lean) |\n",
                encoding="utf-8",
            )

            oai_json = tmp_root / "openai_math_tree.json"
            fc_json = tmp_root / "fc_tree.json"
            jsp_json = tmp_root / "jsp_tree.json"
            oai_json.write_text(
                json.dumps(
                    {
                        "sha": "1" * 40,
                        "truncated": False,
                        "tree": [
                            {"path": "lean/ComparatorChallenges/Schanuel.lean", "type": "blob"},
                            {"path": "lean/ComparatorChallenges/Beal.lean", "type": "blob"},
                            {"path": "lean/ComparatorChallenges/CustomZetaWidget.lean", "type": "blob"},
                            {"path": "lean/ComparatorChallenges/OrphanChallenge.lean", "type": "blob"},
                        ],
                    }
                ),
                encoding="utf-8",
            )
            fc_json.write_text(
                json.dumps(
                    {
                        "sha": "2" * 40,
                        "truncated": False,
                        "tree": [
                            {"path": "FormalConjectures/Wikipedia/Schanuel.lean", "type": "blob"},
                            {"path": "FormalConjectures/Wikipedia/BealConjecture.lean", "type": "blob"},
                        ],
                    }
                ),
                encoding="utf-8",
            )
            jsp_json.write_text(
                json.dumps(
                    {
                        "sha": "3" * 40,
                        "truncated": False,
                        "tree": [{"path": "problems/mathdb-pilot.json", "type": "blob"}],
                    }
                ),
                encoding="utf-8",
            )

            res = census.run_openai_math_census(
                docs_dir, oai_json, fc_json, jsp_json, round2_dir=None
            )
            by_id = {f["doc_id"]: f for f in res["families"]}
            self.assertEqual(by_id["001.md"]["scope_classification"], "FULL_STATED_SCOPE")
            self.assertEqual(
                by_id["002.md"]["scope_classification"], "EXPLICIT_PROOF_PATH_DIVERGENCE"
            )
            self.assertEqual(by_id["002.md"]["uncovered_preprint_count"], 2)
            self.assertEqual(by_id["003.md"]["scope_classification"], "PARTIAL_PREPRINT_COVERAGE")
            self.assertEqual(by_id["003.md"]["uncovered_preprint_count"], 1)
            self.assertEqual(by_id["004.md"]["scope_classification"], "MISSING_COMPARATOR_LINK")
            self.assertEqual(
                res["snapshot_counts"]["orphan_comparator_target_names"], ["OrphanChallenge.lean"]
            )
            ev_totals = res["provenance_graph_summary"]["evidence_category_totals"]
            for cat in census.EVIDENCE_CATEGORIES:
                self.assertGreaterEqual(ev_totals[cat], 1)

            # Verify `--scout-dir` CLI execution against synthetic directory
            out_json = tmp_root / "out_summary.json"
            out_md = tmp_root / "out_report.md"
            proc = subprocess.run(
                [
                    sys.executable,
                    str(CENSUS_SCRIPT_PATH),
                    "--scout-dir",
                    str(tmp_root),
                    "--output-json",
                    str(out_json),
                    "--output-report-md",
                    str(out_md),
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, msg=proc.stderr)
            verified = census.verify_committed_census_artifacts(out_json, out_md)
            self.assertEqual(verified["snapshot_counts"]["formalized_family_docs"], 4)

    def test_cli_help_and_default_offline_verification_succeed(self) -> None:
        help_proc = subprocess.run(
            [sys.executable, str(CENSUS_SCRIPT_PATH), "--help"],
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(help_proc.returncode, 0, msg=help_proc.stderr)
        self.assertIn("--scout-dir", help_proc.stdout)
        self.assertIn("--verify-committed", help_proc.stdout)

        verify_proc = subprocess.run(
            [sys.executable, str(CENSUS_SCRIPT_PATH), "--verify-committed"],
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(verify_proc.returncode, 0, msg=verify_proc.stderr)
        self.assertIn("Verified committed census artifacts: 254 docs", verify_proc.stdout)

    # ------------------------------------------------------------------
    # 3. Committed 254-Family Census JSON & Markdown Parity Tests
    # ------------------------------------------------------------------

    def test_committed_snapshot_sha256_digests_are_valid_hex64(self) -> None:
        dig = self.summary["snapshot_digests"]
        hex64 = re.compile(r"^[0-9a-f]{64}$")
        for key in (
            "openai_math_tree_json_sha256",
            "fc_tree_json_sha256",
            "jsp_tree_json_sha256",
            "openai_lean_docs_manifest_sha256",
        ):
            self.assertRegex(dig[key], hex64)

    def test_committed_scope_classifications_partition_all_254_formalized_families(self) -> None:
        n_docs = self.summary["snapshot_counts"]["formalized_family_docs"]
        self.assertEqual(n_docs, 254)
        self.assertEqual(len(self.summary["families"]), n_docs)
        sc_counts = self.summary["scope_classification_counts"]
        self.assertEqual(set(sc_counts.keys()), set(census.SCOPE_CLASSIFICATIONS))
        self.assertEqual(sum(sc_counts.values()), n_docs)
        self.assertEqual(sc_counts["EXPLICIT_PROOF_PATH_DIVERGENCE"], 2)
        self.assertEqual(sc_counts["PARTIAL_PREPRINT_COVERAGE"], 37)
        self.assertEqual(sc_counts["FULL_STATED_SCOPE"], 215)
        self.assertEqual(sc_counts["MISSING_COMPARATOR_LINK"], 0)

    def test_committed_comparator_722_file_decomposition_conservation_law(self) -> None:
        cnt = self.summary["snapshot_counts"]
        self.assertEqual(cnt["comparator_challenge_lean_files_total"], 722)
        self.assertEqual(cnt["comparator_top_level_lean_files"], 462)
        self.assertEqual(cnt["comparator_subdir_lean_files"], 260)
        self.assertEqual(
            cnt["comparator_top_level_lean_files"] + cnt["comparator_subdir_lean_files"],
            cnt["comparator_challenge_lean_files_total"],
        )
        self.assertEqual(
            cnt["comparator_targets_linked_from_docs"]
            + cnt["orphan_comparator_targets_unlinked_in_docs"],
            cnt["comparator_logical_challenge_targets"],
        )
        self.assertEqual(
            cnt["orphan_comparator_target_names"],
            ["MatrixFields.lean", "SmoothPoincareClearing.lean", "YamabeFamily.lean"],
        )

    def test_committed_preprint_coverage_conservation_laws(self) -> None:
        pca = self.summary["preprint_coverage_accounting"]
        self.assertEqual(
            pca["edge_level_covered_preprints"]
            + pca["edge_level_partially_covered_preprints"]
            + pca["edge_level_uncovered_companion_preprints"],
            pca["unique_doc_preprint_edges"],
        )
        self.assertEqual(
            pca["unique_covered_preprints"]
            + pca["unique_partially_covered_preprints"]
            + pca["unique_uncovered_companion_preprints"],
            pca["unique_preprints_across_formalized_families"],
        )
        self.assertEqual(pca["unique_uncovered_companion_preprints"], 12)

    def test_every_provenance_edge_has_valid_evidence_category(self) -> None:
        edges = self.summary["provenance_edges"]
        self.assertEqual(len(edges), self.summary["provenance_graph_summary"]["total_edges"])
        for edge in edges:
            self.assertIn(edge["evidence_category"], census.EVIDENCE_CATEGORIES)
            self.assertIn("::", edge["source"])
            self.assertIn("::", edge["target"])

    def test_explicit_proof_path_divergence_captures_381_and_385_verbatim(self) -> None:
        div_fams = {
            f["doc_id"]: f
            for f in self.summary["families"]
            if f["scope_classification"] == "EXPLICIT_PROOF_PATH_DIVERGENCE"
        }
        self.assertEqual(set(div_fams.keys()), {"381.md", "385.md"})
        self.assertTrue(
            any(
                "differs from the arguments in the accompanying papers" in q
                for q in div_fams["381.md"]["proof_divergence_quotes"]
            )
        )
        self.assertTrue(
            any(
                "differs from the proof in the first paper" in q
                for q in div_fams["385.md"]["proof_divergence_quotes"]
            )
        )

    def test_family_382_and_385_uncovered_companion_preprints_extracted(self) -> None:
        by_id = {f["doc_id"]: f for f in self.summary["families"]}
        f382_uncov = {
            p["slug"]
            for p in by_id["382.md"]["preprints"]
            if p["coverage_status"] == "UNCOVERED_COMPANION_PREPRINT"
        }
        self.assertIn(
            "The-Mumford-Tate-conjecture-for-abelian-varieties-December-11-2026", f382_uncov
        )
        self.assertIn(
            "Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026", f382_uncov
        )

        f385_uncov = {
            p["slug"]
            for p in by_id["385.md"]["preprints"]
            if p["coverage_status"] == "UNCOVERED_COMPANION_PREPRINT"
        }
        self.assertIn(
            "The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026",
            f385_uncov,
        )
        self.assertEqual(by_id["385.md"]["uncovered_preprint_count"], 3)

    def test_family_337_parenthesized_cat0_preprint_slug_preserved(self) -> None:
        by_id = {f["doc_id"]: f for f in self.summary["families"]}
        slugs_337 = [p["slug"] for p in by_id["337.md"]["preprints"]]
        self.assertEqual(
            slugs_337, ["Sharp-integral-fillings-in-CAT(0)-spaces-September-23-2026"]
        )

    def test_formal_conjectures_exact_and_stem_bridges_present(self) -> None:
        fc_edges = [
            e
            for e in self.summary["provenance_edges"]
            if e["edge_type"] == "ComparatorChallenge->FormalConjectureCandidate"
        ]
        exact_pairs = {
            (e["source"], e["target"])
            for e in fc_edges
            if e["evidence_category"] == "EXACT_IDENTIFIER"
        }
        stem_pairs = {
            (e["source"], e["target"])
            for e in fc_edges
            if e["evidence_category"] == "NORMALIZED_STEM_CANDIDATE"
        }
        self.assertIn(
            (
                "ComparatorChallenge::Schanuel.lean",
                "FormalConjectureCandidate::FormalConjectures/Wikipedia/Schanuel.lean",
            ),
            exact_pairs,
        )
        self.assertIn(
            (
                "ComparatorChallenge::BSD.lean",
                "FormalConjectureCandidate::FormalConjectures/Millennium/BSD.lean",
            ),
            exact_pairs,
        )
        self.assertIn(
            (
                "ComparatorChallenge::Beal.lean",
                "FormalConjectureCandidate::FormalConjectures/Wikipedia/BealConjecture.lean",
            ),
            stem_pairs,
        )
        self.assertIn(
            (
                "ComparatorChallenge::FunctionFieldBSD.lean",
                "FormalConjectureCandidate::FormalConjectures/Millennium/BSD.lean",
            ),
            stem_pairs,
        )

    def test_census_markdown_report_byte_for_byte_parity_with_committed_json(self) -> None:
        self.assertTrue(REPORT_MD_PATH.is_file())
        committed_md = REPORT_MD_PATH.read_text(encoding="utf-8")
        rendered_md = census.render_census_markdown_report(self.summary)
        self.assertEqual(rendered_md, committed_md)

    # ------------------------------------------------------------------
    # 4. All 5 Lean v4.36.0 Bridge Modules, Checksums & Audit Hygiene
    # ------------------------------------------------------------------

    def test_lean_toolchain_lakefile_and_manifest_register_all_five_bridges(self) -> None:
        toolchain = (REPO_ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
        self.assertEqual(toolchain, "leanprover/lean4:v4.36.0")

        lakefile = (REPO_ROOT / "lakefile.toml").read_text(encoding="utf-8")
        self.assertIn('rev = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"', lakefile)
        self.assertIn("autoImplicit = false", lakefile)
        for fname in EXPECTED_BRIDGE_MODULES:
            mod_name = Path(fname).stem
            self.assertIn(f'"{mod_name}"', lakefile)
            self.assertIn(f'name = "{mod_name}"', lakefile)

        manifest = json.loads((REPO_ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
        mathlib_pkgs = [p for p in manifest["packages"] if p["name"] == "mathlib"]
        self.assertEqual(len(mathlib_pkgs), 1)
        self.assertEqual(mathlib_pkgs[0]["rev"], "fc4f59e577feb1a4956671bc04ac18aaaf8cd842")

    def test_all_five_lean_bridge_modules_use_targeted_mathlib_imports(self) -> None:
        actual_lean_files = tuple(sorted(p.name for p in REPO_ROOT.glob("*.lean")))
        self.assertEqual(actual_lean_files, EXPECTED_BRIDGE_MODULES)
        for fname in EXPECTED_BRIDGE_MODULES:
            src = (REPO_ROOT / fname).read_text(encoding="utf-8")
            self.assertTrue(src.startswith("module\n"), msg=f"{fname} must start with `module`")
            self.assertIsNone(
                re.search(r"^\s*(?:public\s+)?import\s+Mathlib\s*$", src, flags=re.MULTILINE),
                msg=f"{fname} must not use monolithic `import Mathlib`",
            )
            public_imports = re.findall(
                r"^public import (Mathlib\.[A-Za-z0-9_.]+)$", src, flags=re.MULTILINE
            )
            self.assertGreaterEqual(len(public_imports), 3, msg=fname)

    def test_all_five_lean_bridge_modules_have_zero_sorry_zero_axiom_zero_native_decide(
        self,
    ) -> None:
        for fname in EXPECTED_BRIDGE_MODULES:
            src = (REPO_ROOT / fname).read_text(encoding="utf-8")
            code_only = _strip_lean_comments(src)
            self.assertIsNone(re.search(r"\bsorry\b", code_only), msg=f"sorry in {fname}")
            self.assertIsNone(re.search(r"\badmit\b", code_only), msg=f"admit in {fname}")
            self.assertIsNone(
                re.search(r"^\s*axiom\b", code_only, flags=re.MULTILINE),
                msg=f"custom axiom in {fname}",
            )
            self.assertIsNone(
                re.search(r"\bnative_decide\b", code_only), msg=f"native_decide in {fname}"
            )

    def test_openai_schanuel_conditional_avoids_complex_log_and_exports_rank_cascade(self) -> None:
        src = (REPO_ROOT / "OpenAISchanuelConditional.lean").read_text(encoding="utf-8")
        code_only = _strip_lean_comments(src)
        self.assertNotIn("Complex.log", code_only)
        self.assertIn("def SchanuelStatement : Prop :=", src)

        required_theorems = (
            "schanuel_preimage_not_all_isAlgebraic_over",
            "schanuel_imp_algInd_e_pi",
            "schanuel_imp_exp_add_pi_transcendental",
            "schanuel_imp_exp_mul_pi_transcendental",
            "schanuel_imp_irrational_e_plus_pi",
            "schanuel_imp_irrational_e_times_pi",
            "schanuel_imp_rlog_two_transcendental",
            "schanuel_imp_algInd_e_rlog_two",
            "schanuel_imp_two_pow_e_transcendental",
            "schanuel_imp_irrational_two_pow_e",
            "schanuel_imp_four_exponentials_conjecture",
            "schanuel_imp_four_exponentials",
            "schanuel_imp_two_pow_three_pow_transcendental",
        )
        for thm in required_theorems:
            self.assertRegex(src, re.compile(rf"^\s*theorem\s+{thm}\b", flags=re.MULTILINE))
            self.assertIn(f"#print axioms OpenAISchanuelConditional.{thm}", src)

        for thm in (
            "schanuel_imp_algInd_e_pi",
            "schanuel_imp_algInd_e_rlog_two",
            "schanuel_imp_two_pow_e_transcendental",
            "schanuel_imp_four_exponentials_conjecture",
            "schanuel_imp_four_exponentials",
        ):
            self.assertRegex(src, re.compile(rf"theorem\s+{thm}\s*\([^)]*SchanuelStatement\)"))

    def test_anthropic_complexity_bridge_exports_wordram_quantifier_duality_and_collapse(
        self,
    ) -> None:
        src = (REPO_ROOT / "AnthropicComplexityBridge.lean").read_text(encoding="utf-8")
        required_theorems = (
            ("AnthropicVpVnp", "vp_eq_textbookVP"),
            ("AnthropicVpVnp", "separationClosure_imp_separation"),
            ("AnthropicETH", "ethIsFalse_iff_forall_pos_inTime"),
            ("AnthropicETH", "dedup_isKCNF_and_satisfiable"),
            ("AnthropicWordRAM", "wordRam_unit_cost_mul_arbitrary_width"),
            ("AnthropicWordRAM", "solvedInTime_imp_solvedInExactLogWidth"),
            ("AnthropicWordRAM", "solvedInTime_imp_wordBoundedStaticAddresses"),
            ("AnthropicWordRAM", "subsetSum_twoComplement_wrap_iff"),
            ("AnthropicWordRAM", "binarySubsetSum_yes_iff_exists_mask"),
            ("AnthropicWordRAM", "binarySubsetSum_solvedInTimeExistsW"),
        )
        for ns, thm in required_theorems:
            self.assertRegex(src, re.compile(rf"^\s*theorem\s+{thm}\b", flags=re.MULTILINE))
            self.assertIn(f"#print axioms {ns}.{thm}", src)

    def test_openai_bsd_bridge_exports_strong_residual_vacuity_and_millennium_theorems(
        self,
    ) -> None:
        src = (REPO_ROOT / "OpenAIBSDBridge.lean").read_text(encoding="utf-8")
        required_theorems = (
            "hasAnalyticContinuation_imp_hasMeromorphicContinuation",
            "unpinned_existential_L_vacuous_witness",
            "hasMeromorphicContinuation_unique",
            "hasMeromorphicContinuation_order_and_trailingCoeff_eq",
            "weakBSD_imp_exists_hasMeromorphicContinuation",
            "strongBSDWith_iff_leadingCoefficientResidual_of_weakBSD_of_finiteSha",
            "weakBSD_tendsto_trailingCoeff_and_ne_zero",
            "cardinal_rank_nat_imp_finrank_eq",
            "picard_nontrivial_of_nonCoboundary_pair",
            "picard_punit_collapse_iff_all_coboundary",
            "adic_punit_vacuity_when_levels_zero",
            "adic_nontrivial_of_compatible_nonzero_thread",
            "hodge_generator_two_spans_over_rat",
            "hodge_empty_cycles_refutes_nontrivial_filtration",
            "hodgeSpan_of_cycles_le_and_finrank_eq",
            "not_spectralMassGapWitness_on_oneDim_vacuum",
            "variational_subspace_gap_100_falsified_by_hidden_mode",
        )
        for thm in required_theorems:
            self.assertRegex(src, re.compile(rf"^\s*theorem\s+{thm}\b", flags=re.MULTILINE))
            self.assertIn(f"#print axioms OpenAIBSDBridge.{thm}", src)

    def test_anthropic_lattice_spec_bridge_exports_pqc_obligations(self) -> None:
        src = (REPO_ROOT / "AnthropicLatticeSpecBridge.lean").read_text(encoding="utf-8")
        required_theorems = (
            "ring_degree_gap_factor_2_pow_21",
            "nist_suite_non_instantiation",
            "vacuous_probability_upper_bound",
            "post_truncation_cast_loses_sign_witness",
            "truncatedAdvantage_vacuous_below_any_nonneg_eps",
            "postselected_strict_drop_not_unit_norm",
            "mlkem_cyclotomic_ring_not_isDomain",
        )
        for thm in required_theorems:
            self.assertRegex(src, re.compile(rf"^\s*theorem\s+{thm}\b", flags=re.MULTILINE))
            self.assertIn(f"#print axioms AnthropicLatticeSpec.{thm}", src)

    def test_cross_lab_grh_bridge_exports_equivalences_and_non_vacuity_witnesses(self) -> None:
        src = (REPO_ROOT / "CrossLabGRHBridge.lean").read_text(encoding="utf-8")
        required_defs = (
            "FCTrivialZeros",
            "SernauHalfPlaneGRH",
            "SernauPaperLibStripAllGRH",
            "SernauStripPrimitiveGRH",
            "FormalConjecturesFullPlaneGRH",
            "CompletedLFunctionGRH",
            "LiCayleyUnitDiskGRH",
            "FCIsDedekindZeta",
            "FCExtendedRiemannHypothesis",
            "AlpogeNumberFieldERH",
            "OpenAINumberFieldERH",
            "liCayley",
            "finiteLiSum",
            "DirichletStripRH",
            "HasAbelianDirichletFactorization",
            "CyclotomicArtinFactorizationHypothesis",
        )
        for dfn in required_defs:
            self.assertRegex(
                src, re.compile(rf"^\s*(?:noncomputable\s+)?def\s+{dfn}\b", flags=re.MULTILINE)
            )

        required_theorems = (
            "imprimitive_eulerFactor_ne_zero_of_re_pos",
            "LFunction_eq_zero_iff_primitiveCharacter",
            "trivialZeros_iff_LFunction_eq_zero_of_re_nonpos",
            "sernauStripPrimitive_iff_sernauPaperLibStripAll",
            "sernauHalfPlane_iff_sernauStripPrimitive",
            "sernauHalfPlane_iff_sernauPaperLibStripAll",
            "formalConjecturesFullPlane_iff_sernauStripPrimitive",
            "formalConjecturesFullPlane_iff_sernauPaperLibStripAll",
            "completedLFunctionGRH_iff_sernauStripPrimitive",
            "fc_grh_omitted_pole_guard_refuted_under_zero_pole_update",
            "natCard_ideal_ringOfIntegers_rat_absNorm_eq_one",
            "dedekindZeta_rat_eq_LSeries_one",
            "fcIsDedekindZeta_rat_riemannZeta",
            "not_exists_entire_dedekindZeta_continuation",
            "openai_erh_imp_fc_erh",
            "alpoge_erh_imp_fc_erh",
            "fcExtendedRiemannHypothesis_rat_iff_riemannHypothesis",
            "alpogeNumberFieldERH_rat_iff_riemannHypothesis",
            "openaiNumberFieldERH_rat_iff_riemannHypothesis",
            "formalConjecturesFullPlaneGRH_imp_riemannHypothesis",
            "star_inv_dirichletCharacter_apply",
            "LSeries_conj_inv_eq",
            "LFunction_conj_inv_eq",
            "primitive_LFunction_zero_iff_one_sub_conj",
            "liCayley_one_sub_conj",
            "norm_liCayley_eq_one_iff_re_eq_half",
            "one_lt_norm_liCayley_iff_re_lt_half",
            "norm_liCayley_lt_one_iff_half_lt_re",
            "exists_supercritical_liCayley_zero_of_ne_half",
            "sernauStripPrimitiveGRH_iff_liCayley_unitDisk",
            "exists_fcIsDedekindZeta_of_abelianFactorization",
            "fcExtendedRiemannHypothesis_iff_of_abelianFactorization",
            "alpogeNumberFieldERH_iff_of_abelianFactorization",
            "openaiNumberFieldERH_iff_of_abelianFactorization",
            "cyclotomicFC_ERH_iff_formalConjecturesFullPlaneGRH",
            "cyclotomicAlpoge_ERH_iff_formalConjecturesFullPlaneGRH",
            "cyclotomicOpenAI_ERH_iff_formalConjecturesFullPlaneGRH",
            "crossLabDirichletGRH_tfae",
            "exists_gt_forall_unitCircle_pow_re_gt_half",
            "finiteLiSum_nonneg_of_all_re_eq_half",
            "primitive_LFunction_finite_zeroSet_re_eq_half_iff_liSum_eventually_nonneg",
        )
        for thm in required_theorems:
            self.assertRegex(src, re.compile(rf"^\s*theorem\s+{thm}\b", flags=re.MULTILINE))
            self.assertIn(f"#print axioms CrossLabGRHBridge.{thm}", src)

    def test_hexagon_selberg_grh_boundary_bridge_exports_eta_negativity_and_boundary_theorems(
        self,
    ) -> None:
        src = (REPO_ROOT / "HexagonSelbergGRHBoundaryBridge.lean").read_text(encoding="utf-8")
        self.assertIn("public import CrossLabGRHBridge", src)
        self.assertIn("structure SelbergClassWitness (F : ℂ → ℂ) : Type where", src)
        for dfn in (
            "dirichletEtaPairTerm",
            "dirichletEta",
            "primitiveDirichletSelbergWitness",
            "riemannZetaSelbergWitness",
            "zetaPow25SelbergWitness",
            "SelbergClassGRHAtDegree",
            "FullSelbergClassGRH",
            "IsHexagonSelberg25Counterexample",
            "HexagonSelberg25Theorem",
            "AgreesOnRightHalfPlaneWithDirichletProduct",
        ):
            self.assertRegex(
                src, re.compile(rf"^\s*(?:noncomputable\s+)?def\s+{dfn}\b", flags=re.MULTILINE)
            )

        required_theorems = (
            ("HexagonSelbergGRHBoundaryBridge", "dirichletEta_differentiable"),
            ("HexagonSelbergGRHBoundaryBridge", "hasSum_dirichletEtaPairTerm_of_one_lt_re"),
            ("HexagonSelbergGRHBoundaryBridge", "dirichletEta_eq_one_sub_two_cpow_mul_riemannZeta"),
            ("HexagonSelbergGRHBoundaryBridge", "dirichletEta_eq_paired_tsum_of_re_pos"),
            ("HexagonSelbergGRHBoundaryBridge", "riemannZeta_im_eq_zero_and_re_neg_of_mem_Ioo"),
            ("HexagonSelbergGRHBoundaryBridge", "riemannZeta_half_re_neg"),
            ("HexagonSelbergGRHBoundaryBridge", "riemannZeta_ne_zero_of_mem_Ioo"),
            ("HexagonSelbergGRHBoundaryBridge", "im_ne_zero_of_riemannZeta_eq_zero_in_strip"),
            ("HexagonSelbergGRHBoundaryBridge", "hardyZ_zero_neg"),
            ("HexagonSelbergGRHBoundaryBridge", "exists_criticalLine_zero_of_hardyZ_pos"),
            ("HexagonSelbergGRHBoundaryBridge", "card_divisors_le_const_mul_rpow"),
            ("HexagonSelbergGRHBoundaryBridge.SelbergClassWitness", "differentiableOn_compl_one"),
            ("HexagonSelbergGRHBoundaryBridge.SelbergClassWitness", "abscissaOfAbsConv_lt_top"),
            ("HexagonSelbergGRHBoundaryBridge.SelbergClassWitness", "coeff_unique"),
            ("HexagonSelbergGRHBoundaryBridge.SelbergClassWitness", "selbergDegree_one"),
            ("HexagonSelbergGRHBoundaryBridge.SelbergClassWitness", "selbergDegree_mul"),
            ("HexagonSelbergGRHBoundaryBridge.SelbergClassWitness", "selbergDegree_pow"),
            (
                "HexagonSelbergGRHBoundaryBridge",
                "primitive_dirichlet_selfConjugate_functionalEq",
            ),
            ("HexagonSelbergGRHBoundaryBridge", "selbergDegree_primitiveDirichlet"),
            ("HexagonSelbergGRHBoundaryBridge", "selbergDegree_riemannZeta"),
            ("HexagonSelbergGRHBoundaryBridge", "zetaPow25_mem_selbergClass_deg25"),
            (
                "HexagonSelbergGRHBoundaryBridge",
                "not_riemannHypothesis_imp_zetaPow25_nonreal_offline_pair",
            ),
            ("HexagonSelbergGRHBoundaryBridge", "not_riemannHypothesis_imp_hexagonSelberg25Theorem"),
            ("HexagonSelbergGRHBoundaryBridge", "hexagonSelberg25Case2_imp_unconditional"),
            ("HexagonSelbergGRHBoundaryBridge", "hexagonSelberg25Theorem_imp_not_selbergClassGRH"),
            (
                "HexagonSelbergGRHBoundaryBridge",
                "selbergClassGRHAtDegree_one_imp_all_crossLab_dirichletGRH",
            ),
            (
                "HexagonSelbergGRHBoundaryBridge",
                "dirichletGRH_and_selbergOffLineZero_imp_not_dirichletProduct",
            ),
            (
                "HexagonSelbergGRHBoundaryBridge",
                "dirichletGRH_and_hexagonSelberg25_imp_not_dirichletProduct",
            ),
        )
        for ns, thm in required_theorems:
            self.assertRegex(src, re.compile(rf"^\s*theorem\s+{thm}\b", flags=re.MULTILINE))
            self.assertIn(f"#print axioms {ns}.{thm}", src)

    def test_openai_bsd_bridge_exports_strong_residual_vacuity_and_millennium_theorems(
        self,
    ) -> None:
        src = (REPO_ROOT / "OpenAIBSDBridge.lean").read_text(encoding="utf-8")
        required_theorems = (
            "hasAnalyticContinuation_imp_hasMeromorphicContinuation",
            "unpinned_existential_L_vacuous_witness",
            "hasMeromorphicContinuation_unique",
            "hasMeromorphicContinuation_order_and_trailingCoeff_eq",
            "weakBSD_imp_exists_hasMeromorphicContinuation",
            "strongBSDWith_iff_leadingCoefficientResidual_of_weakBSD_of_finiteSha",
            "weakBSD_tendsto_trailingCoeff_and_ne_zero",
            "cardinal_rank_nat_imp_finrank_eq",
            "picard_nontrivial_of_nonCoboundary_pair",
            "picard_punit_collapse_iff_all_coboundary",
            "adic_punit_vacuity_when_levels_zero",
            "adic_nontrivial_of_compatible_nonzero_thread",
            "hodge_generator_two_spans_over_rat",
            "hodge_empty_cycles_refutes_nontrivial_filtration",
            "hodgeSpan_of_cycles_le_and_finrank_eq",
            "not_spectralMassGapWitness_on_oneDim_vacuum",
            "variational_subspace_gap_100_falsified_by_hidden_mode",
        )
        for thm in required_theorems:
            self.assertRegex(src, re.compile(rf"^\s*theorem\s+{thm}\b", flags=re.MULTILINE))
            self.assertIn(f"#print axioms OpenAIBSDBridge.{thm}", src)

    def test_hexagon_dixmier_jacobian_poisson_bridge_exports_cotangent_and_obstruction_theorems(
        self,
    ) -> None:
        src = (REPO_ROOT / "HexagonDixmierJacobianPoissonBridge.lean").read_text(encoding="utf-8")
        self.assertIn("def WeylAlgebra (R : Type*) [CommRing R] (σ : Type*) : Type _ :=", src)
        self.assertIn("def DixmierConjectureFor (K : Type*) [Field K] [CharZero K] (n : ℕ) : Prop :=", src)
        self.assertIn("def JacobianConjectureFor (K : Type*) [CommRing K] (n : ℕ) : Prop :=", src)
        self.assertIn("def PoissonConjectureFor (K : Type*) [Field K] [CharZero K] (n : ℕ) : Prop :=", src)
        self.assertIn(
            "def CotangentWeylConjectureFor (K : Type*) [Field K] [CharZero K] (n : ℕ) : Prop :=",
            src,
        )
        self.assertIn(
            "def InlBaseCotangentWeylConjectureFor (K : Type*) [Field K] [CharZero K] (n : ℕ) : Prop :=",
            src,
        )
        self.assertIn("noncomputable def weylFourierEquiv", src)
        self.assertIn("#print axioms HexagonDixmierJacobianPoissonBridge.weylFourierEquiv", src)
        required_theorems = (
            ("HexagonDixmierJacobianPoissonBridge", "weylAlgebra_nontrivial"),
            ("HexagonDixmierJacobianPoissonBridge", "not_exists_ringHom_to_nontrivial_commRing"),
            ("HexagonDixmierJacobianPoissonBridge", "weylAlgebra_not_commutative"),
            ("HexagonDixmierJacobianPoissonBridge", "positionAlgHom_injective"),
            ("HexagonDixmierJacobianPoissonBridge", "momentumAlgHom_injective"),
            ("HexagonDixmierJacobianPoissonBridge", "comm_inl_positionAlgHom"),
            ("HexagonDixmierJacobianPoissonBridge", "pderiv_aeval"),
            ("HexagonDixmierJacobianPoissonBridge", "jacobianMatrix_comp"),
            ("HexagonDixmierJacobianPoissonBridge", "jacobianDet_comp"),
            ("HexagonDixmierJacobianPoissonBridge", "polyAuto_imp_jacobianDet_eq_C_unit"),
            ("HexagonDixmierJacobianPoissonBridge", "bijective_of_surjective_ringEndo"),
            ("HexagonDixmierJacobianPoissonBridge", "bijective_of_surjective_mvPolyAlgEndo"),
            ("HexagonDixmierJacobianPoissonBridge", "jacobianConjectureFor_mono"),
            ("HexagonDixmierJacobianPoissonBridge", "jacobianConjectureFor_one"),
            ("HexagonDixmierJacobianPoissonBridge", "not_jacobianConjectureFor_one_zmod2"),
            ("HexagonDixmierJacobianPoissonBridge", "poissonBracket_jacobi"),
            ("HexagonDixmierJacobianPoissonBridge", "isPoissonEndo_iff_generators"),
            ("HexagonDixmierJacobianPoissonBridge", "dualVectorField_comm_coeff_eq"),
            (
                "HexagonDixmierJacobianPoissonBridge",
                "schrodingerRep_weylCotangentLift_intertwine",
            ),
            (
                "HexagonDixmierJacobianPoissonBridge",
                "dixmierConjectureFor_imp_jacobianConjectureFor",
            ),
            ("HexagonDixmierJacobianPoissonBridge", "poissonCotangentLift_isPoissonEndo"),
            (
                "HexagonDixmierJacobianPoissonBridge",
                "poissonConjectureFor_imp_jacobianConjectureFor",
            ),
            (
                "HexagonDixmierJacobianPoissonBridge",
                "not_jc3_imp_not_dixmier_and_not_poisson_ge_three",
            ),
            (
                "HexagonDixmierJacobianPoissonBridge",
                "cotangentLinearMomentumWeylEndo_imp_jacobian_right_inv",
            ),
            (
                "HexagonDixmierJacobianPoissonBridge",
                "cotangentWeylConjectureFor_iff_jacobianConjectureFor",
            ),
            ("HexagonDixmierJacobianPoissonBridge", "cotangentWeylConjectureFor_one"),
            (
                "HexagonDixmierJacobianPoissonBridge",
                "planarJC2_and_not_dixmier2_imp_no_cotangent_counterexample",
            ),
            (
                "HexagonDixmierJacobianPoissonBridge",
                "isInlBaseCotangent_iff_fourierConj_isCotangent",
            ),
            (
                "HexagonDixmierJacobianPoissonBridge",
                "inlBaseCotangentWeylConjectureFor_iff_jacobianConjectureFor",
            ),
            (
                "HexagonDixmierJacobianPoissonBridge",
                "planarJC2_and_not_dixmier2_imp_no_inlBase_cotangent_counterexample",
            ),
        )
        for ns, thm in required_theorems:
            self.assertRegex(src, re.compile(rf"^\s*theorem\s+{thm}\b", flags=re.MULTILINE))
            self.assertIn(f"#print axioms {ns}.{thm}", src)

    def test_openai_bsd_bridge_exports_strong_residual_vacuity_and_millennium_theorems(
        self,
    ) -> None:
        src = (REPO_ROOT / "OpenAIBSDBridge.lean").read_text(encoding="utf-8")
        required_theorems = (
            "hasAnalyticContinuation_imp_hasMeromorphicContinuation",
            "unpinned_existential_L_vacuous_witness",
            "hasMeromorphicContinuation_unique",
            "hasMeromorphicContinuation_order_and_trailingCoeff_eq",
            "weakBSD_imp_exists_hasMeromorphicContinuation",
            "strongBSDWith_iff_leadingCoefficientResidual_of_weakBSD_of_finiteSha",
            "weakBSD_tendsto_trailingCoeff_and_ne_zero",
            "cardinal_rank_nat_imp_finrank_eq",
            "picard_nontrivial_of_nonCoboundary_pair",
            "picard_punit_collapse_iff_all_coboundary",
            "adic_punit_vacuity_when_levels_zero",
            "adic_nontrivial_of_compatible_nonzero_thread",
            "hodge_generator_two_spans_over_rat",
            "hodge_empty_cycles_refutes_nontrivial_filtration",
            "hodgeSpan_of_cycles_le_and_finrank_eq",
            "not_spectralMassGapWitness_on_oneDim_vacuum",
            "variational_subspace_gap_100_falsified_by_hidden_mode",
        )
        for thm in required_theorems:
            self.assertRegex(src, re.compile(rf"^\s*theorem\s+{thm}\b", flags=re.MULTILINE))
            self.assertIn(f"#print axioms OpenAIBSDBridge.{thm}", src)

    def test_openai_erdos_spec_bridges_exports_all_six_problem_theorems(self) -> None:
        src = (REPO_ROOT / "OpenAIErdosSpecBridges.lean").read_text(encoding="utf-8")
        self.assertIn("def abcFactorialCutoff (K D : ℕ) : ℕ :=", src)
        self.assertIn("abbrev brocardAbcExplicitCutoff : ℕ :=", src)
        required_theorems = (
            ("BrocardConditionalBridge", "positive_sq_is_powerful"),
            ("BrocardConditionalBridge", "finite_brocard_solutions_of_erdos936"),
            ("BrocardConditionalBridge", "not_powerful_factorial_add_one_of_ge_cutoff"),
            ("BrocardConditionalBridge", "not_brocard_square_of_ge_cutoff"),
            ("BrocardConditionalBridge", "finite_brocard_solutions_of_abc"),
            ("Erdos508Bridge", "oai_complex_coloring_iff_plane_coloring"),
            ("Erdos508Bridge", "oai_plane_coloring_iff_unitDistanceGraph_colorable"),
            ("Erdos508Bridge", "fc_hadwigerNelsonAtLeastSix_of_oai"),
            ("Erdos508Bridge", "fc_hadwigerNelsonAtMostSeven_of_oai"),
            ("Erdos508Bridge", "fc_hadwigerNelson_six_or_seven_of_oai"),
            ("Erdos3Bridge", "summable_oaiReciprocalTerm_iff_fc_subtype"),
            ("Erdos3Bridge", "oai_erdosReciprocal_iff_fc_erdos3"),
            ("Erdos3Bridge", "fc_erdos3_variants_three_of_oai"),
            ("Erdos120Bridge", "dyadicGeometricSet_infinite"),
            ("Erdos120Bridge", "fc_erdos120For_dyadicGeometricSet_of_oai"),
            ("Erdos120Bridge", "fc_erdos120_general_imp_dyadic"),
            ("Erdos416Bridge", "oaiV_eq_fcV"),
            ("Erdos416Bridge", "fc_erdos416_regularly_varying_of_oai"),
            ("Erdos416Bridge", "fc_erdos416_parts_i_of_oai"),
            ("Erdos416Bridge", "fc_erdos416_parts_ii_of_oai"),
            ("Erdos184Bridge", "fc_erdos184_of_oai"),
        )
        for ns, thm in required_theorems:
            self.assertRegex(src, re.compile(rf"^\s*theorem\s+{thm}\b", flags=re.MULTILINE))
            self.assertIn(f"#print axioms {ns}.{thm}", src)

    def test_openai_bsd_bridge_exports_strong_residual_vacuity_and_millennium_theorems(
        self,
    ) -> None:
        src = (REPO_ROOT / "OpenAIBSDBridge.lean").read_text(encoding="utf-8")
        required_theorems = (
            "hasAnalyticContinuation_imp_hasMeromorphicContinuation",
            "unpinned_existential_L_vacuous_witness",
            "hasMeromorphicContinuation_unique",
            "hasMeromorphicContinuation_order_and_trailingCoeff_eq",
            "weakBSD_imp_exists_hasMeromorphicContinuation",
            "strongBSDWith_iff_leadingCoefficientResidual_of_weakBSD_of_finiteSha",
            "weakBSD_tendsto_trailingCoeff_and_ne_zero",
            "cardinal_rank_nat_imp_finrank_eq",
            "picard_nontrivial_of_nonCoboundary_pair",
            "picard_punit_collapse_iff_all_coboundary",
            "adic_punit_vacuity_when_levels_zero",
            "adic_nontrivial_of_compatible_nonzero_thread",
            "hodge_generator_two_spans_over_rat",
            "hodge_empty_cycles_refutes_nontrivial_filtration",
            "hodgeSpan_of_cycles_le_and_finrank_eq",
            "not_spectralMassGapWitness_on_oneDim_vacuum",
            "variational_subspace_gap_100_falsified_by_hidden_mode",
        )
        for thm in required_theorems:
            self.assertRegex(src, re.compile(rf"^\s*theorem\s+{thm}\b", flags=re.MULTILINE))
            self.assertIn(f"#print axioms OpenAIBSDBridge.{thm}", src)

    def test_log_relax_oom_and_millennium_hodge_ym_spec_bridges_export_core_theorems(
        self,
    ) -> None:
        oom_src = (REPO_ROOT / "LogRelaxOomBridge.lean").read_text(encoding="utf-8")
        for thm in (
            "clogCert_of_pos",
            "clog_mul_le",
            "clog_pow_le",
            "clog_add_le",
            "clog_add_le_of_pos_sum",
            "clog_pow_strict_ineq_witness",
            "qp_le_iff",
            "qp_compare_dyadic",
            "cPow_eq",
            "regression_million_exponent_le",
            "regression_million_exponent_strict",
            "value_vs_log_overlap_separation",
            "eventually_dyadic_affine",
            "eventuallyLT_dyadic_affine",
            "regression_eventual_exponential",
        ):
            self.assertRegex(oom_src, re.compile(rf"^\s*theorem\s+{thm}\b", flags=re.MULTILINE))
            self.assertIn(f"#print axioms LogRelaxOomBridge.{thm}", oom_src)
        self.assertIn("#print axioms LogRelaxOomBridge.OomExpr.evalBox_sound", oom_src)

        mil_src = (REPO_ROOT / "MillenniumHodgeAndYMSpec.lean").read_text(encoding="utf-8")
        for thm in (
            "identity_iff_two_containments",
            "identity_of_one_generator",
            "identity_of_hodge_eq_bot",
            "abstract_universal_hodge_false",
            "spanned_identity_true",
            "non_saturated_lattice_obstruction",
            "withBot_empty_coniveau_sound_vs_nat_collapse",
            "su2_neg_one_mem_and_central_ne_one",
            "pr7636_ope_blueCard_ascription_vs_natCast_collapse",
            "pr7636_logFree_ope_forces_zero_anomalous_exponent",
        ):
            self.assertRegex(mil_src, re.compile(rf"^\s*theorem\s+{thm}\b", flags=re.MULTILINE))
            self.assertIn(f"#print axioms MillenniumHodgeAndYMSpec.{thm}", mil_src)
        self.assertIn(
            "#print axioms MillenniumHodgeAndYMSpec.GapFormDatum.excitation_energy_pos", mil_src
        )
        self.assertIn(
            "#print axioms MillenniumHodgeAndYMSpec.GapFormDatum.no_zero_energy_excitation", mil_src
        )

    def test_sernau_abc_and_alpoge_fc_bridge_exports_equivalences_and_pr_bridges(self) -> None:
        src = (REPO_ROOT / "SernauAbcAndAlpogeFCBridge.lean").read_text(encoding="utf-8")
        for thm in (
            "mathlib_radical_eq_fc_radical",
            "coprime_iff_pairwise_coprime_of_add_eq",
            "sernau_abc_finite_iff_fc_abc",
            "sernau_abc_iff_fc_lt_constant_mul",
            "fc_abc_iff_fc_quality",
            "sernau_abc_explicit_imp_sernau_abc",
            "alpoge_abcInequalityRationals_imp_sernau_abc",
            "hurwitz_reciprocal_sum_le",
            "sernau_fermat_catalan_iff_fc_fermat_catalan",
            "fc_fermatCatalan_of_sernau_abc",
            "fc_fermatCatalan_explicit_le_of_alpoge",
            "fc_darmon_granville_of_sernau_abc",
            "fc_beal_above_bound_of_alpoge",
            "sernau_erdos_szemeredi_iff_fc_erdos_52",
            "erdos_szemeredi_empty_at_eps_two_false",
            "fc_erdos_52_of_alpoge",
            "fc_erdos_936_all_four_of_sernau_abc",
            "fc_erdos_936_all_four_of_alpoge",
            "sernau_erh_iff_fc_erh",
            "sernau_erh_entire_imp_fc_erh",
            "fc_hooleyHypothesis_of_fc_erh",
            "fc_artin_all_four_of_sernau_erh_entire",
            "sernau_not_cm_iff_alpoge_withoutCM",
            "fc_serre_uniformity_above_of_sernau_rat",
            "fc_serre_uniformity_of_sernau_rat",
            "full_imp_hasFullTorsionAction",
            "xDen_hasPrimitivePrimeDivisor_atTop_of_bound",
            "eventually_hasPrimitivePrimeDivisor_of_goodPrimeSupport",
            "fc_silverman_eds_primitive_prime_divisors_of_bound",
        ):
            self.assertRegex(src, re.compile(rf"^\s*theorem\s+{thm}\b", flags=re.MULTILINE))
            self.assertIn(f"#print axioms SernauAbcAndAlpogeFCBridge.{thm}", src)

    def test_wave8_distribution_and_field_spec_bridge_exports_all_14_countermodels(self) -> None:
        src = (REPO_ROOT / "Wave8DistributionAndFieldSpecBridge.lean").read_text(encoding="utf-8")
        for thm in (
            "lwe_truncated_even_noise_broken_by_parity_distinguisher",
            "lwe_bounded_noise_arora_ge_polynomial_annihilation_vs_unbounded",
            "worst_case_to_average_case_quantifier_flip_collapse",
            "promise_onTrueAnswers_vs_onAllAnswers_complement_collapse",
            "eth_infinitely_often_vs_almost_everywhere_exponent_flip",
            "word_ram_existential_register_width_bitpacking_collapse",
            "word_ram_fixed_width_modular_wraparound_3sum_false_positive",
            "existential_picard_bsd_carrier_unit_collapse_vs_faithful_obstruction",
            "existential_circuit_semantics_smuggling_trivializes_depth_bound",
            "frobenius_pointwise_function_collapse_vs_symbolic_polynomial_nonzero",
            "finrank_and_enat_toNat_totalization_collapses_upper_bound_on_infinite_dim",
            "unguarded_nat_sInf_and_sub_totalization_dual_truth_flips",
            "matrix_fields_pointwise_f2_circuit_collapses_formal_polynomial_correctness",
            "discrete_gaussian_zero_width_weighted_fallback_collapses_lwe_to_noiseless",
        ):
            self.assertRegex(src, re.compile(rf"^\s*theorem\s+{thm}\b", flags=re.MULTILINE))
            self.assertIn(f"#print axioms Wave8DistributionAndFieldSpecBridge.{thm}", src)

    def test_cross_corpus_bridge_registry_json_and_markdown_parity(self) -> None:
        reg_md_path = REPO_ROOT / "CROSS_CORPUS_BRIDGE_REGISTRY.md"
        reg_json_path = CENSUS_DIR / "cross_corpus_bridge_registry.json"
        self.assertTrue(reg_md_path.is_file())
        self.assertTrue(reg_json_path.is_file())
        reg = json.loads(reg_json_path.read_text(encoding="utf-8"))
        self.assertEqual(reg["toolchain"], "leanprover/lean4:v4.36.0")
        self.assertEqual(reg["mathlib_rev"], "fc4f59e577feb1a4956671bc04ac18aaaf8cd842")
        self.assertEqual(reg["module_count"], len(EXPECTED_BRIDGE_MODULES))
        fc_entry = [c for c in reg["upstream_corpora"] if c["corpus_id"] == "google-deepmind-formal-conjectures"]
        self.assertEqual(len(fc_entry), 1)
        self.assertEqual(tuple(sorted(fc_entry[0]["bridge_modules"])), EXPECTED_BRIDGE_MODULES)
        reg_md = reg_md_path.read_text(encoding="utf-8")
        self.assertIn("lsernau/abc-lean", reg_md)
        self.assertIn("SernauAbcAndAlpogeFCBridge.lean", reg_md)
        self.assertIn("Wave8DistributionAndFieldSpecBridge.lean", reg_md)
        self.assertIn("TWildberger/lean-spec-audit", reg_md)

    def test_bridges_sha256_matches_all_five_lean_files_exactly(self) -> None:
        self.assertTrue(BRIDGES_SHA256_PATH.is_file())
        lines = [
            ln.strip()
            for ln in BRIDGES_SHA256_PATH.read_text(encoding="utf-8").splitlines()
            if ln.strip()
        ]
        self.assertEqual(len(lines), len(EXPECTED_BRIDGE_MODULES))
        recorded: Dict[str, str] = {}
        for ln in lines:
            parts = ln.split()
            self.assertEqual(len(parts), 2, msg=f"Malformed sha256 line: {ln!r}")
            digest, fname = parts
            recorded[fname] = digest

        self.assertEqual(tuple(sorted(recorded.keys())), EXPECTED_BRIDGE_MODULES)
        for fname in EXPECTED_BRIDGE_MODULES:
            actual_digest = hashlib.sha256((REPO_ROOT / fname).read_bytes()).hexdigest()
            self.assertEqual(
                recorded[fname],
                actual_digest,
                msg=f"SHA-256 mismatch for {fname}",
            )

    def test_audit_docs_ci_workflow_and_zero_hardcoded_host_paths(self) -> None:
        audit_md = AUDIT_MD_PATH.read_text(encoding="utf-8")
        self.assertIn("### 3.3", audit_md)
        self.assertIn("### 3.4", audit_md)
        self.assertIn("Negative Mathematical Certificate", audit_md)
        self.assertIn("PiPolynomialApproximation.lean", audit_md)
        self.assertIn("Liouville", audit_md)

        readme_md = README_MD_PATH.read_text(encoding="utf-8")
        self.assertIn("OpenAISchanuelConditional.lean", readme_md)
        self.assertIn("CrossLabGRHBridge.lean", readme_md)
        self.assertIn("census/", readme_md)
        self.assertNotIn("all 5 `.lean` modules", readme_md)
        self.assertIn(f"all {len(EXPECTED_BRIDGE_MODULES)} `.lean` modules", readme_md)

        ci_yml = (REPO_ROOT / ".github" / "workflows" / "ci.yml").read_text(encoding="utf-8")
        lakefile_toml = (REPO_ROOT / "lakefile.toml").read_text(encoding="utf-8")

        expected_module_stems = {m[:-5] for m in EXPECTED_BRIDGE_MODULES}
        disk_lean_files = tuple(sorted(p.name for p in REPO_ROOT.glob("*.lean")))
        self.assertEqual(disk_lean_files, EXPECTED_BRIDGE_MODULES)

        readme_table_modules = set(re.findall(r"^\|\s*`([A-Za-z0-9_]+)\.lean`\s*\|", readme_md, flags=re.MULTILINE))
        readme_build_targets = set(re.findall(r"^lake build ([A-Za-z0-9_]+)\s*$", readme_md, flags=re.MULTILINE))
        ci_build_targets = set(re.findall(r"^\s*lake build ([A-Za-z0-9_]+)\s*$", ci_yml, flags=re.MULTILINE))
        lakefile_lib_names = set(re.findall(r'^\[\[lean_lib\]\]\s*\nname\s*=\s*"([A-Za-z0-9_]+)"', lakefile_toml, flags=re.MULTILINE))

        self.assertEqual(readme_table_modules, expected_module_stems)
        self.assertEqual(readme_build_targets, expected_module_stems)
        self.assertEqual(ci_build_targets, expected_module_stems)
        self.assertEqual(lakefile_lib_names, expected_module_stems)
        self.assertIn("tests/test_frontier_census_and_bridges.py", ci_yml)

        # Ensure zero local machine or ephemeral directory paths appear in any tracked source file
        prefixes = ("/" + "Users/", "/" + "home/", "/" + "tmp/")
        for path in REPO_ROOT.rglob("*"):
            if any(part in {".git", ".lake", "__pycache__", ".pytest_cache"} for part in path.parts):
                continue
            if path.is_file() and path.suffix in {".py", ".lean", ".md", ".json", ".toml", ".yml", ".sha256"}:
                txt = path.read_text(encoding="utf-8", errors="replace")
                for pref in prefixes:
                    self.assertNotIn(pref, txt, msg=f"Hardcoded path prefix {pref!r} in {path.name}")


if __name__ == "__main__":
    unittest.main()
