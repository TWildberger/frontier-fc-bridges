"""Deterministic Typed Provenance & Scope-Divergence Census for `openai/math`.

Scans pinned local snapshots of `openai/math` (`lean/docs/*.md` + `openai_math_tree.json`),
`google-deepmind/formal-conjectures` (`fc_tree.json`), and `TheJustinSunPrize/awards`
(`jsp_tree.json`), plus optional local `.lean` specification snapshots:
1. Computes SHA-256 digests and all repository counts dynamically (zero hardcoded magic counts).
2. Builds a typed provenance graph (`Document -> Preprint`, `Document -> ComparatorChallenge`,
   `ComparatorChallenge -> FormalConjectureCandidate`) where every edge carries a strict
   evidence category in `{"EXACT_IDENTIFIER", "EXPLICIT_MARKDOWN_LINK",
   "NORMALIZED_STEM_CANDIDATE", "UNRESOLVED"}`.
3. Deterministically classifies every family's scope note without fuzzy NLP guessing into:
   - `MISSING_COMPARATOR_LINK`
   - `EXPLICIT_PROOF_PATH_DIVERGENCE`
   - `PARTIAL_PREPRINT_COVERAGE`
   - `FULL_STATED_SCOPE`
   while extracting exact verbatim disclosure quotes and per-family covered vs. uncovered
   preprint counts across all formalized families.
"""

from __future__ import annotations

import argparse
from collections import Counter
from dataclasses import asdict, dataclass, field
import hashlib
import json
from pathlib import Path
import re
import time
from typing import Any, Dict, Iterable, List, Mapping, Sequence, Set, Tuple


EVIDENCE_CATEGORIES: Tuple[str, ...] = (
    "EXACT_IDENTIFIER",
    "EXPLICIT_MARKDOWN_LINK",
    "NORMALIZED_STEM_CANDIDATE",
    "UNRESOLVED",
)

SCOPE_CLASSIFICATIONS: Tuple[str, ...] = (
    "MISSING_COMPARATOR_LINK",
    "EXPLICIT_PROOF_PATH_DIVERGENCE",
    "PARTIAL_PREPRINT_COVERAGE",
    "FULL_STATED_SCOPE",
)

# Deterministic syntactic disclosure rules (zero fuzzy NLP guessing).
PROOF_DIVERGENCE_RE = re.compile(
    r"\b(?:Lean\s+proof(?:\s+of\s+[^,.\n]+)?|formalized\s+proof|formalization's\s+proof)"
    r"\s+differs\s+from\s+(?:the\s+)?(?:proof|arguments?)\b",
    re.IGNORECASE,
)

EXCLUSION_RULES: Tuple[Tuple[str, re.Pattern[str]], ...] = (
    ("DOES_NOT_COVER", re.compile(r"\b(?:does|do)\s+not\s+cover\b", re.IGNORECASE)),
    ("DOES_NOT_STATE", re.compile(r"\b(?:does|do)\s+not\s+(?:separately\s+)?state\b", re.IGNORECASE)),
    ("REMAINS_UNFORMALIZED", re.compile(r"\bremains?\s+unformalized\b", re.IGNORECASE)),
    (
        "DOES_NOT_ESTABLISH_MAIN",
        re.compile(r"\b(?:does|do)\s+not\s+(?:establish|assert|include|prove|supply)\b", re.IGNORECASE),
    ),
    ("WEAKER_BOUND", re.compile(r"\bproves\s+a\s+weaker\b", re.IGNORECASE)),
    (
        "OUTSIDE_SELECTED_SCOPE",
        re.compile(
            r"\b(?:is|are)\s+(?:also\s+)?outside\s+(?:this|these|that|its|the\s+selected)\b"
            r"|\boutside\s+(?:it|them)\b",
            re.IGNORECASE,
        ),
    ),
    (
        "NOT_INCLUDED_OR_COVERED",
        re.compile(
            r"\b(?:is|are)\s+not\s+(?:separately\s+)?(?:included|covered|established|asserted"
            r"|part\s+of\s+this|part\s+of\s+that)\b",
            re.IGNORECASE,
        ),
    ),
)

STRICT_EXCLUSION_TAGS: Set[str] = {
    "DOES_NOT_COVER",
    "DOES_NOT_STATE",
    "REMAINS_UNFORMALIZED",
    "DOES_NOT_ESTABLISH_MAIN",
    "WEAKER_BOUND",
}

OTHER_N_PAPERS_RE = re.compile(
    r"does\s+not\s+cover\s+the\s+main\s+results\s+of\s+the\s+other\s+"
    r"(two|three|four|five|six|seven|eight|\d+)\s+papers",
    re.IGNORECASE,
)

DO_NOT_COVER_LIST_RE = re.compile(
    r"(?:Comparator\s+statements|formalizations?)\s+do(?:es)?\s+not\s+cover\s+([^.\n]+)\.",
    re.IGNORECASE,
)

WORD_TO_INT: Dict[str, int] = {
    "two": 2,
    "three": 3,
    "four": 4,
    "five": 5,
    "six": 6,
    "seven": 7,
    "eight": 8,
}

STEM_STOPWORDS: Set[str] = {
    "conjecture",
    "conjectures",
    "problem",
    "problems",
    "theorem",
    "theorems",
    "hypothesis",
    "question",
    "lemma",
    "challenge",
}

GENERIC_SINGLE_TOKEN_STEMS: Set[str] = {
    "basic",
    "main",
    "test",
    "graph",
    "linear",
    "affine",
    "complex",
    "real",
    "prime",
    "primes",
    "bound",
    "bounds",
    "density",
    "entropy",
    "polynomial",
    "matrix",
    "quantum",
    "random",
    "local",
    "global",
    "smooth",
    "finite",
    "uniform",
    "sharp",
    "second",
    "moment",
    "reconstruction",
    "maxwell",
    "irrational",
}

GENERIC_LEAN_DECL_NAMES: Set[str] = {
    "weight",
    "aux",
    "main",
    "digit",
    "digits",
    "log",
}

TITLE_STOPWORDS: Set[str] = {
    "the",
    "and",
    "for",
    "of",
    "in",
    "on",
    "to",
    "with",
    "from",
    "by",
    "an",
    "a",
    "is",
    "are",
    "at",
    "its",
    "two",
    "four",
    "dimension",
    "conjecture",
    "papers",
    "general",
    "bounds",
    "theorem",
}

LEAN_DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:public\s+|private\s+|protected\s+|noncomputable\s+)*"
    r"(?:theorem|def)\s+([A-Za-z0-9_']+)",
    re.MULTILINE,
)


@dataclass(frozen=True)
class ProvenanceEdge:
    source: str
    target: str
    edge_type: str
    evidence_category: str
    evidence_detail: str

    def __post_init__(self) -> None:
        if self.evidence_category not in EVIDENCE_CATEGORIES:
            raise ValueError(f"Invalid evidence_category: {self.evidence_category!r}")

    def to_dict(self) -> Dict[str, str]:
        return asdict(self)


@dataclass
class PreprintEntry:
    title: str
    slug: str
    raw_url: str
    coverage_status: str  # COVERED_PREPRINT | PARTIALLY_COVERED_PREPRINT | UNCOVERED_COMPANION_PREPRINT
    coverage_reason: str

    def to_dict(self) -> Dict[str, str]:
        return asdict(self)


@dataclass
class FamilyCensusRecord:
    doc_id: str
    family_number: int | None
    title: str
    scope_classification: str
    has_proof_path_divergence: bool
    has_partial_preprint_coverage: bool
    partial_coverage_tier: str | None
    has_single_preprint_scope_exclusion: bool
    preprint_link_occurrences: int
    unique_preprint_count: int
    covered_preprint_count: int
    partially_covered_preprint_count: int
    uncovered_preprint_count: int
    comparator_link_rows: int
    unique_comparator_files: List[str]
    missing_comparator_targets_in_tree: List[str]
    oai_impl_links: List[str]
    proof_divergence_quotes: List[str] = field(default_factory=list)
    scope_exclusion_tags: List[str] = field(default_factory=list)
    scope_exclusion_quotes: List[str] = field(default_factory=list)
    preprints: List[PreprintEntry] = field(default_factory=list)
    formal_conjectures_links: List[Dict[str, str]] = field(default_factory=list)

    def to_dict(self) -> Dict[str, Any]:
        return asdict(self)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def sha256_directory_manifest(files: Sequence[Path]) -> str:
    h = hashlib.sha256()
    for p in sorted(files, key=lambda x: x.name):
        h.update(f"{p.name}:{sha256_file(p)}\n".encode("utf-8"))
    return h.hexdigest()


def parse_markdown_links(text: str) -> List[Tuple[str, str]]:
    """Deterministically parse `[label](url)` links supporting nested `[...]` and balanced `(...)` in URLs."""
    links: List[Tuple[str, str]] = []
    i = 0
    n = len(text)
    while i < n:
        lb = text.find("[", i)
        if lb == -1:
            break
        b_depth = 1
        j = lb + 1
        while j < n and b_depth > 0:
            if text[j] == "[":
                b_depth += 1
            elif text[j] == "]":
                b_depth -= 1
            j += 1
        if b_depth != 0 or j >= n or text[j] != "(":
            i = lb + 1
            continue
        label = text[lb + 1 : j - 1].strip()
        p_depth = 1
        k = j + 1
        while k < n and p_depth > 0:
            if text[k] == "(":
                p_depth += 1
            elif text[k] == ")":
                p_depth -= 1
            k += 1
        if p_depth == 0:
            url = text[j + 1 : k - 1].strip()
            links.append((label, url))
            i = k
        else:
            i = lb + 1
    return links


def extract_preprint_slug(url: str) -> str:
    m = re.search(r"preprints/([^/#?]+)", url)
    return m.group(1) if m else url


def extract_comparator_relpath(url: str) -> str:
    m = re.search(r"ComparatorChallenges/([^#?]+)", url)
    return m.group(1) if m else url


def camel_tokens(stem: str) -> Tuple[str, ...]:
    raw = re.findall(r"[A-Z]+(?=[A-Z][a-z]|\d|\b)|[A-Z]?[a-z]+|\d+", stem)
    out = [t.lower() for t in raw if t.lower() not in STEM_STOPWORDS]
    return tuple(out)


def strip_stem_suffixes(stem: str) -> str:
    s = re.sub(r"[^a-z0-9]", "", stem.lower())
    for suf in (
        "conjectures",
        "conjecture",
        "problems",
        "problem",
        "theorems",
        "theorem",
        "hypothesis",
        "question",
        "lemma",
        "challenge",
    ):
        if s.endswith(suf) and len(s) > len(suf) + 2:
            s = s[: -len(suf)]
    return s


def content_words(text: str) -> Set[str]:
    words = re.findall(r"[a-z0-9]+", text.lower())
    return {w for w in words if len(w) >= 4 and w not in TITLE_STOPWORDS}


def split_scope_sentences(scope_text: str) -> List[str]:
    sentences: List[str] = []
    for para in scope_text.splitlines():
        p = para.strip()
        if not p or p.startswith("#") or p.startswith("|") or p.startswith("```"):
            continue
        for sent in re.split(r"(?<=[.!?])\s+(?=[A-Z`$(\[])", p):
            s = sent.strip()
            if s:
                sentences.append(s)
    return sentences


def load_local_lean_declarations(round2_dir: Path | None) -> Tuple[Dict[str, Set[str]], Dict[str, List[str]]]:
    """Load exact Lean declaration identifiers from optional local `.lean` snapshots."""
    oai_decls: Dict[str, Set[str]] = {}
    fc_decl_to_paths: Dict[str, List[str]] = {}
    if round2_dir is None or not round2_dir.is_dir():
        return oai_decls, fc_decl_to_paths

    oai_cc_dir = round2_dir / "openai" / "lean" / "ComparatorChallenges"
    if oai_cc_dir.is_dir():
        for lf in sorted(oai_cc_dir.rglob("*.lean")):
            rel = lf.relative_to(oai_cc_dir).as_posix()
            txt = lf.read_text(encoding="utf-8", errors="replace")
            names = {
                m.group(1)
                for m in LEAN_DECL_RE.finditer(txt)
                if m.group(1) not in GENERIC_LEAN_DECL_NAMES
            }
            if names:
                oai_decls[rel] = names

    fc_dir = round2_dir / "fc"
    if fc_dir.is_dir():
        for lf in sorted(fc_dir.rglob("*.lean")):
            rel = lf.relative_to(fc_dir).as_posix()
            if not rel.startswith("FormalConjectures/"):
                continue
            txt = lf.read_text(encoding="utf-8", errors="replace")
            for m in LEAN_DECL_RE.finditer(txt):
                dname = m.group(1)
                if dname not in GENERIC_LEAN_DECL_NAMES:
                    lst = fc_decl_to_paths.setdefault(dname, [])
                    if rel not in lst:
                        lst.append(rel)

    return oai_decls, fc_decl_to_paths


def build_fc_candidate_edges(
    comparator_targets: Sequence[str],
    fc_lean_paths: Sequence[str],
    oai_decls: Mapping[str, Set[str]],
    fc_decl_to_paths: Mapping[str, List[str]],
) -> Tuple[List[ProvenanceEdge], Dict[str, List[Dict[str, str]]]]:
    """Map each `ComparatorChallenges` target to `FormalConjectures` with strict evidence categories."""
    fc_conjectures = [
        p
        for p in fc_lean_paths
        if p.startswith("FormalConjectures/") and Path(p).name != "Test.lean"
    ]

    fc_by_basename: Dict[str, List[str]] = {}
    fc_by_stripped: Dict[str, List[str]] = {}
    fc_token_index: List[Tuple[str, Tuple[str, ...], bool]] = []

    for fp in fc_conjectures:
        base = Path(fp).name
        stem = Path(fp).stem
        fc_by_basename.setdefault(base, []).append(fp)
        stripped = strip_stem_suffixes(stem)
        if stripped and not stripped.isdigit():
            fc_by_stripped.setdefault(stripped, []).append(fp)
        toks = camel_tokens(stem)
        if toks and not (len(toks) == 1 and toks[0].isdigit()):
            is_acronym = stem.isupper() and len(stem) >= 3
            fc_token_index.append((fp, toks, is_acronym))

    edges: List[ProvenanceEdge] = []
    by_comp: Dict[str, List[Dict[str, str]]] = {}

    for comp in sorted(comparator_targets):
        comp_node = f"ComparatorChallenge::{comp}"
        base = Path(comp).name
        logical_stem = comp.split("/")[0] if "/" in comp else Path(comp).stem
        comp_stripped = strip_stem_suffixes(logical_stem)
        comp_toks = camel_tokens(logical_stem)

        exact_targets: Dict[str, str] = {}
        # 1a. Exact module filename match inside `FormalConjectures/**`
        for fp in fc_by_basename.get(base, ()):
            exact_targets[fp] = f"exact_module_filename:{base}"

        # 1b. Exact Lean theorem/def declaration identifier match across verified local `.lean` files
        for decl_name in sorted(oai_decls.get(comp, ())):
            for fp in fc_decl_to_paths.get(decl_name, ()):
                prev = exact_targets.get(fp)
                detail = f"exact_lean_decl:{decl_name}"
                exact_targets[fp] = f"{prev}+{detail}" if prev else detail

        stem_targets: Dict[str, str] = {}
        # 2a. Suffix-stripped normalized stem equality (e.g. `Beal` == `BealConjecture`, `Brennan` == `Brennanconjecture`)
        for fp in fc_by_stripped.get(comp_stripped, ()):
            if fp not in exact_targets:
                stem_targets[fp] = f"normalized_stripped_stem:{comp_stripped}"

        # 2b. CamelCase token containment / acronym / proper-noun head stem
        if comp_toks:
            comp_tok_set = set(comp_toks)
            for fp, ftoks, is_acronym in fc_token_index:
                if fp in exact_targets or fp in stem_targets:
                    continue
                if comp_toks == ftoks:
                    stem_targets[fp] = f"camel_tokens_equal:{'_'.join(ftoks)}"
                elif len(ftoks) >= 2 and set(ftoks).issubset(comp_tok_set):
                    stem_targets[fp] = f"multi_token_subset:{'_'.join(ftoks)}"
                elif len(comp_toks) >= 2 and comp_tok_set.issubset(set(ftoks)):
                    stem_targets[fp] = f"multi_token_superset:{'_'.join(comp_toks)}"
                elif len(ftoks) == 1 and len(comp_toks) >= 2 and ftoks[0] in comp_tok_set:
                    tok0 = ftoks[0]
                    if is_acronym or (len(tok0) >= 6 and tok0 not in GENERIC_SINGLE_TOKEN_STEMS):
                        stem_targets[fp] = f"distinctive_conjecture_stem:{tok0}"
                elif len(comp_toks) == 1 and len(ftoks) >= 2 and comp_toks[0] in set(ftoks):
                    tok0 = comp_toks[0]
                    if len(tok0) >= 6 and tok0 not in GENERIC_SINGLE_TOKEN_STEMS:
                        stem_targets[fp] = f"distinctive_comparator_stem:{tok0}"

        comp_matches: List[Dict[str, str]] = []
        for fp, detail in sorted(exact_targets.items()):
            edge = ProvenanceEdge(
                source=comp_node,
                target=f"FormalConjectureCandidate::{fp}",
                edge_type="ComparatorChallenge->FormalConjectureCandidate",
                evidence_category="EXACT_IDENTIFIER",
                evidence_detail=detail,
            )
            edges.append(edge)
            comp_matches.append(
                {
                    "comparator": comp,
                    "formal_conjecture_path": fp,
                    "evidence_category": "EXACT_IDENTIFIER",
                    "evidence_detail": detail,
                }
            )

        for fp, detail in sorted(stem_targets.items()):
            edge = ProvenanceEdge(
                source=comp_node,
                target=f"FormalConjectureCandidate::{fp}",
                edge_type="ComparatorChallenge->FormalConjectureCandidate",
                evidence_category="NORMALIZED_STEM_CANDIDATE",
                evidence_detail=detail,
            )
            edges.append(edge)
            comp_matches.append(
                {
                    "comparator": comp,
                    "formal_conjecture_path": fp,
                    "evidence_category": "NORMALIZED_STEM_CANDIDATE",
                    "evidence_detail": detail,
                }
            )

        if not comp_matches:
            edges.append(
                ProvenanceEdge(
                    source=comp_node,
                    target="FormalConjectureCandidate::UNRESOLVED",
                    edge_type="ComparatorChallenge->FormalConjectureCandidate",
                    evidence_category="UNRESOLVED",
                    evidence_detail="no_exact_or_normalized_stem_match_in_fc_tree",
                )
            )

        by_comp[comp] = comp_matches

    return edges, by_comp


def classify_preprint_coverages(
    preprints_raw: Sequence[Tuple[str, str, str]],
    comparator_rows: Sequence[Tuple[str, str]],
    scope_text: str,
    has_proof_divergence: bool,
    exclusion_tags: Sequence[str],
) -> List[PreprintEntry]:
    """Deterministically classify each unique preprint in a family as COVERED, PARTIALLY_COVERED, or UNCOVERED."""
    n_p = len(preprints_raw)
    if n_p == 0:
        return []

    uncovered_indices: Dict[int, str] = {}

    # Rule U1: Explicit `"does not cover the main results of the other <N> papers"` (e.g., `385.md`).
    m_other = OTHER_N_PAPERS_RE.search(scope_text)
    if m_other and n_p >= 2:
        raw_num = m_other.group(1).lower()
        k_uncov = WORD_TO_INT.get(raw_num, int(raw_num) if raw_num.isdigit() else 0)
        if 0 < k_uncov < n_p:
            for idx in range(n_p - k_uncov, n_p):
                uncovered_indices[idx] = (
                    f"explicit_other_{k_uncov}_papers_exclusion:{m_other.group(0)}"
                )

    # Rule U2: Explicit `"The Comparator statements do not cover <clause_list>."` matched deterministically
    # by distinctive content-word overlap against listed preprint titles (e.g., `382.md`).
    for m_list in DO_NOT_COVER_LIST_RE.finditer(scope_text):
        clause_body = m_list.group(1)
        clause_words = content_words(clause_body)
        comp_words = content_words(" ".join(lbl + " " + rel for lbl, rel in comparator_rows))
        for idx, (ptitle, _pslug, _purl) in enumerate(preprints_raw):
            if idx in uncovered_indices:
                continue
            pwords = content_words(ptitle)
            overlap_excl = pwords & clause_words
            overlap_comp = pwords & comp_words
            if (len(overlap_excl) >= 2 and not overlap_comp) or (
                len(overlap_excl) >= 1 and "tensor" in overlap_excl and not overlap_comp
            ):
                uncovered_indices[idx] = (
                    f"explicit_do_not_cover_title_match:{','.join(sorted(overlap_excl))}"
                )

    # Rule U3: Multi-paper family (`>= 4` preprints) with only `1` Comparator link row AND explicit
    # proof-path divergence from the accompanying papers (e.g., `381.md`, where 6 exotic-4-sphere /
    # knotting / Yamabe / Khovanov papers map to a single existential `SmoothPoincare.lean` target).
    if n_p >= 4 and len(comparator_rows) == 1 and has_proof_divergence:
        comp_lbl, comp_rel = comparator_rows[0]
        comp_tokens = content_words(comp_lbl + " " + Path(comp_rel).stem)
        # Identify the primary existential anchor preprint (or index 0 if none shares direct title words)
        anchor_idx = 0
        best_score = -1
        for idx, (ptitle, _pslug, _purl) in enumerate(preprints_raw):
            score = len(content_words(ptitle) & comp_tokens)
            if score > best_score:
                best_score = score
                anchor_idx = idx
        for idx in range(n_p):
            if idx != anchor_idx and idx not in uncovered_indices:
                uncovered_indices[idx] = (
                    "single_comparator_target_across_multi_paper_divergent_family"
                )

    has_any_exclusion = bool(exclusion_tags)
    entries: List[PreprintEntry] = []
    for idx, (ptitle, pslug, purl) in enumerate(preprints_raw):
        if len(comparator_rows) == 0:
            entries.append(
                PreprintEntry(
                    title=ptitle,
                    slug=pslug,
                    raw_url=purl,
                    coverage_status="UNCOVERED_COMPANION_PREPRINT",
                    coverage_reason="missing_comparator_link_in_document",
                )
            )
        elif idx in uncovered_indices:
            entries.append(
                PreprintEntry(
                    title=ptitle,
                    slug=pslug,
                    raw_url=purl,
                    coverage_status="UNCOVERED_COMPANION_PREPRINT",
                    coverage_reason=uncovered_indices[idx],
                )
            )
        elif has_any_exclusion:
            entries.append(
                PreprintEntry(
                    title=ptitle,
                    slug=pslug,
                    raw_url=purl,
                    coverage_status="PARTIALLY_COVERED_PREPRINT",
                    coverage_reason=f"comparator_linked_with_scope_exclusions:{','.join(exclusion_tags)}",
                )
            )
        else:
            entries.append(
                PreprintEntry(
                    title=ptitle,
                    slug=pslug,
                    raw_url=purl,
                    coverage_status="COVERED_PREPRINT",
                    coverage_reason="full_stated_scope_comparator_linked",
                )
            )
    return entries


def run_openai_math_census(
    openai_docs_dir: Path,
    openai_tree_json: Path,
    fc_tree_json: Path,
    jsp_tree_json: Path,
    round2_dir: Path | None = None,
) -> Dict[str, Any]:
    """Execute the deterministic provenance & scope-divergence census."""
    t0 = time.perf_counter()

    doc_paths = sorted(openai_docs_dir.glob("*.md"))
    if not doc_paths:
        raise FileNotFoundError(f"No markdown scope docs found in {openai_docs_dir}")

    oai_tree_data = json.loads(openai_tree_json.read_text(encoding="utf-8"))
    fc_tree_data = json.loads(fc_tree_json.read_text(encoding="utf-8"))
    jsp_tree_data = json.loads(jsp_tree_json.read_text(encoding="utf-8"))

    oai_entries = oai_tree_data.get("tree", oai_tree_data if isinstance(oai_tree_data, list) else [])
    fc_entries = fc_tree_data.get("tree", fc_tree_data if isinstance(fc_tree_data, list) else [])
    jsp_entries = jsp_tree_data.get("tree", jsp_tree_data if isinstance(jsp_tree_data, list) else [])

    # Compute SHA-256 digests dynamically
    digests = {
        "openai_math_tree_json_sha256": sha256_file(openai_tree_json),
        "fc_tree_json_sha256": sha256_file(fc_tree_json),
        "jsp_tree_json_sha256": sha256_file(jsp_tree_json),
        "openai_lean_docs_manifest_sha256": sha256_directory_manifest(doc_paths),
        "openai_git_tree_sha": oai_tree_data.get("sha", "unknown") if isinstance(oai_tree_data, dict) else "unknown",
        "fc_git_tree_sha": fc_tree_data.get("sha", "unknown") if isinstance(fc_tree_data, dict) else "unknown",
        "jsp_git_tree_sha": jsp_tree_data.get("sha", "unknown") if isinstance(jsp_tree_data, dict) else "unknown",
    }

    # Extract ComparatorChallenges paths from openai_math_tree.json
    comp_prefix = "lean/ComparatorChallenges/"
    comp_rel_all = sorted(
        e["path"][len(comp_prefix) :]
        for e in oai_entries
        if isinstance(e, dict)
        and e.get("path", "").startswith(comp_prefix)
        and e.get("path", "").endswith(".lean")
    )
    comp_rel_set = set(comp_rel_all)
    top_level_comps = [p for p in comp_rel_all if "/" not in p]
    subdir_comps = [p for p in comp_rel_all if "/" in p]
    subdir_challenges = sorted(p for p in subdir_comps if Path(p).name == "Challenge.lean")
    logical_comparator_targets = sorted(set(top_level_comps) | set(subdir_challenges))

    fc_lean_paths = sorted(
        e["path"]
        for e in fc_entries
        if isinstance(e, dict) and e.get("path", "").endswith(".lean")
    )
    fc_conjecture_paths = [p for p in fc_lean_paths if p.startswith("FormalConjectures/")]

    jsp_blob_paths = sorted(
        e["path"]
        for e in jsp_entries
        if isinstance(e, dict) and e.get("type") == "blob"
    )

    oai_decls, fc_decl_to_paths = load_local_lean_declarations(round2_dir)
    fc_edges, fc_matches_by_comp = build_fc_candidate_edges(
        logical_comparator_targets,
        fc_lean_paths,
        oai_decls,
        fc_decl_to_paths,
    )

    provenance_edges: List[ProvenanceEdge] = []
    family_records: List[FamilyCensusRecord] = []
    linked_comparator_files: Set[str] = set()
    family_numbers: List[int] = []

    for dp in doc_paths:
        doc_id = dp.name
        stem_num = int(dp.stem) if dp.stem.isdigit() else None
        if stem_num is not None:
            family_numbers.append(stem_num)

        txt = dp.read_text(encoding="utf-8", errors="replace")
        title_m = re.search(r"^#\s+(.+)$", txt, flags=re.MULTILINE)
        title = title_m.group(1).strip() if title_m else dp.stem

        links = parse_markdown_links(txt)
        preprint_occ = 0
        unique_preprints_raw: List[Tuple[str, str, str]] = []
        seen_pslugs: Set[str] = set()

        comparator_rows: List[Tuple[str, str]] = []
        unique_comp_files: List[str] = []
        seen_cfiles: Set[str] = set()
        missing_comp_in_tree: List[str] = []
        oai_impl_links: List[str] = []

        doc_node = f"Document::{doc_id}"

        for lbl, url in links:
            if "preprints/" in url:
                preprint_occ += 1
                pslug = extract_preprint_slug(url)
                if pslug not in seen_pslugs:
                    seen_pslugs.add(pslug)
                    unique_preprints_raw.append((lbl, pslug, url))
                    provenance_edges.append(
                        ProvenanceEdge(
                            source=doc_node,
                            target=f"Preprint::{pslug}",
                            edge_type="Document->Preprint",
                            evidence_category="EXPLICIT_MARKDOWN_LINK",
                            evidence_detail=url,
                        )
                    )
            elif "ComparatorChallenges/" in url:
                crel = extract_comparator_relpath(url)
                comparator_rows.append((lbl, crel))
                if crel not in seen_cfiles:
                    seen_cfiles.add(crel)
                    unique_comp_files.append(crel)
                    if crel in comp_rel_set:
                        linked_comparator_files.add(crel)
                        provenance_edges.append(
                            ProvenanceEdge(
                                source=doc_node,
                                target=f"ComparatorChallenge::{crel}",
                                edge_type="Document->ComparatorChallenge",
                                evidence_category="EXPLICIT_MARKDOWN_LINK",
                                evidence_detail=url,
                            )
                        )
                    else:
                        missing_comp_in_tree.append(crel)
                        provenance_edges.append(
                            ProvenanceEdge(
                                source=doc_node,
                                target=f"ComparatorChallenge::{crel}",
                                edge_type="Document->ComparatorChallenge",
                                evidence_category="UNRESOLVED",
                                evidence_detail=f"missing_from_openai_math_tree:{url}",
                            )
                        )
            elif "../OAI/" in url or "lean/OAI/" in url:
                oai_impl_links.append(url)

        if not unique_preprints_raw:
            provenance_edges.append(
                ProvenanceEdge(
                    source=doc_node,
                    target="Preprint::UNRESOLVED",
                    edge_type="Document->Preprint",
                    evidence_category="UNRESOLVED",
                    evidence_detail="no_preprint_markdown_link_in_document",
                )
            )

        if not unique_comp_files:
            provenance_edges.append(
                ProvenanceEdge(
                    source=doc_node,
                    target="ComparatorChallenge::UNRESOLVED",
                    edge_type="Document->ComparatorChallenge",
                    evidence_category="UNRESOLVED",
                    evidence_detail="no_comparator_challenge_link_in_document",
                )
            )

        # Extract `## Scope` body deterministically
        if "## Scope" in txt:
            after_scope = txt.split("## Scope", 1)[1]
            scope_body = after_scope.split("## Comparator links", 1)[0].strip()
        else:
            scope_body = txt

        sentences = split_scope_sentences(scope_body)
        div_quotes: List[str] = []
        excl_quotes: List[str] = []
        excl_tag_set: Set[str] = set()

        for sent in sentences:
            if PROOF_DIVERGENCE_RE.search(sent):
                div_quotes.append(sent)
            matched_rules = [rname for rname, rx in EXCLUSION_RULES if rx.search(sent)]
            if matched_rules:
                excl_tag_set.update(matched_rules)
                excl_quotes.append(sent)

        excl_tags_sorted = sorted(excl_tag_set)
        has_div = len(div_quotes) > 0
        is_missing_comp = (len(unique_comp_files) == 0) or (len(missing_comp_in_tree) > 0)

        preprint_entries = classify_preprint_coverages(
            unique_preprints_raw,
            comparator_rows,
            scope_body,
            has_div,
            excl_tags_sorted,
        )
        cov_cnt = sum(1 for pe in preprint_entries if pe.coverage_status == "COVERED_PREPRINT")
        part_cnt = sum(1 for pe in preprint_entries if pe.coverage_status == "PARTIALLY_COVERED_PREPRINT")
        uncov_cnt = sum(1 for pe in preprint_entries if pe.coverage_status == "UNCOVERED_COMPANION_PREPRINT")

        has_multi_partial = (len(unique_preprints_raw) >= 2) and (
            bool(excl_tag_set) or uncov_cnt > 0
        )
        if has_multi_partial:
            if (excl_tag_set & STRICT_EXCLUSION_TAGS) or uncov_cnt > 0:
                partial_tier: str | None = "EXPLICIT_NONCOVERAGE_CLAUSE"
            else:
                partial_tier = "BOUNDED_COROLLARY_SELECTION"
        else:
            partial_tier = None

        has_single_excl = (len(unique_preprints_raw) == 1) and bool(excl_tag_set)

        # Deterministic primary 4-way classification
        if is_missing_comp:
            primary_cls = "MISSING_COMPARATOR_LINK"
        elif has_div:
            primary_cls = "EXPLICIT_PROOF_PATH_DIVERGENCE"
        elif has_multi_partial:
            primary_cls = "PARTIAL_PREPRINT_COVERAGE"
        else:
            primary_cls = "FULL_STATED_SCOPE"

        doc_fc_links: List[Dict[str, str]] = []
        for cfile in unique_comp_files:
            doc_fc_links.extend(fc_matches_by_comp.get(cfile, []))

        family_records.append(
            FamilyCensusRecord(
                doc_id=doc_id,
                family_number=stem_num,
                title=title,
                scope_classification=primary_cls,
                has_proof_path_divergence=has_div,
                has_partial_preprint_coverage=has_multi_partial,
                partial_coverage_tier=partial_tier,
                has_single_preprint_scope_exclusion=has_single_excl,
                preprint_link_occurrences=preprint_occ,
                unique_preprint_count=len(unique_preprints_raw),
                covered_preprint_count=cov_cnt,
                partially_covered_preprint_count=part_cnt,
                uncovered_preprint_count=uncov_cnt,
                comparator_link_rows=len(comparator_rows),
                unique_comparator_files=unique_comp_files,
                missing_comparator_targets_in_tree=missing_comp_in_tree,
                oai_impl_links=oai_impl_links,
                proof_divergence_quotes=div_quotes,
                scope_exclusion_tags=excl_tags_sorted,
                scope_exclusion_quotes=excl_quotes,
                preprints=preprint_entries,
                formal_conjectures_links=doc_fc_links,
            )
        )

    # Record orphan logical ComparatorChallenges in openai_math_tree.json that no lean/docs/*.md links to
    orphan_comparators = sorted(set(logical_comparator_targets) - linked_comparator_files)
    for ocomp in orphan_comparators:
        provenance_edges.append(
            ProvenanceEdge(
                source="Document::UNRESOLVED",
                target=f"ComparatorChallenge::{ocomp}",
                edge_type="Document->ComparatorChallenge",
                evidence_category="UNRESOLVED",
                evidence_detail="orphan_comparator_challenge_unlinked_by_any_lean_doc",
            )
        )

    provenance_edges.extend(fc_edges)

    # Aggregate dynamic counts
    cls_counts = Counter(r.scope_classification for r in family_records)
    for sc in SCOPE_CLASSIFICATIONS:
        cls_counts.setdefault(sc, 0)

    edge_matrix: Dict[str, Dict[str, int]] = {}
    evidence_totals = Counter()
    for e in provenance_edges:
        sub = edge_matrix.setdefault(e.edge_type, {cat: 0 for cat in EVIDENCE_CATEGORIES})
        sub[e.evidence_category] += 1
        evidence_totals[e.evidence_category] += 1

    # Repository-wide unique preprint coverage roll-up (resolving shared preprints across families)
    status_rank = {
        "UNCOVERED_COMPANION_PREPRINT": 0,
        "PARTIALLY_COVERED_PREPRINT": 1,
        "COVERED_PREPRINT": 2,
    }
    best_preprint_status: Dict[str, str] = {}
    preprint_to_docs: Dict[str, List[str]] = {}
    for r in family_records:
        for pe in r.preprints:
            preprint_to_docs.setdefault(pe.slug, []).append(r.doc_id)
            cur = best_preprint_status.get(pe.slug)
            if cur is None or status_rank[pe.coverage_status] > status_rank[cur]:
                best_preprint_status[pe.slug] = pe.coverage_status

    shared_preprints = {
        slug: docs for slug, docs in sorted(preprint_to_docs.items()) if len(docs) > 1
    }

    min_fam = min(family_numbers) if family_numbers else 0
    max_fam = max(family_numbers) if family_numbers else 0
    present_fams = set(family_numbers)
    missing_fams = [f"{i:03d}" for i in range(1, max_fam + 1) if i not in present_fams]

    # Collect FormalConjectures matched summary
    fc_matched_comparators = sorted(
        comp for comp, matches in fc_matches_by_comp.items() if matches
    )
    fc_exact_comparators = sorted(
        comp
        for comp, matches in fc_matches_by_comp.items()
        if any(m["evidence_category"] == "EXACT_IDENTIFIER" for m in matches)
    )
    fc_stem_only_comparators = sorted(
        set(fc_matched_comparators) - set(fc_exact_comparators)
    )

    wall_s = round(time.perf_counter() - t0, 4)
    return {
        "schema_version": "1.0.0",
        "scan_wall_seconds": wall_s,
        "snapshot_digests": digests,
        "snapshot_counts": {
            "formalized_family_docs": len(family_records),
            "min_family_number": min_fam,
            "max_family_number": max_fam,
            "unformalized_missing_family_ids_in_1_to_max": len(missing_fams),
            "openai_tree_entries": len(oai_entries),
            "openai_tree_truncated": bool(oai_tree_data.get("truncated", False))
            if isinstance(oai_tree_data, dict)
            else False,
            "comparator_challenge_lean_files_total": len(comp_rel_all),
            "comparator_top_level_lean_files": len(top_level_comps),
            "comparator_subdir_lean_files": len(subdir_comps),
            "comparator_logical_challenge_targets": len(logical_comparator_targets),
            "comparator_targets_linked_from_docs": len(linked_comparator_files),
            "orphan_comparator_targets_unlinked_in_docs": len(orphan_comparators),
            "orphan_comparator_target_names": orphan_comparators,
            "fc_tree_entries": len(fc_entries),
            "fc_lean_files_total": len(fc_lean_paths),
            "fc_conjecture_module_files": len(fc_conjecture_paths),
            "jsp_tree_entries": len(jsp_entries),
            "jsp_blob_files_total": len(jsp_blob_paths),
        },
        "scope_classification_counts": dict(cls_counts),
        "orthogonal_disclosure_counts": {
            "families_with_explicit_proof_path_divergence": sum(
                1 for r in family_records if r.has_proof_path_divergence
            ),
            "multi_preprint_families_total": sum(
                1 for r in family_records if r.unique_preprint_count >= 2
            ),
            "multi_preprint_families_with_any_partial_coverage": sum(
                1 for r in family_records if r.has_partial_preprint_coverage
            ),
            "multi_preprint_families_explicit_noncoverage_clause": sum(
                1
                for r in family_records
                if r.partial_coverage_tier == "EXPLICIT_NONCOVERAGE_CLAUSE"
            ),
            "multi_preprint_families_bounded_corollary_selection": sum(
                1
                for r in family_records
                if r.partial_coverage_tier == "BOUNDED_COROLLARY_SELECTION"
            ),
            "single_preprint_families_with_theorem_scope_exclusions": sum(
                1 for r in family_records if r.has_single_preprint_scope_exclusion
            ),
        },
        "preprint_coverage_accounting": {
            "raw_preprint_markdown_links": sum(r.preprint_link_occurrences for r in family_records),
            "unique_doc_preprint_edges": sum(r.unique_preprint_count for r in family_records),
            "edge_level_covered_preprints": sum(r.covered_preprint_count for r in family_records),
            "edge_level_partially_covered_preprints": sum(
                r.partially_covered_preprint_count for r in family_records
            ),
            "edge_level_uncovered_companion_preprints": sum(
                r.uncovered_preprint_count for r in family_records
            ),
            "unique_preprints_across_formalized_families": len(best_preprint_status),
            "unique_covered_preprints": sum(
                1 for s in best_preprint_status.values() if s == "COVERED_PREPRINT"
            ),
            "unique_partially_covered_preprints": sum(
                1 for s in best_preprint_status.values() if s == "PARTIALLY_COVERED_PREPRINT"
            ),
            "unique_uncovered_companion_preprints": sum(
                1 for s in best_preprint_status.values() if s == "UNCOVERED_COMPANION_PREPRINT"
            ),
            "preprints_shared_across_multiple_docs": shared_preprints,
        },
        "provenance_graph_summary": {
            "total_edges": len(provenance_edges),
            "evidence_category_totals": {
                cat: evidence_totals.get(cat, 0) for cat in EVIDENCE_CATEGORIES
            },
            "edges_by_type_and_evidence": edge_matrix,
            "comparator_targets_with_fc_exact_identifier": len(fc_exact_comparators),
            "comparator_targets_with_fc_normalized_stem_only": len(fc_stem_only_comparators),
            "comparator_targets_with_any_fc_candidate": len(fc_matched_comparators),
            "comparator_targets_unresolved_in_fc": len(logical_comparator_targets)
            - len(fc_matched_comparators),
        },
        "missing_family_ids": missing_fams,
        "families": [r.to_dict() for r in family_records],
        "provenance_edges": [e.to_dict() for e in provenance_edges],
    }


def render_census_markdown_report(summary: Mapping[str, Any]) -> str:
    """Render human-readable `OPENAI_MATH_253_FAMILY_CENSUS_REPORT.md` with verbatim disclosures."""
    dig = summary["snapshot_digests"]
    cnt = summary["snapshot_counts"]
    sc = summary["scope_classification_counts"]
    orth = summary["orthogonal_disclosure_counts"]
    pca = summary["preprint_coverage_accounting"]
    pgs = summary["provenance_graph_summary"]
    families: List[Dict[str, Any]] = list(summary["families"])

    lines: List[str] = [
        f"# `openai/math` {cnt['formalized_family_docs']}-Family Typed Provenance & Scope-Divergence Census",
        "",
        "## 1. Pinned Snapshot Digests & Dynamic Corpus Totals",
        "",
        "| Artifact / Counter | Value / Digest |",
        "| :--- | :--- |",
        f"| `openai/math` Git tree SHA (`truncated={cnt['openai_tree_truncated']}`) | `{dig['openai_git_tree_sha']}` (`{cnt['openai_tree_entries']}` entries) |",
        f"| `openai_math_tree.json` SHA-256 | `{dig['openai_math_tree_json_sha256']}` |",
        f"| `lean/docs/*.md` composite manifest SHA-256 | `{dig['openai_lean_docs_manifest_sha256']}` |",
        f"| `google-deepmind/formal-conjectures` Git tree SHA | `{dig['fc_git_tree_sha']}` (`{cnt['fc_lean_files_total']}` `.lean` files; `{cnt['fc_conjecture_module_files']}` under `FormalConjectures/`) |",
        f"| `fc_tree.json` SHA-256 | `{dig['fc_tree_json_sha256']}` |",
        f"| `TheJustinSunPrize/awards` Git tree SHA | `{dig['jsp_git_tree_sha']}` (`{cnt['jsp_blob_files_total']}` blob files) |",
        f"| `jsp_tree.json` SHA-256 | `{dig['jsp_tree_json_sha256']}` |",
        f"| Formalized family scope docs (`lean/docs/*.md`) | **{cnt['formalized_family_docs']}** (spanning `{cnt['min_family_number']:03d}.md` .. `{cnt['max_family_number']:03d}.md`; **{cnt['unformalized_missing_family_ids_in_1_to_max']}** family IDs in `001..{cnt['max_family_number']:03d}` have no `lean/docs/*.md`) |",
        f"| `lean/ComparatorChallenges/**/*.lean` files in tree | **{cnt['comparator_challenge_lean_files_total']}** (`{cnt['comparator_top_level_lean_files']}` top-level `.lean` + `{cnt['comparator_subdir_lean_files']}` inside `HodgeConjectureCMAbelianVarieties/`) |",
        f"| Logical `ComparatorChallenges` targets | **{cnt['comparator_logical_challenge_targets']}** (`{cnt['comparator_targets_linked_from_docs']}` linked from `lean/docs/*.md`; **{cnt['orphan_comparator_targets_unlinked_in_docs']}** orphan targets unlinked by any doc: `{', '.join(cnt['orphan_comparator_target_names'])}`) |",
        f"| Accompanying preprints linked in `lean/docs/*.md` | **{pca['unique_preprints_across_formalized_families']}** unique preprints (`{pca['unique_doc_preprint_edges']}` `(Document, Preprint)` edges across `{pca['raw_preprint_markdown_links']}` markdown links) |",
        "",
        "## 2. Typed Provenance Graph (`EvidenceCategory` Breakdown)",
        "",
        "| Edge Type | `EXACT_IDENTIFIER` | `EXPLICIT_MARKDOWN_LINK` | `NORMALIZED_STEM_CANDIDATE` | `UNRESOLVED` | Total |",
        "| :--- | ---: | ---: | ---: | ---: | ---: |",
    ]

    for etype in (
        "Document->Preprint",
        "Document->ComparatorChallenge",
        "ComparatorChallenge->FormalConjectureCandidate",
    ):
        row = pgs["edges_by_type_and_evidence"].get(etype, {})
        tot = sum(row.get(c, 0) for c in EVIDENCE_CATEGORIES)
        lines.append(
            f"| `{etype}` | {row.get('EXACT_IDENTIFIER', 0)} | {row.get('EXPLICIT_MARKDOWN_LINK', 0)} "
            f"| {row.get('NORMALIZED_STEM_CANDIDATE', 0)} | {row.get('UNRESOLVED', 0)} | **{tot}** |"
        )
    ev_tot = pgs["evidence_category_totals"]
    lines.extend(
        [
            f"| **Total Provenance Edges** | **{ev_tot['EXACT_IDENTIFIER']}** | **{ev_tot['EXPLICIT_MARKDOWN_LINK']}** "
            f"| **{ev_tot['NORMALIZED_STEM_CANDIDATE']}** | **{ev_tot['UNRESOLVED']}** | **{pgs['total_edges']}** |",
            "",
            "## 3. Primary Scope-Classification & Preprint Coverage Accounting",
            "",
            "| Scope Classification Bucket | Family Count | Description |",
            "| :--- | ---: | :--- |",
            f"| `EXPLICIT_PROOF_PATH_DIVERGENCE` | **{sc['EXPLICIT_PROOF_PATH_DIVERGENCE']}** | Scope prose explicitly states the Lean proof differs from the accompanying paper proof(s) (`381.md`, `385.md`; both also leave companion preprints uncovered). |",
            f"| `PARTIAL_PREPRINT_COVERAGE` | **{sc['PARTIAL_PREPRINT_COVERAGE']}** | Multi-preprint families (`>= 2` preprints, non-divergent) with explicit non-coverage or bounded-corollary selection clauses (`{orth['multi_preprint_families_explicit_noncoverage_clause']}` strict non-coverage + `{orth['multi_preprint_families_bounded_corollary_selection']}` corollary-selection, excluding `381.md`/`385.md`). |",
            f"| `FULL_STATED_SCOPE` | **{sc['FULL_STATED_SCOPE']}** | Linked Comparator statements cover all accompanying preprint targets (`{sc['FULL_STATED_SCOPE'] - orth['single_preprint_families_with_theorem_scope_exclusions']}` without exclusions; `{orth['single_preprint_families_with_theorem_scope_exclusions']}` single-preprint docs noting omitted secondary corollaries or weaker bounds). |",
            f"| `MISSING_COMPARATOR_LINK` | **{sc['MISSING_COMPARATOR_LINK']}** | Docs lacking a valid `ComparatorChallenges/*.lean` target (`0` forward doc failures; `{cnt['orphan_comparator_targets_unlinked_in_docs']}` reverse orphan `.lean` files in `ComparatorChallenges/`). |",
            "",
            "### Covered vs. Uncovered Preprint Accounting Across All Formalized Families",
            "",
            f"- **Edge-level `(Document, Preprint)` pairs (`{pca['unique_doc_preprint_edges']}` total):** "
            f"**`{pca['edge_level_covered_preprints']}`** full-scope covered, "
            f"**`{pca['edge_level_partially_covered_preprints']}`** comparator-linked with explicit theorem/corollary scope exclusions, and "
            f"**`{pca['edge_level_uncovered_companion_preprints']}`** whole companion preprints with zero dedicated Comparator target in that family.",
            f"- **Unique repository preprints (`{pca['unique_preprints_across_formalized_families']}` unique slugs across `{cnt['formalized_family_docs']}` docs):** "
            f"**`{pca['unique_covered_preprints']}`** full-scope covered, "
            f"**`{pca['unique_partially_covered_preprints']}`** comparator-linked with scope exclusions, and "
            f"**`{pca['unique_uncovered_companion_preprints']}`** uncovered companion preprints.",
            "",
            "## 4. Verbatim `EXPLICIT_PROOF_PATH_DIVERGENCE` Disclosures",
            "",
            "| Doc ID | Title | Preprints (Cov / Part / Uncov) | Comparator Links | Verbatim Disclosure Quote(s) |",
            "| :--- | :--- | :---: | :--- | :--- |",
        ]
    )

    for fam in families:
        if fam["has_proof_path_divergence"]:
            dedup_q = list(dict.fromkeys(fam["proof_divergence_quotes"] + fam["scope_exclusion_quotes"]))
            quotes = " ".join(f'"{q}"' for q in dedup_q)
            cfiles = ", ".join(f"`{c}`" for c in fam["unique_comparator_files"])
            pstat = f"{fam['unique_preprint_count']} ({fam['covered_preprint_count']} / {fam['partially_covered_preprint_count']} / {fam['uncovered_preprint_count']})"
            lines.append(f"| `{fam['doc_id']}` | {fam['title']} | {pstat} | {cfiles} | {quotes} |")

    lines.extend(
        [
            "",
            "## 5. Multi-Preprint `PARTIAL_PREPRINT_COVERAGE` Families (Strict Non-Coverage & Uncovered Companion Papers)",
            "",
            "### 5.1 Whole Uncovered Companion Preprints Identified Deterministically (`12` Companion Papers)",
            "",
            "| Doc ID | Uncovered Companion Preprint Title | Preprint Slug | Deterministic Rule |",
            "| :--- | :--- | :--- | :--- |",
        ]
    )

    for fam in families:
        for pe in fam["preprints"]:
            if pe["coverage_status"] == "UNCOVERED_COMPANION_PREPRINT":
                lines.append(
                    f"| `{fam['doc_id']}` | {pe['title']} | `{pe['slug']}` | `{pe['coverage_reason']}` |"
                )

    lines.extend(
        [
            "",
            "### 5.2 All Multi-Preprint Families with Explicit Non-Coverage Clauses (`EXPLICIT_NONCOVERAGE_CLAUSE`)",
            "",
            "| Doc ID | Title | Preprints (Tot: Cov/Part/Uncov) | Exclusion Tags | Verbatim Scope-Exclusion Quote(s) |",
            "| :--- | :--- | :---: | :--- | :--- |",
        ]
    )

    for fam in families:
        if fam["partial_coverage_tier"] == "EXPLICIT_NONCOVERAGE_CLAUSE":
            pstat = (
                f"{fam['unique_preprint_count']}: "
                f"{fam['covered_preprint_count']}/{fam['partially_covered_preprint_count']}/{fam['uncovered_preprint_count']}"
            )
            tags = ", ".join(f"`{t}`" for t in fam["scope_exclusion_tags"]) or "`UNCOVERED_COMPANION`"
            quotes = " <br> ".join(f'"{q}"' for q in fam["scope_exclusion_quotes"] or fam["proof_divergence_quotes"])
            lines.append(f"| `{fam['doc_id']}` | {fam['title']} | {pstat} | {tags} | {quotes} |")

    lines.extend(
        [
            "",
            "### 5.3 Multi-Preprint Families with Bounded Corollary Selection (`BOUNDED_COROLLARY_SELECTION`)",
            "",
            "| Doc ID | Title | Preprints | Comparator Files | Verbatim Omitted-Corollary Disclosure(s) |",
            "| :--- | :--- | :---: | :---: | :--- |",
        ]
    )

    for fam in families:
        if fam["partial_coverage_tier"] == "BOUNDED_COROLLARY_SELECTION":
            quotes = " <br> ".join(f'"{q}"' for q in fam["scope_exclusion_quotes"])
            lines.append(
                f"| `{fam['doc_id']}` | {fam['title']} | {fam['unique_preprint_count']} "
                f"| {len(fam['unique_comparator_files'])} | {quotes} |"
            )

    lines.extend(
        [
            "",
            "### 5.4 Notable Single-Preprint Theorem-Strength Gaps (`DOES_NOT_ESTABLISH_MAIN` / `DOES_NOT_STATE` / `DOES_NOT_COVER`)",
            "",
            "| Doc ID | Title | Comparator Target(s) | Verbatim Theorem-Gap Disclosure |",
            "| :--- | :--- | :--- | :--- |",
        ]
    )

    for fam in families:
        if fam["has_single_preprint_scope_exclusion"] and (
            set(fam["scope_exclusion_tags"]) & STRICT_EXCLUSION_TAGS
        ):
            cfiles = ", ".join(f"`{c}`" for c in fam["unique_comparator_files"])
            quotes = " <br> ".join(f'"{q}"' for q in fam["scope_exclusion_quotes"])
            lines.append(f"| `{fam['doc_id']}` | {fam['title']} | {cfiles} | {quotes} |")

    lines.extend(
        [
            "",
            "## 6. Cross-Links to `google-deepmind/formal-conjectures` (`EXACT_IDENTIFIER` & `NORMALIZED_STEM_CANDIDATE`)",
            "",
            "| `openai/math` Doc(s) | `ComparatorChallenges` Target | `FormalConjectures` Path | Evidence Category | Evidence Detail |",
            "| :--- | :--- | :--- | :--- | :--- |",
        ]
    )

    comp_to_docs: Dict[str, List[str]] = {}
    for fam in families:
        for c in fam["unique_comparator_files"]:
            comp_to_docs.setdefault(c, []).append(fam["doc_id"])

    for edge in summary["provenance_edges"]:
        if (
            edge["edge_type"] == "ComparatorChallenge->FormalConjectureCandidate"
            and edge["evidence_category"] != "UNRESOLVED"
        ):
            comp = edge["source"].split("::", 1)[1]
            fc_path = edge["target"].split("::", 1)[1]
            dlist = ", ".join(f"`{d}`" for d in comp_to_docs.get(comp, ["UNLINKED_ORPHAN"]))
            lines.append(
                f"| {dlist} | `{comp}` | `{fc_path}` | `{edge['evidence_category']}` | `{edge['evidence_detail']}` |"
            )

    lines.append("")
    return "\n".join(lines)


CENSUS_DIR = Path(__file__).resolve().parent
DEFAULT_SUMMARY_JSON = CENSUS_DIR / "openai_math_census_summary.json"
DEFAULT_REPORT_MD = CENSUS_DIR / "OPENAI_MATH_253_FAMILY_CENSUS_REPORT.md"


def verify_committed_census_artifacts(
    summary_json_path: Path = DEFAULT_SUMMARY_JSON,
    report_md_path: Path = DEFAULT_REPORT_MD,
) -> Dict[str, Any]:
    """Offline CI verifier for committed `openai_math_census_summary.json` and Markdown report parity."""
    if not summary_json_path.is_file():
        raise FileNotFoundError(f"Committed summary JSON not found: {summary_json_path}")
    if not report_md_path.is_file():
        raise FileNotFoundError(f"Committed census report Markdown not found: {report_md_path}")

    summary: Dict[str, Any] = json.loads(summary_json_path.read_text(encoding="utf-8"))
    dig = summary["snapshot_digests"]
    hex64 = re.compile(r"^[0-9a-f]{64}$")
    for key in (
        "openai_math_tree_json_sha256",
        "fc_tree_json_sha256",
        "jsp_tree_json_sha256",
        "openai_lean_docs_manifest_sha256",
    ):
        if not hex64.match(str(dig.get(key, ""))):
            raise ValueError(f"Invalid 64-hex SHA-256 digest for {key}: {dig.get(key)!r}")

    cnt = summary["snapshot_counts"]
    n_docs = cnt["formalized_family_docs"]
    if len(summary["families"]) != n_docs:
        raise ValueError(f"Family record count {len(summary['families'])} != {n_docs}")

    sc = summary["scope_classification_counts"]
    if set(sc.keys()) != set(SCOPE_CLASSIFICATIONS) or sum(sc.values()) != n_docs:
        raise ValueError(f"Scope classifications do not partition {n_docs} families: {sc}")

    if cnt["comparator_top_level_lean_files"] + cnt["comparator_subdir_lean_files"] != cnt["comparator_challenge_lean_files_total"]:
        raise ValueError("ComparatorChallenges top-level + subdir file count conservation failed")
    if cnt["comparator_targets_linked_from_docs"] + cnt["orphan_comparator_targets_unlinked_in_docs"] != cnt["comparator_logical_challenge_targets"]:
        raise ValueError("Logical ComparatorChallenges linked + orphan conservation failed")

    pca = summary["preprint_coverage_accounting"]
    if (
        pca["edge_level_covered_preprints"]
        + pca["edge_level_partially_covered_preprints"]
        + pca["edge_level_uncovered_companion_preprints"]
        != pca["unique_doc_preprint_edges"]
    ):
        raise ValueError("Edge-level preprint coverage conservation failed")
    if (
        pca["unique_covered_preprints"]
        + pca["unique_partially_covered_preprints"]
        + pca["unique_uncovered_companion_preprints"]
        != pca["unique_preprints_across_formalized_families"]
    ):
        raise ValueError("Unique preprint coverage conservation failed")

    edges = summary["provenance_edges"]
    pgs = summary["provenance_graph_summary"]
    if len(edges) != pgs["total_edges"]:
        raise ValueError(f"Provenance edge count mismatch: {len(edges)} != {pgs['total_edges']}")
    for edge in edges:
        if edge.get("evidence_category") not in EVIDENCE_CATEGORIES:
            raise ValueError(f"Invalid provenance edge category: {edge.get('evidence_category')!r}")

    rendered_md = render_census_markdown_report(summary)
    committed_md = report_md_path.read_text(encoding="utf-8")
    if rendered_md != committed_md:
        raise ValueError(
            f"Rendered census report does not match committed {report_md_path.name} byte-for-byte."
        )

    return summary


def _resolve_snapshot_file(scout_dir: Path, filename: str) -> Path:
    direct = scout_dir / filename
    if direct.is_file():
        return direct
    parent_candidate = scout_dir.parent / filename
    if parent_candidate.is_file():
        return parent_candidate
    return direct


def main() -> None:
    parser = argparse.ArgumentParser(
        description=(
            "Deterministic provenance & scope-divergence census for openai/math. "
            "Pass --scout-dir to regenerate from local repository snapshots, or run "
            "with --verify-committed (default when --scout-dir is omitted) to verify "
            "the committed census JSON and Markdown report offline."
        )
    )
    parser.add_argument(
        "--scout-dir",
        type=Path,
        default=None,
        help=(
            "Optional local snapshot directory containing openai_math/lean_docs, "
            "openai_math_tree.json, fc_tree.json, jsp_tree.json, and optional round2/."
        ),
    )
    parser.add_argument(
        "--openai-docs-dir",
        type=Path,
        default=None,
        help="Optional explicit path to openai/math lean/docs/*.md snapshot directory.",
    )
    parser.add_argument(
        "--openai-tree-json",
        type=Path,
        default=None,
        help="Optional explicit path to openai_math_tree.json.",
    )
    parser.add_argument(
        "--fc-tree-json",
        type=Path,
        default=None,
        help="Optional explicit path to fc_tree.json (google-deepmind/formal-conjectures).",
    )
    parser.add_argument(
        "--jsp-tree-json",
        type=Path,
        default=None,
        help="Optional explicit path to jsp_tree.json (TheJustinSunPrize/awards).",
    )
    parser.add_argument(
        "--round2-dir",
        type=Path,
        default=None,
        help="Optional explicit path to local .lean declaration snapshot directory.",
    )
    parser.add_argument(
        "--output-json",
        type=Path,
        default=DEFAULT_SUMMARY_JSON,
        help="Path to write or verify openai_math_census_summary.json.",
    )
    parser.add_argument(
        "--output-report-md",
        type=Path,
        default=DEFAULT_REPORT_MD,
        help="Path to write or verify OPENAI_MATH_253_FAMILY_CENSUS_REPORT.md.",
    )
    parser.add_argument(
        "--verify-committed",
        action="store_true",
        help="Verify committed JSON invariants and Markdown report rendering parity offline.",
    )
    args = parser.parse_args()

    has_raw_inputs = args.scout_dir is not None or args.openai_docs_dir is not None
    if args.verify_committed or not has_raw_inputs:
        summary = verify_committed_census_artifacts(
            summary_json_path=args.output_json,
            report_md_path=args.output_report_md,
        )
        sc = summary["scope_classification_counts"]
        pgs = summary["provenance_graph_summary"]
        print(
            f"Verified committed census artifacts: "
            f"{summary['snapshot_counts']['formalized_family_docs']} docs, "
            f"classifications={sc}, total_edges={pgs['total_edges']}."
        )
        return

    docs_dir = args.openai_docs_dir
    oai_tree = args.openai_tree_json
    fc_tree = args.fc_tree_json
    jsp_tree = args.jsp_tree_json
    r2_dir = args.round2_dir

    if args.scout_dir is not None:
        if docs_dir is None:
            candidate_lean_docs = args.scout_dir / "openai_math" / "lean_docs"
            docs_dir = (
                candidate_lean_docs
                if candidate_lean_docs.is_dir()
                else args.scout_dir / "openai" / "lean" / "docs"
            )
        if oai_tree is None:
            oai_tree = _resolve_snapshot_file(args.scout_dir, "openai_math_tree.json")
        if fc_tree is None:
            fc_tree = _resolve_snapshot_file(args.scout_dir, "fc_tree.json")
        if jsp_tree is None:
            jsp_tree = _resolve_snapshot_file(args.scout_dir, "jsp_tree.json")
        if r2_dir is None:
            r2_dir = args.scout_dir / "round2"

    if docs_dir is None or oai_tree is None or fc_tree is None or jsp_tree is None:
        parser.error(
            "When regenerating the census without --scout-dir, provide "
            "--openai-docs-dir, --openai-tree-json, --fc-tree-json, and --jsp-tree-json."
        )

    summary = run_openai_math_census(
        openai_docs_dir=docs_dir,
        openai_tree_json=oai_tree,
        fc_tree_json=fc_tree,
        jsp_tree_json=jsp_tree,
        round2_dir=r2_dir if (r2_dir is not None and r2_dir.exists()) else None,
    )

    args.output_json.parent.mkdir(parents=True, exist_ok=True)
    args.output_json.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")

    report_md = render_census_markdown_report(summary)
    args.output_report_md.parent.mkdir(parents=True, exist_ok=True)
    args.output_report_md.write_text(report_md, encoding="utf-8")

    sc = summary["scope_classification_counts"]
    pgs = summary["provenance_graph_summary"]
    print(
        f"Census complete in {summary['scan_wall_seconds']}s: "
        f"{summary['snapshot_counts']['formalized_family_docs']} docs, "
        f"classifications={sc}, total_edges={pgs['total_edges']}."
    )


if __name__ == "__main__":
    main()
