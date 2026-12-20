# `openai/math` 254-Family Typed Provenance & Scope-Divergence Census

## 1. Pinned Snapshot Digests & Dynamic Corpus Totals

| Artifact / Counter | Value / Digest |
| :--- | :--- |
| `openai/math` Git tree SHA (`truncated=True`) | `25d68c071b4859f800ddbe07a3d51f37830104d2` (`54999` entries) |
| `openai_math_tree.json` SHA-256 | `925a06b019168343d143c354c74c0bd31837351e93d09c21335ca8fd15764e42` |
| `lean/docs/*.md` composite manifest SHA-256 | `c88c71a0efb4cb311026d2ef48f6cacc7e73001af928b48f75811487975e431c` |
| `google-deepmind/formal-conjectures` Git tree SHA | `70ff9daba9339d32f1b828ba453acad1ed4defbb` (`2648` `.lean` files; `2338` under `FormalConjectures/`) |
| `fc_tree.json` SHA-256 | `8766c7b1721409f6f2ccdffd461a10eb2691cc2ac8fa27739b13d3392cd0e2d5` |
| `TheJustinSunPrize/awards` Git tree SHA | `f6ef7124a8569d2549c2614c6cf64e8da9b32d5e` (`65` blob files) |
| `jsp_tree.json` SHA-256 | `28472fb5a58bfce522069cbcdfa7b0ee41cd7551cedc8d4f4e62bfa492fed541` |
| Formalized family scope docs (`lean/docs/*.md`) | **254** (spanning `003.md` .. `386.md`; **132** family IDs in `001..386` have no `lean/docs/*.md`) |
| `lean/ComparatorChallenges/**/*.lean` files in tree | **722** (`462` top-level `.lean` + `260` inside `HodgeConjectureCMAbelianVarieties/`) |
| Logical `ComparatorChallenges` targets | **463** (`460` linked from `lean/docs/*.md`; **3** orphan targets unlinked by any doc: `MatrixFields.lean, SmoothPoincareClearing.lean, YamabeFamily.lean`) |
| Accompanying preprints linked in `lean/docs/*.md` | **381** unique preprints (`385` `(Document, Preprint)` edges across `386` markdown links) |

## 2. Typed Provenance Graph (`EvidenceCategory` Breakdown)

| Edge Type | `EXACT_IDENTIFIER` | `EXPLICIT_MARKDOWN_LINK` | `NORMALIZED_STEM_CANDIDATE` | `UNRESOLVED` | Total |
| :--- | ---: | ---: | ---: | ---: | ---: |
| `Document->Preprint` | 0 | 385 | 0 | 0 | **385** |
| `Document->ComparatorChallenge` | 0 | 465 | 0 | 3 | **468** |
| `ComparatorChallenge->FormalConjectureCandidate` | 10 | 0 | 45 | 413 | **468** |
| **Total Provenance Edges** | **10** | **850** | **45** | **416** | **1321** |

## 3. Primary Scope-Classification & Preprint Coverage Accounting

| Scope Classification Bucket | Family Count | Description |
| :--- | ---: | :--- |
| `EXPLICIT_PROOF_PATH_DIVERGENCE` | **2** | Scope prose explicitly states the Lean proof differs from the accompanying paper proof(s) (`381.md`, `385.md`; both also leave companion preprints uncovered). |
| `PARTIAL_PREPRINT_COVERAGE` | **37** | Multi-preprint families (`>= 2` preprints, non-divergent) with explicit non-coverage or bounded-corollary selection clauses (`8` strict non-coverage + `31` corollary-selection, excluding `381.md`/`385.md`). |
| `FULL_STATED_SCOPE` | **215** | Linked Comparator statements cover all accompanying preprint targets (`156` without exclusions; `59` single-preprint docs noting omitted secondary corollaries or weaker bounds). |
| `MISSING_COMPARATOR_LINK` | **0** | Docs lacking a valid `ComparatorChallenges/*.lean` target (`0` forward doc failures; `3` reverse orphan `.lean` files in `ComparatorChallenges/`). |

### Covered vs. Uncovered Preprint Accounting Across All Formalized Families

- **Edge-level `(Document, Preprint)` pairs (`385` total):** **`197`** full-scope covered, **`176`** comparator-linked with explicit theorem/corollary scope exclusions, and **`12`** whole companion preprints with zero dedicated Comparator target in that family.
- **Unique repository preprints (`381` unique slugs across `254` docs):** **`197`** full-scope covered, **`172`** comparator-linked with scope exclusions, and **`12`** uncovered companion preprints.

## 4. Verbatim `EXPLICIT_PROOF_PATH_DIVERGENCE` Disclosures

| Doc ID | Title | Preprints (Cov / Part / Uncov) | Comparator Links | Verbatim Disclosure Quote(s) |
| :--- | :--- | :---: | :--- | :--- |
| `381.md` | Exotic four-spheres and the smooth Poincaré conjecture | 6 (1 / 0 / 5) | `SmoothPoincare.lean` | "The formalized proof differs from the arguments in the accompanying papers." |
| `385.md` | Beal’s conjecture and powerful progressions | 4 (0 / 1 / 3) | `Beal.lean`, `FermatLastTheorem.lean` | "The Lean proof of Beal’s conjecture differs from the proof in the first paper, and the formalization does not cover the main results of the other three papers." |

## 5. Multi-Preprint `PARTIAL_PREPRINT_COVERAGE` Families (Strict Non-Coverage & Uncovered Companion Papers)

### 5.1 Whole Uncovered Companion Preprints Identified Deterministically (`12` Companion Papers)

| Doc ID | Uncovered Companion Preprint Title | Preprint Slug | Deterministic Rule |
| :--- | :--- | :--- | :--- |
| `381.md` | Gluing, sweep operators and skein width in dimension four | `Gluing-sweep-operators-and-skein-width-in-dimension-four-December-4-2026` | `single_comparator_target_across_multi_paper_divergent_family` |
| `381.md` | A smoothly knotted two-sphere with infinite cyclic knot group | `A-smoothly-knotted-two-sphere-with-infinite-cyclic-knot-group-December-4-2026` | `single_comparator_target_across_multi_paper_divergent_family` |
| `381.md` | Polynomial monopole degrees and infinitely many exotic four-spheres | `Polynomial-monopole-degrees-and-infinitely-many-exotic-four-spheres-December-4-2026` | `single_comparator_target_across_multi_paper_divergent_family` |
| `381.md` | The exact Yamabe invariant of an exotic four-sphere | `The-exact-Yamabe-invariant-of-an-exotic-four-sphere-December-4-2026` | `single_comparator_target_across_multi_paper_divergent_family` |
| `381.md` | The connected-sum monoid of smooth homotopy four-spheres | `The-connected-sum-monoid-of-smooth-homotopy-four-spheres-December-4-2026` | `single_comparator_target_across_multi_paper_divergent_family` |
| `382.md` | Arithmetic tensor geometry | `Arithmetic-tensor-geometry-December-11-2026` | `explicit_do_not_cover_title_match:tensor` |
| `382.md` | Adelic comparison for tensors and Hodge filtrations | `Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026` | `explicit_do_not_cover_title_match:adelic,comparison,filtrations,hodge` |
| `382.md` | Monodromy and algebraic relations among periods | `Monodromy-and-algebraic-relations-among-periods-December-11-2026` | `explicit_do_not_cover_title_match:monodromy,relations` |
| `382.md` | The Mumford–Tate conjecture for abelian varieties | `The-Mumford-Tate-conjecture-for-abelian-varieties-December-11-2026` | `explicit_do_not_cover_title_match:abelian,mumford,tate,varieties` |
| `385.md` | The Erdős–Mollin–Walsh conjecture and gaps in powerful progressions | `The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026` | `explicit_other_3_papers_exclusion:does not cover the main results of the other three papers` |
| `385.md` | Simultaneous adelic comparison and arithmetic tensor geometry | `Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026` | `explicit_other_3_papers_exclusion:does not cover the main results of the other three papers` |
| `385.md` | Absolute spectral height inequalities on the projective line | `Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026` | `explicit_other_3_papers_exclusion:does not cover the main results of the other three papers` |

### 5.2 All Multi-Preprint Families with Explicit Non-Coverage Clauses (`EXPLICIT_NONCOVERAGE_CLAUSE`)

| Doc ID | Title | Preprints (Tot: Cov/Part/Uncov) | Exclusion Tags | Verbatim Scope-Exclusion Quote(s) |
| :--- | :--- | :---: | :--- | :--- |
| `222.md` | Perceptron free energies and microscopic jamming exponents | 2: 0/2/0 | `DOES_NOT_ESTABLISH_MAIN` | "It does not assert convergence of the finite-system pressure or the paper's extension to all bounded Borel log-potentials." |
| `237.md` | The three-quarter exponent for honeycomb self-avoiding walk | 4: 0/4/0 | `DOES_NOT_STATE`, `OUTSIDE_SELECTED_SCOPE` | "The paper's $h^{4/3+o(1)}$ mean-length law and its central-visit and hexagonal-chord exponents are outside them." <br> "It does not state the paper's small-force exponent, near-critical correlation scale, or the $3/4$ spatial and moment laws." <br> "That length law, its lower bound for the normalizing mass, the arch and strip mean laws, and the remaining moment and renewal conclusions are outside this supporting comparison." |
| `266.md` | Exactly three mutually unbiased bases in dimension six | 2: 0/2/0 | `DOES_NOT_ESTABLISH_MAIN`, `OUTSIDE_SELECTED_SCOPE`, `WEAKER_BOUND` | "The linked formalization proves a weaker family bound: every family in its mutually unbiased bases model has at most five members." <br> "The selected statement does not establish the paper's upper bound of three or its computer-assisted exclusion of four arbitrary bases." <br> "The paper's full character-sum vanishing theorem and its mutually unbiased bases bound are outside this selected statement." |
| `360.md` | Weak MTW curvature gives convexity and regular optimal transport | 2: 0/2/0 | `DOES_NOT_COVER` | "The latter finite-family result does not cover the paper's arbitrary-potential local-injectivity assertion." |
| `379.md` | Euclidean tensor geometry and its applications to complexity and combinatorics | 7: 0/7/0 | `REMAINS_UNFORMALIZED` | "The paper’s extension to infinite-dimensional real Hilbert spaces remains unformalized." <br> "The paper’s explicit $n^{\Omega((\log n)^{1/12})}$ lower bound for the $n\times n$ grid remains unformalized." <br> "The paper’s stronger $\exp(c(\log N)^2/(\log\log N)^2)$ lower bound for circuits approximating only the degree-$N$ coefficients of these polynomials remains unformalized." <br> "The paper’s $\Omega(Jn\sqrt{\log n})$ lower bound for $J\ge1$ independent products remains unformalized, even for a single product." <br> "The paper’s corresponding upper and conditional lower bounds for exact integer division and integer square root remain unformalized." <br> "The paper’s lower bound of $\lceil n^{9/4}/2\rceil$ on the number of nonscalar multiplication or division gates at each side length $n\ge2$ remains unformalized." <br> "For sets of size at most $k$, the paper’s threshold $B_r^k$ with $\log B_r=O((\log r)^4(\log\log(2r))^{5/2})$ remains unformalized." |
| `381.md` | Exotic four-spheres and the smooth Poincaré conjecture | 6: 1/0/5 | `UNCOVERED_COMPANION` | "The formalized proof differs from the arguments in the accompanying papers." |
| `382.md` | Arithmetic tensor geometry, periods and transcendence | 8: 0/4/4 | `DOES_NOT_COVER`, `DOES_NOT_STATE` | "The Comparator statements do not cover the papers’ general tensor bounds, adelic comparison of Hodge filtrations, monodromy theorem for period relations, or the Mumford–Tate conjecture for abelian varieties." <br> "They also do not state decidability of the real exponential field, Gross’s leading-term formula, or the $p$-adic exponential graph’s local dimension formula." |
| `385.md` | Beal’s conjecture and powerful progressions | 4: 0/1/3 | `DOES_NOT_COVER` | "The Lean proof of Beal’s conjecture differs from the proof in the first paper, and the formalization does not cover the main results of the other three papers." |

### 5.3 Multi-Preprint Families with Bounded Corollary Selection (`BOUNDED_COROLLARY_SELECTION`)

| Doc ID | Title | Preprints | Comparator Files | Verbatim Omitted-Corollary Disclosure(s) |
| :--- | :--- | :---: | :---: | :--- |
| `003.md` | The quasi-Riemann hypothesis | 2 | 4 | "The paper's later applications are not included." |
| `039.md` | Nagata’s conjecture and maximal Seshadri constants | 2 | 2 | "Outside it, the constant is $\sqrt{L^2/r}$ and the boundary class defining this Seshadri constant on the point blowup is nef." |
| `049.md` | A stable-coordinate counterexample in four variables | 2 | 3 | "The three-variable case is not covered." |
| `052.md` | Tangent splittings and product decompositions | 2 | 2 | "Automatic integrability and the paper's additional corollaries are not included." |
| `087.md` | The Mahler conjectures, functional inequalities and polar-product symplectic width | 3 | 4 | "The nonsymmetric Mahler conjecture and the functional inequalities are not included." <br> "The paper's functional inequality is outside this selected statement." <br> "An embedding at capacity exactly $4$ is not asserted." |
| `088.md` | Sharp projection-body inequalities and a counterexample to simplex maximization | 2 | 3 | "Other inequalities in the projection-body family are not included." <br> "The paper's exponential-factor result for every sufficiently large dimension is not included." |
| `090.md` | Triangular-lattice optimality, long-range Riesz and Coulomb energies, and spherical logarithmic energy | 2 | 4 | "The separate uniqueness statement for periodic equality cases is outside this selected theorem." |
| `099.md` | The sharp exponential scale of edit-distance distortion | 3 | 4 | "The paper's constant-distortion binary conversion and the companion upper embedding theorem are outside them." |
| `100.md` | Cylinder coverings below the half-area bound | 4 | 3 | "The affine extension of the directionwise conclusion to every nondegenerate tetrahedron is outside the selected regular-tetrahedron statements." |
| `113.md` | Approximate counting and entropy of perfect matchings | 2 | 6 | "The paper's sharp global face-dimension bound is not part of that selected statement." |
| `116.md` | Uniform black-box noncommutative identity testing across characteristics | 2 | 2 | "The paper's deterministic polynomial bit-construction bound and matrix-dimension bound $O(ns^2)$ are not separately asserted in it." |
| `129.md` | Exponential state costs for two-way automata | 2 | 3 | "The separate results about one-way liveness and the Sakoda–Sipser problem are outside this scope." |
| `133.md` | The computational complexity of Weisfeiler–Leman refinement | 4 | 4 | "The paper's conditional running-time exclusions are outside these selected construction statements." |
| `140.md` | Memory–sample lower bounds for noiseless Gaussian regression | 6 | 8 | "The formalized streaming result uses the $2/3$ threshold; the stronger $3/5$ variant is outside this scope." <br> "The separate streaming consequences and several intermediate comparison constructions are outside this selection." |
| `157.md` | Graph coloring, clique minors, and Colin de Verdière invariants | 2 | 2 | "The paper's fractional-chromatic strengthening and the Colin de Verdière consequence are outside this selected statement." |
| `162.md` | Counterexamples to Ryser’s covering conjecture | 2 | 3 | "Equal part sizes and numerical thresholds are not asserted." |
| `167.md` | Planar distinct distances and unit-distance bounds | 2 | 2 | "The separate unit-distance power-saving theorem is not included." |
| `197.md` | A torsion-free group algebra that is not directly finite | 3 | 4 | "The further conclusion that the group is nonsofic is outside these statements." <br> "The paper's additional spectral-measure integral conclusion is not included." |
| `199.md` | Counterexamples to Auslander–Reiten, Tachikawa and related homological conjectures | 2 | 2 | "The later field-extension, endomorphism-algebra, and related homological consequences are not included." |
| `205.md` | Saxl’s conjecture and universal tensor squares | 2 | 2 | "The stronger claim that every constituent appears in the orbit span of one prescribed tensor is not included." |
| `227.md` | Critical SK autocorrelation processes and dynamics across the temperature transition | 4 | 5 | "The paper's full range $\beta<1$, explicit cutoff location, and continuous-time conclusion are outside this selected statement." |
| `238.md` | Optimal logarithmic mixing of the Thorp shuffle | 10 | 13 | "The paper's asymptotic conclusion about the product of two random permutations is outside this selected finite estimate." <br> "These are the earlier nine statements associated with the paper; its changed later statements and six other result blocks are outside this scope." <br> "The paper's full physical-mixing conclusion is outside these selected representation estimates." <br> "The bounded regular-moment and other moment/rank conclusions are not included." <br> "These selected estimates support the paper's full-density argument; the full $L^2$ and total-variation mixing conclusion is outside them." <br> "Physical-shuffle law identification is not included." <br> "The Thorp mixing consequence is outside this selected statement." |
| `243.md` | Separating choiceless counting from polynomial time and witnessed choice | 2 | 2 | "The separate witnessed-symmetric-choice result is not included." |
| `250.md` | Boone–Higman embeddings with higher finiteness | 3 | 3 | "The paper's converse about recursively presented subgroups is not included." |
| `254.md` | Classifying spaces and geometric obstructions for Artin groups | 3 | 3 | "Later corollaries in the manuscript are not included." |
| `263.md` | The ionization and generalized ionization conjectures | 2 | 2 | "The energy uses the full antisymmetric Sobolev form domain; fixed-$m$ convergence and ground-state attainment are outside this statement." <br> "Ground states are inputs to the statement; their existence is not asserted separately." |
| `269.md` | Uniform Laughlin gap and stability under bounded scalar disorder | 2 | 4 | "Stability under projected one-body potentials and uniqueness of the perturbed ground state are outside it." |
| `331.md` | Reflexive midpoint convexity and diamond distortion | 7 | 7 | "These retain their stated support, head, and tail hypotheses; the remaining auxiliary assertions of the paper are outside this scope." |
| `350.md` | Yau’s nodal bounds: surfaces and higher dimensions | 3 | 3 | "The known lower bound is not part of this selected statement." |
| `376.md` | Universal computation in forced Navier–Stokes flows | 4 | 6 | "The paper's fixed-particle halting detector and its reciprocal maps on solid boxes are outside its scope." |
| `386.md` | The Birch and Swinnerton-Dyer rank conjecture and Tate–Shafarevich groups | 4 | 5 | "The third paper’s extension to higher symmetric powers is not part of this formalization." <br> "The fourth paper’s extension to smooth proper varieties of arbitrary dimension over finitely generated fields of positive characteristic is outside this scope." |

### 5.4 Notable Single-Preprint Theorem-Strength Gaps (`DOES_NOT_ESTABLISH_MAIN` / `DOES_NOT_STATE` / `DOES_NOT_COVER`)

| Doc ID | Title | Comparator Target(s) | Verbatim Theorem-Gap Disclosure |
| :--- | :--- | :--- | :--- |
| `097.md` | The Euclidean Steinitz–Bergström bound | `SteinitzBergstrom.lean` | "The result is existential and does not supply an online algorithm." |
| `112.md` | Beyond the square-root exponent for depth-three circuits | `DepthThree.lean` | "The result does not assert a fixed exponent $n^{1/2+\varepsilon}$ or a lower bound for unrestricted depth." |
| `126.md` | Exponential semidefinite complexity of perfect matching | `MatchingAffineLift.lean`, `MatchingPSD.lean` | "They do not state the paper's exponential bound for every fixed positive shift." |
| `195.md` | A counterexample to the small Cohen–Macaulay module conjecture | `SurfaceConeCandidateSupport.lean` | "The resulting existence statement gives only the ring properties above; it does not assert the absence of small Cohen–Macaulay modules." <br> "That conclusion, the numerical obstruction used to prove it, and the counterexample essentially of finite type are outside this comparison." <br> "The candidate's ring properties alone do not establish the counterexample." |
| `260.md` | Spacetime Penrose inequalities: enclosing area, charge, rotation, and anti-de Sitter extensions | `CKSBondiPenrose.lean` | "The paper's general Bondi–Penrose inequality for possibly disconnected weakly trapped boundaries remains unformalized." |
| `261.md` | Localization and delocalization in the Anderson model | `PlanarAndersonSpectrum.lean` | "It does not assert the pure-point spectral type claimed in the accompanying paper." |
| `280.md` | Unitary vertex operator algebras and conformal nets | `VertexAlgebraNet.lean` | "The selected statement does not include complete rationality of the net, unitarizability of all simple modules, the braided tensor equivalence, or the classification of local extensions described in the paper." |
| `301.md` | Trace cones and Razak–Jacelon stabilization | `TraceIdealTransportSupport.lean` | "This comparison does not establish that conclusion." <br> "Existence of the stabilization models, norm uniqueness, and final intertwining are also outside it." |
| `372.md` | Global uniqueness in smooth isotropic elasticity | `ElasticityUniqueness.lean` | "The selected statement is uniqueness; it does not supply a reconstruction algorithm." |

## 6. Cross-Links to `google-deepmind/formal-conjectures` (`EXACT_IDENTIFIER` & `NORMALIZED_STEM_CANDIDATE`)

| `openai/math` Doc(s) | `ComparatorChallenges` Target | `FormalConjectures` Path | Evidence Category | Evidence Detail |
| :--- | :--- | :--- | :--- | :--- |
| `076.md` | `AsymptoticallyMinimalLittlewood.lean` | `FormalConjectures/Wikipedia/LittlewoodConjecture.lean` | `NORMALIZED_STEM_CANDIDATE` | `distinctive_conjecture_stem:littlewood` |
| `199.md` | `AuslanderReiten.lean` | `FormalConjectures/Paper/AuslanderReiten.lean` | `EXACT_IDENTIFIER` | `exact_module_filename:AuslanderReiten.lean` |
| `386.md` | `BSD.lean` | `FormalConjectures/Millennium/BSD.lean` | `EXACT_IDENTIFIER` | `exact_module_filename:BSD.lean` |
| `385.md` | `Beal.lean` | `FormalConjectures/Wikipedia/BealConjecture.lean` | `NORMALIZED_STEM_CANDIDATE` | `normalized_stripped_stem:beal` |
| `250.md` | `BooneHigman.lean` | `FormalConjectures/Wikipedia/BooneHigmanConjecture.lean` | `NORMALIZED_STEM_CANDIDATE` | `normalized_stripped_stem:boonehigman` |
| `156.md` | `BorsukNine.lean` | `FormalConjectures/Wikipedia/BorsukConjecture.lean` | `NORMALIZED_STEM_CANDIDATE` | `distinctive_conjecture_stem:borsuk` |
| `072.md` | `Brennan.lean` | `FormalConjectures/Wikipedia/Brennanconjecture.lean` | `NORMALIZED_STEM_CANDIDATE` | `normalized_stripped_stem:brennan` |
| `005.md` | `Catalan.lean` | `FormalConjectures/Wikipedia/Catalan.lean` | `EXACT_IDENTIFIER` | `exact_module_filename:Catalan.lean` |
| `005.md` | `Catalan.lean` | `FormalConjectures/Wikipedia/FermatCatalanConjecture.lean` | `NORMALIZED_STEM_CANDIDATE` | `distinctive_comparator_stem:catalan` |
| `179.md` | `CirculantHadamard.lean` | `FormalConjectures/Arxiv/2402.13202/CirculantHadamard.lean` | `EXACT_IDENTIFIER` | `exact_module_filename:CirculantHadamard.lean` |
| `179.md` | `CirculantHadamard.lean` | `FormalConjectures/Wikipedia/Hadamard.lean` | `NORMALIZED_STEM_CANDIDATE` | `distinctive_conjecture_stem:hadamard` |
| `383.md` | `ClassicalABC.lean` | `FormalConjectures/Wikipedia/ABC.lean` | `NORMALIZED_STEM_CANDIDATE` | `distinctive_conjecture_stem:abc` |
| `382.md` | `ComplexFourExponentials.lean` | `FormalConjectures/Wikipedia/Exponentials.lean` | `NORMALIZED_STEM_CANDIDATE` | `distinctive_conjecture_stem:exponentials` |
| `119.md` | `CourtadeKumar.lean` | `FormalConjectures/Paper/CourtadeKumar.lean` | `EXACT_IDENTIFIER` | `exact_module_filename:CourtadeKumar.lean` |
| `251.md` | `Dixmier.lean` | `FormalConjectures/Arxiv/math.0608009/DixmierConjecture.lean` | `NORMALIZED_STEM_CANDIDATE` | `normalized_stripped_stem:dixmier` |
| `251.md` | `DixmierAllDiscrete.lean` | `FormalConjectures/Arxiv/math.0608009/DixmierConjecture.lean` | `NORMALIZED_STEM_CANDIDATE` | `distinctive_conjecture_stem:dixmier` |
| `383.md` | `EffectiveABC.lean` | `FormalConjectures/Wikipedia/ABC.lean` | `NORMALIZED_STEM_CANDIDATE` | `distinctive_conjecture_stem:abc` |
| `172.md` | `EuclideanRamsey.lean` | `FormalConjectures/Paper/EuclideanRamseyCircle.lean` | `NORMALIZED_STEM_CANDIDATE` | `multi_token_superset:euclidean_ramsey` |
| `172.md` | `EuclideanRamseyCircle.lean` | `FormalConjectures/Paper/EuclideanRamseyCircle.lean` | `EXACT_IDENTIFIER` | `exact_module_filename:EuclideanRamseyCircle.lean` |
| `384.md` | `ExtendedRiemannHypothesis.lean` | `FormalConjectures/Millennium/RiemannHypothesis.lean` | `NORMALIZED_STEM_CANDIDATE` | `distinctive_conjecture_stem:riemann` |
| `073.md` | `FalconerAllDimensions.lean` | `FormalConjectures/Wikipedia/Falconer.lean` | `NORMALIZED_STEM_CANDIDATE` | `distinctive_conjecture_stem:falconer` |
| `385.md` | `FermatLastTheorem.lean` | `FormalConjectures/Wikipedia/Fermat.lean` | `NORMALIZED_STEM_CANDIDATE` | `distinctive_conjecture_stem:fermat` |
| `376.md` | `ForcedNavierStokesComputation.lean` | `FormalConjectures/Millennium/NavierStokes.lean` | `NORMALIZED_STEM_CANDIDATE` | `multi_token_subset:navier_stokes` |
| `382.md` | `FourExponentials.lean` | `FormalConjectures/Wikipedia/Exponentials.lean` | `NORMALIZED_STEM_CANDIDATE` | `distinctive_conjecture_stem:exponentials` |
| `386.md` | `FunctionFieldBSD.lean` | `FormalConjectures/Millennium/BSD.lean` | `NORMALIZED_STEM_CANDIDATE` | `distinctive_conjecture_stem:bsd` |
| `266.md` | `HadamardCubeFiber.lean` | `FormalConjectures/Wikipedia/Hadamard.lean` | `NORMALIZED_STEM_CANDIDATE` | `distinctive_conjecture_stem:hadamard` |
| `369.md` | `HotSpots.lean` | `FormalConjectures/Paper/HotSpots.lean` | `EXACT_IDENTIFIER` | `exact_module_filename:HotSpots.lean` |
| `197.md` | `KaplanskyDirectFiniteness.lean` | `FormalConjectures/Wikipedia/Kaplansky.lean` | `NORMALIZED_STEM_CANDIDATE` | `distinctive_conjecture_stem:kaplansky` |
| `197.md` | `KaplanskyFinitelyPresented.lean` | `FormalConjectures/Wikipedia/Kaplansky.lean` | `NORMALIZED_STEM_CANDIDATE` | `distinctive_conjecture_stem:kaplansky` |
| `294.md` | `KaplanskyQuasitrace.lean` | `FormalConjectures/Wikipedia/Kaplansky.lean` | `NORMALIZED_STEM_CANDIDATE` | `distinctive_conjecture_stem:kaplansky` |
| `294.md` | `KaplanskyStableFiniteness.lean` | `FormalConjectures/Wikipedia/Kaplansky.lean` | `NORMALIZED_STEM_CANDIDATE` | `distinctive_conjecture_stem:kaplansky` |
| `076.md` | `LittlewoodFiniteFlatness.lean` | `FormalConjectures/Wikipedia/LittlewoodConjecture.lean` | `NORMALIZED_STEM_CANDIDATE` | `distinctive_conjecture_stem:littlewood` |
| `087.md` | `MahlerConjecture.lean` | `FormalConjectures/Wikipedia/LehmerMahlerMeasureProblem.lean` | `NORMALIZED_STEM_CANDIDATE` | `distinctive_comparator_stem:mahler` |
| `087.md` | `MahlerConjecture.lean` | `FormalConjectures/Wikipedia/Mahler32.lean` | `NORMALIZED_STEM_CANDIDATE` | `distinctive_comparator_stem:mahler` |
| `087.md` | `MahlerConjecture.lean` | `FormalConjectures/Wikipedia/MultivariableMahlerMeasure.lean` | `NORMALIZED_STEM_CANDIDATE` | `distinctive_comparator_stem:mahler` |
| `039.md` | `Nagata.lean` | `FormalConjectures/Arxiv/2611.26641/NagataHigman.lean` | `NORMALIZED_STEM_CANDIDATE` | `distinctive_comparator_stem:nagata` |
| `376.md` | `NavierStokesAlternating.lean` | `FormalConjectures/Millennium/NavierStokes.lean` | `NORMALIZED_STEM_CANDIDATE` | `multi_token_subset:navier_stokes` |
| `376.md` | `NavierStokesVelocity.lean` | `FormalConjectures/Millennium/NavierStokes.lean` | `NORMALIZED_STEM_CANDIDATE` | `multi_token_subset:navier_stokes` |
| `197.md` | `OddKaplansky.lean` | `FormalConjectures/Wikipedia/Kaplansky.lean` | `NORMALIZED_STEM_CANDIDATE` | `distinctive_conjecture_stem:kaplansky` |
| `382.md` | `PadicSchanuel.lean` | `FormalConjectures/Wikipedia/Schanuel.lean` | `NORMALIZED_STEM_CANDIDATE` | `distinctive_conjecture_stem:schanuel` |
| `155.md` | `PeriodicTilingThree.lean` | `FormalConjectures/Arxiv/2211.15847/PeriodicTilingConjecture.lean` | `NORMALIZED_STEM_CANDIDATE` | `multi_token_subset:periodic_tiling` |
| `073.md` | `PlanarFalconer.lean` | `FormalConjectures/Wikipedia/Falconer.lean` | `NORMALIZED_STEM_CANDIDATE` | `distinctive_conjecture_stem:falconer` |
| `003.md` | `QuasiRiemannHypothesis.lean` | `FormalConjectures/Millennium/RiemannHypothesis.lean` | `NORMALIZED_STEM_CANDIDATE` | `distinctive_conjecture_stem:riemann` |
| `382.md` | `RiemannZetaValues.lean` | `FormalConjectures/Wikipedia/RiemannZetaValues.lean` | `EXACT_IDENTIFIER` | `exact_module_filename:RiemannZetaValues.lean` |
| `382.md` | `RiemannZetaValues.lean` | `FormalConjectures/Millennium/RiemannHypothesis.lean` | `NORMALIZED_STEM_CANDIDATE` | `distinctive_conjecture_stem:riemann` |
| `382.md` | `Schanuel.lean` | `FormalConjectures/Wikipedia/Schanuel.lean` | `EXACT_IDENTIFIER` | `exact_module_filename:Schanuel.lean` |
| `382.md` | `SchanuelDiscrepancies.lean` | `FormalConjectures/Wikipedia/Schanuel.lean` | `NORMALIZED_STEM_CANDIDATE` | `distinctive_conjecture_stem:schanuel` |
| `173.md` | `SeymourSecondNeighborhood.lean` | `FormalConjectures/Wikipedia/SeymourSecondNeighborhoodConjecture.lean` | `NORMALIZED_STEM_CANDIDATE` | `normalized_stripped_stem:seymoursecondneighborhood` |
| `383.md` | `SharpHigherABC.lean` | `FormalConjectures/Wikipedia/ABC.lean` | `NORMALIZED_STEM_CANDIDATE` | `distinctive_conjecture_stem:abc` |
| `161.md` | `SidorenkoCounterexample.lean` | `FormalConjectures/Wikipedia/SidorenkoConjecture.lean` | `NORMALIZED_STEM_CANDIDATE` | `distinctive_conjecture_stem:sidorenko` |
| `381.md` | `SmoothPoincare.lean` | `FormalConjectures/Millennium/Poincare.lean` | `NORMALIZED_STEM_CANDIDATE` | `distinctive_conjecture_stem:poincare` |
| `UNLINKED_ORPHAN` | `SmoothPoincareClearing.lean` | `FormalConjectures/Millennium/Poincare.lean` | `NORMALIZED_STEM_CANDIDATE` | `distinctive_conjecture_stem:poincare` |
| `379.md` | `Sunflower.lean` | `FormalConjectures/Wikipedia/ErdosRadoSunflowerConjecture.lean` | `NORMALIZED_STEM_CANDIDATE` | `distinctive_comparator_stem:sunflower` |
| `382.md` | `TranscendentalExpExp.lean` | `FormalConjectures/Wikipedia/Transcendental.lean` | `NORMALIZED_STEM_CANDIDATE` | `distinctive_conjecture_stem:transcendental` |
| `382.md` | `ZagierMZV.lean` | `FormalConjectures/Paper/ZagierMZV.lean` | `EXACT_IDENTIFIER` | `exact_module_filename:ZagierMZV.lean` |
