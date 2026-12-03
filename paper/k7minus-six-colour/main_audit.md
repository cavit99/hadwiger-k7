# Independent audit of the six-colour manuscript

**Verdict: GREEN.** The revised manuscript proves C21, the sharp `4n−7` bound in the 4-bilight class, and the five-connected `4n−8` theorem with its unique exception. Separate internal reconstructions of the changed global proof and the entire equality proof found no unresolved inference under the stated literature inputs.

## Provenance and simultaneous-work update, 3 December 2026

Editorial-only update preparing arXiv v2 / Zenodo v3: updated `\date` to 3 December 2026, added one two-sentence provenance and independent-work paragraph in Section 1 recording the 21 September 2026 public posting and 1–2 December 2026 Zenodo deposits (`10.5281/zenodo.24720654`, `10.5281/zenodo.24751389`), and added `KS2026` (Kawarabayashi–Simon, `arXiv:2612.03262v1`) to `references.bib`. All six mathematical proof files (`preliminaries.tex`, `rooted.tex`, `global.tex`, `fiveconnected.tex`, `finite.tex`, `deg5_figure.tex`) are byte-identical to the 1 December 2026 audited revision. Rebuilt cleanly to 16 A4 pages with zero warnings and zero overfull/underfull boxes; pages 2 and 16 were visually inspected.

| File | SHA-256 |
|---|---|
| [main.tex](main.tex) | `4edc3cbc6b354fea93fd5c7471b5cb2be53ce4aee5786b7097a24eb0bdf6dfeb` |
| [preliminaries.tex](preliminaries.tex) | `9c377ac4f38320866530c488ee042e345cc344793637a3b4dc6e11ab1a744f0c` |
| [rooted.tex](rooted.tex) | `28e5e000c0c733e8c52aeb7563d245bf716251ceb1f17d096fabf173d361af2c` |
| [global.tex](global.tex) | `2790207d02c579500e9b191bc563bd8d12b0f60bd00981f06c76ca17c54f0fde` |
| [fiveconnected.tex](fiveconnected.tex) | `dbbb35a9921cfd5f6993269e2b316105c075a9c2735d47095318df861ea4629e` |
| [finite.tex](finite.tex) | `51ddb23ddf33e6e6b942d55860f4e6578831b82e01affc9488b05d4fc4818faf` |
| [deg5_figure.tex](deg5_figure.tex) | `6bd3067d3f1e95a3884dbaeac0dd345d66b8953d8666bc72282c62fa804204ee` |
| [references.bib](references.bib) | `69ae2ae65b0fed57e4e58d561e9165bdcebc4d80aa686a41c41b6bf288605f59` |
| [main.pdf](main.pdf) | `6a6c27f9d999fedc49c4021aedeb021293f115a7f3bd6ef086377f5729d37148` |

## Exact revision, 1 December 2026

| File | SHA-256 |
|---|---|
| [main.tex](main.tex) | `2c0070270d881cf7e4f385efcab2f4e633c7e0b364b45cfc06eca88312ac0d85` |
| [preliminaries.tex](preliminaries.tex) | `9c377ac4f38320866530c488ee042e345cc344793637a3b4dc6e11ab1a744f0c` |
| [rooted.tex](rooted.tex) | `28e5e000c0c733e8c52aeb7563d245bf716251ceb1f17d096fabf173d361af2c` |
| [global.tex](global.tex) | `2790207d02c579500e9b191bc563bd8d12b0f60bd00981f06c76ca17c54f0fde` |
| [fiveconnected.tex](fiveconnected.tex) | `dbbb35a9921cfd5f6993269e2b316105c075a9c2735d47095318df861ea4629e` |
| [finite.tex](finite.tex) | `51ddb23ddf33e6e6b942d55860f4e6578831b82e01affc9488b05d4fc4818faf` |
| [deg5_figure.tex](deg5_figure.tex) | `6bd3067d3f1e95a3884dbaeac0dd345d66b8953d8666bc72282c62fa804204ee` |
| [references.bib](references.bib) | `d4d327e01d565efe8dfa0d11ca62fe3f4243bf297d8cade5f0921f12a200b168` |
| [main.pdf](main.pdf) | `40aff8bdc9d792e21bf417d0a8c25cbbb064d5478d20986ef87ea10571586c66` |

The unified manuscript has 16 A4 pages (consolidated from 24 pages by sharing the eight-vertex classification, five-cut connectivity criterion, local crossing-cut lemma, and minimum-degree-six elimination across the $4n-7$ and $4n-8$ regimes without dropping any proof step). All 16 pages were inspected from rendered PNGs, including Theorems 1.1 and 1.2 on page 1, Theorem 2.1 on page 2, the rooted target tables on pages 3 and 13, Figure 1 (the two-panel TikZ illustration of the local degree-five four-cycle and diamond configurations) on page 12, Section 7 (`fiveconnected.tex`), Appendix A on page 15, and the Use of AI and formal verification note and References on page 16. Tectonic and BibTeX completed with zero LaTeX warnings and zero overfull or underfull boxes. All `\ref`, `\eqref`, and `\cite` targets resolved cleanly.

### Cold reconstruction audit of the unified 16-page rewrite

An independent read-only reconstruction audit checked every quantifier, density inequality, connectivity claim, contraction preimage lift, cross-reference, external citation, and all 189 bag-pair checks of Appendix A across `main.tex`, `preliminaries.tex`, `rooted.tex`, `global.tex`, `fiveconnected.tex`, `finite.tex`, and `references.bib`, returning **PASS** with zero proof gaps. Three minor local precision improvements flagged during that pass were applied before sealing the hashes above: explicit handling of $e(D)\le1$ and at-most-one remaining nonedge in Lemma 2.2 (`preliminaries.tex`), allowing $|A\cup D|\ge5$ boundary branch sets in Lemma 4.5 (`rooted.tex`), and stating $N_G(U)=R\cup D$ directly for the four-cycle $U$ in Lemma 6.3 (`global.tex`). Subsequent editorial passes re-attached "with five edges to spare" specifically to the exception-free $4n-7$ bound in the Abstract and Section 1, restored the closing proof-method sentence in the Abstract, improved paragraph pacing in Lemmas 3.2–3.3, made the statement of Lemma 7.6 self-contained while unpacking its $|P|=1$ vs. $|Q|=1$ degree check, cited the September 2026 general Hadwiger disproof (`OpenAI2026`, replacing the unpublished Git note in `References` while preserving August 1 repository provenance in `README.md`), and documented the exact scope of the companion Lean 4 formalisations in `Use of AI and formal verification`.

### Citation and editorial check

The editor checked the eight bibliography records and all 30 citation
locators against the primary texts. ArXiv v1 remained the sole posted
version for all six arXiv sources as of 1 December 2026. The published
metadata for the two journal articles was checked against the publishers
and Crossref. The Norin–Totschnig entry follows the paper's byline,
including the accent in Agnès.

- Conjectures 1.4 and 1.5, Theorems 1.6, 2.6 and 2.9, Lemmas 3.1, 3.3,
  4.10 and 5.6, Observations 4.1 and 5.2, Corollary 4.2 and its proof, and
  Section 5. The introduction explicitly notes the rooted density hypothesis
  of Theorem 2.9. [Dvořák–Norin–Rahman v1](https://arxiv.org/html/2609.17760v1)
- Theorem 4 and Corollary 13 for the rooted density inputs, Theorems 1.1
  and 3.3 for the comparison results, and Lemma 1 for the quasi-five
  crossing argument. [Dvořák v1](https://arxiv.org/html/2609.13818v1),
  [Chang–Deng–Tang–Yang v1](https://arxiv.org/html/2609.26041v1),
  [Kou et al. v1](https://arxiv.org/html/2509.25809v1)
- Conjecture 21, Section 3 and Theorem 13, with the latter reproducing
  (2.4) in the Robertson–Seymour–Thomas paper. The bibliography uses
  the publisher's volume 13. The authors' copy gives volume 14 on its
  cover. [Norin–Totschnig v1](https://arxiv.org/html/2507.03244v1),
  [Robertson–Seymour–Thomas, authors' copy](https://thomas.math.gatech.edu/PAP/hadwiger.pdf),
  [Combinatorica](https://doi.org/10.1007/BF01202354)
- Theorem 5 for Mader's atom theorem. It retains that number in the journal
  article. [Kriesell–Schmidt v1](https://arxiv.org/pdf/1610.09093v1),
  [Journal of Graph Theory](https://onlinelibrary.wiley.com/doi/abs/10.1002/jgt.22243)
- September 2026 $\alpha(G)\le 2$ counterexample to general Hadwiger at large $t$ (leaving $t=7$ unaffected since $R(3,7)=23$) and public Lean 4 formalisation. [OpenAI `openai/math`](https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/A-counterexample-to-Hadwigers-conjecture-September-23-2026), [Bonnet et al.](https://github.com/EdouardBonnet/hadwiger-counterexample) (earlier independent August 1 repository provenance for the $4n-2$ critical-graph density bound remains recorded in [README.md](README.md)).

## Changed global argument

A reviewer separate from the editor reconstructed the new argument in Sections 5–7. At a five-cut with `m` missing root edges, the sum of the side densities is at least `m+3`. When both sides have density at least two, the larger side can provide every missing root edge and the smaller side supplies two compatible helpers. With a low opposite side, the heavy density is at least `m+9+ρ(G)`. This stronger, still variable expression is needed before fixing the exact density.

The proof minimizes the pair (order, edge count). If `ρ(G)≥−6`, deleting an edge keeps the density hypothesis. In a new dense bifragment, removing the restored edge's end from the first fragment keeps that fragment nonempty. At boundary five the original side density was at least three, so the shortened side is still heavy whenever needed. The second fragment has at least two vertices before restoration. These checks justify the use of minimality at equal order. Every subsequent graph reduction lowers order. The reviewer checked the revised three-vertex side, the common-vertex case of the two external triples, the degree-six and degree-seven endpoints, and the model projection through the degree-four attachments in the sharpness examples.

## Five-connected equality proof

A reviewer separate from the construction independently reconstructed the whole of [Section 7](fiveconnected.tex) (`dbbb35a9921cfd5f6993269e2b316105c075a9c2735d47095318df861ea4629e`, consolidating the prior Section 8 revision `0bde35268b4f51a0fe2db8b786ce416b81a7dcda91577e7a5b0347e4f7f920d1`). An additional reconstruction checked the two successive density-gaining contractions and the use of the localized crossing-cut lemma. The induction is on order among all five-connected counterexamples outside the eight-vertex exception.

1. On eight vertices the two surviving four-edge complements are four disjoint edges and a four-cycle with four isolates. Only the former is five-connected. Splitting one of its vertices in a five-connected graph at the required density yields at least four of its six old neighbours at each end and nine incidences in total. The two ends can absorb vertices from distinct fully seen pairs. Only the third pair can remain missing.
2. At a five-cut the side densities sum to `m+2`. The rooted table leaves exactly two heavy balances: three against three for the missing graph consisting of a triangle and a disjoint edge, and six against six for five independent roots. In either balance, a side supplies all missing root edges or two disjoint paths for a single chosen missing edge. The unique-neighbour contraction preserves internal connectivity and gives the claimed density and root contacts. The opposite model supplies every other missing edge on the same five labels. The retained side is five-connected after this substitution. In the three-against-three case, if the smaller graph is the exception, its two root vertices complete to the retained triangle are fixed. Choosing a different missing edge excludes the exception on the next substitution.
3. Heavy disjoint anticomplete sides are excluded using a five-linkage and the two-helper theorem. Every five-cut then has precisely two components. A low side containing two components already supplies two helpers adjacent to all five roots, while its heavy opposite supplies the clique. The possible three-component boundary with one missing edge can fill that edge using one component and retain the other two.
4. A contraction at a degree-five vertex with at most two common neighbours raises the density to at least `−7`. If the quotient lacks the target, the 4-bilight theorem gives two positive fragments. They lift to distinct anticomplete five-fragments and a low one has no common neighbour of the contracted ends. A two-vertex proper five-fragment must have two adjacent degree-five vertices sharing three neighbours. A second contraction forces another such pair. Both pairs are genuinely low, even if the choice of side used only the uniqueness of a neighbour. Their four vertices form a diamond with five external neighbours and density `−1`. Each of two disjoint adjacent edges of the diamond sees all five roots. The opposite side provides the clique and yields a full seven-bag model.
5. Without this outcome every eligible neighbour of the degree-five vertex leaves two anticomplete pairs on deleting it from the neighbourhood. The resulting matching-neighbourhood conclusion rules out all two-vertex fragments. The three-vertex proof checks connected paths and triangles when a degree-five vertex is present and uses the eight-vertex edge count otherwise. In the last end argument both sides of each of the two chosen cuts have order at least four. A strictly nested nontrivial fragment would contradict minimality or meet the exclusion of disjoint heavy fragments. A singleton cannot have both ends of the chosen triangle-free edge in its neighbourhood. If the chosen end contains only vertices of degree at least six, the rooted-star argument uses just those degrees, and a switch to a common degree-five neighbour gives a strict density gain if required. The corner inequalities use exactly these local facts. No global assumption excluding all singleton fragments is needed.
6. The join of a triangle with a cycle is five-connected, has `4n−9` edges, and excludes the target at every order from six. Four bags missing the triangle would give at least five adjacencies in a minor of a cycle. The separate 24-edge example is exactly the eight-vertex exceptional graph.

The written argument uses Dvořák's rooted target theorem, the stated Dvořák–Norin–Rahman tools, Mader's atom theorem and the stated disjoint-paths theorem. The final colouring implication uses Dvořák–Norin–Rahman Theorem 1.6. Chang, Deng, Tang and Yang's Theorem 3.3 gives the same helper input; their Theorem 1.1 concerns two independent deleted edges. The proof uses no computational census. The [Lean 4 companion](lean/README.md) (85 modules, `0` `sorry`s, `0` `axiom`s) formally verifies all four main theorems of the manuscript and both all-order sharpness families (plus finite vertex Menger and Mader's atom theorem), taking only the named external literature inputs as explicit theorem parameters (with three finite certificate checks via `native_decide`); the `Use of AI and formal verification` note on page 16 of `main.tex` was updated solely to reflect this completed formalisation without altering any mathematical text, and page 16 was re-inspected from rendered PNG with zero LaTeX warnings and zero overfull or underfull boxes.

## Historical review of the September manuscript

The following part of the audit identifies the earlier 16-page version at Git revision `f47fe6919563e22b74bd0dd01e2237c5b3dd3fd3`. Its version-specific findings are preserved here.

### September artifact hashes

The audited manuscript is the following frozen source and its compiled
16-page PDF. SHA-256 values identify the exact files.

| File | SHA-256 |
|---|---|
| [main.tex](main.tex) | `9a01d50b276ad4698a17f830b1b8a8cb1f72df6aa5e027570ceb2b23217601cf` |
| [preliminaries.tex](preliminaries.tex) | `154216056703898d0fe7efe8c66f1fdc3ec6765a57523a9b116fbf042ed8f1e5` |
| [rooted.tex](rooted.tex) | `850470da79df0157db15e85d3be402c60ac67bfcddd3b9b99d73028d6c0f183c` |
| [global.tex](global.tex) | `0e95903cae23f4b7474c7fb8936871d6e5d337904955fc001eece62724c6210f` |
| [finite.tex](finite.tex) | `8ed1f5f2b8cdc0dd328045d5c57e4c267ccf779ffff28f360092fbe28205be44` |
| [references.bib](references.bib) | `ded089d41254ede7b13c9dee176b7a9d032f1ee95e88ae9e48524c40381f3336` |
| [main.pdf](main.pdf) | `4284ef08ed93affecba2988ac49e65a66a29526d9cebf220aafa8f854536c2d9` |

The following underlying proofs were inspected in the original
reconstruction or the focused revision review. The manuscript contains
its own supporting proofs rather than requiring the reader to reconstruct
them from these notes.

| Source | SHA-256 |
|---|---|
| [Global density and colouring theorem](../../results/hc7_k7minus_bilight_extremal.md) | `4c48b60d4de77de2afc357ba81b47d8f2107656b5684005f743d247f894620d3` |
| [Two-helper theorem](../../results/five_root_one_missing_contact.md) | `078ba860d4cdde187cdc6e618a4e1842dd623523dbefbe3ead06544c7d8afa18` |
| [Rooted reductions](../../results/hc7_c21_rooted_density_low_degree_reduction.md) | `431bd7d7d2b5bcb59e385781234c6d7ed6824f62ee50eb8ddf49e69da792cef2` |
| [Degree-five elimination](../../results/hc7_c21_helper_degree_six.md) | `85927a0f7d1af6229930fd67f7144eac35b934c54ad504539a34d39e209020ee` |
| [Rooted dart](../../results/rooted_dart_nonroot_degree_five.md) | `37dcf256f64fca7c49a1bd4ec66021371fba9a7863bf9523597ba4b898ecfad2` |
| [Elementary nine-vertex lemma](../../results/hc7_k7minus_degree7_quotient_hand_proof.md) | `34b881c8b29ca1abfd3d322ee1aa63d7cbc5b7f132aecca7edeb682844af3bd6` |

## Editorial revision, 24 September 2026

**Verdict: GREEN for mathematical equivalence.** A reviewer separate from
the editors compared all five LaTeX sources with Git revision
`66c9cabcee92a809be95e8e3dbc2e2dc700cf656` and checked the source hashes above.
The [preceding audit](https://github.com/cavit99/hadwiger-k7/blob/66c9cabcee92a809be95e8e3dbc2e2dc700cf656/paper/k7minus-six-colour/main_audit.md)
preserves the earlier artifact hashes.

The revision standardises branch-set terminology, clarifies the proof
outline and tightens the prose. The review checked that hypotheses,
quantifiers, root ownership, density and separation conditions, induction
and lifting are unchanged. In particular, adjacency to the branch sets
at a boundary does not require adjacency to every vertex in them, and
atom minimisation remains unrestricted by density. The introduction now
explicitly attributes the exact edge count to minimality. No theorem or
proof dependency changed; this was not a fresh reconstruction of the proof
or a new review of the external literature.

The editor rebuilt the 16-page PDF without warnings, inspected every
rendered page and recorded its hash above. The author, AI-use statement,
bibliography and computation-free proof are unchanged.

## Main inferences checked

- **External tools and small root sets.** The labelled target table agrees
  with Dvořák's Theorem 4 and the version reproduced in DNR Theorem 2.6.
  Lightness for `k` roots tests boundaries of order less than `k`, rather
  than always testing order four. The root-forgetting inequality, maximal
  reducible-fragment replacement and extraction hypotheses are retained.
  When an isolator has order equal to the root count, the manuscript now
  explicitly chooses the whole-graph isolator; the total density bound
  then applies. The empty rooted clique covers zero-root isolators.
- **Reordered rooted induction.** Nonroot minimum degree five and internal
  five-connectivity follow from the basic reductions without using the
  later contraction obstruction. Consequently a violating quotient set
  cannot contain a contracted nonroot vertex: its preimage would have
  boundary at most four. A contracted root is excluded by root-freeness.
  This gives a direct, noncircular replacement for the source's compressed
  merged-interior argument. The remaining blocker has the claimed proper
  five-boundary, density one and no shared neighbour of the contracted ends.
- **Root ownership and degree five.** The adjacent degree-five pair's
  rerooted density is exactly its number of missing target edges. The
  labelled density theorem supplies those edges simultaneously. Its two
  eventual helper bags avoid all original roots. The local quasi-five
  contraction lemma was checked by its corner counts; the subsequent
  lightness argument handles both possible singleton sides. All actual
  reductions decrease order or, for edge deletion, lexicographic size,
  and lift through fixed disjoint connected preimages.
- **The padded atom.** The selected atom minimises over all eligible
  fragments, without any positive-density restriction. Padding excludes
  atoms meeting the roots, and is never used to construct a minor model.
  Mader's precise hypothesis is `S subseteq T minus the opposite fragment`;
  its overbar was checked in the rendered primary statement. The low edge
  meets the atom and has both ends outside its opposite fragment, giving
  exactly the hypotheses and the contradiction in the manuscript.
- **Global compatibility.** The expanded DNR separation argument retains
  the lower-root density and lightness assumptions. The joined models
  assign disjoint path interiors to matching root bags, including trivial
  paths at shared boundary vertices. The degree-five four-cycle cases,
  the low-side rooted-star construction and every corner case of the end
  lemma were reconstructed. Every connectivity invocation has a nonempty
  opposite side. A minimum low eligible fragment is an unrestricted end
  because a smaller heavy fragment would violate orientation consistency.
- **Terminal cases and scope.** Once six-connectivity is established,
  contractions force four common neighbours on each edge. The degree-six
  two-paths argument uses six-connectivity directly; its separation lifts
  to a proper cut of order at most five. The degree-seven reduction uses
  one entire exterior component, with a valid fixed preimage. DNR
  Theorem 1.6 supplies exactly the connectivity and density needed for the
  colouring corollary. No proper minor is assumed to inherit chromatic
  criticality, and neither theorem asserts HC7.

Primary statements and proofs inspected include
[Dvořák, Theorem 4](https://arxiv.org/html/2609.13818v1),
[DNR, Sections 2–5 and Theorem 1.6](https://arxiv.org/html/2609.17760v1),
[Kriesell–Schmidt, Theorem 5, printed page 5](https://arxiv.org/pdf/1610.09093v1),
and the RST two-paths statement reproduced as
[Norin–Totschnig, Theorem 13](https://arxiv.org/html/2507.03244v1).
The dart uses the explicitly identified terminal construction from DNR
Lemma 3.1. The local quasi-five lemma is proved in the manuscript; the
stronger global hypotheses of its cited source are not silently assumed.
The audit does not reprove the full external dependency chains.

## Elementary quotient revision

**Verdict: GREEN for the replacement.** A reviewer separate from the editor
reconstructed the complement-maximalisation argument, checked all nine
marked cases by hand and compared them with the exact Appendix A pinned
above. Edge deletion has the correct monotonicity; the five maximal forms
and nine vertex orbits are exhaustive. All displayed bags are connected
and disjoint, with exactly twenty contacts. The unchanged global reduction
contracts a whole exterior component and lifts through its fixed connected
preimage. No new hypothesis or computational premise is needed.

This replaces the earlier appendix, SHA-256
`8917dba9aecb046eed6ac3b508837a9cdcc0d6800f012cf48b85837bb377c4f4`.
The [prior review record](https://github.com/cavit99/hadwiger-k7/blob/cb8a9db56144ba8151448095e0eda82213f1ec56/paper/k7minus-six-colour/main_audit.md)
preserves the original 232-case verification, its coverage and shared-predicate
trust boundary. The original note and verifier are unchanged. The editor
reran the verifier as an optional cross-check; its certificate digest is
unchanged. It is no longer an input to the manuscript's proof.

The editor rebuilt the 16-page PDF without warnings, rendered all pages
and visually inspected pages 1 and 16. The other fourteen page renders
are byte-identical to the previous PDF. The introduction now describes
the elementary proof; the author, AI-use statement and theorem scopes
are unchanged. These build and rendering checks are the editor's report.
The separate replacement audit covers the exact proof sources.

## Prior attribution revision

**Verdict: GREEN for the editorial change.** A reviewer separate from the
editor compared the frozen sources with Git base
`373ec9d9272223063bb9df401aea80c9efb50890`. The introduction and an
immutable historical citation now recognise the repository's independent
critical-graph density reduction. The reviewer inspected the dated July
and August proofs: vertex deletion gives chromatic number seven, Mader
gives seven-connectivity, and Corollary 3 at revision `2f78c8b` gives
the density required by DNR Theorem 1.6. These Git records do not establish
the other authors' discovery dates or historical firstness.

The final colouring proof retains DNR Theorem 1.6 as its cited formulation.
The distinct rooted-density and separation inputs remain attributed to
DNR. In that revision, no theorem, mathematical argument, finite input or
verification code changed. The reviewer checked its source and PDF hashes;
the editor reported a warning-free 16-page build and visual inspection.
The linked prior review record preserves those artifact pins. The current
elementary-proof replacement and its rendering checks are recorded above.
