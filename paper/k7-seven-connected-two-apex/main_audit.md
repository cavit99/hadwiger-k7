# Independent audit of the seven-connected two-apex manuscript

**Verdict: GREEN.** The revised manuscript proves Theorem 1.1 and Corollaries 1.2–1.4. The proof comparison and reconstruction found no unresolved mathematical inference under the stated literature inputs. This is a separate internal audit.

## Exact revision, 10 December 2026 (JCTB preflight reseal)

| File | SHA-256 |
|---|---|
| [main.tex](main.tex) | `4629aaa10237fdc3db0daa97d7599b99e436a6c5e2993ee46409a11717b974ba` |
| [preliminaries.tex](preliminaries.tex) | `e7c85c3f18eb8e1ff2b9d4dd828b45c906f9fbae74b9b86bed7681f533281767` |
| [surfaces.tex](surfaces.tex) | `834113711769d23b5144b582beac37cc37d119fbaa0030aeb3af59a169286791` |
| [high_tangle.tex](high_tangle.tex) | `02deb40a58f324bdecd51a544f5ab4df55a1da561927afb5855032fbbc09651d` |
| [bounded_tw.tex](bounded_tw.tex) | `0253d2863c5ce0f716a3d53dbdc01505c6e0db6d2d29db8702928f8c073bedcf` |
| [references.bib](references.bib) | `05c027f7d4e79fd70f6c080064b1c666f9438912fb3b241f46491db9e1e59248` |
| [main.pdf](main.pdf) | `774e06c130fcdbe83dda710477d15e59f59f0a382e948f7ad9ba0da53011f294` |
| [Lean verification guide](lean/README.md) | `74d9e54b6ee61841da9d908be0cf9dea348ad6c04a998c9ddea7d52fd5c3287c` |

Editorial and reproduction preflight only (no mathematical changes; `preliminaries.tex`, `surfaces.tex`, `high_tangle.tex`, `bounded_tw.tex`, and `references.bib` are byte-identical to the 4 December seal):

- Shortened the abstract from 261 to 224 words (within JCTB's 250-word limit), added `\address{Independent researcher}`, added the `Funding and competing interests` section, and pinned the formalisation citation to commit `b40845ce` (recording `MainTheorems.lean`'s zero-`FourColorPlanarity` import split from `3ee27a2a`).
- Updated `lean/README.md` to build all eight Lean targets imported by `VerifyIntegrated.lean` and expanded `lean/cache-roots.txt` to all 287 Mathlib imports across `Paper2`, `FourColorPlanarity`, and `GraphMinor` (verified `14/14` downloads via `xargs lake exe cache get`).
- Re-verified live on 10 December 2026: all 8,638 Lean build jobs succeed and `lake env lean --trust=0 VerifyIntegrated.lean` exits 0 with `Audited 34945 Paper 2 declarations` and dependencies strictly restricted to `[propext, Classical.choice, Quot.sound]`.
- Rebuilt `main.pdf` with Tectonic (44 A4 pages, six figures, zero errors, zero undefined references/citations, zero overfull boxes; pages 1, 43, and 44 visually inspected).

## Previous revision, 4 December 2026 (attribution and disclosure reseal)

| File | SHA-256 |
|---|---|
| [main.tex](main.tex) | `814c9e90ab0fa905d3f39ddf3db5eff892e7b57ad51e47d14c45e100b4816496` |
| [preliminaries.tex](preliminaries.tex) | `e7c85c3f18eb8e1ff2b9d4dd828b45c906f9fbae74b9b86bed7681f533281767` |
| [surfaces.tex](surfaces.tex) | `834113711769d23b5144b582beac37cc37d119fbaa0030aeb3af59a169286791` |
| [high_tangle.tex](high_tangle.tex) | `02deb40a58f324bdecd51a544f5ab4df55a1da561927afb5855032fbbc09651d` |
| [bounded_tw.tex](bounded_tw.tex) | `0253d2863c5ce0f716a3d53dbdc01505c6e0db6d2d29db8702928f8c073bedcf` |
| [references.bib](references.bib) | `05c027f7d4e79fd70f6c080064b1c666f9438912fb3b241f46491db9e1e59248` |
| [main.pdf](main.pdf) | `3748829ef259635829a79da9c667d63c8c08f0a155581080fdb3fddfdcb9f89b` |
| [Lean verification guide](lean/README.md) | `d9da535d914e9fed6b8d9679891c369dd9438bae570b88321c0cf2c8134f5689` |

The abstract and Corollary 1.3 now state the six-colourability conclusion
unconditionally. The unnumbered algorithmic remark combines Theorem 1.1 with
Kawarabayashi's Theorem 1.1 for a planarising set of size at most two and
Inoue et al.'s Theorem 1 for the planar four-colouring.
[Kawarabayashi, author's copy](https://research.nii.ac.jp/~k_keniti/focsfinal.pdf#page=2)
· [Inoue et al., arXiv:2610.39753v1](https://arxiv.org/html/2610.39753v1).

The formal verification section now credits `mahdi-jfri/GraphMinor` at
`438ee573` alongside `RBarish-UTokyo/FourColorTheorem-Lean4` at `20fa3459`.
Both repository names can break at the slash. The shortened AI and companion
code disclosure names OpenAI Astra 6.2 and Google Gemini 4 Neon. The previous
editorial seal at `71bfc82c` verified the algorithmic citations, the placement
of Figure 1 and all 26 verification map entries, including Corollary 1.4 on
page 2. The seal at `d97d754a` clarified the structural announcement and the
attribution of the two-pinwheel theorems.
The Four Colour integration is recorded at `4847f296`, the mathematical
review at `71a67cf0` and the earlier prose and figure polish at `d7a14418`.

The PDF has 44 A4 pages and six figures. The final Tectonic and BibTeX logs
show zero errors, undefined references or citations, multiply defined labels,
hyperref warnings or overfull horizontal or vertical boxes. The final log
has four underfull vertical box diagnostics. Page 43 contains both revised
sections and was rendered at 140 dpi and visually inspected.

The local Zenodo/arXiv bundle contains a byte-identical PDF and seven files
at the archive root, including the generated `main.bbl`. A standalone build
from the extracted archive produced 44 pages with matching extracted text,
auxiliary file and bibliography. The source archive's SHA-256 is
`a0a1d3968d9fdf0c744c29f67dff2c7eb5f1ce6f94aa8138713fd06d3e8d5e99`.

### Phase 1–3 manuscript polish and cold re-audits

- Corollary 1.2 now gives exactly two apices and at least twelve degree-seven
  common neighbours of a planarising pair, yielding the degree-eight finiteness
  corollary. The introduction clarifies the role of Wagner's graph $V_8$.
- Section 3 extracts the single-vortex surgery as Lemma 3.5 and stages
  Proposition 3.6. Section 4 extracts the forest reduction and transfer as
  Lemma 4.3, stages the receiver construction as Proposition 4.4 with
  Figure 1, reduces Lemma 4.6 to the $d=5$ case used here, and extracts the
  Euler surplus calculation as Lemma 4.7. Section 5 drops the unused second
  assertion of Theorem 5.3, stages Theorem 5.7, adds the arc key to Figure 5,
  and illustrates the final sector construction in Figure 6.
- The first cold pass checked the torso, Euler surplus, short stars and
  bounded-width construction, and found two issues in Lemma 4.3. Part (1)
  now obtains the $K_6$ minor after prolonging the forest along the nested
  cylinder, as confirmed on re-audit. Part (2) uses one fixed minor model,
  stops $F^+$ at $m_1(x)$ so that every $m_2(x)$ belongs to the receiver core,
  and checks $B\cap R_{\mathrm{disc}}\neq\varnothing$ before transferring an
  arm. When a transfer is needed, pruning the donor's entire portion of
  that arm component preserves connectivity and adjacencies through
  $m_2(x)$, as checked in the second cold pass.
- Proposition 3.6 now applies the spacing bound to a boundary vertex in
  both discs. This covers shared boundaries, nesting, and overlap with
  disjoint boundaries on the sphere. The overview reference `prop:proj-core`
  resolves to Proposition 3.8. Figure 1 shows the five-cycle belt and the
  marked subdivisions inside the receiver. Figure 6 distinguishes the open
  dashed $D$-arc of $B_4$ from the solid detour and places the facial-cycle
  label clear of the drawing.

### Companion Lean 4 formalisation audit (4 December 2026)

**Verdict.** The end-to-end Lean v4.35.0 integration passed at Paper 2 Lean
commit `5fd651dd`. The declarations `theorem_1_1`, `corollary_1_2`,
`corollary_1_2_strong`, `corollary_1_3` and `corollary_1_4` in
`Paper2.Integration` all compile with zero external theorem premises.
Corollary 1.3 discharges `h4CT` through `Paper2.fourColor_of_isPlanar` using
`FourColorPlanarity` pinned at `20fa34599f5189dd569d96dd22f306c94ab1c446`
and Dunpeng Cai's Apache-2.0 graph-to-map transfer in
[`Paper2/ExtBridges/FourColor/`](lean/Paper2/ExtBridges/FourColor/).

At that revision, `lake env lean --trust=0 VerifyIntegrated.lean` audited
**34,945 Paper 2 declarations** by defining module and namespace, with zero
warnings, zero `sorry`s, zero custom axioms and dependencies restricted to
`[propext, Classical.choice, Quot.sound]`. Its four non-vacuity witnesses
use the same top-level predicates. `leanchecker` replayed the four-colour
bridge and final assembly in 21.96 s. The reseal records those runs at
`5fd651dd`. The [Lean verification guide](lean/README.md) gives the pinned
environment, reproduction commands, statements and definition correspondence.

The preceding 34,647-declaration audit and independent review of the
top-level graph predicates are recorded at `d7a14418`.

The preceding 42-page manuscript seal and 34,634-declaration audit at
Lean revision `18398e8c` are recorded in `b3d32928`.

### Previous revision, 3 December 2026 (pre-Lean-section archive)

| File | SHA-256 |
|---|---|
| [main.tex](main.tex) | `ac9c3bd820d5a520640a473090e194e8ecc90fce4db2d91f74676d3174b1b4c3` |
| [preliminaries.tex](preliminaries.tex) | `cff4786d4a2ff88e85c9ff56674fbf8038224cc12381715f3537b884ec9761bd` |
| [surfaces.tex](surfaces.tex) | `aa25b9fa69905e94fbc592511ce1715008deee925de1bd738e791c17b21e65e5` |
| [high_tangle.tex](high_tangle.tex) | `f529e258b5b90d055b7130a7aff3c3cf34b0dc7d864cf7fe7f58f3527c69229c` |
| [bounded_tw.tex](bounded_tw.tex) | `4050d6eed03016288f8c92952c98117a6025a935fce6ed4a505c590b4b3d2216` |
| [references.bib](references.bib) | `588e939ddd7f92d72aeb04d4a51c5d1ac7602f0c310a24feab391626b4807f8f` |
| [main.pdf](main.pdf) | `fb2e4f6a7bae047616921895a722df336ec95eabe7feb51b5bf88c7b4f7b173a` |


The PDF has 40 A4 pages. Its title is *Large seven-connected graphs with
no K7 minor are two-apex* and its author is Cavit Erginsoy. All pages
were rendered and inspected, including the routing figure on p. 27,
the cap models and order bound on p. 36, and the references on pp. 39–40.
The final TeX pass and BibTeX report zero errors, zero undefined
references or citations, zero hyperref warnings, zero overfull horizontal
boxes and zero badness-10000 underfull horizontal boxes in the bibliography.
Five underfull vertical boxes occur on pp. 6, 12, 24, 31 and 38.
The rendered pages show customary short page endings without clipped or
overlapping content. The 30 bibliography entries cover 112 citation
commands, including 62 with optional locators. Poppler's text extraction
produces control codes for some maths symbols that render correctly.

The existing bounded-treewidth model checker passed its three cap models,
ten handoffs and both pinwheel cases. The pinwheel routing checker passed
both marked 104-rung subdivisions and its five negative mutations.

## Proof comparison

The pre-polish review below uses the 3 December manuscript numbering. The
five source revisions match their adjacent cold-audit pins. The review
reconstructed the manuscript's transfers and new arguments against those
revisions and the cited primary texts.

| Source proof | SHA-256 | Transfer checked |
|---|---|---|
| [Klein-bottle tangle elimination](../../results/hc7_klein_bottle_tangle_elimination.md) | `4c029084eb8b6426c23790abfca7a4d7a2ceb673c28048f4b2ea339b8c8a290f` | Section 3, equilateral mesh, the three possible enlargements and the linked-skeleton obstruction |
| [Projective-plane tangle elimination](../../results/hc7_projective_plane_tangle_elimination.md) | `9dad335ada0d35e64da69de63923f779e5c0db37f71f38d6a2fdef129b8bdc47` | Section 3, cleared zones, rooted cuff model, bounded metric diameter and the tangle oriented by a projective minor |
| [Constant treewidth and bounded order](../../results/hc7_constant_treewidth_and_bounded_order.md) | `b8af69e3140be3228c5b2229c3ece677b366196666fc99822e7dc09e8e4f5d52` | Section 4, dispersed apices and the anchored torso. Corollary 1.3 uses the large-order structural theorem directly |
| [High-order tangle two-apex theorem](../../results/hc7_high_order_tangle_two_apex.md) | `bba6878b884997b6946e2ddcef6a7d528824f5a64e4571ef074c8e26ce72eec2` | Section 4, the bounded deletion budget, facial degree count, fan packing and pinwheel |
| [Bounded-treewidth two-apex theorem](../../results/hc7_bounded_treewidth_two_apex.md) | `71ae58e94988178489d5dec4864b546cb4d92348c701aa3f65fc5115a512cc24` | Section 5, explicit order bound, return lemma, cap crosses and final planar strip |

**Section 2.** In Lemma 2.1, deleting a contracted mark costs at most one
original vertex: give its connected preimage to the side containing at
least half its surviving neighbours and remove the contacts on the other
side. The marked components are mutually nonadjacent, allowing the
replacements to be made together. The resulting no-two-cut property gives
the three-mark cycle, including the case of adjacent theta ends. If a
cycle omits at most two marks, three spaced short-arc bypasses omit three
different marks and retain at least 90. Their interiors are disjoint
because the contacts of a single off-cycle component are confined to its
short arc. The three omitted marks complete the four apex bags, and the
three arcs of the retained cycle complete the other three. For a
five-element attachment set, choosing a closest pair of contracted marks
keeps the other four marks outside the two path bags. For Lemma 2.2,
contracting a shared edge lifts the path and cycle through the two ends of
that edge. An excursion reaching cycle `t+4` before the last contact with the first
cycle supplies two extra traversals across `t+2` rings. The resulting
bramble contradicts the singular linkage's pathwidth bound.

**Section 3.** The Klein-bottle quotient is locally the triangular mesh
at its stated scale. The jump and split paths use disjoint mesh rays; for
the double split the cyclic limit order is `b,p,a,q`, with the two
constructed pairs alternating. The reserved paths stay out of the
noncorresponding branch sets of the one-crossing template. Subdividing
parallel edges for the representativity input leaves a simple graph;
each target branch set has an original vertex and projects after removal
of the subdivision vertices. In Proposition 3.4 the outer cleared zone is
strictly beyond the collar used for surgery. Cell edges, exterior chords
and boundary vertices retain their ownership independently of the tight
nest's chosen lens sides. Every piece that can hide an edge incident with a
strict interior vertex, including a contact from an original non-major
apex, lies behind one of the designated faces. Outside those faces the
linked cells have empty interiors and their edges are literal skeleton
edges. This gives conclusion (3) with boundary chords permitted and is
stronger than the induced-core and bounded-contact conclusions alone.
For the projective obstruction, the five retained tails force a free
five-set at the inner cuff, and the sixth start is outside the five
model bags. Each of the ten free edge pairs contributes one adjacency.
The bounded separators delete only groups inside their original metric
balls. Euler's inequality then bounds the surviving vertices without an
apex neighbour, and connectivity bounds the metric diameter. For the
sphere case of the mesh proof, conformality and the separator budget put
the surviving non-planar component of the projective minor inside the
literal planar induced core, giving the contradiction.

**Section 4.** Proposition 4.3 combines construction of the protected
disc with the argument that upgrades its outcome to a two-apex deletion.
The constants are chosen before planting the receiver: combing bounds,
nest size, cosmopolitan threshold, protected order, and finally the
rooted-minor threshold. The triangle-edge outcome contradicts minimum
degree six in the one-vertex deletion. In the non-rural outcome a small
annular separator gives a disc containing the protected path with all
strict interior degrees at least six. The separator contacts are
cofacial after the exterior contraction, making the disc bound applicable.
Combing preserves the forest's prescribed edge pairs. The guards retain
separate links to the gateways in cyclic order, including the receiver
placement after reflection. Two unlabelled adjacent bags would require
eight distinct ports in one tree with at most five ports. With one
unlabelled bag, the two reserved vertices on a port arm let it take an
apex neighbour while retaining its adjacency to the neighbouring bag.
The torso argument composes the split models with disjoint preimages and
keeps reserved supports out of those preimages. The charges in the
five-wheel argument use original degrees away from the marked set and
the faces incident with deleted vertices. Integral flow preserves the
previous source arcs during augmentation and recovers three arms from
each selected block. In Lemma 4.8, the interval greedy argument gives
104 disjoint intervals or 104 through a common interior point. In the
second case the first-to-last paths lie on the same side of the same
Jordan curve and are disjoint. Their endpoints therefore nest in reverse
linear order, which replaces the Erdős–Szekeres step and justifies
`N=(104−1)^2+1`. The cycles close on disjoint arcs of the other ring.
The degree-three lift uses the median of the incident contacts and
keeps the marked vertex strictly inside each selected rung. The
corrected Norin–Thomas (10.2) applies with 104 rungs and two hubs.

**Section 5.** The reduced lean tree gives the same explicit bound as the
source, including the vacuous case `w<7`. Grouping leaves enough spare
fine sections both to build disjoint models and to pay for bad sections.
The proof uses the direct bridge normalisation and return construction
in place of the printed (L6). In the return lemma the connectivity
budget counts deleted stationaries and protected portal vertices
together. Moving components route through distinct bridge interiors,
and a pure stationary pair uses a bridge disjoint from those interiors.
Reattaching the transferred incidences produces two directed source-to-sink
paths. For Theorem 5.7, a cyclic component gives the drawn cylinder.
In a path component the interior pair gives either a feasible ordinary
pinwheel or the actual twisted minor drawn in Norin–Thomas Figure 8
(12 rungs, six marked). In the side-triple case the three drawings of
Figure 2 have four disjoint connected owners, each touching the marked
rail. For four right ends the two crosses connect the split owners. For
three right ends they connect owner 4 and supply the missing 1–3
adjacency. For two right ends they connect owner 4 and supply 2–3. The
reserve cell is disjoint from those owners. If the exterior is rural,
an apex whose neighbours are all on the exposed face fits into it. In
the remaining case the short replacement of the exposed face cycle
leaves three free contacts for completing the apex triangle, while the
three feeders and the remaining inner rim supply the fourth planar bag.
The threshold `N₇=N₀(max{1,3Θ−1})` covers the complementary treewidth ranges.

**Corollaries 1.2–1.4.** The large-order minimum-degree-eight case would
leave a simple planar graph of minimum degree at least six. For the
colouring corollary, vertex deletion gives chromatic number seven and
minor minimality gives Mader's contraction-critical hypothesis.
Satz 6 has the excluded complete seven-vertex exception. Deleting the
two apices leaves a four-colourable graph, and two fresh colours finish
the argument. In the equality case the planar remainder saturates its
Euler bound and both vertices saturate their incident-edge bounds,
forcing the stated join. Its seven-connectivity is equivalent to
five-connectivity of the remainder. A hypothetical seven-bag model
would leave at least five mutually adjacent bags wholly in the
planar remainder.

## Primary metadata and citation locators

The journal records were matched to publisher or Crossref metadata and
the cited text where a locator is supplied. The entries for preprints and
slides were matched to their deposits or title pages. The two
Kawarabayashi–Norin–Thomas–Wollan articles use the original publication
byline `Serguei Norine`. Mader's connectivity article retains the 1968
date printed on its first page; Springer and Crossref date the issue
December 1967. The preprint date in the Dvořák–Thomas entry is its initial
deposit year and its link targets v2. An exact-title Crossref search and
Dvořák's publication list found no journal version. Norin–Thomas's
(10.2) is cited from the corrected text.

| Entry | Primary record |
|---|---|
| Arnon2023 | [arXiv:2304.02701](https://arxiv.org/abs/2304.02701), Appendix A |
| BD2002 | [Cambridge, CPC 11(6), 541–547](https://doi.org/10.1017/S0963548302005369) |
| DKW2012 | [Elsevier, JCTB 102(2), 454–469](https://doi.org/10.1016/j.jctb.2011.08.001), [arXiv:1003.3915](https://arxiv.org/abs/1003.3915) |
| DS2003 | [Elsevier, JCTB 88(2), 219–225](https://doi.org/10.1016/S0095-8956(02)00005-9) |
| DT2014 | [arXiv:1401.1399v2](https://arxiv.org/abs/1401.1399v2) |
| Erginsoy2026 | [arXiv:2612.04223](https://arxiv.org/abs/2612.04223), [DataCite record for Zenodo v2](https://api.datacite.org/dois/10.5281/zenodo.24751389) |
| FMW2013 | [EJC 20(2), P64](https://doi.org/10.37236/3476), [arXiv:1102.3760](https://arxiv.org/abs/1102.3760) |
| GST2022 | [SIAM, SIDMA 37(4), 2332–2364 (2023)](https://doi.org/10.1137/22M150914X), [arXiv:2207.04798](https://arxiv.org/abs/2207.04798) |
| HT2018 | [Elsevier, JCTB 131, 55–84](https://doi.org/10.1016/j.jctb.2018.01.004), [arXiv:1401.2973](https://arxiv.org/abs/1401.2973) |
| Jorgensen1994 | [Wiley, JGT 18(5), 431–448](https://doi.org/10.1002/jgt.3190180502) |
| KM2007 | [Springer, 23(1), 1–46](https://doi.org/10.1007/s00373-006-0684-x) |
| KNTWbdtw | [Elsevier, JCTB 136, 1–32 (2019)](https://doi.org/10.1016/j.jctb.2017.08.006), [arXiv:1203.2171](https://arxiv.org/abs/1203.2171) |
| KNTWlarge | [Elsevier, JCTB 129, 158–203 (2018)](https://doi.org/10.1016/j.jctb.2017.09.007), [arXiv:1203.2192](https://arxiv.org/abs/1203.2192) |
| KR2009 | [ACM, STOC 2009, 445–454](https://doi.org/10.1145/1536414.1536476) |
| KS2026 | [arXiv:2612.03262](https://arxiv.org/abs/2612.03262) |
| KW2010 | [ACM, STOC 2010, 687–694](https://doi.org/10.1145/1806689.1806784) |
| Koman1969 | [DML-CZ facsimile, 10(1–2), 9–46](https://dml.cz/handle/10338.dmlcz/142231) |
| LT2019 | [Elsevier, JCTB 134, 1–35](https://doi.org/10.1016/j.jctb.2018.05.001), [arXiv:1407.4428](https://arxiv.org/abs/1407.4428) |
| Mader1968a | [Springer, 178(2), 154–168](https://doi.org/10.1007/BF01350657) |
| Mader1968b | [Springer, 175(3), 243–252](https://doi.org/10.1007/BF02052726), [print facsimile](https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0175/PPN235181684_0175.pdf#page=264) |
| NT2016 | [Elsevier, JCTB 121, 326–366](https://doi.org/10.1016/j.jctb.2016.07.008), [corrected arXiv v3](https://arxiv.org/abs/1402.1999v3) |
| OpenAI2026 | [Preprint dated 23 September 2026](https://raw.githubusercontent.com/openai/math/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/A-counterexample-to-Hadwigers-conjecture-September-23-2026/paper.pdf) |
| RSGM17 | [Elsevier, JCTB 77(1), 162–210](https://doi.org/10.1006/jctb.1999.1919) |
| RSST1997 | [Elsevier, JCTB 70(1), 2–44](https://doi.org/10.1006/jctb.1997.1750) |
| RST1993 | [Springer, 13(3), 279–361](https://doi.org/10.1007/BF01202354) |
| ST1993 | [Elsevier, JCTB 58(1), 22–33](https://doi.org/10.1006/jctb.1993.1027) |
| TW2022 | [ACM, JACM 71(4), Article 27, 1–56 (2024)](https://doi.org/10.1145/3664648), [arXiv v4](https://arxiv.org/abs/2207.04923v4) |
| ThomasSlides | [Author's deck, PDF dated 2009, pp. 52–53](https://thomas.math.gatech.edu/SLIDE/ktminors.pdf#page=52), [IWOCA 2009 abstract, LNCS 5874, p. 19](https://doi.org/10.1007/978-3-642-10217-2_4) |
| Wagner1937 | [Springer, 114(1), 570–590](https://doi.org/10.1007/BF01594196) |
| Yu2003 | [Springer, 7(1), 89–103](https://doi.org/10.1007/s000260300006) |

The source locator check covered the following passages, including theorem
numbers given in prose.

- Bramble duality (1.4), the lean decomposition Theorem 3, the singular
  linkage Lemma 5.1, Mader's Satz 6, Kawarabayashi–Mohar Conjecture 8.3,
  and Arnon Appendix A. [Seymour–Thomas](https://thomas.math.gatech.edu/PAP/search.pdf)
  · [Bellenbaum–Diestel](https://www.math.uni-hamburg.de/home/diestel/papers/LeanTDs.pdf)
  · [Diestel–Kawarabayashi–Wollan](https://www.math.uni-hamburg.de/home/diestel/papers/EP_clique.pdf)
  · [Mader](https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0175/PPN235181684_0175.pdf#page=264)
  · [Kawarabayashi–Mohar, p. 36](https://www.sfu.ca/~mohar/Reprints/2007/BM07_GC23_Kawarabayashi_GraphMinorTheory.pdf#page=36)
- Hegde–Thomas §§1–2 and Theorem 2.1, Koman §2.2, Table 13 and Figure 5,
  Dvořák–Thomas §§2.4–2.5, Theorems 23–25 and 27–28, Lemmas 26 and 32–36,
  and Liu–Thomas Theorems 3.5, 5.2 and 5.8. [Hegde–Thomas](https://thomas.math.gatech.edu/PAP/disks.pdf)
  · [Koman](https://dml.cz/handle/10338.dmlcz/142231)
  · [Dvořák–Thomas v2](https://arxiv.org/pdf/1401.1399v2)
  · [Liu–Thomas](https://thomas.math.gatech.edu/PAP/exclsubdbded.pdf)
- Thilikos–Wiederrecht Definitions 1, 12–14, 19 and 25, §§1.3 and 3.4, the
  depth definition after Proposition 17, Theorem 27 and Lemmas 28 and 31.
  [Thilikos–Wiederrecht v4](https://arxiv.org/pdf/2207.04923v4)
- Yu Definition (2.3) and Theorem (2.4), DeVos–Seymour Theorem 3.1,
  Fabila-Monroy–Wood Theorem 9, Golovach–Stamoulis–Thilikos Corollary 1
  and Kawarabayashi–Wollan Theorem 1. [Yu](https://yu.math.gatech.edu/Papers/obstruction.pdf)
  · [DeVos–Seymour](https://web.math.princeton.edu/~pds/papers/partial3col/paper.pdf)
  · [Fabila-Monroy–Wood](https://arxiv.org/pdf/1102.3760)
  · [Golovach–Stamoulis–Thilikos](https://arxiv.org/pdf/2207.04798)
  · [Kawarabayashi–Wollan](https://research.nii.ac.jp/~k_keniti/uniquelink.pdf)
- The large-order paper Theorems 1.8, 2.5, 3.1 and 11.1–11.2, Corollary
  5.4 and the proof on authors' copy pp. 38–39. The bounded-width paper
  Lemmas 2.1, 2.3–2.4, 3.4, 4.1 and 8.1, and Theorems 2.5, 3.8 and 7.3.
  The corrected Norin–Thomas §9, (10.2) and Figure 8. [Large-order authors' copy](https://thomas.math.gatech.edu/PAP/k6large.pdf)
  · [Bounded-width authors' copy](https://thomas.math.gatech.edu/PAP/k6bdtw.pdf)
  · [Corrected Norin–Thomas](https://arxiv.org/pdf/1402.1999v3)

## Changes to TeX during this audit

- [preliminaries.tex](preliminaries.tex) now uses the source's closed radial
  walk metric and cycle-bounded zone and gives the witness-edge definition
  of conformality. The locator is §2.5. For society crosses the citation
  uses Yu (2.4). Lemma 2.1 now states how the contracted mark cut is lifted,
  how the theta is obtained when its ends are adjacent, and how the closest
  pair is selected for five attachments.
- [surfaces.tex](surfaces.tex) locates transaction depth after
  Thilikos–Wiederrecht Proposition 17 in §2.1.
- [high_tangle.tex](high_tangle.tex) locates the deleted sets at Yu (2.3)–(2.4)
  and identifies the authors' pagination for the proof of Theorem 1.8.
  The conflict graph in Lemma 4.8 has arcs between distinct centres.
- [bounded_tw.tex](bounded_tw.tex) cites the drawn Figure 8 directly for
  the twisted minor. Its caption counts 12 vanes, whereas the drawing has
  12 rungs with six marked vanes.
