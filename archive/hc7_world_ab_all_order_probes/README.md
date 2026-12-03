# World A and World B structural pullback probes

**Status.** Archived partial all-order proofs, finite checks, barriers and
negative findings on routes that did not close. The probes use neither the
Graph Minor Structure Theorem (GMST) nor well-quasi-ordering (WQO). Both
unrestricted structural targets remain open, so the probes stay in the archive.

| Probe | Source commit and branch | Proof and reproduction |
| --- | --- | --- |
| World A | `9724fc2`, `feature/hc7-world-a-3apex-ultra` | [Three-apex working proof](hc7_world_a_3apex_working.md) and [World A commands](hc7_world_a_3apex_working.md#finite-checks-and-reproduction) |
| World B | `09acc63`, `feature/hc7-world-b-split-planar-ultra` | [Split-planar working proof](hc7_world_b_split_planar_working.md) and [World B verifier catalogue](world_b_probe/README.md) |

The working proofs retain their original text apart from link targets and
command paths. World B's catalogue records the separate internal check and
SHA-256 of the original working proof. Use `git show 9724fc2` and
`git show 09acc63` to inspect the original revisions.

## Exact targets and shared rigidity

- **World A.** Every finite seven-connected three-apex planar
  $K_7$-minor-free graph is two-apex planar. The adjacent-apex pullback
  asks for the same conclusion when the planarising triple
  $A=\{a,b,c\}$ contains an edge, as it does when splitting one apex
  of a two-apex quotient along that edge. Put $H=G-A$ and let $S_3$
  be the vertices of $H$ adjacent to all three apices
  (written $S$ in the working proof).
- **World B.** Every finite seven-connected $K_7$-minor-free graph with
  $(G/uv)-\{a,b\}$ planar is two-apex planar, where $uv$ is an edge
  and $a,b$ are distinct vertices outside it. Write $J=G-\{a,b\}$.
  The rim $C$ bounds the face of $H=J-\{u,v\}$ exposed by deleting
  the contracted vertex from $J/uv$. The strict interior is $I=H-V(C)$.
- **Planarising-pair rigidity at $\delta(G)\ge7$.** Both probes prove
  that every planarising triple contains the planarising pair whenever
  one exists, and that the pair is unique. In World A this is exactly
  the test that one apex has all its neighbours in $H$ on one face of $H$.
  In World B the triples $\{a,b,u\}$ and $\{a,b,v\}$ force the pair to
  be $\{a,b\}$, so the target is precisely that $J$ is planar. World B's
  six-regular $K_{2,2,2,2}$ shows the degree threshold is sharp.
  [World A, Proposition 1](hc7_world_a_3apex_working.md#which-pair-must-be-deleted) ·
  [World B, Theorem 1](hc7_world_b_split_planar_working.md#rigidity-of-the-planarising-pair)
- **Triangle common-neighbour cap.** In every seven-connected
  $K_7$-minor-free graph without a planarising pair, each triangle has at
  most three common neighbours. Hence the common neighbourhood of the
  endpoints of any edge induces a graph of maximum degree at most three.
  [World A, Lemma 2 and its consequence](hc7_world_a_3apex_working.md#common-neighbours-and-facial-cycles)

## World A all-order closures and finite evidence

| Hypothesis under the World A setup | Conclusion and source |
| --- | --- |
| $A$ contains an edge and $\lvert S_3\rvert\ge5$ | Two-apex planarity or a $K_7$ minor. [Proposition 3](hc7_world_a_3apex_working.md#common-neighbours-and-facial-cycles) |
| $H$ is a four-connected triangulation and $\lvert S_3\rvert\ge5$ | A $K_7$ minor, including when $A$ is independent and with arbitrary other labels. [Theorem 8](hc7_world_a_3apex_working.md#triangulated-bases) |
| $H$ is a five-connected triangulation and each base vertex sees at least two apices | A $K_7$ minor for every apex-edge pattern. The reduction retains five fully adjacent bags and uses the 210 templates on seven base vertices. [Lemma 6 and Theorem 7](hc7_world_a_3apex_working.md#triangulated-bases) · [Template verifier](world_a_probe/five_marked.py) |

The working proof also records the Euler and Mader degree bounds, the
independence of the exclusive pairs of two planarising triples meeting once,
and how a facial $K_4$ construction or a $K_6$ model in an apex deletion
can extend to $K_7$. A $K_6$ model in such a deletion must use the other
two apices in different bags and needs the deleted apex to reach all six bags.
[Counting bounds](hc7_world_a_3apex_working.md#which-pair-must-be-deleted) ·
[Apex deletion](hc7_world_a_3apex_working.md#what-a-six-connected-deletion-supplies)

The two deterministic attachment campaigns checked 2,560 sampled
seven-connected three-apex hosts. They found 525 planar pairs and 2,035
certified $K_7$ models, with zero unresolved hosts. The labelled base orders
were 19–41 in the triangulated-parent campaign and 16–41 in the campaign
that removed two parent edges. [Attachment sampler](world_a_probe/probe.py) ·
[Campaign totals](hc7_world_a_3apex_working.md#finite-checks-and-reproduction)

## World B all-order closures and disk reductions

| Hypothesis under the World B setup | Conclusion and source |
| --- | --- |
| At least four rim vertices see all of $a,b,u,v$ | A $K_7$ minor. The disk degree identity forces at least six degree-seven vertices in every host and at least three degree-five interior vertices seeing both apices in every $K_7$-minor-free host. In the latter case adding either apex separately to $H$ is nonplanar. [Proposition 2 and disk curvature](hc7_world_b_split_planar_working.md#common-neighbours-and-the-curvature-of-the-disk) |
| $I$ is a tree or unicyclic | A $K_7$ minor. The residual unicyclic case is a triangle with a six-vertex rim. [Corollary 3](hc7_world_b_split_planar_working.md#common-neighbours-and-the-curvature-of-the-disk) |
| $C$ is a pentagon, with either all bounded faces of length at most four or both splitters seeing both apices | A $K_7$ minor. The bounded-face argument also works with up to two specified rim vertices seeing both apices when no bounded face of length at least five contains the specified set. [Theorem 4](hc7_world_b_split_planar_working.md#the-pentagonal-boundary) |

The exact nonplanarity test for $J$ is four cyclically alternating
splitter feet or three common feet. Either gives an unrooted $K_5$
model in $J$. Every such model puts $u$ and $v$ in distinct bags.
The set of split neighbours can be a proper subset of the rim. A
seven-connected two-apex control has six split neighbours on a seven-vertex
rim. [Disk reduction](hc7_world_b_split_planar_working.md#the-disk-of-the-split) ·
[Disk verifier](world_b_probe/disk.py)

## Negative findings, barriers and remaining obligations

- **RST (1993) and Jørgensen at $t=6$.** Robertson, Seymour and Thomas
  (1.2) requires a simple, non-five-colourable, $K_6$-minor-free graph
  whose smaller loopless minors are all five-colourable. Its structural
  companion (2.7) caps edge common neighbours at three in simple
  six-connected non-apex $K_6$-minor-free graphs. The unrestricted
  six-connected apex assertion is Jørgensen's conjecture. It holds for
  sufficiently large graphs and remains open in full. The repository's
  seven-cut and deletion-transversal results also require colouring
  hypotheses for their minimum-host conclusions. In particular a
  planarising triple itself meets every $K_5$ model.
  [RST, (1.2) and (2.7)](https://thomas.math.gatech.edu/PAP/hadwiger.pdf) ·
  [Large-order theorem, Conjecture 1.1 and Theorem 1.3](https://arxiv.org/abs/1203.2192) ·
  [Recent formulation of the open conjecture](https://arxiv.org/abs/2611.12172) ·
  [World A on deletion](hc7_world_a_3apex_working.md#what-a-six-connected-deletion-supplies)
- **Cone reductions $K_1\vee L$.** World A's universal-vertex subcase
  is equivalent to every six-connected two-apex planar $K_6$-minor-free
  graph being one-apex planar. The cone makes the planarising triple
  contain edges, so even adjacent-apex World A implies that restricted
  $t=6$ assertion. World B with universal apex $a$ implies that every
  six-connected $K_6$-minor-free $L$ with $(L/uv)-b$ planar has $L-b$
  planar. These are the precise all-order $t=6$ obligations exposed by
  the probes. [World A, Proposition 5](hc7_world_a_3apex_working.md#what-a-six-connected-deletion-supplies) ·
  [World B cone](hc7_world_b_split_planar_working.md#rigidity-of-the-planarising-pair)
- **Three-apex $\mathrm{HC}_7$ already has an all-order proof.** The
  Four Colour Theorem, palette recycling and Martinsson–Steiner's Strong
  Hadwiger theorem for four colours give six-colourability in the
  three-apex $K_7$-minor-free class.
  [Three-apex planar endgame, Theorem 1](../../results/hc7_three_apex_planar_endgame.md#theorem-1-three-apex-hc_7-theorem)
- **World A contraction rigidity.** A minimum structural counterexample
  has at most six base edges whose contraction preserves seven-connectivity
  and zero if the base is triangulated. For each apex, at most one face
  contains all but one of its neighbours, and the exceptional neighbour
  sends at most two candidate edges to that face. The minor-free
  $K_2\vee I_{12}$, with $I_{12}$ the icosahedral graph, shows the
  structural class can have zero seven-contractible base edges. A separate
  host with a verified $K_7$ model exhibits a seven-contractible base edge
  that restores a planarising pair.
  [Proposition 4](hc7_world_a_3apex_working.md#contractions-and-the-planar-lift) ·
  [Contraction verifier](world_a_probe/check_contractions.py)
- **World B contraction rigidity.** In a minimum structural counterexample
  all seven-contractible edges have their endpoints among $a,b,u,v$ and
  the feet shared by every split witness. There are at most two such feet
  and at most one seven-contractible edge in $H$. Outside that set an
  edge without a degree-seven common neighbour lies in a seven-cut
  without a singleton component. The explicit 20-vertex host shows a
  seven-contractible rim edge can destroy split nonplanarity and restore
  the prescribed planar pair. Its original $K_7$ model limits the
  example to the proposed lift. A duplicated-icosahedron split also has
  a $K_7$ model and blocks all 25 edges avoiding the split twins by
  degree-seven common neighbours.
  [Theorem 5 and examples](hc7_world_b_split_planar_working.md#induction-prior-inputs-and-the-remaining-obligation) ·
  [Contraction verifier](world_b_probe/induction.py)
- **World A remaining attachments.** For a triangulated base with at
  least two labels per vertex and at most three fully adjacent vertices,
  the matching route needs disjoint mixed-label edges using no two
  opposite edges of a separating four-cycle. With four fully adjacent
  vertices, one contraction suffices. Allowing one-label vertices can
  eliminate every fully adjacent singleton or edge, as in the 95-vertex
  subdivided icosahedron. Its larger bags still give a verified $K_7$.
  The general adjacent-apex residue includes bases with zero triple-common
  neighbours and requires simultaneous access to the apex neighbourhoods.
  [Matching and sparse residue](hc7_world_a_3apex_working.md#remaining-structural-question) ·
  [Sparse-label verifier](world_a_probe/sparse_labels.py)
- **World B remaining interiors and pentagonal quotients.** A conflicting
  split with at least two independent interior cycles still needs a $K_5$
  model whose five bags each meet both apex neighbourhoods, with a
  separate contact between the two apex bags. Five paths to apex
  neighbours can end in fewer than five existing bags. The 17-vertex
  control has an apex missing the entire rim and both splitters, so the
  canonical rim models can lack the required contacts. Yu's two-paths
  criterion does not force the extra apex incidences, and the DeVos–Seymour
  disk bound requires minimum interior degree six where these hosts have
  degree-five vertices. The pentagonal prism forces a chordless quotient
  in the bare five-path linkage problem. A chordless quotient can remain
  $K_7$-minor-free even with both apex contacts in each rim bag, as in
  $K_4^-\vee C_5$. The unresolved pentagonal case needs control of
  path placement at a bounded face that meets all five bag labels.
  [Remaining obligation](hc7_world_b_split_planar_working.md#induction-prior-inputs-and-the-remaining-obligation) ·
  [Pentagonal barriers](hc7_world_b_split_planar_working.md#the-pentagonal-boundary) ·
  [17-vertex control](world_b_probe/README.md)

## Verification scripts

Run from the repository root. The linked reproduction sections give the
commands and expected outputs. These checks certify the stated finite
inputs. The all-order conclusions use the reductions in the working proofs.

| World A | World B |
| --- | --- |
| [five_marked.py](world_a_probe/five_marked.py) checks 210 seven-base-vertex templates | [disk.py](world_b_probe/disk.py) checks rim feet, witnesses and the 17-vertex control |
| [probe.py](world_a_probe/probe.py) reproduces both attachment campaigns | [apex_triples.py](world_b_probe/apex_triples.py) checks prescribed pairs and the lower-degree boundary |
| [check_contractions.py](world_a_probe/check_contractions.py) checks 9,732 planarity tests on 49 hosts and the contraction controls | [induction.py](world_b_probe/induction.py) checks protected contractions and the 20-vertex nonlifting example |
| [sparse_labels.py](world_a_probe/sparse_labels.py) checks the 95-vertex sparse-label barrier | [pentagon.py](world_b_probe/pentagon.py) checks 128 chorded-pentagon models |
| | [tree_interior.py](world_b_probe/tree_interior.py) and [unicyclic.py](world_b_probe/unicyclic.py) check the low-cycle constructions |
| | [facial_roots.py](world_b_probe/facial_roots.py) checks exploratory cofacial incidence on 23,663 boundary quartets |
