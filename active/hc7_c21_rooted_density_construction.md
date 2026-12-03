# Conjecture 21: completed rooted-density construction

The revised C21 manuscript proves the exact five-connected edge bound for
a `K7^-` minor. The current construction for the full `K7` conjecture
starts with C21 at all possible minimum degrees. Its two deficient
branch sets can be chosen simultaneously as induced paths.
[Research ledger](../RESEARCH_LEDGER.md) · [Current construction](#4-what-remains-towards-hc7)

## 1. Changed external input

Dvořák, Norin and Rahman, *Every graph with no K7= minor is 6-colorable*,
[arXiv:2609.17760v1](https://arxiv.org/html/2609.17760v1), submitted
15 September 2026, state:

- Theorem 1.1: every `Q=K7-2K2`-minor-free graph is six-colourable.
- Theorem 1.3: every five-connected graph of order `n>=6` with
  `e>=4n-7` contains Q.
- Theorem 1.6: a minor-minimal non-six-colourable `K7^-`-minor-free graph
  is seven-connected and has `e>=4n-2`.

Their first theorem resolves Conjecture 19. Their density theorem directly
excludes our former remaining host: seven-connectivity implies
five-connectivity, minimum degree eight gives `n>=9` and `e>=4n`.
No neighbourhood or exterior-colouring case remains for that application.
These are external preprint results. The statements and this implication
have been inspected; we have not independently reconstructed their whole
proof. They are not our own completion of the user's objective.

## 2. The completed theorem

The [global proof](../results/hc7_k7minus_bilight_extremal.md),
[first audit](../results/hc7_k7minus_bilight_extremal_audit.md) and
[second audit](../results/hc7_k7minus_bilight_extremal_second_audit.md)
establish that every 4-bilight graph on `n>=3` vertices with `e>=4n-2`
contains `K7^-`. In particular this proves Dvořák–Norin–Rahman Conjecture
1.5 for five-connected graphs. Their Theorem 1.6 then gives C21.

The new construction has two parts.

1. The [rooted helper theorem](../results/five_root_one_missing_contact.md)
   gives five prescribed-root bags and two root-free helpers with at least
   ten of eleven possible contacts involving a helper. It holds at rooted
   four-density two in every 4-light five-rooted graph, without an order
   bound. Its reductions preserve all roots and fixed disjoint preimages;
   padding is used only to select a fragment. This part is computation-free.
2. The global proof eliminates degree-five vertices and all five-cuts of
   a minimum density counterexample. A low-density fragment contains a
   low-triangle edge; consistent orientation makes an inclusion-minimal
   such fragment an unrestricted end. A new local end lemma gives the
   contradiction. The resulting six-connected graph has only high-triangle
   edges, and the degree-six and degree-seven terminal arguments finish.

The degree-seven step uses an
[elementary nine-vertex lemma](../results/hc7_k7minus_degree7_quotient_hand_proof.md),
with a [separate internal audit](../results/hc7_k7minus_degree7_quotient_hand_proof_audit.md),
together with a written reduction from arbitrary host order. Five maximal
complement types and explicit models replace the former 232-case
computational premise; its original proof and verifier remain preserved.
The [earlier helper probes](hc7_c21_helper_search_findings.md) are not proof
inputs. The [working draft](../archive/hc7_c21_global_composition_working_2026-09-21.md)
preserves the superseded routes; it is not the audited final proof.

**Sharp bound, 30 November.** Every 4-bilight graph on `n≥3` vertices
with `e≥4n−7` contains `K7^-`. The sum of the two rooted densities at a
five-separation is at least `m+3`, where `m` root edges are missing.
This still gives a full rooted five-clique on the denser side whenever
both sides give helpers. A new small-side argument handles an eight-vertex
side with only 24 edges. The opposite component can add a prescribed
missing boundary edge as a minor, bringing that side to 25. For every
`n≥8` the four-partite graph `K_{2,2,2,2}` with independent vertices
attached to a fixed four-clique attains `4n−8` and avoids `K7^-`. The
larger examples have a four-cut. The uniform five-connected bound
improves Dvořák–Norin–Rahman Conjecture 1.5 by five edges.
[Proof](../results/hc7minus_sharp_bilight_density.md) ·
[Separate internal audit](../results/hc7minus_sharp_bilight_density_audit.md)

Chang, Deng, Tang and Yang's 22 September preprint gives the same rooted
two-helper theorem in Theorem 3.3. Its Theorem 1.1 forces `K7` with two
independent edges deleted at `4n−9` in five-connected graphs. The
one-deleted-edge theorem above gives a stronger target at `4n−7`.
[Primary statements](https://arxiv.org/html/2609.26041v1)

**Five-connected equality, 1 December.** At `n≥6` the only
five-connected graph avoiding the target at `e≥4n−8` is
`K2,2,2,2`. With that graph excluded the exact maximum is `4n−9`
at every order, attained by a triangle joined to a cycle. At a balanced
five-cut the two outstanding density-table cases admit a smaller
five-connected minor with a prescribed missing root edge. At a
degree-five vertex, contractions gaining at least one unit of density
force either a four-vertex diamond with two complete helpers or a
matching neighbourhood. A triangle-free incident edge and a minimal
nontrivial five-fragment then finish the induction. The written
proof and the extent of kernel verification are recorded separately.
[Equality proof](../paper/k7minus-six-colour/fiveconnected.tex) ·
[Manuscript audit](../paper/k7minus-six-colour/main_audit.md) ·
[Lean project](../paper/k7minus-six-colour/lean/README.md)

**Complete Lean 4 verification of the `K7^-` manuscript.** All four main
theorems of the principal manuscript are now formally verified in Lean 4
(`0` `sorry`s, `0` `axiom`s across 85 modules): `C21.Graph.rootedHelpers`
(Theorem 4.1, including finite vertex Menger and Mader's atom theorem),
`C21.Graph.extremal_seven_complete` (Theorem 2.1),
`C21.Graph.sharp_and_C21_complete` (Theorems 1.1 and 2.1), and
`C21.Graph.fiveConnectedException_complete` (Theorem 1.2), taking only the
named published external literature theorems as explicit parameters.
[Formal statements and external parameters](../paper/k7minus-six-colour/lean/README.md)

## 3. Barriers remain valid

- A [boundary-star replacement](../barriers/five_root_star_replacement.md)
  can preserve density and destroy lightness. The final argument proves
  admissibility of its particular operations instead.
- [Density one](../barriers/five_root_helper_completion.md#1-the-density-one-extension-fails)
  does not force the ten-contact rooted model. The global end argument
  excludes those obstructions in a minimum counterexample.
- [Arbitrary density](../barriers/five_root_helper_completion.md#3-arbitrary-density-does-not-force-all-eleven-contacts)
  cannot force all eleven contacts. This blocks a direct strengthening
  of the rooted theorem to complete helpers.
- Independently selected helper models can yield `K_{2,2,2,2}`, without
  `K7^-`; the [working draft](../archive/hc7_c21_global_composition_working_2026-09-21.md)
  records that exact model-composition obstruction. The final proof does
  not rely on arbitrary such composition at six-cuts.

The [former six-cut frontier](hc7_k7minus_sixconnected_4n_sparse_threecut_frontier.md)
is now historical. Its global target follows from the new theorem; its
stronger local placement assertions are not automatically proved.

## 4. What remains towards HC7

**Current three-rung strategic path (2 December 2026).** Pure edge-density
(`P ∨ K_2` reaches `5n - 15`), isolated degree-seven casework, and single-colouring
local shore repairs have reached diminishing returns. Current `HC_7` research
focuses on the global decomposition path opened by the cold-audited
[surface precolouring and treewidth package](../results/hc7_surface_precolouring_and_treewidth.md),
noting that `K_7` embeds on `S_1` (torus) and `N_3` (Euler genus 3), so every
non-null surface piece in Dvořák–Thomas Theorem 12 lies in `{S_0, N_1, N_2}`
with `0` major apices on `N_1` and `N_2`:

1. **Rung 1 (CLOSED — GREEN audited, 2 December 2026):**
   [Unconditional logarithmic treewidth](../results/hc7_unconditional_log_treewidth.md)
   ([GREEN audit](../results/hc7_unconditional_log_treewidth_audit.md),
   [exact rational checker](../results/hc7_rung1_discharging_check.py)) eliminates
   Corollary 3.2 Outcome (ii) at all `delta(G) >= 7` via an 8-line two-star
   contraction excluding adjacent interior degree-five vertices and two-hop
   discharging (`|W| <= 109|C| - 324 < 132|C|`), proving **`tw(G) <= c_0 log(n + 1)`
   for every `n`-vertex minimum `HC_7` host**, an explicit lean-tree-decomposition
   order bound `N(W)` at bounded width, and `|V(F_i)| <= 7|X_i|` for every
   nondegenerate `N_1` or `N_2` piece (forcing `X_i != empty`). The companion
   [computational & algebraic disk probe](experiments/hc7_rung1_disk_probe/README.md)
   proves that every zero-curvature flat torus under the local rules requires
   adjacent degree-five vertices in `D`, and both investigations exhibit the
   exact parity-path strip barrier refuting unrestricted mixed-list subgraph
   hyperbolicity.
2. **Rung 2 (CLOSED — GREEN audited):**
   [Constant treewidth and bounded order for `HC_7`](../results/hc7_constant_treewidth_and_bounded_order.md)
   ([GREEN audit](../results/hc7_constant_treewidth_and_bounded_order_audit.md),
   [charge verifier](experiments/hc7_s0_constant_tw_probe/verify_charges.py),
   [family verifier](experiments/hc7_s0_constant_tw_probe/verify_families.py))
   closes Rung 2 completely: it proves **WQO-free, unconditionally computable
   uniform constants `C, N`** (bypassing KTW 2.8 via GSW Flat Mesh Theorem 6.2 +
   KTW 11.4 post-Claim-1) such that **every minor-minimal counterexample to
   `HC_7` (at all minimum degrees, including `delta(G) = 7`) satisfies
   `tw(G) <= C` and `|V(G)| <= N`** (Theorem A), via anchored internally
   4-connected torso + Fabila-Monroy–Wood Theorem 9 facial cover (Lemma A.1) and
   multi-pair two-star discharging with exact `2|S|` Euler face-length
   cancellation (Lemma A.2). Purely structurally, it proves **`tw(G) <= C` for
   every seven-connected `K_7`-minor-free graph with `delta(G) >= 8`**
   (Corollary A.3), **global two-apex planarity for two dispersed apices on
   `S_0`** (Theorem 3), linear nested-triangle two-apex patch bounds (Theorem 1),
   the four-vertex common-neighbour bound `97` (Proposition 4), and the
   single-dispersed-vertex dichotomy (Theorem 9). Its non-spherical prerequisites
   are [Projective-plane tangle elimination](../results/hc7_projective_plane_tangle_elimination.md)
   ([GREEN audit](../results/hc7_projective_plane_tangle_elimination_audit.md),
   [finite cuff checker](experiments/hc7_n1_tangle_probe/verify_cuff_model.py)),
   [Klein-bottle tangle elimination](../results/hc7_klein_bottle_tangle_elimination.md)
   ([GREEN audit](../results/hc7_klein_bottle_tangle_elimination_audit.md)), and
   [spherical piece & vortex bounds](../results/hc7_spherical_piece_and_vortex_bounds.md)
   ([GREEN audit](../results/hc7_spherical_piece_and_vortex_bounds_audit.md)).
   Additional reconnaissance is preserved in
   [hc7_rung2_vortex_nest_working.md](hc7_rung2_vortex_nest_working.md) and
   [hc7_n2_tangle_elimination_working.md](hc7_n2_tangle_elimination_working.md).
3. **Rung 3 (Norin–Thomas for `K_7` CLOSED — GREEN audited):**
   [Bounded-treewidth two-apex planarity & Norin–Thomas for `K_7`](../results/hc7_bounded_treewidth_two_apex.md)
   ([GREEN audit](../results/hc7_bounded_treewidth_two_apex_audit.md),
   [finite model verifier](experiments/hc7_bounded_tw_probe/verify_models.py))
   and [High-order tangles in seven-connected `K_7`-minor-free graphs](../results/hc7_high_order_tangle_two_apex.md)
   ([GREEN audit](../results/hc7_high_order_tangle_two_apex_audit.md),
   [collar verifier](experiments/hc7_concentrated_probe/verify_collar.py),
   [pinwheel routing verifier](experiments/hc7_concentrated_probe/verify_pinwheel_routing.py))
   together prove purely structurally and WQO-free that **every seven-connected
   `K_7`-minor-free graph on at least `N_7 = N_0(max{1, 3 Theta - 1})` vertices
   is two-apex planar** (Corollary 6 — establishing Norin–Thomas for `K_7`),
   **only finitely many seven-connected `K_7`-minor-free graphs have
   `delta(G) >= 8`** (Corollary 4), and every minimum `HC_7` host has order
   `< N_0(ceil(C))` via 4CT (Corollary 5).
4. **Rung 4 (GMST-free all-order `HC_7` & `K_7`-Jørgensen — OPEN):**
   Push past the asymptotic threshold `N_7` to all finite graphs without GMST
   (starting from all-order 3-apex planar and split-planar 2-apex pullbacks plus
   7-contractible-edge / 7-cut reductions, with the
   [generalized Jørgensen-`K_7` finite census](experiments/hc7_jorgensen7_census/FINDINGS.md)
   certifying zero exceptions through `n <= 14` and zero `delta >= 8` through
   `n <= 15`).

   The [archived World A/B structural pullback probes](../archive/hc7_world_ab_all_order_probes/README.md)
   prove planarising-pair rigidity, close several dense three-apex attachments
   and split-disk cases, and leave both unrestricted pullbacks open. The cone
   reductions expose restricted `t=6` Jørgensen obligations, and a minimum
   structural counterexample has at most six seven-contractible base edges in
   World A (zero for a triangulation) and at most one in World B.

**Wave 1–2 synthesis, 2 December.** Six coordinated investigations (finite
oracles plus five mathematical campaigns) updated the `HC7` frontier without
closing `HC7`:

- **Audited GREEN promotions:**
  - [Surface precolouring extension, low-genus obstructions and logarithmic treewidth at δ≥8](../results/hc7_surface_precolouring_and_treewidth.md)
    ([separate GREEN audit](../results/hc7_surface_precolouring_and_treewidth_audit.md),
    with [verified certificate checker](../results/hc7_w2_surface_certificates.py)):
    closes `HC7` unconditionally when one deletion leaves Euler genus `≤2` or an
    independent deletion leaves a projective-planar graph; forces Euler genus
    `≥3` after any six-chromatic two-vertex deletion (covering every nonedge);
    proves `τ_{K₆}≥2, τ_{K₅}≥4, τ_{K₆⁻}≥3, τ_{K₃,₄}≥3` and `Δ(G[N(a)∩N(b)])≤3`;
    via Postle–Thomas Theorem 3.17 and Dvořák–Thomas Theorem 12 proves that
    every minimum host either satisfies `tw(G)≤c log(n+1)` or contains a large
    adjacent-apex planar disk; and by disk Gauss–Bonnet (Corollary 3.2b) rules
    out that disk whenever `δ(G)≥8` (`|W|≤(23/3)|C|−20<8|C|`), proving
    **`tw(G)≤c log(n+1)` for every minimum `HC7` counterexample with `δ(G)≥8`**.
    Also proves the explicit `K_{3,3,4}` (`μ=7`) and projective-plane packing barriers.
  - [Exact H₂ and H₃ degree and induced-path bounds](../results/hc7_h2_h3_degree_and_path_bounds.md)
    ([separate GREEN audit](../results/hc7_h2_h3_degree_and_path_bounds_audit.md))
    proves that in exact H₂ every triangle vertex `i∈{0,1,2}` has `d(i)≥9` with
    all exterior neighbours on a single nonseparating induced `3`–`4` path,
    `d(3),d(4)≥8`, at most one degree-seven neighbour of `u`, and synchronized
    `i5`/`i6` colourings force crossed `3`–`6` and `4`–`5` paths; in exact H₃
    the four-clique has degrees `≥8,8,9,9`.
- **Computer-assisted finite oracles:** The [native C++20/CaDiCaL suite](experiments/hc7_hunter/README.md)
  found zero counterexamples to `HC7`, Kawarabayashi–Toft, or Jørgensen across
  350M+ Abelian/dihedral Cayley sets (`n≤55`), 30.87M voltage-lift,
  nonabelian-Cayley (`43` groups), and genus-2/`N₃` evaluations (`n≤64`), and
  3.8B+ local proposals. All `20,000/20,000` sparse edges (`codeg=2,4`) across
  `10,000` eligible 7-connected double-apex hosts unlocked across all quotient
  classes; no 7-connected 2-apex planar graph contains an exact H₁ vertex; and
  H₂/H₃ 2-apex rooted coverage is capped at `5/9` at every order.
- **Remaining unaudited working drafts (retained in `active/`, pending audit decisions):**
  - [Short deficient shores and δ=9 codegree reductions](hc7_higher_rank_shores_working.md)
    (with [5-private-window checker](experiments/hc7_five_private_window.cpp)):
    excludes `|P|=4,5` for `k=2,3` (`|P|≥6,7,10` at `δ=7,8,9`, `≥11` at `δ=9`
    above rank `(1,·)`), forces singleton `B` at `k=2, d(x₁)=8`, proves global
    `codeg(edge)≤3`, `codeg(nonedge)≤4`, no literal `K₅`, and `C₄`-free
    7-cuts at `δ=9` above rank `(1,·)`, and closes uniformly `3K₃` 9-regular hosts.
  - [Colouring-free structural H₁ subcases](hc7_w2_h1_structural_working.md):
    closes subcubic/cactus exteriors and 3-apex planar deletions where `z` sees
    all of `D−{r}`, and proves an unconditional 6-path packing for any five
    exterior terminals; unrestricted 7-connected H₁ remains open.
  - [Reconfiguration, edge locks and bipartite two-root closure](hc7_w2_reconfig_edgelock_working.md):
    closes the bipartite two-root case unconditionally across all `δ` (forcing
    an odd cycle outside `N(a)∩N(b)` for every nonedge), proves single-vertex
    recolouring exposes an unlocked edge fixing two prescribed vertices, and
    gives a 2-line unconditional `codeg(edge)≤4` proof at `δ=9` (any rank).

**Primary construction, 1 December.** Let `G` be a minor-minimal
non-six-colourable graph with no `K7` minor, and minimize the lexicographically
sorted orders of the two deficient bags of a spanning `K7^-` model supplied
by C21. The two shores are induced paths. A nonsingleton path has two
private rows at each end, meaning rows touched by that end alone. All
outside neighbours of its interior belong to the fifth common bag, and
each interior vertex has at least five neighbours there. In an actual
six-colouring of a contraction of one path, an odd interval fails to
extend. Its ends see all five other colours and its internal vertices
come in successive pairs with identical two-colour lists. The goal is
to restore a colouring, get a strictly smaller spanning model, or
construct seven pairwise adjacent bags in the original host.
[Minimum spanning model and contraction colourings](../results/hc7_spanning_deficient_shores.md) ·
[Separate audit](../results/hc7_spanning_deficient_shores_audit.md)

**Complement separators.** The complement of `G` remains connected
after deleting any independent set of `G` that leaves at least two
vertices. A separator inducing a clique minus one edge in the complement
gives rank `(1,1)`. If that separator has order at least three, every
complete-join decomposition of its deletion in `G` has factor chromatic
numbers one and five. In particular, above rank `(1,1)` the complement
is three-connected. For every six-colouring of any edge contraction,
removing the contracted vertex’s entire colour class leaves a five-chromatic
graph with connected complement. At two nonadjacent singleton shores the
core is six-chromatic, and the separate root-deletion colourings must
still be combined into one colouring of the core omitting a colour at
each root, or replaced by a complete minor construction.
[Complement-separator and edge-contraction theorem](../results/hc7_stable_set_join_reduction.md) ·
[Separate audit](../results/hc7_stable_set_join_reduction_audit.md)

#### Simultaneous colour omissions at two roots

The component theorem and the two explicit barriers below have separate
internal audits. The other deductions in this subsection are working
arguments; the icosahedral enumeration is a finite diagnostic.

**Exact colouring test.** For nonadjacent roots write $J=G-\{a,b\}$ and
$U_v=V(J)\setminus N(v)$. A common root colour is possible exactly when
some independent $S\subseteq U_a\cap U_b$ leaves $J-S$ five-colourable.
Different root colours are possible exactly when there are independent
$S\subseteq U_a$ and $T\subseteq U_b$ with $J-(S\cup T)$ four-colourable.
For the latter lift give $a$ and $S$ one new colour and $b$ and $T-S$
another. Conversely take the actual root colour classes in a joint
extension. In particular, take omitted classes $S,T$ from *two separate*
one-root extensions. In a minimum counterexample $J-(S\cup T)$ is exactly
five-chromatic: the colouring omitting $S$ gives the upper bound and the
different-colour lift excludes four. The stable-deletion theorem gives
connected complement for $J$ and for $G-(S\cup\{a\})$. It does not by
itself apply to $J-I$ for arbitrary independent $I\subseteq J$, since
$I\cup\{a,b\}$ may contain edges.

**An unbounded case with a lift.** Let $D=N(a)\cap N(b)$. If $G-D$ is
bipartite and the roots are connected there, a path and five bags in $D$
give the minor whenever six colours fail. If the roots are separated and
all other components are singletons, contracting the components attached
to the roots gives either a five-colouring that lifts using the sixth
colour on the correct bipartition sides, or a six-bag model to which one
of the original roots can be appended. In particular, making $a$ and
$b$ complete outside their respective omitted classes $S,T$ cannot
generate a $K_7$-minor-free example with disjoint extension sets.
In any remaining bipartite case a component containing an edge misses
both roots, and $D$ separates them. Also $D$ contains a $K_5$ minor
but every such model uses all of $D$: a spare $d\in D$ would give the
two further bags $\{a,d\}$ and $\{b\}$. Contracting a component disjoint
from the roots can leave its bag adjacent to neither pole; colouring its
contracted vertex with the sixth colour does not colour its internal edges.
[Common-neighbourhood theorem](../results/hc7_two_root_independent_omissions.md) ·
[Separate audit](../results/hc7_two_root_independent_omissions_audit.md)

**Extremal Kempe exchanges.** Minimize $|S\cap N(b)|$ over the colourings
and named omissions at $a$. A positive minimum excludes a shared root
colour but leaves the different-colour test above. In the 34-vertex
example the minimum is one. Even after maximizing $|S|$ among minimizers,
one colouring realizes the ten ordinary locks, both locks for each of the
five remaining pairs, and an actual two-colour path between the roots for
every such pair. Every five-colouring of $J-S$ is colourful at $b$.
The roots are the actual singleton shores. From the displayed colouring,
no single pair exchange extends both roots, but two single-component
exchanges keeping a colour missing at $a$ suffice. Thus neither a strict
decrease of the marked count nor a minor extracted from the locks is
forced. A different extremum, minimizing $|S|$ among the count minimizers,
makes *each* $s\in S$ colourful on $J-S$ in every five-colouring.
Otherwise restore that colouring and move $s$ to its missed colour,
decreasing the count or its tie-breaker. Compatibility of all these
neighbourhoods with five disjoint bags remains open.
[Nonedge barrier and both swaps](../barriers/hc7_two_root_kempe_minimum.md)

For a count-minimizing colouring write $B_i=N(b)\cap\varphi^{-1}(i)$
and $m=|B_1|>0$, with colour 1 missing at $a$. In each $(1,c)$-component
$K$ avoiding the colour-$c$ neighbours of $a$ one has
$|K\cap B_c|\ge |K\cap B_1|$: interchanging on $K$ preserves the
omission and changes the count by the difference. If no component for
$c$ joins $B_1$ to a colour-$c$ neighbour of $a$, sum this inequality
over all components meeting $B_1$ to obtain $|B_c|\ge m$. For each of
the other $r$ colours there is a two-colour path between the roots
and $|B_c|\ge1$ by nonextendability. Hence
$$d(b)\ \ge\ (6-r)m+r.$$
In particular, if $d(b)\le9$ and none of the five colours gives such a
path, then $m=1$. In that case at least two of the other five colours occur just
once at $b$. For each, swapping the component containing the marked
vertex transfers the mark to that unique neighbour while preserving the
omission at $a$. These are alternative colourings; the swaps need not
preserve one another's components or provide disjoint paths.

**Testing actual disjointness.** On the join of an icosahedron and an
edge, complete two new nonadjacent roots outside two intersecting
independent triples, respectively. Of the ten six-colour partitions of
the core, two extend at the first root only, two at the second only and
none at both. Every bichromatic graph is connected, so single-component
exchanges permute colour names and the two extension sets have infinite
Kempe distance. The seven-connected augmented host contains an explicit
$K_7$ minor, already after deleting the second root. This finite
diagnostic precludes assuming a finite minimum distance from the
individual extensions and core minor exclusion alone. Its augmented host
fails proper-minor criticality.
[Construction, enumeration and seven bags](experiments/hc7_icosahedral_two_root_colours.py)

There is also a direct lift when the two one-root deletions of the
seven-connected host become planar on deleting the same two further
vertices $s,t$. The plane graph $J-\{s,t\}$ is three-connected. By
uniqueness of its sphere embedding, the remaining neighbours of each
root lie on one face in the same embedding. If the faces differ, insert
both roots in their faces and four-colour. If they agree, insert a single
vertex adjacent to the union on that face, four-colour, and give the two
nonadjacent roots its colour. Fresh colours for $s,t$ finish the lift.
Proper-minor six-colourability does not supply a common planarizing pair.
[Whitney's embedding theorem, modern proof](https://arxiv.org/abs/2005.04895)

**Sparse edges.** Albar–Gonçalves, Theorem 4 at $r=7$, supplies an edge
$xy$ with $d(x)\le9$ and codegree at most four. A five-colouring of its
vertex deletion would miss a colour on the common neighbours. Moving
the $x$-neighbours of that colour to a fresh sixth colour and assigning
the vacated colour to $x$ and the sixth colour to $y$ would colour $G$.
Thus the deletion is six-chromatic, including when no deficient model
has an edge bag at $xy$. For a quotient colouring let $S$ be the other
vertices with the contracted colour, and $H=G-(S\cup\{x,y\})$.
In a critical host the five two-colour paths between $x,y$ must exist
for every five-colouring of $H$ and every feasible $S$: if one path
fails, interchange the component containing $x$ in $G-xy$.
For each $z\in S$ the *same* colouring on deleting $x,z$ omits the
contracted colour at $z$, with $y$ its unique representative at $x$.
Hence a global minimum of one is attained for some nonadjacent pair in
any minimum host. This does not prescribe either deficient singleton.
[Albar–Gonçalves, Theorem 4](https://arxiv.org/pdf/1304.5468)

There is an exact cut test for the paths at this fixed $S$. For a partition
$S=U\mathbin{\dot\cup}V$, consider the vertices of $H$ with a neighbour
in each of $\{x\}\cup U$ and $\{y\}\cup V$. In a given five-colouring
the path for colour $i$ exists exactly when this set contains colour $i$
for every partition. A path must cross every such partition via a vertex
of colour $i$. Conversely, if no path exists, put the sixth-colour vertices
reachable from $x$ in the bichromatic graph on its side of the partition.
The test keeps the whole class available and does not assert that the
paths for different colours have disjoint sixth-colour vertices.

At codegree four, a 36-vertex seven-connected double-apex graph has all
five paths for **every** five-colouring with one fixed $S$, with connected
complement on $H$. Another quotient class allows the original edge to be
restored. The example rules out a fixed-class extraction, leaving the
all-classes condition and minimum-rank codegree-two case open.
[Fixed-class barrier](../barriers/hc7_fixed_edge_colour_class.md) ·
[Audit with a second quotient class](../barriers/hc7_fixed_edge_colour_class_audit.md)

**Equal-root identification.** In a counterexample of minimum order,
identifying $a,b$ gives a smaller graph with chromatic number seven: its
colourings lift with equal roots and $J$ has a six-colouring. It must
contain a $K_7$ model. The bag containing the identified vertex splits
on lifting; any component of that preimage contains one of the two
roots, so there are exactly two pieces. Otherwise the model lifts.
The six other bags lie in $J$. This conclusion uses only the failure
of an equal-colour extension. The 34-vertex barrier already excludes
that extension, admits a different-colour extension and has singleton
shores. An unused path joining the two pieces while avoiding the other
six bags would lift the model. Neither the quotient nor the Kempe
paths supply such a path.

#### Deficient paths and pair deletions

**Shores of length at least two.** Write `A=x₀…xₖ`, `I` for its
interior, `R` for its fifth row, and `T=N_G(I)∩R`. Two row vertices
`r,s` separate `T` from contacts with four of the other five bags,
two labels per gate. Let `W` be the union of the components of
`R−{r,s}` meeting `T`. The exceptional bag `D` is endpoint-private
and `W` has at least three distinct neighbours in `D`. Two shores
with interiors use different fifth rows. Inside `G[W∪{r,s}]`, a path
between the gates disjoint from a path joining `T` to a contact with
`D` would permit a transfer that shortens `A`. At lengths two and
three, the resulting disk order makes `G[T]` a linear forest and
forces every interior vertex to have degree at least eight in the
critical host.
[Distinct fifth rows](../results/hc7_distinct_interior_rows.md) ·
[Short-interior linear forest](../results/hc7_short_interior_linear_forest.md)

With both shores fixed, minimize `|R|`. Each vertex of `W` touching
`D` then separates the gates. The gates and those cutvertices are
ordered along a path. Each component left between them has at most two
consecutive row neighbours among the marked vertices and at least five
actual neighbours on `A`. Thus for `k∈{2,3}` the gated graph
`G[W∪{r,s}]` is itself an induced path. With such a gated path at any
length, exactly three neighbours in `D` force a six-colouring under
the proper-minor colouring hypothesis. Hence at short lengths
`|N_G(W)∩D|≥4`. For `k=2`,
a six-colouring outside `W∪I` also extends if the shore ends have a
common colour and each vertex of `W` sees at most two other colours in
`D`. At four or more neighbours the available contractions need not
give these lists. At length at least four the unmarked components also
remain possible. An exchange must preserve connectivity and all required
row contacts, or the colouring must extend jointly over the two paths.
[Induced row path and colouring theorem](../results/hc7_gated_row_spine.md)

**Common neighbours of a pair on one path.** For distinct `x,y` on
one deficient path put `J=G−{x,y}` and `C=N_G(x)∩N_G(y)`. Four
private rows and the opposite shore give five clique-minor bags in
`J−C`. A subset of `C` separating `J`, or a vertex with at least
four neighbours in `C`, would give five bags adjacent to both poles.
The new model either completes `K7` or has rank `(1,1)`. Thus in a
surviving model, `G[C]` is subcubic, excludes a `K4` minor, and
admits three colours in isolation. Extending them still requires the
exterior colouring. A theta in `G[C]` would also give an exit: choose
internal vertices on two of its arms and split the third arm into two
adjacent bags touching both chosen vertices. The connected `J−C` and
the two poles complete the five bags touching the chosen pair.
[Common-neighbour separator theorem](../results/hc7_edge_shore_common_neighbour_separator.md)

**Edge shores.** At rank `(2,2)`, three common neighbours allow a
three-piece partition of the shared row and a new deficient pair of
rank `(1,m)`. Consequently each edge has codegree at most two and
its deletion is six-chromatic. At rank `(1,2)` the replacement private
row may have order at least two. For a pair of codegree at least five
above rank `(1,1)`, five prescribed common neighbours and rooted
density give `e(J)≤4|J|−11`. At minimum degree at least eight such
pairs intersect pairwise, forming a star or a triangle in the complete
graph on `V(G)`. At minimum degree at least nine there is at most one.
It is a nonedge whose endpoint degrees each exceed every outside degree
by at least thirteen. Among ranks `(1,2)` and `(2,2)`, a
five-chromatic edge deletion survives only at `(1,2)` and minimum
degree seven or eight. At degree nine, in the six-chromatic deletion
case let `Q` consist of the common nonneighbours of the edge ends.
It contains an edge, and
all but at most one `z∈Q` satisfy `d_Q(z)≥d_C(z)+d_G(z)−8`, where
`d_U(z)` counts neighbours in `U`.
[Changing the deficient pair](../results/hc7_edge_shore_three_connections.md) ·
[Codegree and rooted density](../results/hc7_edge_shore_codegree_density.md)

If the edge deletion is five-chromatic, its common neighbours see
all five colours in every optimal colouring. At exactly five common
neighbours they have fixed representatives linked in pairs by
two-colour paths. A triangle and a disjoint edge on those
representatives would supply the contacts absent from a rooted
bipartite extraction across the two sets. With five disjoint paths
from `C` to the external bags, a transfer can retain the opposite
singleton if the end piece away from it owns two labels private to
the same pole. For mixed ownership the pole can fail to restore the
other contact. The three middle contacts with a private row do not
specify a split preserving its contacts with the other bags.

If the edge deletion is six-chromatic, every contraction colouring
has a nonempty exterior sixth class contained in `Q`. For an
inclusion-minimal such class, the neighbours of each of its vertices
meet every colour in every five-colouring of the remainder. If `z` is
the sole exterior sixth-colour vertex, each of the five
two-colour subgraphs on colours `i,6` of `G−xy` must join the poles.
For any colour `i` absent from `C`, a joining path uses two distinct
colour-`i` neighbours of `z`, one adjacent to each pole. If `C` is
empty, this would give two pairs of codegree at least five, impossible
at minimum degree nine. Two universally colourful neighbourhoods in
one five-chromatic quotient remainder alone do not justify a prescribed
pivot to `{x},{z}` or `{y},{z}`. The 34-vertex example has the universal
palettes in one colouring and all five joining paths in another. It
has rank `(1,1)` elsewhere.
[Prescribed-pivot barrier](../barriers/hc7_edge_shore_prescribed_pivot.md)

The open step needs the actual colouring constraints and a single
model retaining the required contacts. A sufficient condition for a
singleton at `z` is that its other nonneighbours induce a bipartite
graph. Deleting one independent part together with `z` leaves a
six-chromatic graph. A `K6` model there has at most one bag missing
`N(z)`, a singleton in the other independent part. Adjoining
`z` then gives `K7` or two singleton shores, with the second shore
possibly away from the old edge.

**Seven-cuts and two-vertex deletions.** Any five-cut of a pair
deletion is a seven-cut of `G` with the same components. Each cut
has exactly two full components. Each is a singleton or contains a
triangle, by the bipartite and triangle-free odd-cycle exclusions.
At nonadjacent poles a nonsingleton side is nonplanar after dropping
the boundary edges and adding a vertex adjacent to all five boundary
vertices. At minimum degree eight or nine both sides contain triangles
and each gives a wheel rooted at any five of the seven cut vertices.
The two wheels have no guaranteed common rim order or hub assignment.
For a gated interior, `I∪W` is connected with boundary contained in
the two shore ends, the two gates and `N_G(W)∩D`. With exactly three
neighbours in `D` this is an exact seven-cut by connectivity, so
`I∪W` contains a triangle and its exterior beyond the cut is connected.
[Seven-cut structure and disk-side extension](../results/hc7_seven_cut_components.md) ·
[Bipartite exclusion](../results/hc7_seven_cut_bipartite_components.md) ·
[Odd-cycle exclusion](../results/hc7_seven_cut_triangle_free_odd_cycle.md)

For a five-cut of a nonadjacent pair deletion spanning nine edges,
write `uv` for the missing edge. If one pole sees both ends, its
addition to one of the end bags gives five clique bags at the cut.
Use one full component as the sixth bag and the other full
component together with the unused pole as the seventh. If an end misses
both poles, contracting that end and the poles with either
component imposes a common partition on the boundary and the two
colourings glue. Thus a surviving attachment of the poles to
`{u,v}` is a matching. In the boundary colourings obtained by
identifying the poles through the opposite component, their shared
colour is absent from the five-cut. For these colourings, gluing
fails only if one side forces `u,v` equal and the other forces them
different. This local deduction leaves that incompatibility open.

**Pair-deletion density.** Let `J=G−{a,b}`. The deletion loses
`d(a)+d(b)−1` edges if `a,b` are adjacent and `d(a)+d(b)` otherwise.
A hypothetical lower bound `e(G)≥4n−2` would reach `4|J|−7`
for degree sum at most 14 in the edge case and 13 in the nonedge
case. The corresponding sums for `4|J|−8` are 15 and 14.
Dvořák–Norin–Rahman’s `4n−2` bound assumes exclusion of `K7^-`,
so it supplies no such lower bound here. At minimum degree
`δ∈{8,9}`, choose a vertex `a` of degree `δ` and a nonneighbour
`b` of smallest degree. The complement reduction guarantees a
second nonneighbour of degree at least `d(b)`. The degree sum is at
least `(n−2)δ+2d(b)`, giving
`e(G−{a,b})≥(n−4)δ/2≥4|J|−8`. The five-connected equality theorem
applies since `J` is six-chromatic and the exception has chromatic
number four. The resulting disjoint `K7^-` model may have the two
roots missing different deficient bags, leaving the last contact open.
[Dvořák–Norin–Rahman, Theorem 1.6](https://arxiv.org/html/2609.17760v1) ·
[Five-connected equality theorem](../paper/k7minus-six-colour/fiveconnected.tex)

The 40-vertex dense-core barrier has two degree-seven singleton
shores, a six-chromatic 38-vertex core with 165 edges and a `K7^-`
model, and a five-cut spanning eight edges. Deleting any set inducing
at most one edge leaves the complement connected. The host takes
the six-colouring outcome, so these static restrictions cannot force
six-connectivity of the core or a complete minor.
[Dense singleton-core barrier](../barriers/hc7_dense_singleton_core.md)

The earlier exact attachment search closed fifteen labelled cores
and row partitions at host orders 13–28. On a 17-vertex witness a
singleton row and a degree-six core vertex force two root edges
that lift a minor. More generally, a connected core set seeing both
roots can absorb them by contraction. Its bag then contacts every
outside core vertex of degree at most six when the host has minimum
degree seven. This remains a test in the original host.
[Witness table and reproducible certificates](experiments/hc7_step3/README.md)

**Earlier degree-seven constructions.** The following material retains
the conditional conclusions and barriers of the degree-seven programme.

**External update, 7 October 2026.** The
[reviewed OpenAI release](../archive/openai_math_review_2026-10-07/README.md)
changes the general conjecture's standing, not this fixed-case target.
The counterexample graphs already contain `K7`. The companion linear
list bound does not give six colours here, and its simultaneous rooted
model and path theorem requires connectivity and list-chromatic bounds
unavailable in a degree-seven critical host. Simultaneous construction
is a useful design principle, but no new closing lemma has been imported.
The earlier split-clique case below remains open.

The general counterexample now has a public Lean formalisation. Its
arbitrarily large graphs have independence number at most two, so
sufficiently large examples contain a `K7` subgraph by Ramsey's theorem.
The November paper on covering a three-dimensional convex body with
eight smaller copies resolves Hadwiger's geometric covering question.
[Graph counterexample formalisation](https://github.com/EdouardBonnet/hadwiger-counterexample) ·
[Covering theorem](https://arxiv.org/abs/2611.32334)

C21 guarantees a seven-bag minor with at most one missing adjacency in
every non-six-colourable graph. HC7 requires all 21 adjacencies. Completing
that contact while preserving disjoint connected bags remains unproved.
A density-only version of the new theorem cannot supply the last step:
two universal vertices joined to a five-connected plane triangulation give
seven-connected `K7`-minor-free graphs with `5n-15` edges, as noted in
Dvořák–Norin–Rahman's introduction. Their chromatic structure must matter.

The complete [C21 manuscript](../paper/k7minus-six-colour/main.pdf) now
includes the supporting constructions and exact proof dependencies, with
a [separate internal audit](../paper/k7minus-six-colour/main_audit.md).
External review and historical priority remain outstanding. No author
contact has been authorised, and no particular HC7 construction follows
automatically from this theorem.

The global construction starts in the actual minor-minimal non-six-colourable
`K7`-minor-free host: combine its proper-minor six-colourings with a changeable
`K7^-` model to obtain a `K7` model or a valid colouring lift. This is an
HC7-level construction obligation, not a proved reduction to a small local
case. The density-only and all-eleven-contact barriers above remain in force.
The old `K7^-`-minor-free critical-host degree, clique and defect restrictions
cannot be transferred to this larger class. The separate `3,2,2`
[seven-cut colouring theorem](../results/hc7_k7minus_three_component_seven_cut_exclusion.md)
can be reused only when its actual connectivity and boundary hypotheses hold.

**Conditional degree-seven checkpoint — conjectural:** every seven-connected graph `G`
with `chi(G)=7`, every proper minor six-colourable, and a degree-seven
vertex contains a `K7` minor. This would exclude an entire unbounded case;
it would not settle HC7. A hypothetical minimal counterexample has a
vertex of degree seven, eight or nine, by Mader's connectivity and edge
bounds; see [Rolek–Song, Theorems 1.8 and 2.1](https://sciences.ucf.edu/math/zxsong/wp-content/uploads/sites/13/2018/04/Coloring-graphs-with-forbidden-minors.pdf).

The [existing degree-seven programme](hc7_degree7_model_separator_frontier.md)
already supplies a connected exterior, proper-minor colourings realising
every single repeated neighbour pair, and rooted five-bag models. Its
global compatibility step is still open. For `S=N(u)`, the construction
must produce either a `K7` model or a six-colouring of `G-u` using at most
five colours on `S`; the latter extends to `u`. Choose the repeated pair,
colouring and rooted bags together. More fixed-model responses or a fresh
enumeration of neighbourhoods do not close this checkpoint.

Use the [actual boundary-aligned edge response](../results/hc7_low_degree_boundary_edge_alignment.md)
as a common-host witness, subject to its precise hypotheses. The
[selected-response barrier](../barriers/hc7_degree7_single_edge_response_alignment_barrier.md)
and [reversible rotations](../barriers/hc7_near_k7_rotation_involution_barrier.md)
exclude the old shortcuts. Keep the original critical host fixed; a
quotient supplies a colouring, not inherited criticality. Any recursive
construction needs a proved decreasing parameter and both colouring and
minor lifts. No such completion mechanism is presently established.

### Current construction and its limits

The [recolouring calculation](hc7_degree7_colour_repair_working.md), with
a separate internal audit, works with all six-colourings of one actual
edge-deletion graph. For an interior edge it identifies every endpoint
connection requiring `u` and gives a coupled interchange that can remove
all such exceptions. A single endpoint repair is precisely the reverse
of the earlier separating-edge move; it is not a decreasing reduction.
Even the strengthened singleton-root incidence does not suffice:
the [ten-vertex selected-layer counterexample](../barriers/hc7_degree7_selected_colour_layers.md)
has a written width-five certificate. It lacks criticality and seven-
connectivity, so the full construction remains possible.

**Working boundary-edge refinement.** For `h=sv`, with `s in S` and
`v in C`, the same interchange argument gives at most one exceptional
connection: the equality colour already occurs at `s`. An exception
forces a repeated pair `{s,t}` with `t in N_F(s)-N_G(v)`, where
`F=overline{G[S]}`. If `d_F(s)=2`, there are at most two companion roots.
Moreover `D=N_C(s)` contains an edge: otherwise `{u} union D` is an
independent subset of `N(s)` of size `|D|+1`, contrary to Dirac's bound
`alpha(G[N(s)])<=d(s)-5=|D|`. Thus the chosen boundary edge can belong
to an actual triangle through `s`. These restrictions do not synchronise
its different edge responses. The missing construction is one collection
of four disjoint connected core bags meeting both endpoint components and
retaining the boundary contacts to `u`. Separate colourful-set models
do not supply that collection; zero exceptional connections is not an exit.

#### Completed case: the two-triangle neighbourhood

The [case-closure theorem](../results/hc7_two_triangle_case_closure.md)
has a fresh separate whole-chain internal audit. If a seven-connected
graph of chromatic number at least seven has a vertex `u` with
`N(u)=P dotunion Q dotunion {r}`, where `P,Q` are anticomplete triangles
and `r` is complete to both, it contains a `K7` minor. Both chromatic
branches of `J=G-{u,r}` are covered. Other degree-seven neighbourhoods
and degrees eight and nine remain open.

The structural theorem is more general. A five-connected graph `J` with
an ordinary `K5` minor, two anticomplete triangles `T=P union Q`, and
at least six neighbours for every nonempty root-free set has either a
`K5` model meeting `T` in every bag or `J-z` planar for `z outside T`.
In the original host, the model extends with `{u},{r}`; a four-colouring
of `J-z` extends by giving `u,z` colour five and `r` colour six.

Its direct construction retains the whole
[extremal prism](../results/hc7_two_triangle_extremal_prism.md).
[Path-containing web cells](../results/hc7_two_triangle_web_path_cells.md)
give the apex outcome. Otherwise
[cutvertex exclusion](../results/hc7_prism_remainder_cutvertex_exclusion.md)
and the [two-connected cell theorem](../results/hc7_prism_two_connected_cell_exclusion.md)
exhaust the remainder: all actual cells are empty. Three disk Euler
bounds contradict the actual degree and rail-contact bounds. The decisive
projection uses a connected complementary region to retain every actual
rail contact, and a separate connected projection only to fix its side
of the surviving cycle. No completion edge becomes a minor contact.

The earlier [three-connected insertion proof](../results/hc7_two_triangle_three_connected_remainder.md)
and the independent [common-graph planarity lemma](../results/three_web_remainder_planarity.md)
remain audited results, but neither is needed in the final chain. The
[isolated-gate precursor](../archive/hc7_prism_isolated_gate_working_2026-09-22.md)
is preserved. The final proof bypasses its cofacial-insertion difficulty
by excluding the cells themselves. The following older response and
allocation gaps are historical route nonclosures, not gaps in this
case-closure theorem.

#### Which supergraphs of the four minimal neighbourhoods are excluded

The [spanning two-triangle theorem](../results/hc7_two_triangle_spanning_family.md)
and its [independent audit](../results/hc7_two_triangle_spanning_family_audit.md)
allow every set of cross edges between the triangles. For a cross edge
`pq`, delete `u,r,p,q` and root at the other four vertices. Every
order-three separation has a root on both open sides by seven-connectivity.
A rooted four-clique extends with `{u},{r},{p,q}`. Without it, restoring
`u` gives a planar graph. A four-colouring then either extends to a
six-colouring of the host by recolouring one independent class, or
forces four bags meeting the common neighbourhood of the triangle `r,p,q`.

In complement notation the spanning family consists precisely of the
spanning subgraphs of `K3,3 ⊔ K1`. In a hypothetical critical host,
the [degree-seven complement theorem](../results/hc7_degree7_aligned_near_k7_model.md)
also excludes degree one and permits at most one isolated vertex.
Consequently the candidates in this family under those restrictions
are `(K3,3 − M) ⊔ K1` for a matching `M` of size zero through three.
The old induced theorem applies at size zero. The three positive sizes
correspond to one, two or three independent cross edges.

All four candidates are spanning subgraphs of the split complement
`K3,4`. The positive sizes are also subgraphs of the spindle complement.
In the labels of the [certificates](../barriers/hc7_degree7_three_kempe_models.md),
deleting vertex 0 there gives `K3,3` minus one edge on parts `{1,2,5}`
and `{3,4,6}`. The spindle complement cannot contain `K3,3` itself.
Its degree-two vertex must be omitted and the remaining graph has eight
edges. Each candidate contains a six-cycle, since one may extend the
deleted matching to a perfect matching before taking its complement in
`K3,3`. Neither of the other two maximal complements contains a six-cycle.
In `F2` every cycle consists of two of the four internally disjoint
5–6 paths of lengths 2,2,2,3. In `F3` the two four-cycles share vertex
6, and the extra edge 4–5 makes only five-cycles. All four edge-minimal
neighbourhoods themselves remain open.

One remaining neighbourhood with a universal neighbour `r` has a
pentagon on the other six vertices, with one vertex doubled into an
adjacent pair. In cyclic order write its parts as `{a,a′},b,c,d,e`.
In `G−{u,r}` the triangle `a,a′,b` admits an immediate partition of
its complement into two connected sets each adjacent to all three
triangle vertices: the exterior and the path `c,d,e`. The exterior
already contains every unmarked vertex. Maximizing its size leaves
the middle vertex `d` as a cutvertex of the path. This prevents the
block argument for a second triangle from yielding five bags meeting
the six roots. A `b`–`e` path disjoint from two paths matching
`{a,a′}` to `{c,d}`, all internally exterior, would give the required
model: split the first path between its ends and join the interiors of
the other two to the bag `{c,d}`, retaining `a,a′` as singletons.
Pairwise path existence does not supply this simultaneous linkage.

**Recorded route nonclosure.** For each exact non-bipartite complement
there is a [seven-connected 27-vertex example](../barriers/hc7_degree7_three_kempe_models.md)
with the designated contraction colouring, all its Kempe paths and five
rooted bags avoiding its repeated colour. Every minor is six-colourable,
including the host. Its two-apex structure excludes a `K7` minor. The
examples for `H2,H3` realize five of the nine possible repeated pairs.
The other four cannot supply the rooted minor in those hosts.

For exact `H2`, let `A={0,1,2}`. With any `x∈A` repeated with 5, the
3–4 Kempe path avoids both legs from 6 to `A−{x}` because its colours
are distinct from theirs. In the graph induced by the exterior and
`{5,6}` after deleting the path, the component at the edge 5–6 therefore
touches both members of `A−{x}`. If one path kept all three contacts, this
component, the two adjacent pieces of the path containing its separate ends,
the three singleton vertices of `A` and `{u}` would give seven bags.
Changing `x` may change the path. The three-response theorem below gives
a common path when the selected paths and trees admit the specified planar
embedding. In exact `H3` a 4–5 path must leave a component at
6 touching all four clique vertices for the construction with four
singleton leaves and the path as one bag. The four-leaf Kempe star can
separate 4 from 5. The `H4` example likewise separates its repeated pair
even though vertex 0 is adjacent to four of the five roots.

#### Three rooted responses on a common exterior

**Written proof, separately audited.** For `H2`, coverage of the three
vertices of `A={0,1,2}` suffices for the following alternative at every
host order. Delete `u` and `A`, and contract `56` to `b`. The response
omitting `i` and either `5` or `6` gives a `3–4` path and a disjoint
tree containing `b` whose preimage touches both other vertices of `A`.
Select any such path and tree for each of the three indices. If their
union is planar after adding `34`, two fixed paths on the faces incident
with that edge suffice. One avoids the trees of two distinct indices.
Their union at `b` touches all of `A`. Its preimage, the two pieces of
the path and the four singleton bags `0,1,2,u` give `K7`. Thus every selection
in a host excluding `K7` must already give a nonplanar union after adding
`34`. The proof uses bare rooted models and allows disconnected unions.
[Three-response theorem](../results/hc7_h2_three_pairs_facial_paths.md) ·
[Independent audit](../results/hc7_h2_three_pairs_facial_paths_audit.md)

**Oracle outcome.** No seven-connected example satisfying coverage and
excluding `K7` was obtained. Such an example would refute the
Kawarabayashi–Toft two-apex conjecture. For `H2,H3`, even adding a
single vertex to an arbitrary `K6`-minor-free base is excluded by
coverage. If the deleted vertex is a neighbour of `u`, add `u` to
the five bags for a pair covering it. If it lies outside `N[u]`, add
`u` to the local five bags. These are `0,1,2,35,46` for `H2`
and `0,1,2,3,456` for `H3`, where a string denotes one bag. For
deletion of `u` itself, append any exterior component to the same
five bags. Such a component exists and sees all seven neighbours by
seven-connectivity.
[Niu and Zhang, Question 1.4](https://math.wvu.edu/~cqzhang/Publication-files/my-paper/DM-2009-Apex.pdf#page=2)

Three explicit seven-cut gluings pass every rooted test on their respective
neighbourhoods but already contain `K8`. Take the 27-vertex `H2`, `H3`
or `H4` example as the first
piece, use the `H3` example as the second, and identify precisely the
equally labelled vertices 8 through 14. Keep all edges. In the second
piece relabel 0 through 7 as 27 through 34 and 15 through 26 as
35 through 46. Each 47-vertex graph stays connected after six deletions
because both pieces stay connected and still intersect. The first centre,
7, has degree seven. Here are seven mutually adjacent bags in root order
0 through 6, all avoiding 7.

| First piece | Seven bags |
|---|---|
| `H2` | `{0}, {1}, {2,9}, {3,10,19,18}, {4,8}, {5,11,27}, {6,13,14,29}` |
| `H3` | `{0}, {1,10,18,19,20,21}, {2}, {3,11,29}, {4,9,27}, {5,12,13}, {6,14,15,16,8}` |
| `H4` | `{0,8,27}, {1}, {2,9,17,18,29}, {3,12}, {4,16,20,25,26}, {5,11}, {6,13,14}` |

Deleting any two bags gives the requested five roots for that pair.
Retaining all seven and adjoining the centre gives the larger minor.
These are failed constructions for the oracle.
[Piece definitions and adjacency generator](../barriers/hc7_degree7_three_kempe_models_verify.py)

**Remaining inference.** Nonplanarity of the augmented union supplies
neither a real `3–4` path avoiding a tree with all three contacts nor
a different seven-bag allocation. A linkage in the augmented graph
could use the added edge itself. In `H3` there is a different simultaneous
obligation. Contract `56` after deleting `u,0,1,2,3`. Seek disjoint
connected sets at `4` and at `56` touching `{2,3}` and `{0,1}`,
respectively. Each pair `(i,6)` gives this construction with just the
contact at `i` omitted. Indeed, retain its bags at 4 and 5, give each
the path up to the appropriate contact root inside that root's bag,
leaving the root itself free, and restore 6 at 5. A common allocation
would complete the four clique singletons with these two bags and `u`.
The four choices can use different paths.

Seven-connectivity guarantees five-connectivity after deleting `x,y`
and four-connectivity after deleting `u,x,y`. In the certified `H3`
response for `45`, deleting 8,14,15,16 after the triple deletion
isolates 6. A fifth unit in the critical host would need another
argument. The unrooted minor theorems do not prescribe these bags, and
the rooted frame theorem requires a pointed frame at the specified roots.
[Lo, Theorem 1.3](https://arxiv.org/html/2603.27973v1) ·
[Kawarabayashi and Simon, Theorem 10](https://arxiv.org/html/2611.12172v1)

#### Next attack: the split-clique neighbourhood

**Open construction target:** exclude `G[N(u)]=K3 dotunion K4` in the
original seven-contraction-critical host. Write its triangle as `P`,
its four-clique as `D`, and its exterior as `C=G-N[u]`. For every
`r in D`, the new structural theorem applies to `J_r=G-{u,r}` with
triangles `P,D-{r}`. The apex alternative would six-colour `G`, so a
triangle-meeting `K5` model exists. Its bags need not distribute the
three roots of either triangle into distinct bags.

A concrete sufficient construction is a partition of the common graph
`M=G-({u} union D)=P union C` into connected sets `A,B`, each meeting
`P` and each adjacent to all four vertices of `D`. Since `M` is connected,
these two parts are adjacent. Together with singleton bags `D` and `{u}`,
they give the required `K7`. This partition is not yet proved to exist.
The attack must choose the two parts, root ownership and proper-minor
colourings together; models obtained for different choices of `r` cannot
be combined without a valid ownership argument. All final bags may change.

A [30-vertex split example](../barriers/hc7_split_clique_all_responses.md)
realizes all twelve choices of the repeated pair and all 72 required
Kempe paths. In the same graph every `J_r` has the five-bag model above,
and deleting `P` leaves a four-connected graph with a literal `K5`.
There is no `K7` minor. Its connectivity is four and its chromatic
number is five. A proof using those models still needs to use the
original host conditions to choose the two connected sets together.

The current [whole-host contraction attempt](hc7_split_clique_global_colour_lifts.md#contracting-an-independent-anti-neighbourhood)
chooses v in P and contracts the independent set `I=C-N(v)` into
disjoint stars. The connected anchor `{u,v}` then dominates the quotient.
Two disjoint D-neighbourhoods in I give a six-colouring lift; complementary
connected-cover and end-block constructions give actual K7 models. These
unaudited terminal operations exclude `|I|<=2` and further unbounded
configurations. The remaining independent case still needs a joint
allocation; independence itself has not been obtained in general. A
minimum-length fan does not yet supply the necessary terminal assignment.
This whole-case attack does not assume the six-cut in the conditional
construction below. No complete split-clique closure is claimed.

The [7 October global-colouring construction](hc7_split_clique_global_colour_lifts.md)
retains the full boundary-colouring condition. At a six-cut T in C,
with P and D on opposite sides, it gives an actual six-colouring of G
unless the P side contains a rooted K4 at `T-{a,b}`, for each nonedge ab
of T. The proof is working and unaudited. The remaining rooted models
on both sides still lack two compatible helper bags, so neither this
separator branch nor the whole case is closed. Independent whole-side
contractions can return incompatible boundary partitions. The
[forest-expansion counterexample](../barriers/bipartite_forest_two_colour_lift.md)
also rules out repairing a general matroid contraction with just the
quotient colour and one spare colour. These failures leave simultaneous
recolouring and a different allocation possible; no valid induction has
been obtained.

The same working note now [minimises the triangle-side shore](hc7_split_clique_global_colour_lifts.md#minimising-a-shore-while-retaining-the-root-placements)
in the fixed host, allowing triangle roots on the cut while keeping the
four-clique on the other side. Every proper subset of that minimum shore
has at least seven neighbours. When at least two triangle roots remain
inside, two disjoint connected sets meeting those roots and sharing four
cut neighbours would give K7 directly. Their existence is unproved;
[splitting every cut neighbourhood among three rooted parts](../barriers/hc7_six_cut_three_part_partition.md)
is too strong. The singleton endpoint has two adjacent degree-seven
centres with respective four-cliques and is now excluded below. The release's
doubled-route lemma cannot retain an arbitrary whole rooted model across
this cut; the exact applicability limits are in the working note.

**November constructions in the original host.** For any `p∈P` and
any four exterior vertices `Q`, five disjoint paths in `G−{u,p}` join
the three classes `D,Q,P−{p}`. Three join `D` to `Q`, one joins `D` to
`P−{p}`, and one joins `Q` to `P−{p}`. These paths, `u` and `p` give
seven pairwise adjacent bags whenever `Q` is a clique in `N(p)`. At
`d(p)=7`, the four exterior neighbours must form a clique, since two
nonadjacent ones together with `u` would give an independent triple
whose star contraction permits a six-colouring lift. All triangle-side
degree-seven vertices, including the singleton minimum shore, are
therefore excluded. [Five-path proof](../results/hc7_split_clique_mader_paths.md) ·
[Separate internal audit](../results/hc7_split_clique_mader_paths_audit.md)

At `d(p)=8` write `T=N(p)−N[u]`, of size five. Six disjoint paths in
`G−u` now use all twelve vertices of `D,P,T` as ends whenever the other
two vertices of `P` have degree at least eight. Because every neighbour
of `p` there is a terminal, its path is a single edge to a vertex `x`
of `T`. The other five paths avoid `x`. If the missing edges of `T`
form a matching, `x` repairs any missing contact at the `T` end on the
path from `P−{p}`. This includes `T=K_{2,2,1}`, which has no four-clique.
With a five-cycle on `T`, a chosen end can miss two of the other path
ends and its spare can fail to reach both. Using just edges of this five-cycle can never give the three
contacts: a spare joined to an adjacent endpoint has only two neighbours
among the other three cycle vertices, and a singleton spare has degree two.
Additional contacts along the path interiors, different branch sets, or an
original-host colouring lift would be needed. The unrestricted degree-eight subcase is open.
[Six-path proof](../results/hc7_split_clique_degree_eight_paths.md) ·
[Separate internal audit](../results/hc7_split_clique_degree_eight_paths_audit.md)

A second construction uses any two marks from the triangle and any two
from the four-clique. If their common exterior neighbours contain a
cycle, that cycle can be retained or rerouted through the component of
the remaining triangle vertex. Three disjoint segments of the resulting
cycle and four disjoint bags at the marks form `K7`. In a hypothetical
counterexample each of the eighteen marked common-neighbour graphs is
therefore a forest. Seven-connectivity may route the contacts of the marks
through different vertices, so it gives no immediate lower bound on the
order of any one forest. [Cycle construction](../results/hc7_split_clique_common_neighbour_cycles.md) ·
[Separate internal audit](../results/hc7_split_clique_common_neighbour_cycles_audit.md)

**Alternative construction, unresolved.** In a counterexample of minimum
order among all counterexamples, identify two disjoint nonadjacent pairs
of neighbours of the degree-seven vertex `u` in `G−u`, one triangle end
and one four-clique end in each pair. A six-colouring of the quotient
would lift using at most five colours on `N(u)`. Its smaller order
therefore forces it to have a `K7` minor. Each identified vertex must
belong to a different branch set, and undoing each identification must
disconnect its bag. Otherwise the single vertex `u` reconnects all breaks
within one bag and lifts the model. If a path in `G−u` joins one
pair, avoids both vertices of the other pair and has interior `X`
disjoint from the four poles, then deleting `X` from the quotient gives
an actual minor of `G`. Contract that path for its pair and spend `u`
on the other. Thus every quotient `K7` model meets `X`. Constructions
from different pair choices need not preserve the same five intact bags.
No disjoint reconnection or colouring lift for the remaining forests
follows. On the four-clique side a degree-seven vertex has only three
exterior neighbours. Omitting another four-clique vertex leaves two
paths from the triangle to that exterior triple which must both touch
the omitted vertex. Free routing leaves those contacts unassigned.

A [working root-placement strengthening](hc7_split_clique_construction_working.md)
reconstructs the proof with one triangle kept singleton. It gives four
partitions of the same three-connected `M`: in the partition indexed by
`r`, one P-meeting part is adjacent to all of `D` and the other misses
only `r`. This deduction is not separately audited. The explicit joint
construction joins two deficient parts and keeps the P-containing component
of their complement. The unresolved step is retaining all four clique
contacts in that component; no intersection-connectivity assumption or
common spanning tree is available. The [maximal-partition exchanges](hc7_split_clique_exchange_working.md)
give smaller possible shapes for the full helper, but do not resolve
this loss of contacts. These remain working deductions, not a further
completed case.

The [current four-root construction](hc7_split_clique_rooted_construction_working.md)
avoids that unaudited root-placement premise. It reserves two disjoint
connected bags in the actual host; any remaining rooted `K4` would lift
to `K7`. Fabila-Monroy--Wood's full obstruction theorem gives a spanning
web directly, because the four roots have two disjoint actual edges.
Minimising the number of reserved vertices gives explicit decreasing
exchanges, with all root contacts retained. The
[seven-boundary cell theorem](../results/hc7_split_clique_seven_boundary_cell.md),
with a separate internal audit, now excludes every triangle-free cell
with three actual web gates and four contacts on one reserved path.
More generally it excludes the entire family in which every cell vertex
has at least five boundary neighbours. The proof combines two connected
internal helpers with an exterior clique model retaining all three gates
and the two middle contacts. No quotient inherits criticality.

A minimum remaining exact cell has a two-connected interior and a
four-connected graph after completing its three gates to a triangle;
the working construction gives the actual-shore decrease and the cutvertex
exit. The [planar-cell theorem](../results/hc7_planar_seven_boundary_cell.md),
with a separate internal audit, closes the planar completed-side case:
two edge bounds force opposite-port paths, contracting them supplies a
proper-minor colouring with at most two port colours, and a four-colour
extension at the three cofacial gates colours the whole original host.
No arbitrary precolouring extension across a longer cycle is assumed.

Thus the remaining completed side is nonplanar, and its low-boundary-degree
vertices lie in internal triangles. The
[odd-wheel counterexample](../barriers/hc7_seven_boundary_odd_wheel.md)
shows that seven-connectivity, the neighbourhood independence bounds and
this completed-side connectivity do not themselves force the desired
minor, even when every choice of two path contacts gives rooted
four-density four for the helper theorem. The original colouring
obstruction or additional frame information must enter. Cells with extra
reserved contacts and the final whole-host colouring also remain outside
these closures.

Requiring both the gate side and the port side to be nonplanar also
fails: the [explicit 42-vertex barrier](../barriers/hc7_both_nonplanar_cell.md)
retains seven-connectivity, the local Dirac inequalities and the exact
boundary and path data. Its finite hypotheses and six-colouring are
checked by a deterministic verifier; it has not had a separate audit.
Independent helper and linkage models therefore cannot be combined on
these structural premises alone. The original split-clique frame and
non-six-colourability remain available; neither is realised by the example.

The subsequent colouring attempts reach a common lift obstruction.
Contracting full sides supplies actual exterior colourings and common
available colours on the deleted sides, but not their list-colouring
extensions. Likewise, a quotient identifying both port pairs and a gate
edge gives a compatible outside response only: it is not an edge-deletion
colouring of the whole graph until the cell is restored. The four-clique
list-matching formulation reproduces the existing repeated P--D pair
rather than a decreasing exchange. These are route nonclosures, not new
counterexamples. The bipartite matroid proof does not supply this lift:
its contractions combine original colours, and its spanning forests may
consume the vertices reserved for the extra path. The complete case
still requires an original-host colouring or seven compatible bags; a
new approach need not preserve these chosen sides or models.

More specifically, normalising a selected bipartite scheme can absorb
actual neighbours of the fourth D root into another prescribed D bag.
Even a triangle of such neighbours does not itself prevent that loss;
additional original-host edges must enter the rerouting. Marked forest
allocations without this retention step therefore remain conditional.
The [cell-free colouring discussion](hc7_split_clique_rooted_construction_working.md#the-remaining-global-construction)
also records why the present exchanges do not imply a three-colour reserve.

**Working simultaneous-star construction; no case closure.** For
`r in D`, put `Q=D-{r}`, `T=N_C(r)` and `k=|T|`, so `d(r)=k+4`.
Suppose some `q_j in Q` misses an independent set `W subset T` of
order `k-2`. Choose any other `q_i in Q` and any `p in P`. Contract
the disjoint stars `{u,p,q_i}` and `{r,q_j} union W`, then six-colour
the resulting proper minor. Lift to `J=G-{u,r}`, giving the leaves
of each star its contracted colour. This is proper: each identified
leaf set is independent, and every other original J-edge survives
between distinct quotient vertices. The two star colours differ because
`q_i q_j` is an edge.

Each of `P union Q` and `T union Q` now uses at most five colours.
Their nonempty sets of missing colours must be the same singleton
`{gamma}`: distinct representatives would colour u,r and hence G.
Thus both unions use exactly five colours. In the first, the unique
repeated pair is `p q_i`; in the second, `W union {q_j}` is one colour
class and all four other vertices have distinct colours. Give the merged
ur vertex colour gamma. This yields a colouring of `G/ur` in which P
and T each use exactly one Q colour, and those colours differ. It works
for every prescribed choice above. The minor has `k+1` fewer vertices;
this is an explicit colouring lift, not an induction. It does not retain
an earlier colouring or its paths.

The hypothesis holds whenever `d(r)=7`: T is a triangle by Dirac's
bound and u's anticompleteness to T. In any six-colouring of `G/ur`,
the triangles T,Q avoid the merged vertex's colour, so they share a
colour and have a nonedge `t q_j`. Take `W={t}`.
It also holds for the degree-eight and degree-nine instances of the
[common-stem residue](hc7_split_clique_exchange_working.md#where-a-two-p-partition-can-still-resist-the-label-switch).
There the third owned Q label misses T, and T induces a disjoint union
of paths on four or five vertices. Its larger bipartition class has
at least `k-2` vertices, from which W can be chosen. This applies to
that recorded configuration, not to every higher-degree neighbour.

Relabel gamma as six and the Q colours as one, two, three. Then P and T
each have unique vertices `p_i,t_i` of colours `i=4,5`. In J there is
a `p_i`--`t_i` path using only colours `i,6`: otherwise the component
of u in that two-colour graph of `G-ur` can be interchanged and the
edge ur restored properly. These two paths can share colour-six vertices.
If the induced graph `J[4,5,6]` has no
two disjoint paths between the pairs `{p4,p5}` and `{t4,t5}`, Menger gives
a single separating vertex x of colour six. It has a neighbour of each
Q colour: recolouring x with a missing Q colour would destroy the forced
two-colour connection and permit the same interchange. These neighbours
need not be the prescribed Q roots.

There is a joint extraction if the two displayed bichromatic paths A,B
can be chosen disjoint in such a colouring. Let I be the colour-six class
in J. In every five-colouring of `J-I`, each
of `P union Q,T union Q` uses all five colours: otherwise restore I
in colour six and colour u,r with distinct available colours. For each
Q colour i, one of P,T omits i. This forces paths from `q_i` to that
set's colour-four and colour-five vertices in the respective bichromatic
subgraphs of `J-I`; swapping the component
at `q_i` would otherwise remove i from the colourful union. The first
paths avoid B, and the second avoid A. Contract A,B and truncate these
paths at their first contacts. They form a rooted `K_{3,2}` scheme.
The bipartite theorem supplies five compatible bags; lifting retains both
P and T contacts in each helper. The literal Q edges and `p4p5` complete
their clique, and `{u},{r}` complete K7. This is a working conditional
construction, without a separate audit.

The missing step is choosing, within this family of common colourings,
two disjoint paths in their specified two-colour layers.
An arbitrary free-pairing linkage in `J[4,5,6]` need not preserve that
avoidance. For example, a wheel with rim `p4,p5,t4,t5` in that cyclic
order and a centre x of colour six has two disjoint cross-cap edges,
but both prescribed bichromatic paths must use x. Its connected rim
also prevents a four--five Kempe switch from repairing this. This is
an obstruction to that local inference, not a critical-host counterexample.
An attempted rerouting instead uses helpers `{x,p4,t5}` and `{p5,t4}`.
The first still needs paths from Q to x in colours `i,6`; the second
needs paths in colours `i,4,5` avoiding `p4,t5`. Neither is forced by
the current construction. The simultaneous-star freedom has not yet
supplied these missing attachments.

Adding an exterior star contraction does not preserve the colouring
lift automatically: its centre need not admit the common missing colour
when restored. Unlike u,r, its neighbourhood is not one of the two
controlled neighbour sets. No valid iteration has been obtained. Neither
the adjacent-degree-seven case nor the whole split-clique case is closed.

**Audited three-contact closure; the four-contact branch remains.** Choose
`p in P`, six-colour `G/up` with its contracted vertex coloured six,
and let I be the other vertices of that colour. Then I is independent
and anticomplete to p. Put `K=G-({u,p} union I)`, and let X be the
component of `K-D` containing the edge `P-{p}`. That edge together
with D uses all five colours in every five-colouring of K.

The [three-contact theorem](../results/hc7_split_clique_three_contact.md),
with a [separate reconstruction audit](../results/hc7_split_clique_three_contact_audit.md),
proves that if X misses any D vertex, G contains K7. The six paths
in the earlier five-bag extraction combine with three additional
colour-six paths from p to form a fully rooted K3,3 scheme. The two
literal root triangles and u complete K7. No maximality, connectivity
hypothesis or induction is needed for this branch.

Thus in a hypothetical counterexample, X contacts all four D vertices
for **every** p and **every** colouring of `G/up`. The same applies
for every independent `I subset C` anticomplete to p for which
`G-({u,p} union I)` is five-colourable: its colouring extends back to
`G/up`. The [earlier extraction](../archive/hc7_split_clique_asymmetric_extraction_2026-09-22.md)
is frozen; its three-contact allocation gap is resolved.

**Working exchanges in the remaining four-contact branch.** Normalise a
colouring of `G-u` as `P={p_6,a_5,b_4}`, `D={d_4,q_1,q_2,q_3}`.
Swapping any components on colours five and six is valid. Swapping
the one L containing the edge pa makes a the unique colour-six
neighbour of u, and therefore supplies a colouring of `G/ua`.
The new removed class is
`I'=(I-L) union ((V_5 intersection L)-{a})`. Old colour-five vertices
are removed, and old colour-six vertices are restored. The former may
separate X, so the new component need not contain the old one or be
larger. Maximising |X| over all choices supplies no strict exchange
without a retention argument. Universal four-contact retention does
not itself repair this: all four contacts can remain in an unchanged
part of X. Replacing the entire layer on colours four, five and six
by another proper three-colouring is also valid, but supplies no
monotone parameter by itself.

There is a further direct construction if d lies in both the
four--five component containing ab and the four--six component
containing pb. The resulting a--d and p--d paths, together with the
six forced a/p--Q paths, form a fully rooted K2,4 scheme. Its minor,
the literal D clique and edge ap, and singleton u give K7. Criticality
forces the p--Q paths but not p--d: b shares d's colour. Swapping a
component which misses d can move the repeated colour to another P
vertex, but no increasing exchange or complete four-contact
construction has been proved. This conditional construction is working
material, not a further independently audited closure.

**Universal fixed-class entry; audited reduction, not case closure.** The
[flexible-class theorem](../results/hc7_split_clique_flexible_entry.md), with a
[separate reconstruction audit](../results/hc7_split_clique_flexible_entry_audit.md),
now supplies some p and independent `B={p} union I` for which
`K=G-({u} union B)` has two five-colourings fixing D, with opposite owners
of colour five on `A=P-{p}`. This is available in every hypothetical
split-clique host; a two-exception response is not required. If one endpoint
is forced to have five after one deletion, deleting its whole colour class
either supplies the flexible pair or gives a rooted K2,4 scheme and K7.
Every minimal induced obstruction Z for the lists below contains both A
vertices and contacts all four D vertices. Local swaps on Z force paths
under one actual whole-host colouring; they need not extend through X-Z.

Two working normalisations sharpen the same problem. Choose B largest among
the flexible choices. Then B dominates the exterior: adding a vertex which
misses B preserves independence and both opposite-owner colourings by
restriction, a contradiction. This does not connect B. Also, for any fixed
admissible B, at least two D colours occur on the non-five endpoint of A
across its five-colourings. If that colour were always j, bichromatic paths
from all three P vertices to `D-{d_j}` would form a K3,3 scheme: a component
swap changing j fixes D unless it contains a D root, and the D clique then
forces the required path. The literal triangles and u would complete K7.

These facts supply opposite-owner colourings with different repeated D
colours: if a chosen opposite pair has the same label, pair a colouring
with another label with a colouring having the opposite owner. Normalise
the resulting whole-host colourings as
`phi(P)=(p_6,a_5,b_4)` and `psi(P)=(p_6,a_3,b_5)`, with D fixed and the
same entire sixth class B. Criticality forces all six p/a-to-`{d1,d2,d3}`
bichromatic paths under phi, and all six p/b-to-`{d1,d2,d4}` paths under
psi. Also `I=B-{p}` contacts every D vertex. In a colouring with repeated
label j, if I misses d_i for `i!=j`, recolour d_i six and u with i.
The two different labels cover all four D vertices. Hence a largest flexible
B dominates all G, and no response pairing p with a D root can retain B
monochromatic. These are working deductions, not a connected-bag allocation.

**Paired exchange and the selected proper-minor repair.** The
[whole-response construction](hc7_split_clique_global_colour_lifts.md#exchanging-a-flexible-colour-class)
can replace part of B while restoring both complete colourings, and can
change its P root. Some equal-size exchanges decrease the number of
edges inside the restored class union, but the
[maximum-class barrier](../barriers/hc7_flexible_nucleus_root_edge.md#maximum-flexibility-does-not-force-an-exchange)
prevents forcing augmentation from these fixed-class data alone.

The [next actual-minor construction](hc7_split_clique_global_colour_lifts.md#repairing-a-clique-contraction-colouring-in-the-original-host)
contracts `{u} union P`. Restoring this clique against a fixed quotient
colouring is exactly a two-edge matching problem between P and the four
D colours. However, a new explicit frame defeats restoration from
**every** quotient colouring, even with K7 exclusion and no literal K6.
The construction therefore deletes the contracted vertex before changing
the exterior. A two-step Kempe repair can then introduce its former
colour at selected P-neighbours and restore all of G, even on that
barrier. The D colours may move. The unresolved step is to force both
component-avoidance conditions, or convert their failures into compatible
minor bags. The second switch must not create a new conflict at its own
target root. No decreasing sequence of such repairs is proved. Cycle,
star and rooted-model contractions have not supplied that forcing step;
their smaller quotients do not inherit seven-chromatic criticality.
The entire split-clique case remains the target. These are working,
unaudited constructions, not another case closure.

The construction must retain the original-host colouring constraints.
The output may use three P bags and three D-containing bags, omitting or
merging D roots, instead of insisting on two helpers and four singleton D
bags. Either output must explicitly retain all twenty-one K7 contacts.

There is a joint exchange description, not yet a minor construction.
Choose such a pair with minimum disagreement and orient an edge xy from x
to y when `psi(x)=phi(y)`. A successor-closed set can be changed from phi
to psi without losing properness. Since `b->a`, failure of a to reach b
would permit a change leaving neither A endpoint in colour five. Thus a,b
lie in one strongly connected component. Any additional component permits
a sink change in phi or a source change in psi, reducing disagreement
without changing the A colours. Hence all disagreement lies in one such
component, disjoint from B and D. This uses boundary nonextendibility, not
just the existence of two selected path systems. However, the
[seventeen-vertex counterexample](../barriers/hc7_two_colouring_region.md)
has all twelve paths and precisely one directed triangle of disagreement,
yet has treewidth five. Thus these selected data do not suffice for the
minor construction. The example permits a boundary-extending colouring
and does not assert global minimality of its selected pair. The full
colouring relation and original-host hypotheses remain available.

**A whole-layer recolouring construction in the triangle subcase.** Suppose
the disagreement region is exactly `{a,x,b}`, with colour signatures
`a=(5,3), x=(3,4), b=(4,5)`. Write F_i for the unchanged vertices of
colour i outside `{u,a,x,b}`, and let `H=G[F_1 union F_2 union F_5]`.
Then H+x is four-chromatic. Indeed, any three-colouring of H+x using `{1,2,5}` extends
to G: keep F_3,F_4,B in their old colours, set a=3 and b=4, and give u
the colour in `{1,2,5}` missing from d1,d2. The two original colourings
ensure that a misses F_3, b misses F_4, and x misses both. Every restored
edge is proper. Conversely H is three-colourable, so adding x needs at
most a fourth colour. This is a working reduction with a complete lift,
not a separately audited case closure or a recursive critical-host step.

A second actual four-chromatic graph is `J=G[V(H) union {a,b}]`, and
`J-ab` is three-colourable. To see this, fix d1=1,d2=2 in any three-colouring
of H+a. If a avoids five, set b=4,x=3,u=5 and keep the other outside
colours; again every edge restores properly. Thus a is forced to five.
The symmetric argument forces b to five in every colouring of H+b, so
J is not three-colourable. Giving both a,b colour five colours J-ab;
giving b a new fourth colour colours J.

These conclusions use whole induced layers, including edges absent from
the selected paths. A K4 minor in H+x still needs compatible attachments
to all three P bags; neither four-chromaticity nor an arbitrary returned
model provides them. A proper-minor colouring of its contraction only
guarantees one available colour per expanded bag. No simultaneous
augmentation, valid induction or general disagreement-region construction
has been obtained. The triangle subcase and the whole split-clique case
remain open.

The remaining construction must use these colourings in the original host.
Minimality colours Z-v only; it gives no extension across X-Z or through
vertices restored from B. Even contracting the whole component X does not
repair this: the quotient may give p a D colour and the vertices of I
different colours, imposing new restrictions throughout their neighbourhoods
in X. A smaller list instance is not a smaller critical host.

The [root-edge counterexample](../barriers/hc7_flexible_nucleus_root_edge.md)
rules out inferring that deleting ab makes the list instance colourable.
It has X=Z, both opposite-owner colourings, all four contacts and a
K7-minor-free literal split-clique frame; the frame is six-colourable and
not seven-connected. Thus neither exterior restoration nor K7 exclusion
alone explains the failure. The original host's full hypotheses remain
available for a construction.

**Earlier edge-response refinement; conditional working reduction.**
The [edge-response normal form](hc7_degree7_colour_repair_working.md)
can retain X without the preceding pivot. In its two-exception case,
normalise a colouring of `G-h`, for an exterior edge `h=xy`, as
`P={a1,a2,b}`, `D={d1,d2,d3,d4}`, with `ai,di` coloured i for
`i=1,2`, d3,d4 coloured three,four, and `u,x,y` coloured five.
The singleton P vertex b has colour six. In each of the five--i
layers, swap the component containing ai after deleting u, and restore h.
These are two colourings of `G-u`; they fix D and the entire sixth
colour class `B={b} union I`. Thus the same graph `K=G-({u} union B)`
and its component X containing `A={a1,a2}` are retained. The audited
three-contact theorem makes this fixed X adjacent to all four D vertices.

In fact h lies inside X. Otherwise its exterior endpoints both lie
outside X. Splice the original edge-deletion colouring on X with either
repaired colouring outside X; the fixed D colours are the only interface
in K. This five-colours K with only four colours on `A union D`, a
contradiction. The argument uses no inherited criticality of K.

For `v in X`, give v the list of colours one to five excluding the
colours of its D-neighbours; additionally forbid five at both A vertices.
This list instance is uncolourable, since a colouring would extend over
the other components of `K-D` and again remove the fifth boundary colour.
Deleting h makes it colourable. The two repairs violate the lists only
at a1 and a2, respectively. Hence an inclusion-minimal induced
uncolourable subgraph Z contains both A vertices and both h endpoints;
it is connected and satisfies `d_Z(v)>=|L(v)|`. These facts do not
make Z contraction-critical or provide a lift from a contracted Z.

**An audited configuration closure within this construction.** The
[Ore-core theorem](../results/hc7_split_clique_ore_core.md), with a
[separate reconstruction audit](../results/hc7_split_clique_ore_core_audit.md),
excludes a literal five-clique `R=A union E`, `|E|=3`, and an exterior
vertex y adjacent to every vertex of `E union D`. It applies in the
original seven-connected split-clique host, with arbitrary additional
vertices and without a colouring premise. Components outside
`R union D union {u,y}` can be joined through at most three D vertices
to give an R-full bag containing b. The remaining D vertex joins u
to y in a disjoint second R-full bag; these bags and R give K7.
This eliminates the Ore-type list obstruction, whose four D contacts
can otherwise all occur at y.

The general list obstruction remains open. No literal-five-clique
classification has been obtained. Replacing R by a minor model loses
the boundary count: an outside component can have seven neighbours
inside a few large bags and no D contact. The two repaired path systems
also cannot yet be combined into one bipartite scheme: their shared
vertices can have different required owners. A first D-full bag may
remove the other component's D contacts.

The response cases outside this construction remain open as well. With
zero exceptions, deleting the singleton P colour may give only a
five-colouring of `K-h`, while K itself can require six colours; if
the endpoints have that deleted colour, the class contains h and is
not independent in G. With one exception, moving the defective edge
along its bichromatic component may encounter a nontrivial block, so
an adjacent edge need not be separating. A new proper-minor colouring
does not retain the old response. These are first unsupported steps,
not counterexamples to a joint construction using the original host.

**Attempted six-root construction; no valid induction yet.** For every
`r in D`, `J=G-{u,r}` is six-chromatic and therefore contains an ordinary
K6 minor by HC6. The colour repair below with X empty excludes five colours.
A model rooted at all six vertices of `P union Q` would finish
the whole split-clique case by adjoining u. The ordinary model does not
retain those roots automatically; the earlier
[three-helper normalisation gap](hc7_degree7_exceptional_construction_working.md#11-three-helpers-when-the-first-triangle-is-singleton)
remains relevant.

There is a global batch of deletions retaining six-chromaticity.
Let X be an independent subset of C, anticomplete to r, with
`|N_G(X) intersection P|<=1`. Suppose `J-X` had a five-colouring.
Of the two colours absent from Q, choose one whose P vertex, if present,
misses X. Give X, r and that P vertex colour six, and give u the chosen
colour. This would six-colour G, so `chi(J-X)=6`. Alternatively, choose
an adjacent parent in `J-X` for each x and contract the resulting
disjoint stars. A five-colouring of that quotient would lift to `J-X`,
so the quotient is also six-chromatic. All six roots remain distinct,
and rooted models lift through fixed disjoint star preimages. Neither
operation asserts that its hypothesis survives iteration. A minimal
six-critical subgraph can change after deletion; choosing one does not
provide an independent set meeting all such subgraphs.

The colouring lift does not establish the required relative
six-connectivity. A failure after one root-free edge contraction would
have an actual root-free region Y with
`N_J(Y)={x,y} union Z`, `|Z|=4`; contracting xy gives it a five-cut.
Seven-connectivity of G forces Y to meet `N_C(r)`. An ordinary K6 model
in the quotient can lie behind this cut without retaining the six roots.
A six-root allocation across the original boundary, or a colouring
extension through Y, is still needed. Neither follows from the batch
colouring lift, so this does not supply a smaller induction instance.

Two other construction attempts do not close the case. Contracting a
maximal partition's sparse full part B gives one common available colour
on its restored vertices, not degree-sized lists: outside neighbours may
use all five other colours. Small blocks therefore do not justify a
list-colouring extension. A six-path flow in `G-u`, with P capacities
`(2,2,2)` and D capacities `(2,2,1,1)`, gives two valid reserved-pair
webs when its incidence graph is an alternating spanning path. But a
cell in either view may contain a tail from the other reserve, with
only one path gate. Clean cells in a common remainder, a suitable
incidence pattern and a third view are all unproved. The completed
three-web planarity argument cannot be imported under these premises.

The full split-clique frame also excludes a two-apex explanation, even
without chromaticity. If `G-R` were planar for a pair R, it would be
five-connected and contain no K4: in a planar K4 embedding, a face's
three vertices would separate any additional vertex. Thus R meets
`{u} union D` twice and `{u} union P` once, forcing `R={u,d}` with
`d in D`. The planar graph `G-R` has minimum degree at least five and
Euler's inequality forces at least twelve degree-five vertices. Each
must see both deleted vertices to have G-degree at least seven. This
contradicts `d_G(u)=7`. This working deduction does not show that a
K7-minor-free graph must be two-apex; no such structural premise is used.

The attempted two-separator descent has a concrete nonclosure, not a
counterexample or an exhaustive normal form. A separator `Z={z1,z2}`
may leave two components with H0 boundaries `Z union {q1,t}` and
`Z union {q2,t}`, where `T={q1,q2,t}` and neither separator vertex
sees q1 or q2. If both components see all four F contacts, each actual
boundary has order eight. The natural helpers miss different clique
gates; expanding both corresponding exterior bags consumes the two
components. An alternative exterior model rooted at t and all four
ports is not supplied by the linkage argument, which can leave its
surviving clique side at an omitted q1 or q2. Contracting Z does not
repair the proof: it may reduce an original seven-boundary set to six
and does not preserve the degree data. A valid colouring lift or a
different simultaneous allocation remains possible.

The colouring terminal need only be `chi(G-{u,r})<=5`: the
[existing selected-edge argument](hc7_degree7_exceptional_construction_working.md#4-scope-of-the-negative-findings)
would extend it to a six-colouring of G. The construction must therefore
produce a rooted minor or a valid five-colouring of that whole graph,
possibly through an apex description. Separate planarity or colouring
of its pieces is insufficient. The
[six-vertex colouring barrier](../barriers/hc7_split_clique_three_colour_rooted_minor.md)
also excludes a proposed shortcut: two disjoint Kempe components can
have conflicting simultaneous swaps across an edge.

#### Previous attack: use six-chromaticity at the model separator

**Preserved preceding plan and its failed construction; no case closure.** A duplication
check against [the matching-bridge theorem, Theorem 3.5](../results/hc7_degree7_matching_bridge_bundle.md)
and [the connector-or-separator theorem](../results/hc7_exact7_rooted_k5_connector_separator.md)
shows that constructing four rooted bags and then seeking a connector is
already an unresolved repository mechanism. Rebuilding the core is not
the next research task.

Its useful specialised form is as follows. Delete the whole `r`-class
`I0` of a six-colouring of `G-u`. The resulting graph `H` has colourful
`T` in every five-colouring. Delete the repeated-pair class `C` of one
such colouring, containing `p in P,q in Q`. The four remaining roots
`Z=T-{p,q}` are colourful in the four-colourable graph `L=H-C`:
otherwise restoring `C` omits a colour on `T`. Martinsson--Steiner
[Theorem 1.3](https://arxiv.org/html/2209.00594v1#S1), or the bichromatic
`K2,2` scheme and our bipartite theorem, supplies a `Z`-rooted `K4`.

A `p-q` path avoiding these four bags in `J` completes a `T`-meeting
`K5`, hence `K7` with `{u},{r}`. If there is no such path, an actual
inclusion-minimal `p-q` separator inside the four bags has order at
least five, by five-connectivity of `J`. Its two distinguished components
are full to it. Thus one bag contains two separator vertices, but no
valid split follows merely from this fact. The separator can have
arbitrary order. This is the old obstruction, not a new reduction.

The selected case adds `chi(J)=6`. In particular `I0-{r}` is nonempty;
the connector may use these vertices and all other unused colours.
Nonemptiness alone gives no linkage. The next construction must show
how six-chromaticity forces a compatible bag exchange across that actual
separator, or how failure yields a five-colouring of `J` or six-colouring
of `G`. All colourings, repeated pairs and bags may change. A successful
model of this form is sufficient, not compulsory for case closure.

The following restarts still lack an improvement: a Kempe swap can move
cut vertices out of the core colours, but rebuilding the core can move
the separator back; minimising the `r`-class does not synchronise root
and neighbour contacts; contracting a full shore supplies a colouring
without an expansion. None is a new mechanism merely because `I0-{r}`
is nonempty.

Begin with two complementary construction workers and the coordinating
agent: one develops a joint recolouring from actual proper-minor
responses, the other a simultaneous allocation across the full separator.
They must produce an explicit exchange, not more sufficient conditions.
Before scaling, specify its use of `chi(J)=6`, retained roots and contacts,
success and failure outcomes, and a strict improvement or complete lift.
If it applies unchanged to a known weaker barrier, test that example
first. A failure for one frozen colouring or model does not refute an
existential construction.

Only after such an exchange has promise should further workers handle
its separator cases and targeted computational tests, using existing
tools. Recursion requires a preserved class, strict descent and a lift;
none follows from choosing a smaller quotient. If the first construction
cycle returns the same ownership gap, change the proposed operation
before allocating another cycle. Independent reconstruction begins when
an argument appears to close the case or remove a substantial gap. The
whole six-chromatic case remains the success criterion; we do not yet
have a validated new operation that closes it.

**First joint construction cycle.** The
[cap-edge response](hc7_two_triangle_six_chromatic_working.md#a-joint-cap-edge-colouring-response)
first finishes any cap edge with three actual common neighbours in J.
Otherwise one contraction colouring supplies at most two alternating
paths. Their prefixes expand one endpoint, keep the other singleton,
and reserve five distinct common neighbours, including u,r and the third
cap root. This corrects the common-contact deficit simultaneously, but
does not preserve the opposite triangle or the linkage after the expanded
set is deleted. The single-path case gives six-chromatic proper minors;
these do not inherit seven-criticality. The eligible opposite-cap switch
has an inverse and preserves path length. No strict improvement or case
closure was obtained, and no separate audit was commissioned. The
[failed continuations](hc7_two_triangle_six_chromatic_working.md#why-the-joint-response-has-not-closed-the-case)
identify the exact missing lift; repeating a shortest-response argument
without a different operation is not an advance.

**Primary-source recheck, 22 September 2026.** Targeted searches and
version checks found no theorem supplying this joint construction:

- [*Colorful Minors*, v5, 4 September, Theorem 3.1](https://arxiv.org/html/2507.10467v5#S3)
  needs an ordinary `K_k` model with `k>=floor(3qt/2)+t`.
  One annotation for `T` and five target bags require `K12`, not our `K6`.
- [*The Erdős–Pósa Property for Colorful Minors*, 4 September, Corollary 2.3](https://arxiv.org/pdf/2609.04956)
  gives the one-annotation packing–covering property exactly for
  outerplanar targets. It gives no general bounded hitting-set theorem
  for a `T`-meeting `K5`; the critical-host case remains possible.
- [Liu–Luo v2, 9 September](https://arxiv.org/html/2609.06867v2), and
  [Lin, 8 September, Lemma 2.4](https://arxiv.org/html/2609.08713v1),
  give simultaneous star contractions costing at most one colour.
  Neither gives an exact six-colouring lift or the missing bag contacts.
- [Dvořák–Norin–Rahman, v1, 15 September](https://arxiv.org/html/2609.17760v1)
  remains the current version. Its `K7^-`-free critical-host restrictions
  do not apply to the present host, and its colouring theorem does not
  complete the missing adjacency. Its preserved induction class remains
  a useful methodological example.

These checks do not establish an exhaustive literature search. They
support concentrating on the joint construction rather than reopening
the asymptotic or density-only programmes. Its probability of success
cannot presently be quantified responsibly.

#### Existing constructions and exact nonclosures

The [extremal prism reduction](../results/hc7_two_triangle_extremal_prism.md)
now supplies an exact representation if that rooted model is absent.
It applies already in four-connected graphs with an ordinary `K5`
minor and two anticomplete triangles. Maximising one connected helper
forces its complement to be an induced subdivision of the triangular
prism. Every original vertex is retained. In the actual critical graph,
each triangle vertex has at least two neighbours in the helper `E`,
and each path interior vertex has at least four. Moreover `G[E union {r}]`
requires at least four colours. Explicit exchanges confine every non-cut
vertex's prism contacts to one end triangle or a segment of at most two
edges of one path; its degree inside `E` is at least three.

The missing step is extending this exchange through vertices with no
path-interior contact and through separations of `E`, while retaining
the complementary helper's connectivity and all root contacts. A proposed
exclusion of three-connected `E` omitted these vertices and is withdrawn.
No induction or case closure follows from the representation. The
construction keeps the original colouring responses available; it does
not assume that a contracted helper or another extremal choice inherits
them.

The [contraction and colouring attack](hc7_degree7_exceptional_construction_working.md#8-what-the-contraction-attack-establishes)
now forces a triangle around a root with exactly two helper neighbours
and proves exact colouring lifts for a path owning a root. Contracting an induced
three-vertex path retains the prism theorem's premises, but can leave
the owned-root configuration inside the smaller helper. Mandatory Kempe
moves on both triangles, obtained using bipartite contractibility, are
also reversible. The unresolved construction must retain the complementary
connected set's contacts while rerouting or splitting it; neither fewer
quotient vertices nor a change of repeated pair establishes descent.

The subsequent [three-owner construction](hc7_degree7_exceptional_construction_working.md#9-a-construction-for-some-three-owner-patterns)
excludes a common root missing an independent pair of the four-vertex
path, and handles the minimal remaining contact sets when deleting the
root pair leaves a five-chromatic graph. The six-chromatic branch forces
an ordinary `K6` minor. The [two-bag construction](hc7_degree7_exceptional_construction_working.md#10-a-six-clique-model-using-two-remainder-bags)
turns any such model with exactly two bags entering `E` into the required
rooted `K5`, for arbitrary subdivision lengths. The stronger
[two-singleton construction](hc7_two_triangle_six_chromatic_working.md)
now finishes if just two vertices of either triangle are singleton in
the `K6` model. It uses the whole graph after deleting those two vertices,
allows arbitrary remaining bags, and covers every placement of the other
triangle. When all three of its roots lie in one bag, three choices of
helper pair give nested actual cutvertex shores; their incompatible
boundary restrictions force a linkage. It subsumes the previous
[singleton-triangle case](hc7_degree7_exceptional_construction_working.md#11-three-helpers-when-the-first-triangle-is-singleton).
Its four-colour deletion application also finishes if deleting a triangle
edge's ends leaves a four-colourable graph. These are working proofs,
without separate audits, and do not close the whole six-chromatic branch.

**First unresolved step in the extensions.** In a general `K6` model, a
part of a root bag can carry its only contacts to two helpers. Moving it
to one helper loses the other contact. Retaining only one singleton root
leaves routing cuts containing whole helper bags and up to two actual
vertices; the cutvertex nesting above no longer applies. Six disjoint
paths from `T` to chosen model representatives do not fix this: they can
enter other bags first. The stronger actual boundary condition has not
yielded a split preserving every required contact. These are route
nonclosures, not counterexamples to the desired construction.

The colouring attempts retain the same unresolved compatibility issue.
Minimising the size of the `r`-colour class gives five-colourings after
its deletion, with `T` using all five colours. Proper-minor colourings
can use fewer colours on `T`, but their restrictions need not agree with
those five-colourings. Contracting a triangle edge in `G` gives a
six-chromatic proper minor, yet does not make the relevant pair deletion
in `J` four-colourable. Across an actual
seven-cut, a colouring of a contracted shore likewise need not lift
through that shore. A valid joint recolouring or a simultaneous bag
reassignment remains possible; no decreasing transition has been proved.

The [intact-helper barrier](../barriers/hc7_prism_intact_helper_barrier.md)
rules out repairing root ownership solely after contracting two connected
pieces to single vertices. Its four-connected eleven-vertex graph has an
extremal helper and contacts from both pieces to all three paths, but no
`K5` model whose five bags all meet the triangles. It fails the stronger original-host
connectivity and contact bounds. A valid repair must retain those bounds
and the pieces' internal splitting choices.
The new two-bag construction has the additional premise of an explicit
`K6` model; the barrier does not refute this stronger statement.

Deleting the whole `r`-colour class from any six-colouring of `G-u`
gives a five-chromatic graph in which the six roots are colourful in
every five-colouring. The [new marked-minor reduction](../results/hc7_two_triangle_colourful_reduction.md),
with [separate internal reviews](../results/hc7_two_triangle_colourful_reduction_audit.md),
either finishes the model or reduces this pair to four-connectivity.
It covers all separators of order at most three, decreases vertex order,
and preserves the original marks in fixed disjoint preimages. Five
surviving marks finish by the existing rooted-certificate theorem; six
retain two literal triangles, with cross edges allowed.

The four-connected construction remains unproved and is an optional
stronger target, rather than the required next theorem. This reduction
handles both chromatic values of `G-{u,r}` but closes neither branch. Taking a
minimum `r`-colour class does not force a usable connector: the class may
be `{r}`. Paths from different Kempe colourings can reuse a vertex while
representing independent demands, so they do not automatically form a
bipartite scheme. The existing first-hit helper transfer can lose a
required triangle contact. The needed repair remains a simultaneous
choice of all five bags or a valid recolouring of the original host.

Two proposed reductions also remain invalid. Minimising arbitrary
seven-cut shores selects the original singleton `{u}`, without a terminal
construction. Contracting a connected fibre and using its quotient
colouring does not give a colouring lift. Closing an edge fibre under its
equality colour and the colour of `u` can reach another protected root;
if the endpoint connection closes inside the fibre, restoring the edge
creates an odd cycle and defeats the proposed two-colour lift.
A repair must preserve the required boundary partition and prove either
a colour extension or a strictly decreasing, liftable construction.
