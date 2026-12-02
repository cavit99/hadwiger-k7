# Independent reconstruction audit of the Wave 2 surface arguments

**Verdict: GREEN.** Audit date: 2 December 2026. **Overall verdict** GREEN for the
numbered claims at the pinned revision. This is a separate internal audit. The two
treewidth arguments require the attachment and embedding details supplied below.
The finite certificates establish only the stated finite checks.

## Revision and verdicts

Promoted byte-identically from audited Git revision
`cbf0a2d3f2a7fe6f828ddaffa8990464289ed720` (`cbf0a2d`) on
`feature/hc7-surface-tw-audit`. Line numbers refer to that revision.

| Pinned file | SHA-256 |
|---|---|
| [Promoted source](hc7_surface_precolouring_and_treewidth.md) | `14e9c400ad0f1548a8810e840c9c06e2dd9c334c4b0568736ad7c364b39323b1` |
| [Certificate script](hc7_w2_surface_certificates.py) | `a798d5d5c6f9209dfe33e63810b978bf98426df41828ad8a40180f4b305734aa` |

| Claim | Lines | Verdict | Decisive check |
|---|---:|---|---|
| Theorem 1, independent deletion | 19–24 | **GREEN** | A literal six-clique gives a clique cut, and projective-planar graphs without a six-clique are five-colourable. |
| Theorem 1, at most one deletion | 19–26 | **GREEN** | Minor closure and the Euler genus bound force a universal deleted vertex over a six-chromatic remainder. |
| Theorem 2 | 30–73 | **GREEN** | Gallai's order bound, complete torus and Klein bottle classifications, and the embedded face and two-apex checks close all surfaces of Euler genus at most two. |
| Theorem 3 | 77–97 | **GREEN** | Postle–Thomas permits arbitrary marks. Both colour patterns and the actual path contraction preserve the required boundary data. |
| Corollary 3.1 | 99–108 | **GREEN** | A list-uncolourable component forces the chromatic, path, and common-neighbour conclusions. |
| Corollary 3.2 | 112–124 | **GREEN** | The clique-sum attachment argument and the nest-to-width calculation both reconstruct. |
| Corollary 3.2b | 126–146 | **GREEN** | The inherited drawing gives the disk inequality, and Proposition 4 supplies the subcubic bound independently. |
| Proposition 3.3 | 156–158 | **GREEN** | The added star is a subgraph after representing its centre by a retained root. |
| Proposition 4 | 164–172 | **GREEN** | All four transversals and both rooted statements follow with the stated orders and connectivity. |
| Proposition 5 | 187–194 | **GREEN** | Exact transversal values, one missing contact, and the rank-three matrix with SAP all check. |
| Proposition 5.1 | 196–200 | **GREEN** | The strip survives each independent deletion and the surface bound is applicable. |
| Proposition 5.2 | 206–212 | **GREEN** | Conditioning on the labelled assignment gives the two denominators and verifies the gluing barrier. |
| Surface certificate script | script 10–73 | **GREEN** | Executed against the pinned authors' catalogue and cross-checked with a separate parser. |

Two original publisher downloads did not return readable full text. For the
projective-plane input I checked a stronger primary theorem with its own proof.
For the torus input I checked Thomassen's exact restatement as Theorem 12.1 in his
subsequent paper. The report identifies these routes separately from material
obtained directly from the original citation.

## Host assumptions and Theorem 1

Every proper minor of a minimum host is six-colourable. Deleting one vertex and
giving it a new colour shows that the host is seven-chromatic. It is noncomplete
because a complete seven-chromatic graph is `K_7`. Mader's §3, Satz 6 (p. 249)
gives seven-connectivity for `n≥7` in his `n`-homomorphism-critical class with the
exception of `K_7`. The original definition on p. 243 is criticality under his
graph contraction order. The exception is excluded here. The result gives at least
eight vertices and minimum degree at least seven. The spanning C21 observation
uses the repository's all-graph `K_7^-` theorem. Given its model, connectedness
allows each unused component to be assigned to a bag it touches. Any accidental
twenty-first contact would give the excluded `K_7`. This justifies applying the
spanning statement to a minor-minimal host without requiring a globally smallest
host. [Mader, Satz
6](https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0175/PPN235181684_0175.pdf#page=264)
· [Repository C21 proof](../results/hc7_k7minus_bilight_extremal.md) · [Spanning
argument](../results/hc7_spanning_deficient_shores.md).

**Lines 19–24.** Induced vertex minimality supplies six-colourings of any two
proper induced sides. Their colour maps are injective on a common clique, so a
permutation identifies them. This also covers a disconnected graph via the empty
separator. If the host contains a six-clique `L`, choose a nonempty component of
its complement in the host's vertex set. It cannot touch every vertex of `L`,
because contraction of the component then gives a seventh bag. Its neighbourhood
is a proper subset of `L` and separates it from at least one remaining clique
vertex. The graph on `L` alone is six-colourable. Hence the induced critical
subgraph has no literal `K_6` and the same holds after removing the inherited
independent set. The projective-plane input needs neither connectivity nor a
specified embedding. In Böhme–Mohar–Stiebitz Theorem 1, set `ε=1` and `H(1)=6`.
Without a literal `K_6`, the choice number is at most five. Their §4 proves this
case and their introduction attributes the ordinary colouring result at `ε=1` to
Albertson–Hutchinson. Chenette et al. and Kawarabayashi et al. state the
classification explicitly. Thus the only six-critical projective-planar graph is
`K_6`. The original Albertson–Hutchinson publisher PDF returned HTTP 403. The
stronger theorem supplies the precise input independently. [Böhme–Mohar–Stiebitz,
Theorem 1 and §4](https://www.sfu.ca/~mohar/Papers/Stiebitz.pdf) ·
[Albertson–Hutchinson
publication](https://doi.org/10.1111/j.1749-6632.1979.tb32768.x) · [Chenette et
al., p. 2](https://thomas.math.gatech.edu/PAP/5colkb.pdf).

**Line 26.** An exceptional vertex survives operations disjoint from it. For its
deletion the whole remainder stays embeddable. For contraction incident with it,
deleting its image leaves a subgraph of the former remainder. All other
contractions are contractions of embedded edges in the remainder. A graph already
embeddable has the same property under taking minors. This proves minor closure
and allows use of minimum-host criticality. In that host `H=G-v` has at least
seven vertices, is connected by seven-connectivity, and has minimum degree at
least six. In a minimum Euler genus embedding of a connected graph one can use a
cellular embedding, by capping the regular neighbourhood if necessary. Here each
facial walk has at least three edge-sides by simplicity and minimum degree. Hence
$e(H)\le 3|H|-6+3g$ and $6|H|\le 2e(H)\le 6|H|-12+6g\le 6|H|$. Every vertex of `H`
has degree six and is adjacent to `v`, by the lower bound of seven in the host.
Proper-minor colourability and the one fresh colour argument give `χ(H)=6`.
Robertson–Seymour–Thomas (1.2) concerns their defined critical Hadwiger graphs,
and its consequence (1.1) with `t=5` uses the Four Colour Theorem. That
consequence applies to any six-chromatic `H`. Its six bags each touch the
universal singleton. The case of zero exceptional vertices is covered by taking
any `v` in a putative host. [RST,
§1](https://thomas.math.gatech.edu/PAP/hadwiger.pdf) · [Four Colour Theorem,
Appel–Haken](https://doi.org/10.1090/S0002-9904-1976-14122-5).

## Theorem 2 and finite surface certificates

**Lines 30–36.** Deleting two vertices leaves a five-connected graph. Its
chromatic number is five or six since one can give each removed vertex a separate
new colour. For a nonedge one new colour suffices, so the remainder is
six-chromatic. Every proper subgraph of the host is a proper minor and has a
six-colouring. In Gallai's *Kritische Graphen II*, p. 373, Satz (E2.1), an
ordinary `k`-critical graph with `k≥2` and fewer than `2k-1` vertices is
*zerlegbar*. Footnote 1 defines this as a partition into two nonempty sets with
all cross edges. In the host the two induced factors would have positive chromatic
numbers summing to seven and at most six individually. Hadwiger through order six
supplies clique models of those orders and complete cross adjacency joins the
models. This proves `|G|≥13`. The sphere and projective plane are excluded for a
six-chromatic deletion by the preceding colouring input. [Gallai, p.
373](https://real.mtak.hu/201455/1/cut_MATKUTINT_8_3_1963_pp373_-_395.pdf) ·
[Established cases in RST, §1](https://thomas.math.gatech.edu/PAP/hadwiger.pdf).

**Lines 36–44, torus.** Theorem 12.1 in Thomassen's *Color-Critical Graphs on a
Fixed Surface* explicitly lists all four six-colour-critical toroidal graphs. They
are `K_6`, `C_3+C_5`, the complete join of `K_2` with the Hajós join of two
`K_4`s, and the graph obtained by adding all distance-two and distance-three
chords to the 11-cycle. It cites his 1994 classification. Chenette et al., Theorem
1.2, gives the exact forbidden-subgraph form. Taking a six-critical subgraph is
therefore legitimate even when the larger drawing was arbitrary. The 1994
publisher PDF returned HTTP 403. The exact statement and identification were read
from Thomassen's own 1997 paper. [Thomassen 1994
publication](https://doi.org/10.1006/jctb.1994.1052) · [Thomassen 1997,
§12](https://www.sciencedirect.com/science/article/pii/S0095895696917220/pdf#page=32)
· [Chenette et al., Theorem 1.2](https://thomas.math.gatech.edu/PAP/5colkb.pdf).

The three edge counts are $3+5+15=23$, $11+14+1=26$, and $11\cdot6/2=33$. In the
supplied embedding, the connected regular neighbourhood of `F` is orientable of
genus at most one. If its genus were zero then capping would make `F` planar,
which all three edge counts exclude. With genus one and `b'` boundary circles it
has Euler characteristic `-b'`. The complementary components have at least one
boundary circle apiece, and their Euler characteristics sum to `b'`. A connected
surface with nonempty boundary has Euler characteristic at most one, with equality
only for a disk. There are at most `b'` components, so equality makes every
component a disk with one boundary. This proves cellularity in the **given** torus
drawing. Facial walks have length at least three, and their total excess over
three is $2e-3(e-|F|)=3|F|-e$, namely one, one and zero. The distinct corners of
any of these faces form a separator of size at most four if it contains an extra
vertex. Some vertex of `F` remains outside the corners since `|F|≥8`. A drawn path
cannot leave the face without a corner. Five-connectivity therefore excludes all
extra vertices. The first two orders contradict `|G|≥13`. The 33-edge toroidal
bound on 11 vertices excludes additional edges in the last case.

**Lines 46–51, two extra vertices over the cycle cube.** If `a` misses a
nonadjacent core pair `u,v` and `b` misses a core vertex `w` outside that pair,
the two displayed independent classes are disjoint and allow either status of the
edge `ab`. The other eight vertices give four independent pairs by matching cyclic
opposite positions. Both arcs between the two members of any such pair contain at
least four old edges. If the colouring construction fails and the missing set of
`a` is not a clique, fix one nonadjacent pair in it. Then the missing set of `b`
is contained in that pair. A core clique is contained in a cyclic interval of four
vertices, since translating one of its vertices to zero puts it in `[-3,3]` and
extremes at linear distance four, five or six are not adjacent. The empty clique
is included. A two-element missing set is either covered by such an interval or is
equivalent by rotation and reflection to `{0,4}` or `{0,5}`. The rows each give
six disjoint connected bags and all 15 pairwise contacts. Every bag contains a
vertex outside the indicated missing-set superset. Adjoin the corresponding apex
as a singleton. The other apex is unused in this model.

**Lines 53–62, Klein bottle.** Theorem 10 gives nine underlying six-critical
graphs, eighteen 2-cell drawings and one non-2-cell drawing. Corollary 12 makes
the embedded classification explicit. Figures 3–5 and §6 identify the seven
cellular `K_6` drawings and the unique noncellular `K_6` drawing. Excluding
literal `K_6` removes both kinds. Drawings 7–12 and 17 have at most ten vertices
and faces with at most four corners, so the same face separator argument forces
`|G|≤12`. For each of Drawings 13–16 I checked the exact faces in the draft, not
just the absence of 3 and 4 from them. All faces meeting 3 or 4 are triangles. An
extra vertex in one of those faces would be separated by its at most three
corners. An edge from 3 or 4 to an old vertex not already adjacent would have to
run in an incident face and reach one of its corners. Each such triangle already
has every edge between its corners. Edges and vertices in the pentagons cannot add
an edge incident with 3 or 4. Thus deleting `{0,1,2,5}` separates the edge `34`
from surviving vertices of `F` in the actual `H`. This contradicts
five-connectivity, irrespective of additions inside the pentagons.
[Kawarabayashi–Král’–Kynčl–Lidický, Theorem 10, Corollary 12 and Figures
3–5](https://kam.mff.cuni.cz/~bernard/pub/klein6.pdf) · [Authors' face and
rotation
data](https://kam.mff.cuni.cz/~bernard/klein/out/out_6-critical_drawings).

The authors' data downloaded by `curl` had SHA-256
`c3d953a8a823db58729f308985d00b441bc5a839cca1546e4cff3e0a475610a1`. I ran the
pinned script with the repository-local downloaded file.

```sh
mkdir -p .audit-sources
curl -fsSL https://kam.mff.cuni.cz/~bernard/klein/out/out_6-critical_drawings -o .audit-sources/drawings
UV_CACHE_DIR=/tmp/hadwiger-k7-uv-cache uv run python3 active/hc7_w2_surface_certificates.py .audit-sources/drawings
```

```text
PASS: 165 eight-sets, 3 rooted contact certificates, 18 cellular drawings
```

A separate whitespace parser compared the rotation edges with both occurrences of
every facial edge-side, checked $V-E+F=0$ in all 18 records, and checked the exact
pentagon tuples and neighbourhoods. A separate construction of the 33 core edges
repeated the eight-set and contact checks and tested the interval claim on all
core subsets. The printed pass is a computer-assisted finite result. Catalogue completeness
and the identity of the noncellular drawing
come from the external classification. The script tests neither. The shore
applications at line 64 use the cited results only under their minimum-rank
hypotheses. At `(2,2)` both deletions are six-chromatic. At `(1,2)` the
degree-at-least-nine result excludes the five-chromatic deletion, and Theorem 2
supplies the lower genus bound. [Edge-shore chromatic
consequence](../results/hc7_edge_shore_three_connections.md) · [Codegree and
density application](../results/hc7_edge_shore_codegree_density.md).

## Theorem 3 and Corollary 3.1

**Line 77, primary-source check.** I fetched the cited Postle–Thomas PDF and read
Theorem 3.17 on printed p. 17, the list definitions on pp. 2–3, and Definitions
3.1–3.5. The theorem takes a graph embedded in a surface of Euler genus `g`, a
subset `S` of its vertices, and a type 345 list assignment `L`. It produces a
subgraph containing `S` with at most `β(|S|+g)` vertices. Every `L`-colouring on
`S` that extends to that subgraph extends to the whole graph. The initial
definition of a `k`-list assignment uses **at least** `k` colours at each vertex.
The three type 345 options are five-lists on arbitrary graphs, four-lists on
triangle-free graphs, and three-lists on graphs without cycles of length at most
four. This draft uses only the five-list option. The theorem permits any placement
of `S`, including an empty set. Facial cycles, prescribed rings, face distances,
edge-width, criticality of the input graph, cellularity and an absence of short
separating cycles are absent from its hypotheses. The ring and distance conditions
belong to other statements such as Theorem 3.18. If an assignment on `S` is
required to be proper on the original induced graph on `S`, add those edges to the
small subgraph. Its order does not change. Restriction gives the reverse extension
implication. The colours of the small subgraph outside `S` can change.
[Postle–Thomas, Theorem 3.17 and the type 345
definition](https://thomas.math.gatech.edu/PAP/hyperbolic.pdf).

**Lines 79–91, induced reductions.** For distinct root colours 5 and 6, at most
one colour is forbidden off `D`, so those lists are of size at least five.
Enlarging the lists at `D` to all six colours and marking `T∪D` meets the
five-list hypothesis. A colouring of the retained **induced** graph witnesses
extension to the small embedded graph with these enlarged lists. Its colours at
`D` already obey both root restrictions and stay fixed. The colours on `T` stay
fixed, so restoring all edges within `T` and its arbitrary outside edges preserves
properness. The remaining outside contacts are controlled by the lists. One
exception forbids at most one colour everywhere. Zero exceptions use all six. For
equal root colours, deleting colour 6 from vertices seeing either root also leaves
at least five colours at every vertex. Keeping all vertices of the resulting
equal-pattern subgraph `Q` and all outside vertices preserves every edge of `Q`.
When `D⊆V(Q)`, marking `V(Q)` in the distinct-pattern application yields order at
most `β(g+|V(Q)|)≤β(β+1)(g+|T|)`. Each pattern extends on its own boundary data,
and undoing the colour permutation restores the original exterior colour names.
Strict inequality in the hypotheses ensures a deletion.

**Lines 93–97, contraction, lift and decrease.** When `x∈D−V(Q)`, the edges
`ax,xb` exist and their contraction to `p` leaves `Q` intact. The same works for a
path whose entire interior lies in `W−V(Q)`. In particular it avoids `T`. The
colour of `p` in any quotient colouring is distinct from every original root
neighbour in `Q` and every original outside neighbour of either root. Restricting
to `Q` witnesses the equal-pattern list extension on `T`. Colour the restored path
interior through that extension and both roots by the colour of `p`. The lack of
an edge between the roots and the original attachment condition cover every
restored edge. On the minor side, if `p` occurs, its sole branch set absorbs the
entire connected preimage. All other bags and witness-edge endpoints remain
disjoint. If `p` is unused every bag stays as it was. This lift concerns unrooted
clique minors. A rooted model requiring two distinct owners for `a,b` needs a
different operation.

A deletion restricts the embedded patch and preserves `T` and the outside. A
contraction restricts the patch to the surviving vertices, introduces just the one
outside vertex `p` in place of the exceptional pair, and preserves the attachment
hypothesis. No contraction creates an edge between two surviving patch vertices.
Vertex count decreases, including when measured on the whole graph. Thus the
induction class allows zero, one and two exceptions with the same bound on the
genus and the same marked boundary. For a whole nonedge deletion the exterior is
just the exceptional vertices, so the patch bound yields bounded **total** order
at fixed genus. For a general interface the bound is on patch order.

**Lines 99–108, separator.** With no boundary marks, the equal-pattern `Q` cannot
be list-colourable, because such a colouring extends to the entire patch with both
roots receiving colour 6. Choose a list-uncolourable component and call its vertex
set `S`. Each list contains colours 1–5. Thus five colours on `G[S]` would colour
the component from its lists, and `G[S]` is six-colourable by minor minimality.
This proves `χ(G[S])=6` and RST supplies the `K_6` minor. In any six-colouring of
`G[S]`, if a colour is absent from the vertices touching a root, permuting it to 6
would give the same list-colouring contradiction. If an `a`–`b` path avoids `S`,
contract it to one vertex and take a six-colouring of that proper minor. The
vertices in `S` and their adjacencies persist, and the contracted colour is absent
from their root neighbours. This contradicts the established all-six-colours
property. A common neighbour outside `S` would give such a path of length two. The
size of `S` is at most `βg`, and it is at least seven by seven-connectivity. The
three patch size estimates apply directly to the nonedge, the edge, and the
one-vertex deletion. A spanning model with two singleton deficient bags supplies
one path through each row. This forces the common separator to meet all five rows.
It supplies no prescribed contacts of the six interior bags with those rows.

## Corollary 3.2

**Lines 112–115, primary-source check.** I fetched the Dvořák–Thomas arXiv PDF and
read §1.2, §1.3, Theorem 12, the attachment argument before Lemma 13, Lemmas 9 and
10, and the proof of Theorem 1 in §1.4. Theorem 12 applies to every `H`-minor-free
graph for fixed `H`. It provides clique-sum pieces with an excluded embedding
surface, a bounded apex set, boundedly many bounded-depth vortices, every embedded
triangle bounding a 2-cell face, and at most `a(H,Σ_i)−1` major apices. Here
`a(H,Σ_i)` is the minimum number of vertices deleted **from H** to leave a graph
drawable on that surface. A major apex has a neighbour in the embedded part
outside the union of the vortices. For a vertex in the embedded part, membership
in a vortex is precisely membership in the relevant boundary. Consequently a
nonmajor apex has no neighbour in `F_i−X_i` in the piece. Major status is
determined in the piece, including its artificial edges.

On the sphere `a(K_7,Σ_i)=3`, since `K_4` embeds and `K_5` does not. The
projective plane and the torus both contain embedded `K_6`. For example the
projective drawing is the antipodal quotient of the icosahedral triangulation, and
the torus admits a triangular `K_7` embedding. For the latter, triangulate the
integer square grid by diagonals of step `(1,1)`. Quotient by the translation
lattice `i+2j=0 mod 7`. There are seven vertices and the three edge steps give
differences 1, 2, 3 and their negatives, so every pair is adjacent. Adding
crosscaps or handles off the drawing extends these embeddings to all nonspherical
closed surfaces of the respective types. Condition (a) then gives `a(K_7,Σ_i)=1`
on any permitted nonspherical nonnull surface. The allowed genera are bounded
because `K_7` embeds on some closed surface of each type, and the embedding
persists upon increasing that genus. The null case has no embedded part. The
authors call a piece degenerate when its embedded part has at most four vertices,
even if a vortex is large. [Dvořák–Thomas, Theorem 12 and preceding
definitions](https://arxiv.org/pdf/1401.1399) · [Projective embedding in
Kawarabayashi et al., Figure 5](https://kam.mff.cuni.cz/~bernard/pub/klein6.pdf).

**Lines 116–118, genuine host edges.** The key reduction is from a decomposition
drawing to the host's actual induced patch. The following gives the missing detail
about redundant clique-sums. A clique-sum identifies two equal-size cliques and
can delete edges inside the identified clique. It introduces no vertices. The
iterated sums can be represented by a tree with one original piece per node, a
connected subtree for each vertex, and each tree-edge intersection a clique in
both incident pieces before deletions. To see this inductively, a clique in either
input to a sum is contained in one previous piece as a clique. Indeed it cannot
have vertices exclusive to opposite sides of any preceding sum. If it lies wholly
in the preceding intersection it was complete on both sides before deletions.
Choose a containing piece on each input side and link those nodes at the current
sum. This maintains the connected-subtree property. Each edge of the final host
comes from some piece. If both ends of a host edge belong to piece `G_i` but its
original edge lies in another piece, both ends occur along the tree path between
those pieces. The first intersection on the path is complete in `G_i`, so that
edge already belongs to `G_i`. In particular `G[V(G_i)]⊆G_i` on the same vertex
set.

Now take `z∈V(F_i)−(X_i∪N_{F_i}(X_i))` in a piece with at least seven vertices.
Suppose a host edge joins `z` to a vertex outside that piece. Pick a piece
containing the edge and follow the tree path there. The first intersection clique
`K` contains `z`. If `|K|≤6` then both sides of that tree edge contain genuine
host vertices outside `K`. The original piece has at least seven vertices, and the
external endpoint lies on the other side. The separation induced by the tree edge
contradicts seven-connectivity. If there were no vertices outside `K` on the other
side, the sum would simply supply no such edge. This is the precise limit of the
size argument.

For a clique `K` of size at least seven that contains `z`, every member lies
either in `F_i` or among the major apices. A vortex interior and a nonmajor apex
cannot touch `z` in the piece. An edge from `z` to a boundary vertex must be
embedded, so `K` avoids `X_i` by the choice of `z`. Removing the at most two major
apices leaves at least five vertices with all ten edges in `F_i`. At each vertex
of this `K_5`, the six pairs of its four neighbours would all have to appear
consecutively in the local cyclic rotation to make every triangle facial. There
are at most four consecutive pairs among those four neighbours. The obstruction
applies to artificial edges because the facial condition concerns the original
embedded part of the piece. Thus no such large intersection contains `z`.

For a closed disk with boundary cycle `C`, put `T=V(C)` and let `W` be the
vertices in the inherited drawing in the disk. If its interior avoids `X_i` and
its embedded neighbours, each interior host edge with its other end in `G_i) is
present in that piece. It is an embedded edge or meets a major apex. An embedded
edge from the interior cannot cross `C) or run through a non-endpoint vertex of
`C). In particular an edge from the interior to a boundary vertex is drawn inside
the disk up to that endpoint. All host edges with an interior end and both ends in
`W) therefore inherit their drawing from `F_i). The only edges of `G[W]` that
could escape this argument have both ends in `T), and those are removed for the
embedded patch and kept in the colouring interface. This proves the required
placement, with the actual cyclic order even if some edges of `C` are absent from
the host.

For `|W|>B|C|`, Theorem 3 with genus zero excludes zero or one exception and two
nonadjacent exceptions by minor minimality. Thus there are two major apices
adjacent in the host and the piece is spherical. Use the adjacent threshold in
Theorem 3 to get `|W|≤β|T∪D|≤β(|C|+|D|)`. This proves the stated common-neighbour
lower bound using host adjacency. Any disk large enough for this argument lies in
a piece with at least seven vertices.

**Lines 120–122, depth and width.** In Dvořák–Thomas, a `k`-nest has `k+1`
vertex-disjoint nested boundary cycles, no `X_i` inside the outermost disk, and an
egg in the interior of the innermost disk. After dropping the outermost cycle,
`X_i` is outside each remaining closed disk. An edge from `X_i` to its interior
would cross its boundary cycle, so the remaining interiors avoid the required
neighbours too. If the large-disk alternative fails globally then each closed disk
in this remaining nest satisfies `|W_j|≤B|C_j|`. Indeed the preceding disk
argument would promote any violation to the second outcome. For successive disks
`W_{j+1}⊆W_j−V(C_j)`, so `|W_{j+1}|≤(1−1/B)|W_j|`. With the egg retained and
`|W_1|≤n`, this gives `1≤n(1−1/B)^{k−1}` for `k≥1`. Solving gives
`k≤1+log(n)/(−log(1−1/B))`. The bounded pieces and bounded embedded parts cause no
exception.

In the proof of Theorem 1, Dvořák–Thomas trace each vortex boundary by edges. The
drawing of the embedded part meets each vortex disk exactly in its boundary
vertices. Trace successive pairs along that disk, closing the cycle if there are
at least three. For two vertices, a single trace edge gives a face incident with
both. For one vertex, choose an incident face. If a trace edge already exists and
simplicity is required, redraw that edge along the trace in the auxiliary
embedding. This preserves the abstract embedded graph and avoids parallel edges.
Only vertices of `X_i` are endpoints of new or redrawn edges. In a nest relative
to `X_i` only the outermost cycle can use any of those edges. Discard that cycle
and the remaining cycles, original drawing and egg certify a nest with one fewer
cycle in `F_i`. Thus the tracing raises the maximum nest parameter by at most one.
The empty boundary case requires no tracing.

Lemma 9 needs a bounded set of faces covering `X_i` and absence of a `k`-nest
relative to that set of vertices. The tracing supplies at most one face per
nonempty boundary, and the calculation supplies an excluded `k=O(log(n+1))`. Its
bound is linear in `k+2` with both the surface genus and number of faces bounded.
Lemma 10 needs the boundary sequence of each vortex to be a path in the embedded
graph and pairwise disjoint vortex vertex sets. The trace supplies the path, and
the almost-embedding supplies disjointness and the exact intersection with the
embedded part. Its bound is `d(tw(F_i^{trace})+1)−1`. This works also for a
bounded embedded part with large vortices. Add all apices to every bag and take
the maximum over the pieces, joining decompositions at bags containing the
complete adhesion cliques. Subsequent edge deletions only decrease treewidth. This
proves the claimed bound on the **whole host** in the first outcome. The
structural and width lemmas are exactly the parts used here. Theorem 1 of the
source uses lists of size at least seven at this specialization and supplies no
six-colouring conclusion. [Dvořák–Thomas, Lemmas 9–10 and
§1.4](https://arxiv.org/pdf/1401.1399).

## Corollary 3.2b

**Lines 126–130, embedding.** Use the actual embedded subgraph established for
Corollary 3.2. Every vertex of `F_i` is a host vertex, since clique-sums identify
existing vertices without inserting any. The artificial elements of the piece
consist of possible edges. Retain each host edge with an end in the disk interior
and both ends in `W` at its inherited position, and add the drawn edges of `C`.
All host edges between two boundary vertices were first removed, so this adds each
boundary edge once and creates no parallel edge. The simple cycle `C` is bounding
in this specific drawing, so the outer face has exactly `|C|` edge-sides. A vortex
or another piece cannot supply an unembedded interior to boundary host edge, by
the attachment and edge inheritance arguments above. Every exterior neighbour of
an interior vertex is one of the two major apices. Thus all interior degrees used
in the draft are degrees in an actual disk graph.

**Lines 130–146, curvature and double count.** Write `m=|C|`, `k` for the number
of components, and `V,E,F` for the counts of the plane graph including the outer
face. Interior common neighbours lose at most two host neighbours and have degree
at least six. Every other interior vertex loses at most one and has degree at
least seven. Boundary degrees are at least two. A face boundary walk in a simple
graph with these degrees has at least three edge-sides. A loop would be needed for
length one. An edge traversed in both directions as an entire walk of length two
requires immediate reversal at both ends, which cannot occur at a vertex of degree
at least two. There are no isolated vertices. Bridges contribute both edge-sides,
and in a face with several boundary walks their lengths are summed. Consequently
`3(F−1)+m≤2E`. Euler's formula for a plane graph with `k` components is
`V−E+F=1+k`, so substitution gives `6V−2E−2m≥6k≥6`. The degree sum rewrites this
as a sum of `6−d` at the interior vertices and `4−d` at the boundary, at least
six. With `D_int` the common neighbours in the interior and `A` the remaining
interior vertices, discarding the nonpositive terms on `D_int` yields
`Σ_A(d−6)+Σ_C(d−2)≤2m−6`. This also gives `|A|≤2m−6`.

Every edge inside `D_int` is real. For each `x∈D_int`, its neighbours there are
common neighbours of the host triangle `abx`. Proposition 4 rules out four such
neighbours by a rooted `K_4` in the three-vertex deletion and three singleton
bags. That argument precedes and is independent of any treewidth or surface
reduction. Thus every vertex of `D_int` has at least three edges into `A∪V(C)`.
The boundary has no chords in the constructed graph, so the contribution of a
boundary vertex is at most `d−2`. For an interior vertex in `A`, `d≥7` gives
`d≤7(d−6)`. These inequalities give `3|D_int|≤7(2m−6)`. Adding the three parts
gives `|W|≤(23/3)m−20<8m`. At `m=3` both interior sets are empty by the same
calculation. Enlarging the universal `β` to at least three is harmless and gives
`B≥12>8`. It excludes every large disk from Corollary 3.2, including one with a
triangular boundary. The constant in the remaining logarithmic bound may depend on
this enlarged `β`.

## Proposition 3.3 and adjacent-root checks

**Lines 150–158.** The chain on `x_1,…,x_m` is planar. After the first `K_4`,
insertion into the last triple creates the next last-triple face. Consecutive
windows of four force four-colour periodicity. Each edge changes the index by at
most three. A connecting path requires at least `1+(m−1)/3` vertices, so in any
smaller subgraph the terminal colours can be set by separate component
permutations. This gives the stated barrier for four identical lists. At an
adjacent pair, a colour class missing the common neighbourhood allows the
specified recolouring. Its vertices moved away from neighbours of `a` are
independent and avoid `b`. The old colour can go to `a` and the fresh one to `b`.
A five-bag model meeting the common neighbourhood would lift with both singletons.
The separate global list example also checks. The fresh lists of size six at the
two adjacent apices force a distinct colour pair and the copy associated with that
pair loses exactly the two added colours. Voigt proves the required planar
four-list obstruction. [Voigt's primary
paper](https://par.cse.nsysu.edu.tw/resource/paper/2010/100223/List%20colourings%20of%20planar%20graphs.pdf).

For Proposition 3.3 take the induced vertex-critical subgraph of a putative
counterexample. It has no literal `K_6` by the clique-cut argument. If at most one
root survives, the projective-planar remainder uses five colours and at most one
fresh colour is required. When both survive, common neighbourhood commutes with
the induced restriction. Representing the new star centre by `a` embeds the
abstract graph `(H')^+` as a subgraph of `J'-b` by deleting any unneeded edges
incident to `a`. This certifies the absence of a six-clique. Its projective-plane
drawing comes from the separate subgraph inclusion in `H^+`. The five-colouring of
`(H')^+` supplies a colour absent from the common neighbourhood, even if that
colour does not occur in `H'`. The adjacent-root recolouring then works. In the
cofacial case a closed disk parametrizing the face allows disjoint spokes from its
centre to one boundary occurrence per marked vertex. Repeated boundary vertices do
not force crossing spokes.

## Proposition 4

**Lines 164–166, chromatic input and transversals.** For a nonempty independent
set, a five-colouring of its deletion would extend with one fresh colour. Deleting
one vertex therefore leaves a six-chromatic proper minor and hence a `K_6` minor.
This gives `τ_{K_6}≥2`. A set inducing a bipartite graph requires at most two
fresh colours, so its deletion is at least five-chromatic. For at most three
removed vertices, only a triangle needs the separate check. If its deletion were
four-colourable, it would be exactly four-chromatic, since three new colours would
extend any three-colouring. Let the deleted triangle be `u,v,w`. If a colour class
misses the triple common neighbourhood, move its members seeing `u` to colour 5 if
they miss `v`, and to colour 6 otherwise. In the latter case they miss `w`. Only
this one independent class uses the new colours in the deletion. Assign `u` the
old colour and `v,w` the new colours 5 and 6. All incidences are satisfied.
Therefore the triple common neighbourhood is colourful in the exact sense of
Martinsson–Steiner Theorem 1.3, which requires `χ=4` and all four colours on the
set in **every** proper four-colouring. Its four disjoint adjacent connected sets
each meet that common neighbourhood. The three deleted singletons complete their
`K_7`. This contradicts the host hypothesis. Thus after every deletion of size at
most three the remainder is at least five-chromatic, contains a `K_5` minor and is
nonplanar. This yields `τ_{K_5}≥4`. The phrase “deleting any bipartite graph” on
line 166 means deleting a vertex set inducing a bipartite graph. The induced
qualifier should be explicit. [Martinsson–Steiner, Theorem 1.3 and Corollary
1.4](https://arxiv.org/pdf/2209.00594).

**Lines 168–170, Lo and rooted minors.** Lo's Theorem 1.3 in the cited v1 takes a
four-connected nonplanar graph of minimum degree at least five. It supplies a
`K_6^-` minor and also a `K_{3,4}` minor unless the graph is isomorphic to `K_6`.
Deleting at most two vertices here leaves at least eleven vertices,
five-connectivity, and nonplanarity as above. The hypotheses hold, giving both
transversals of at least three. [Lo, Theorem
1.3](https://arxiv.org/html/2603.27973v1).

In any deletion of at most three vertices, RST (3.5) has its small-separation
alternative excluded, and the disk drawing alternative fails by nonplanarity. RST
(3.4) turns the resulting tripod into a legless one since there is no
3-separation. Kawarabayashi–Simon Lemma 7 gives the same four-connected
formulation. In a legless tripod, the three designated roots are internal on the
three separate centre-to-centre paths. Removing the roots leaves two disjoint
connected sides touching each root. After deleting the roots and the initial set,
at most six host vertices were removed. A shortest path between the two sides
there has all interior vertices outside the sides, so its interior can be attached
to one side. If the path is an edge they already touch. This retains each of the
six root contacts. For four roots, RST (2.6) supplies a clique model with distinct
owners. The order-two trisection, at-most-three separation, and plane alternative
are all excluded. The four-root conclusion is from RST (2.6). Kawarabayashi–Simon
Lemma 8 concerns a pointed frame and has separate five-connectivity and
non-cofaciality hypotheses. Taking the initial deletion set to be the vertices of
a triangle makes four prescribed common neighbours the four roots. The resulting
bags and the triangle are a `K_7` model, so there are at most three common
neighbours of any triangle. This yields the degree bound for the induced common
neighbourhood of an edge. A four-clique there would combine with the edge to make
a literal `K_6`. [RST (2.6),
(3.4)–(3.5)](https://thomas.math.gatech.edu/PAP/hadwiger.pdf) ·
[Kawarabayashi–Simon Lemmas 7–8](https://arxiv.org/html/2611.12172v1).

**Line 172.** A planarizing pair is a hitting set for each of the three nonplanar
minor targets `K_5,K_{3,4},K_6^-`. A `K_6` model must use both vertices in
different bags. Otherwise five bags survive after the pair is deleted, giving a
nonplanar minor in a planar graph. Thus even one vertex hits every `K_6` model. A
planar graph or one-apex graph can be handled by padding its planarizing set when
it has at least two vertices, and very small graphs have no models of these
targets. For the uniform three-root assertion, take a facial triple in the
five-connected plane remainder of a seven-connected two-apex graph. Adding a star
at the face would make a planar graph with a `K_{3,3}` model if both connecting
sets existed. The star and the two sets form one side of that model, with the
three designated vertices as singletons on the other.

## Propositions 5, 5.1 and 5.2

**Lines 187–194, Proposition 5.** The connectivity of `K_{3,3,4}` is six, by
retaining vertices in two parts after at most five deletions and by deleting both
smaller parts for a cut. With at most three singletons in a clique model, a
seven-bag model would use at least eleven vertices. The displayed seven-bag
construction has four singletons of part counts `(2,1,1)`. The three mixed pairs
use all remaining vertices. Each pair contacts every bag and the only missing
contact is the same-part singleton pair. After any single deletion, taking one
singleton from each part leaves six vertices of part counts `(1,2,3)` or `(2,2,2)`
up to permutation. In the first case pair the three vertices in the largest part
with the three others. In the second use one mixed pair of each part combination.
This produces six clique bags. After two deletions, six bags with at most three
singletons need at least nine vertices, whereas only eight remain. Hence
`τ_{K_6}=2`. After any two deletions, the second deletion destroys at most one bag
of the six-bag model after the first one. The five other bags are still a clique
model. Deleting a whole three-part leaves `K_{3,4}`. In a five-bag model at least
two bags miss its three-vertex side, and they cannot touch. Thus `τ_{K_5}=3`
exactly.

In the order `a,d,b,c`, independent arithmetic for the `J=diag(1,1,−1)` products
gives the matrix

```text
  0   0  -1  -8
  0   1  -1  -4
 -1  -1   0  -1
 -8  -4  -1   0
```

Columns `a,d,b` are independent, so `U` maps onto three-space. Over a complement
to its kernel the form of `U^T J U` is congruent to `J`, and it vanishes on the
seven-dimensional kernel. The off-diagonal pattern has zeros within parts and
negative values across parts. For SAP, a symmetric witness is block diagonal and
hollow. Injectivity of `U^T J` gives `UX=0` from `MX=0`. In the largest part the
independence of `a,d` kills the row belonging to `d`, and symmetry kills its
column. Each remaining three-by-three hollow block has column sums zero. The
equations for its three off-diagonal entries are `p+q=p+r=q+r=0`, forcing zero.
This is a genuine SAP certificate, so `μ≥7`. The independent graph on the four
vertices of the largest part has `μ=1`. Van der Holst–Lovász–Schrijver Theorem 2.7
gives `μ(G)≤μ(G-v)+1` and §4.1 supplies the value for an edgeless graph of order
four. Applying the upper bound six times gives `μ≤7`. This example has `τ_{K_5}=3`
and connectivity six, so it does not satisfy the full host transversal and
connectivity conditions. [Van der Holst–Lovász–Schrijver, Theorems 2.4, 2.7 and
4.1](https://ir.cwi.nl/pub/1257/1257D.pdf).

**Lines 196–200, Proposition 5.1.** Replace each vertex disk by a wheel with a
ten-cycle rim and five disjoint two-vertex ports. Give the two ports on each strip
the order that permits two parallel connecting edges. The indicated diagonal
across the resulting rectangle can be drawn inside it. Twisting an original
projective-plane band changes the required endpoint labels and gives the same
local drawing. When the hub survives, all surviving rim vertices stay connected to
it. If an independent deletion removes the hub, the whole rim survives. An
independent deletion cannot remove both vertices of either port. To cover both
connecting edges from distinct ports it must choose one of the two mixed pairs.
One is itself the diagonal and is not independent. The other fails to cover the
diagonal. Each strip therefore gives a surviving contact and the surviving wheels
yield `K_6`. Lanuel–Lazarus–Pendavingh Theorem 1 bounds `μ` by `7−2χ(Σ)` for a
graph embeddable on a surface `Σ`, so the projective-plane bound is five. Minor
monotonicity therefore gives exactly five after every independent deletion,
including the empty one. The projective-plane Euler bound excludes `K_7` on that
surface. Embeddability is preserved under taking minors, so `P` excludes the
minor.

For arbitrary deletions of at most three vertices, if one wheel loses two or more,
discard it. At most one vertex total was removed from the other five wheels. A
strip cannot fail after one port deletion, as the two connecting edges are
disjoint. If every wheel loses at most one, every wheel is still connected. A
failed strip costs at least two distinct deleted ports, and the port sets of
different strips are disjoint. There is at most one failed strip. Omit one end
wheel if it exists, otherwise choose any five wheels. Their five bags give `K_5`,
proving the transversal bound. Rim vertices have degree at most five, so the
example falls outside seven-connectivity. [Lanuel–Lazarus–Pendavingh, Theorems
1–2](https://arxiv.org/pdf/2303.00556).

**Lines 206–212, Proposition 5.2.** The colour symmetric group is transitive
separately on the `q` equal assignments and the `q(q−1)` ordered distinct
assignments. Each fixed assignment thus has the corresponding normalized number of
extensions in each piece. After fixing it, the proper extensions in the pieces are
independent and glue uniquely. Summing gives `E_1E_2/q+D_1D_2/[q(q−1)]`. An edge
between the two roots in either piece makes its equal-pattern count zero. In the
example with two copies of `K_7^-`, the unique possible repeated pair in a
six-colouring is its sole nonedge. Agreeing missing pairs therefore allow a
six-colouring. Marking an adjacent pair in the second copy restores the missing
edge on the first seven vertices and creates a literal `K_7`. Each piece has the
same unlabelled chromatic and Tutte polynomial in the two experiments.

## Scope of the comparison statements

- The RST proof outline and (2.7) support the historical matching comparison on
  line 174. Its degree and triangle conclusions concern its defined non-apex
  Hadwiger graphs. Kawarabayashi–Simon Theorem 10 is a frame theorem with
  hypotheses on a pointed frame. Theorem 24 asserts a `K_6^-` minor in a nonplanar
  five-connected graph, and Lemma 25 checks the labelled `K_4^-` case with an
  additional frame-producing condition. Neither yields a five-bag model with five
  prescribed common-neighbour roots. The large-order theorem of
  Kawarabayashi–Norine– Thomas–Wollan (Theorem 1.3) assumes six-connectivity and
  exclusion of a `K_6` minor. Its all-`t` extension is described immediately below
  it as an announcement, and Kawarabayashi–Simon states the all-order case as
  Conjecture 1. Kawarabayashi–Mohar Conjecture 8.3 states the stronger
  seven-connected, two-apex proposal for `K_7` exclusion. [RST proof
  outline](https://thomas.math.gatech.edu/PAP/hadwiger.pdf) ·
  [Kawarabayashi–Simon](https://arxiv.org/html/2611.12172v1) ·
  [Kawarabayashi–Norine–Thomas–Wollan](https://arxiv.org/pdf/1203.2192) ·
  [Kawarabayashi–Mohar](https://www.sfu.ca/~mohar/Reprints/2007/BM07_GC23_Kawarabayashi_GraphMinorTheory.pdf).
- The packing example on line 178 uses an actual set of superposed `K_6`
  subdivisions. General position keeps original vertices clear of other drawings
  and puts at most two drawings through each new crossing vertex. One may
  subdivide to enforce simplicity. A connected support with no noncontractible
  cycle would lift to the sphere, since all its closed walks are generated by
  simple cycles. A support of the nonplanar minor `K_5` cannot do so. Any two
  noncontractible simple closed curves in the projective plane intersect, so two
  disjoint supports are impossible. The packing and hitting conclusions follow.
  Robertson–Seymour's integral comparison uses a fixed planar minor target. Liu's
  Corollary 1.3 is stated for subdivisions, with the fixed-minor form following by
  the finite set of minimal topological expansions. Half-integral packing allows
  each vertex to occur twice. In Diestel– Kawarabayashi–Wollan Theorem 1.1 the
  connectivity expression evaluates to 104 for two `K_6` models and 90 for three
  `K_5` models. The alternative cover has a bound depending on the two parameters.
  [Robertson–Seymour, *Graph Minors
  V*](https://www.sciencedirect.com/science/article/pii/0095895686900304) · [Liu,
  Corollary 1.3 and the deduction of Conjecture
  1.1](https://arxiv.org/pdf/1707.07221) · [Diestel–Kawarabayashi–Wollan, Theorem
  1.1](https://arxiv.org/pdf/1003.3915).
- The spectral comparisons use separate statements about edge count, adjacency
  spectral radius, and the Colin de Verdière parameter. The nodal-domain theorem
  requires a connected graph, a Colin de Verdière matrix, and a minimal-support
  nonzero kernel vector. It supplies the two connected strict sign supports of
  that vector. McCarty Theorem 1.4 specializes at `μ=5` to `e≤5n−15`, and the
  adjacent-apex triangulations attain it. Tait Theorem 1.2 fixes the clique order
  and assumes sufficiently large vertex count. For `K_7` the maximizer is the join
  of `K_5` with an independent set and uses six colours. Kotlov–Lovász–Vempala's
  bound `μ≥n−5` requires a planar complement. The September 2026 chromatic
  conjecture counterexample has independence number at most two. Ramsey's theorem
  then gives a literal seven-clique in its sufficiently large examples, so those
  examples supply no all-order conclusion for this fixed threshold. [Nodal theorem
  2.16](https://ir.cwi.nl/pub/1257/1257D.pdf) · [McCarty Theorem
  1.4](https://arxiv.org/pdf/1706.07451) · [Tait Theorem
  1.2](https://arxiv.org/pdf/1703.09732) ·
  [Kotlov–Lovász–Vempala](https://doi.org/10.1007/BF01195002) · [September 2026
  preprint, Theorem 1.1 and
  construction](https://raw.githubusercontent.com/openai/math/main/preprints/A-counterexample-to-the-Colin-de-Verdiere-chromatic-conjecture-September-23-2026/paper.pdf).
- Kostochka–Yancey Theorem 3 at `k=7` gives `e≥ceil((40n−28)/12)`. The separator
  and treewidth conclusions above supply no missing rooted contacts and do not
  bound `n` in the logarithmic-width branch. Resolving the unspecialized host
  still requires a six-colouring lift or an ordinary `K_7` model.
  [Kostochka–Yancey, Theorem 3](https://arxiv.org/pdf/1209.1050).
