# Separate internal audit of the common-neighbour cycle theorem

## Verdict

GREEN.

**30 November 2026.** The theorem passes a separate reconstruction
in the original seven-connected graph. The audited source has SHA-256
`35b08159e1bbe73706cc6bdac9823aaf9f4c0378468f78abef75380fcf1bf9b5`.
[Cycle theorem](hc7_split_clique_common_neighbour_cycles.md)

Fix the four marked vertices `a,b,c,d` before choosing a cycle. A cycle
containing three distinct common neighbours can supply three bags by
distributing its vertices among three successive nonempty arcs. The three
edges where successive arcs meet in the cyclic ordering give all three
interbag adjacencies. Each arc has its own common neighbour, so it sees
all four marked bags, even if another part of the cycle consists of
vertices with no contacts to the marks.

The component `F` containing the unmarked triangle vertex `p` is disjoint
from the entire original cycle, from `u` and from all four marks. If it
has a neighbour at `c` or `d`, attach it to that mark and attach `u` to
the other. The two triangle marks each see `p` and `u`, and the actual
edge `cd` joins the two enlarged bags. The original cycle remains
available in its entirety.

If neither four-clique mark sees `F`, then `c` lies outside both `F` and
its neighbourhood. Removing the external neighbourhood is a proper vertex
cut and has size at least seven. Apart from `u,a,b`, all these neighbours
lie on the cycle, giving four distinct attachments. In particular a
triangle cycle cannot reach this case. Among four attachments some pair
is nonconsecutive in both cyclic directions. A path between them through
connected `F` may use just one interior vertex. It avoids every other
cycle vertex and every mark. Either original arc supplies three retained
common neighbours including its two ends, and the interior of the other
arc supplies a fourth common neighbour `z` outside the new cycle.

The bags `{a,u}`, `{b,z}`, `{c}`, `{d}` are connected and avoid the
new cycle. The edges `ab,cd,uc,ud,zc,zd` supply all six pairwise
contacts. The three new cycle bags complete the model. Keeping these
ownership checks together also covers repeated neighbours of different
attachments within `F`. The proof uses no colouring, order cutoff or
external structural theorem. I found no unresolved hypothesis or gap.
The conclusion permits all eighteen marked common-neighbour sets to
induce forests.
