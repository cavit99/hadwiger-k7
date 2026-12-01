# Independent audit of the short-interior linear forest theorem

## Verdict

GREEN. The [written proof](../results/hc7_short_interior_linear_forest.md)
with SHA-256 `1e334eebf9ab931aeb4f83fbd7a6f723a18346eb362aad57074b4bce4accb8cd`
proves the ordering of the entire union of row neighbours and the stated
degree consequence. I reconstructed both conclusions from the gate
obstruction before comparing the argument with this revision.

## Which vertices survive the disk reduction

The [two-path obstruction](../results/hc7_distinct_interior_rows.md) applies
to the graph on the gated row and the two added vertices. Its hypotheses
are the original minimum spanning model, seven-connectivity and exclusion
of a complete seven-bag model. Both gates are actual row vertices.
They are distinct from each other and from the two new terminals.
The exterior of the gated row attaches separately at the two gates, so
a simple row path between the gates exists entirely inside the gated row.
Each component of the row with the gates deleted which meets an interior
neighbour can touch only the exceptional foreign bag.

For the two prescribed pairs $\{r,s\},\{t,d\}$, Seymour's theorem gives
boundary order $r,t,s,d$. The version checked permits disconnected
deleted sets. They are mutually anticomplete and have at most three
distinct neighbours apiece. This is enough to bound the neighbourhood
of each of their connected components. All four terminals survive.
[McCarty, Wang and Yu, Definition 3.1 and Theorem 3.2](https://arxiv.org/html/1808.05124#S3)

Consider a component $C$ of a deleted set. Both gates survive, so $C$
is in $W$, where every row neighbour outside $C$ occurs in its
literal boundary in $H$. If $C$ has no contact with $D$ and has
$t$ on its boundary, its neighbours in the host lie in at most two
row vertices and the at most four actual vertices of $A$. Without
$t$, there are at most three row neighbours and only the two ends of
$A$. In either case a foreign bag survives deletion of this boundary
and witnesses the contradiction to seven-connectivity. In particular
every such component touches $D$, regardless of the number of vertices
it touches in $D$.

If the same component contained a vertex of $T$, both $t$ and $d$
would be boundary vertices. It would have at most one **row** vertex
on its boundary. The simple row path between the gates has neither end
in $C$ and cannot pass through $C$ on that single row attachment.
But inside the connected $C$ there is a path from a member of $T$
to a contact with $D$, allowing a single vertex in both roles. Its
extension by $t,d$ gives the forbidden second path. Thus no removed
component contains any member of $T$. All original edges between its
members and all their original spokes at $t$ are retained.

## Recovering the host cut and the colouring

Use the linear order of the original spokes at the boundary vertex
$t$, with the outside sector giving the break. If an original edge
$uw$ skips $v$, the sector between $tu$ and $tw$ containing
$tv$ misses the outside of the disk. This sector belongs to the
bounded side of the simple closed curve $tuwt$. The rest of $tv$
cannot cross the curve, so $v$ is strictly inside. The drawing can meet
the disk boundary only at the four prescribed vertices after pushing the
unmarked portions of the disk boundary outward. A gate used as $u$
or $w$ then lies on the curve and is among the deleted vertices.
Every surviving gate and $d$ can be approached from outside the disk
and lies outside the curve. In particular the skipped vertex cannot
itself be a gate.

Any path in the literal auxiliary graph avoiding $t,u,w$ between
retained vertices would project to a walk in the completed disk graph
avoiding the same vertices. Each excursion through a removed set has
surviving ends in its completed boundary. Thus the disk separation
prevents access to every surviving gate and to $d$ in the auxiliary
graph. In the host with $A,u,w$ deleted, any path from $v$ to a
foreign bag must first reach a surviving gate or a literal contact with
$D$ in the gated row. In the latter case appending the corresponding
edge to $d$ contradicts the same disk separation. The real deletion
uses at most six vertices and leaves every foreign bag intact. This
proves consecutiveness of every actual $T$-edge in the one order.

Finally a degree-seven interior vertex has five row neighbours and
two path neighbours. The five vertices induce a subgraph of a path,
so one side of a bipartition has at least three vertices. Contracting
the star through three such independent vertices gives a proper minor
of the original host. In its six-colouring give the triple the colour
of the star vertex and keep every vertex outside the star as coloured.
Every exterior edge at the triple was represented at the star vertex,
and there are no edges within the triple. The other four neighbours
of the centre use at most four colours. A sixth colour therefore
restores the centre and completes a host colouring. Smaller degrees are
excluded by seven-connectivity.

**Scope.** I found no unresolved assumption in these conclusions.
Contraction-criticality enters only in the degree consequence. Bounding
the real separator by six uses $k\leq3$. The general elimination of
path interiors remains open.
