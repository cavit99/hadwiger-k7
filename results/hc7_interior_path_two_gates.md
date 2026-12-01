# Two fifth-row vertices separate a deficient path interior from four foreign bags

**Status.** Written proof.

**Theorem.** Let $G$ be a finite seven-connected graph without a $K_7$
minor. Among its spanning $K_7^-$ models choose one minimizing the sorted
pair of orders of the two deficient bags. Let one deficient bag be the
induced path $A=x_0\ldots x_k$, with $k\ge2$, and let $B$ be the other.
Write $I=A-\{x_0,x_k\}$. The two ends of $A$ own two private rows
apiece. Write $R$ for the fifth row, so $T=N_G(I)\cap R$ contains
every neighbour of $I$ outside $A$. Call $B$ and the four private
rows the five **foreign bags**. A contact with a bag means an edge of
the original graph. These path and ownership properties follow from the
[minimum spanning-model theorem](../results/hc7_spanning_deficient_shores.md).

There is a **unique** foreign bag $D$ for which two vertices $r,s\in R$
suffice to separate $T$, within $G[R]$, from all contacts with the
other four foreign bags. More precisely, $r\ne s$ and every component
of $G[R]-\{r,s\}$ meeting $T$ is anticomplete to those four bags. One
vertex of $R$ never suffices, even for $D$. The pair $r,s$ need
not be uniquely specified by the theorem.

In $G$, the path ends, $r,s$, and at least three **distinct vertices
of $D$** form the following separation. Let $X$ consist of $I$ and
all components of $G[R]-\{r,s\}$ meeting $T$. Then

\[
 N_G(X)\subseteq \{x_0,x_k,r,s\}\cup (N_G(X)\cap D),
 \qquad |N_G(X)\cap D|\ge3 .
\]

### A transfer preserving all branch sets

Suppose $C\subset R$ is nonempty and connected, $R-C$ is connected,
and both $C$ and $R-C$ meet $T$. Suppose $C$ contacts a foreign
bag $F$, and $R-C$ retains a contact with every foreign bag other
than $F$. Transfer $C$ to $F$. The two new bags are connected
and adjacent across an edge of $G[R]$ between $C$ and $R-C$.
All twenty required adjacencies survive, including the contact of
$R-C$ with $I$.

If $F=B$, the new $B$ also contacts $I$, giving $K_7$. Otherwise
$F$ was private to a path end $x$, and now contacts $I$. Move $x$
to its other private row. The reduced path still touches that row through
the former path edge at $x$, touches $F$ through $I$, touches
$R-C$ through $I$, and retains the two private contacts of its
opposite end. All vertices are assigned once, $B$ keeps its order,
and $A$ loses one vertex. This strictly decreases the sorted pair.
Consequently such a transfer is impossible in the chosen model.

### Five disjoint paths and their bag contacts

Delete $x_0,x_k$. The resulting graph is five-connected. Choose
$v\in I$ and five distinct vertices in the union of the foreign bags.
The fan form of Menger's theorem gives five paths from $v$ to these
vertices, disjoint away from $v$. On each path stop at its first foreign
vertex, then discard the prefix through its last vertex of $I$.
Between that vertex of $I$ and the first foreign vertex is a nonempty
path in $R$ because no edge joins $I$ directly to a foreign bag. These
five $R$-paths are vertex-disjoint, each starts in $T$, and their
last vertices contact five distinct original foreign vertices. Several
of the latter can belong to the same bag.

Consider *any* five disjoint nonempty paths in $R$ each starting in
$T$ and ending at a foreign contact. A single vertex counts as a path.
Grow their vertex sets to a partition of $R$ into five connected pieces,
successively assigning an adjacent unassigned vertex. Connectedness of
$G[R]$ ensures that the process reaches all vertices. In the graph on the five pieces, put an edge whenever the
pieces are adjacent in $G[R]$. A piece **monopolizes** a foreign label
if it contains every $R$-contact with that foreign bag.

Each piece whose deletion leaves the piece graph connected must monopolize
at least two foreign labels. Indeed, if it monopolizes just one label,
transfer it to that bag. If it monopolizes none, transfer it to any
foreign bag it touches. The other four pieces form a connected remainder
and still meet $T$, so the transfer just proved applies. Distinct
pieces monopolize disjoint labels. Thus at most two pieces are non-cut
vertices in the piece graph, and a connected graph of order five with
this property is a path. To check the last assertion, every leaf of a
spanning tree is a non-cut vertex. Three edges at one vertex extend to
a spanning tree with at least three leaves, while a cycle has five
non-cut vertices.

Each end piece therefore monopolizes two labels, with disjoint pairs at
the two ends. The three internal pieces all contact a foreign bag, and
none can use any of those four labels. Hence the pairs contain exactly
two labels each and every internal piece contacts exactly the same fifth
label. In particular, one label chosen at the end of each of the five
original paths can give at most three distinct labels.

### Four prescribed labels and the separator

There cannot be four disjoint $T$-to-contact paths in $R$ with four
different end labels. To see why the fifth path can be added while
retaining these four requirements, append a terminal copy $(z,F)$ for
each $z\in R$ contacting a foreign bag $F$. Direct an arc from $z$
to the copy. Use the usual vertex-capacity-one flow network on $R$,
with a source leading to $T$, both directions of each $R$-edge, and
a unit arc from each terminal copy to a common sink. Four disjoint
paths with different labels give a flow using their four specified
terminal copies. The initial fan proves that maximum flow is at least
five. Augment once along a simple residual source-to-sink path. It
cannot reverse a used terminal-to-sink arc, since that would require
leaving the sink. Integral path decomposition gives five disjoint
$R$-paths still ending at the four specified copies and one further
copy. Their labels contradict the preceding paragraph.

Now append just one sink vertex for each foreign label, with arcs to it
from all its $R$-contacts. The vertex form of Menger's theorem, with
endpoints allowed in the separator, gives a set $Z\subseteq R$ of
vertices and a set $\mathcal D$ of foreign labels such that
$|Z|+|\mathcal D|\le3$, and every path in $R$ from $T$ to a contact
with a label outside $\mathcal D$ meets $Z$. Indeed four disjoint
paths to four different label vertices have just been excluded.

Fix one five-piece path partition. Denote its pairs of monopolized labels
by $L,H$ and its common internal label by $D$. Within each piece a
path from its own $T$-vertex to any of its labels exists. Paths chosen
in different pieces are disjoint.

* If no label is deleted, the five original paths require at least five
  vertices of $R$. If three labels are deleted, the cost bound leaves
  no vertex of $R$. Every undeleted label is reachable since $R$ is
  connected.
* If two labels are deleted, at least two pieces still reach undeleted
  labels. Use both ends if neither pair is deleted completely. Otherwise
  use the opposite end and one internal piece reaching $D$. These two
  paths require two more deletions, exceeding the bound.
* If the single deleted label differs from $D$, both ends and an
  internal piece still reach undeleted labels, requiring three further
  deletions. If the deleted label is $D$, the two ends still require
  two further deletions.

It follows that $\mathcal D=\{D\}$ and $Z=\{r,s\}$ has order exactly
two. This argument excludes every different single label for *any*
two-vertex choice, so the distinguished bag is independent of the
partition. The asserted component property is the separator statement
in $R$. The set $X$ in the theorem is connected since each included
component touches $I$. Its only possible neighbours outside $D$
are the four displayed vertices. The four other foreign bags remain
outside $X\cup N_G(X)$. Seven-connectivity gives $|N_G(X)|\ge7$,
which proves the final bound. If $D=B$, it follows in particular that
$B$ has an interior vertex touching $R$. The same minimum-model
theorem makes $R$ the fifth row for $B$ as well. ∎

The conclusion allows arbitrarily many actual neighbours in $D$. It
leaves open whether the path can always be shortened in the original
graph or a six-colouring can be extended there.
