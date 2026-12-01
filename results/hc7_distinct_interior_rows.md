# Deficient path interiors use different rows

**Status.** Written proof.

**Theorem.** Let a finite seven-connected simple graph without a
$K_7$ minor have a spanning $K_7^-$ model. Minimize the sorted orders
of its two deficient shores lexicographically among all spanning models
in this graph. For either shore $A$ with at least three vertices, the
exceptional bag in the two-gate theorem is one of its four endpoint-private
rows. If both deficient shores have at least three vertices, their
interiors have their outside neighbours in **different** rows.

For each such $A$, its two row gates individually separate two disjoint
pairs of foreign labels from the interior's row neighbours. There is also
a two-path obstruction on the actual gated part of the row, stated below.
The assertions hold at arbitrary host order and arbitrary path length.

## The two pairs at the gates

Write $A=x_0\ldots x_k$, $I=A-\{x_0,x_k\}$, $B$ for the opposite
shore, $R$ for the unique row containing $T=N(I)\cap R$, and $D$ for
the exceptional bag. The foreign labels denote the five actual bags
other than $A,R$. A label's contacts here are vertices of $R$ adjacent
to that bag. Use the [minimum-model theorem](../results/hc7_spanning_deficient_shores.md)
and the [two-gate theorem and its five-path construction](../results/hc7_interior_path_two_gates.md).

Fix any gate pair $r,s$ furnished by that theorem. Let $W$ be the union
of the components of $R-\{r,s\}$ meeting $T$, writing $R$ also for its
induced graph. No vertex of $W$ contacts a foreign bag other than $D$.
Use the five disjoint paths obtained from the original fan in the
two-gate proof. Their distinct last **foreign vertices** matter below.
That proof extends the row portions to a partition into five connected
pieces whose adjacency graph is a path. Every piece meets $T$. The two
end pieces each contain all contacts of two foreign labels, with the two
pairs disjoint. Each of the three middle pieces contains a contact to
$D$, and their fan paths witness three distinct vertices of $D$.

Each end piece contains a gate, since it contains a path from $T$ to
a nonexceptional contact. Thus each contains exactly one gate. All three
middle pieces lie in $W$ by connectedness. Deleting $W$ therefore leaves
no connection between the two end pieces. Every component of
$R-\{r,s\}$ disjoint from $W$ attaches to at least one gate and cannot
attach to both. Consequently $R-W$ has exactly two connected components
$E_r,E_s$, containing their respective gates and lying in their
respective end pieces. Each $E_i$ meets the rest of $R$ only through
$i$, meaning that the ends in $E_i$ of all edges leaving $E_i$ equal
$i$. All contacts of the corresponding pair of labels lie in $E_i$:
they lie in its end piece and avoid $W$. In particular any row path
between contacts of opposite pairs traverses both gates. Any path from
$T$ to a contact of one pair traverses its gate, since
$T\cap E_i\subseteq\{i\}$. These statements include a contact equal to
the gate itself. Among the five foreign labels, exactly the two assigned
labels have **all** their contacts in $E_i$, since $D$ has a middle
contact and the opposite pair has contacts in $E_j$.

## A two-path obstruction on the gated row

**Lemma.** On the graph induced in $R$ by $W\cup\{r,s\}$ add terminals
$p,q$ adjacent respectively to $T$ and to the row contacts of $D$
present in this graph. Add no edge between the terminals. There are no
vertex-disjoint paths joining $r$ to $s$ and $p$ to $q$.

**Proof.** Suppose the paths exist. The first, $P$, stays in the row.
The second supplies a row path from $T$ to a $D$ contact avoiding $P$.
We must also retain a $T$ contact on the side of $P$. Contract $P$ to
a vertex $h$ in the gated row, adjoin just $q$ as above, and use the
image of $T$ as a source set. There are disjoint paths from this set
to the two distinct targets $h,q$, with trivial paths allowed.
Indeed, deleting $h$ leaves the specified path to $q$. Deleting $q$
leaves access to $h$. No other single vertex can block access to $h$:
in the original row the two end pieces contain disjoint $T$-to-gate
paths, each stopping at its gate and lying in $W$ before that point.
Truncate them at first contact with $P$. Their pre-contraction
vertices outside $P$ are disjoint, even if one starts on $P$.
The set form of Menger's theorem now gives the assertion.

Lift the path to $h$ back to $P$ and include $E_r,E_s$ with it.
This is a connected row set containing a $T$ contact and contacts
of all four nonexceptional labels. The path to $q$, with $q$ removed,
is a disjoint nonempty row set meeting $T$ and touching $D$.
It avoids $E_r,E_s$, since it stays in the gated row and avoids both
gates on $P$. Grow these two connected sets to a partition of $R$.
They are adjacent since $R$ is connected. Keep the first as the row
and give the second to $D$. If $D=B$, this adds the missing $A,B$
contact and gives a $K_7$ model. If $D$ was private to an end $x$,
move $x$ into its other private row. The shortened path touches that
row through its old path edge, touches $D$ and the retained row
through $I$, and keeps the two contacts at the other end. All bags
span, the opposite shore has its old order, and the sorted pair
strictly decreases. Both outcomes are impossible. $\square$

## Comparing two interiors in the same row

Suppose both shores have interiors with the same fifth row $R$.
The four other rows are private at the ends of each path, possibly
paired differently. Denote this set of four rows by $\mathcal P$.
Use the construction of the first section for each shore separately.
Write $T_A,T_B$ for their interior neighbour sets in $R$, and
$D_A,D_B$ for the respective exceptional bags. Every $T_A$ vertex
is a contact of the foreign label $A$ for the $B$ construction,
and conversely for $T_B$.

**Both exceptional bags are opposite shores.** Each construction
partitions $\mathcal P$ into its two pairs of labels at the gates.
The partitions agree. Otherwise, in each of the two disjoint $A$ end
pieces one can connect contacts of its two assigned labels by a path.
These labels are on opposite sides of the $B$ partition, so each of
the two paths would use both $B$ gates.

Call the common pairs left and right. Fix a simple row path from a
contact of a left label to a contact of a right label. It traverses
the left and then the right gate of each construction. Of the two
left gates let $g$ be the first on this path, and of the right gates
let $h$ be the last. Both source sets $T_A,T_B$ are separated by
$g$ from all left contacts. To see this, the construction owning $g$
already has that property for its own source set. For the other
source set every path to a left contact traverses its own left gate.
If this gate is distinct from $g$, its suffix on the fixed path
leads to the right contact avoiding $g$. A path from this gate to
any left contact avoiding $g$ would thus give a walk between opposite
contacts avoiding $g$, impossible. Coincident left gates already
give the assertion. The reversed argument applies at $h$.

Delete $g,h$ and the four original path ends from $G$. The two
interiors survive and have outside neighbours only in $R$. Every
excursion between the row and an interior returns to a vertex of its
source set. No surviving path from the interiors can first reach a
private row, because its last row segment would go from a surviving
source to a private contact avoiding $g,h$. This contradicts
seven-connectivity.

**At least one exceptional bag is private.** Interchange the path names
so that $D_B$ is private. The $B$ construction has $A$ in one of its
end pairs. The opposite end pair consists of two labels $U,V$ in
$\mathcal P$. At least one differs from $D_A$, so it belongs to an
end pair of the $A$ construction. Its $A$ end piece contains a
path from $T_A$ to a contact of that label. This is a path between
opposite $B$ label pairs. Therefore **both** $B$ gates belong to this
one $A$ end piece.

If $D_A=B$, none of the three $A$ middle pieces contains a $B$ gate.
Each contains a vertex of $T_A$, a contact of label $A$ in the $B$
construction. None can also contain a vertex of $T_B$, since the
$B$ gate for the pair containing $A$ separates $T_B$ from every such
contact. But the fan for $A$ supplies three distinct original
vertices of $B$ touched by those middle pieces. At most two are
ends of $B$. Contact with the third gives the forbidden $T_B$
vertex.

It remains that $D_A$ too is private. The $A$ end piece assigned
label $B$ contains all of $T_B$ and also meets $T_A$. A path in this
piece between the two sets traverses the $B$ gate for the pair
containing $A$. The $A$ end pieces are disjoint, so the one just
identified as containing both $B$ gates is the one assigned $B$.
By symmetry both $A$ gates belong to the $B$ end piece assigned $A$.

Consider the other $B$ end piece, assigned $U,V$. It avoids both $A$
gates and contains a vertex of $T_B$. In the $A$ construction every
such vertex is an actual contact of $B$ and thus lies in the component
$E_i$ assigned $B$. The only way out of $E_i$ in $R$ is through its
gate. The connected $B$ end piece being considered therefore lies in
$E_i$. In particular all contacts of both private labels $U,V$ lie
there. Yet among private labels $E_i$ contains all contacts of only
the single label paired with $B$. This is a contradiction.

These cases exclude a common fifth row. Finally, if $D_A=B$ for
any path $A$ with an interior, the two-gate theorem supplies at least
three distinct vertices of $B$ touching the gated region through $R$.
At least one is an interior vertex of $B$, forcing its fifth row to
be $R$ as well. This has just been excluded. $\square$

What remains includes a long shore opposite a singleton or an edge.
When both shores have interiors, each fifth row is private to an end
of the opposite path. The proof uses no restriction on the number of
neighbours in the exceptional private bag and no proper-minor colouring.
