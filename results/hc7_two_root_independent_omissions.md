# Colouring outside the common neighbourhood of two nonadjacent roots

**Status.** Written proof.

**Theorem.** Let $a,b$ be nonadjacent vertices in a finite simple graph
$G$, and put $D=N(a)\cap N(b)$ and $L=G-D$. Suppose $L$ is bipartite.
If $a,b$ lie in the same component of $L$, or every component of $L$
disjoint from $\{a,b\}$ is a singleton, then $G$ is six-colourable or
has a $K_7$ minor. The components containing the roots have unrestricted
orders and root attachments subject to these hypotheses.

**Proof.** Suppose $G$ has no six-colouring. Then $G[D]$ requires at
least five colours, since two fresh colours suffice on $L$. Use the
proved cases of Hadwiger's conjecture through order six whenever taking a
clique minor from a chromatic lower bound below.
[Robertson, Seymour and Thomas](https://doi.org/10.1007/BF01202354)

If an $a$–$b$ path lies in $L$, split it at any edge into two connected
bags containing the respective roots. Both are adjacent to every bag of
a $K_5$ minor in $D$, and the split edge joins them.

Otherwise $a,b$ belong to different components of $L$. Discard the
singleton components containing neither root. Each component $C$ left
in $L-\{a,b\}$ is adjacent to exactly one of $a,b$. All neighbours of
that root in $C$ belong to the same side of its bipartition, by
bipartiteness of the component before the root was removed.

Keep $D$, delete the roots and contract each such $C$ to one vertex
$t_C$, obtaining a minor $F$. The contracted vertices form an independent
set. If $F$ admits a five-colouring, keep it on $D$. In each $C$ use
the colour of $t_C$ on the side containing all the root neighbours, and
a fresh sixth colour on the other side. No neighbour of $C$ in $D$
has the colour of $t_C$. Give both roots and all discarded singletons
the sixth colour. This is a proper colouring of $G$, contrary to hypothesis.

Take a $K_6$ model in $F$. At most one bag misses $D$, since each bag
missing $D$ is a singleton in the independent set of contracted vertices.
Lift each $t_C$ used by the model to its entire connected preimage $C$.
Different bags have disjoint preimages, and the edges witnessing their
contacts lift. If all six bags meet $D$, append $\{a\}$. Otherwise the
unique bag missing $D$ lifts to some $C$. Append the singleton root
adjacent to $C$. It also touches every other bag through $D$. This
gives seven pairwise adjacent bags in the original host. ∎

**Corollary for two omitted colour classes.** Put $J=G-\{a,b\}$. If both
$V(J)\setminus N(a)$ and $V(J)\setminus N(b)$ are independent, then
$G$ is six-colourable or has a $K_7$ minor.

**Proof.** Let $X,Y$ be the neighbours only of $a,b$, respectively, and
$Z$ the vertices of $J$ adjacent to neither. The sets $X\cup Z$ and
$Y\cup Z$ are independent. The graph $L$ is bipartite with parts
$\{a\}\cup Y\cup Z$ and $\{b\}\cup X$. Each vertex of $X\cup Y$
has a root neighbour and every vertex of $Z$ is isolated in $L$. Apply
the theorem. ∎

In particular, consider two six-colourings of $J$, one extending over
$a$ with omitted class $S$ and one extending over $b$ with omitted class
$T$. Adding all edges from $a$ to $V(J)\setminus S$ and from $b$ to
$V(J)\setminus T$ preserves the two individual extensions. If the original
host had no simultaneous extension, the augmented host still has none,
so the corollary gives a $K_7$ minor there. A model using new root edges
requires a separate lift. In an actual seven-chromatic $K_7$-minor-free
host, for **every** nonedge at least one root misses both ends of an
edge in $J$.
