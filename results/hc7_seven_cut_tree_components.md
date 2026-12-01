# Tree components behind a seven-vertex cut

**Status.** Written proof with a computer-assisted finite lemma.

**Theorem.** Let $G$ be a finite simple seven-connected graph whose proper minors are six-colourable. Suppose $T$ is a seven-vertex cut and some component $C$ of $G-T$ is a tree of order at least two. Then $G$ is six-colourable or has a $K_7$ minor.

In particular, for any two nonadjacent vertices of a minimum counterexample to $HC_7$, every component behind a five-vertex cut of their deletion is a singleton or contains a cycle.

## Lifting the boundary colours

Every component of $G-T$ has a neighbour at every vertex of $T$, since any missed contact would leave a cut of size at most six. Fix a component $D$ different from $C$. The order-two case of the theorem, including an adjacent pair with identical neighbours in $T$, follows from [the seven-cut theorem, Theorem 1](hc7_seven_cut_components.md). Assume $|C|\ge3$ and $G$ is not six-colourable.

We use the following colouring operation. Suppose several disjoint independent subsets of $T$ are contained in pairwise disjoint connected sets in $C\cup T$, each of which meets $T$ exactly in its specified subset. Contract each connected set, with at least one genuine contraction. In a six-colouring of the resulting proper minor, give each boundary vertex the colour of its image and keep the colours on all vertices outside $C\cup T$. This colours $G-C$: the original edges within a contracted boundary block are absent and every other required inequality survives in the minor. If the identified blocks leave at most four colours on $T$, the two other colours properly colour the tree $C$.

A degree-seven vertex has no independent triple in its neighbourhood. Indeed, contract it together with such a triple. On deleting the vertex again, a six-colouring of the minor gives the triple one colour, so its seven neighbours use at most five colours. An unused colour restores the vertex.

## A boundary containing an independent triple

Choose an independent triple $U\subset T$ and put $W=T-U$. Every leaf of $C$ sees all of $W$. It has only one neighbour in $C$, hence misses at most one vertex of $T$. If it misses one, it has degree seven, and the preceding observation forces the missed vertex to lie in $U$.

If $W$ is a clique, split the tree at an edge of the path between two leaves. The two pieces are adjacent, connected and each sees every vertex of $W$. Some $t\in U$ sees both leaves because they miss at most two vertices in total. Use the four singleton bags in $W$, the two tree pieces and $D\cup\{t\}$. The last bag sees $W$ through $D$ and both tree pieces through $t$. These are seven clique-minor bags.

Otherwise let $P$ be an independent pair in $W$. If a leaf $l$ can be removed while every vertex of $U$ still sees $C-l$, contract $P\cup\{l\}$ and $U\cup(C-l)$. These two connected sets force a triple and a disjoint pair to be monochromatic, leaving at most four colours on $T$.

In the remaining case each leaf is the sole neighbour in $C$ of a different member of $U$. A third leaf would miss the private vertices of the first two, which is impossible. Thus $C$ is a path with ends private to $p,q\in U$, respectively. The third vertex of $U$ sees both ends, since each end already misses the opposite private vertex. Consequently $U$ together with the two ends is connected. Every interior vertex misses $p,q$ and has just two path neighbours, so it sees all five vertices of $T-\{p,q\}$ by minimum degree seven. Add any one interior vertex to $P$ and use these two disjoint connected sets in the colouring operation. This includes the three-vertex path.

## A boundary of independence number at most two

**Finite lemma.** Let $T$ induce any graph on seven vertices with independence number at most two. Add vertices $x_1,x_2,x_3,z$. The $x_i$ form a path in this order, and $z$ sees all of $T$ and none of the path. The path ends each miss at most one vertex of $T$, the middle misses at most two, and every boundary vertex sees the path. Then this eleven-vertex graph has a $K_7$ model, or there are three disjoint nonedges of $T$ whose respective pairs of endpoints are both adjacent to $x_1,x_2,x_3$.

**Proof of the finite lemma.** We may enlarge the missing-neighbour sets to sizes $1,2,1$ while preserving their empty intersection. If either end has no missing vertex, choose its new one different from the other end's choice. For distinct end choices any extension of the middle set works. For equal end choices the given middle set avoids their common vertex and can be extended while still avoiding it. Both conclusions lift when deleted incidences are restored.

Starting boundary graphs are all edge-minimal graphs on $T$ with independence number at most two. Their complements are precisely the maximal triangle-free graphs on seven labelled vertices. Generate these by deciding each edge in turn, rejecting an addition with a common neighbour and retaining final graphs in which each missing edge has a common neighbour. Reducing by all vertex permutations gives six initial boundary graphs. For each one take all middle pairs and unordered endpoint choices with empty three-way intersection. Reversal of the path accounts for the unordered choice.

At every boundary the [finite verifier](../active/hc7_seven_cut_tree_verify.py) checks a positive witness. Seven disjoint connected bags with all 21 contacts work on every supergraph of this boundary. Three disjoint nonedges seen by the indicated path vertices work on every supergraph that keeps those nonedges. For this latter witness verify also the three children obtained by adding each of the three edges in turn. Every supergraph that loses the witness contains one such child. Adding a boundary edge strictly decreases the number of missing boundary edges, so induction covers every supergraph of every initial boundary. The decision to try a pair allocation after a bag search needs no certificate of minor exclusion.

Run `uv run python3 active/hc7_seven_cut_tree_verify.py`. Of the 1,743 labelled minimal boundaries there are six up to isomorphism. Across 3,276 initial attachment and boundary cases the verifier checks 3,514 clique models and 119 pair allocations with all their children covered, and prints `PASS`. ∎

**Completion of the theorem.** Choose two leaves of $C$ as singleton end pieces and let the remaining vertices form the middle piece. They induce a connected nonempty subtree adjacent to both leaves. If the original tree has another leaf, the middle piece sees at least six terminals through it. Otherwise the original tree is a path, and an interior vertex sees at least five terminals. The two end pieces each see at least six, and the three pieces together see all of $T$.

Contract the three pieces separately and contract $D$ to $z$, deleting any other components. The finite lemma applies to this minor. A clique model lifts by putting each contracted piece back into its unique owning bag. For a pair allocation, in the original graph merge each allotted pair together with its entire tree piece. The three connected sets are disjoint, and the seven terminals now use at most four colours. The colouring operation restores $C$. For the core corollary, adjoining both deleted vertices to a five-cut gives a seven-cut with precisely the same components. ∎
