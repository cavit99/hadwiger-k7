# Common-neighbour separators for two vertices of a deficient shore

**Status.** Written proof.

**Theorem.** Let $x,y$ be distinct vertices of a finite simple graph $G$. Suppose $J=G-\{x,y\}$ is five-connected, put $C=N_G(x)\cap N_G(y)$, and assume $J-C$ contains a $K_5$ minor. Each of the following hypotheses suffices to partition $V(J)$ into five connected, pairwise adjacent bags, every one of which has a neighbour of $x$ and a neighbour of $y$.

1. Some $S_0\subseteq C$ disconnects $J$.
2. Some $c\in C$ has at least four neighbours in $C$.

If $xy$ is an edge, adjoining the singleton bags $\{x\}$ and $\{y\}$ gives a $K_7$ model. Otherwise the result is a spanning $K_7^-$ model with those two singleton deficient bags. There is no upper bound on $|C|$ or on component orders.

## Four roots on the side of a clique model

**Lemma.** Let $F$ be a finite graph with five disjoint, connected, pairwise adjacent vertex sets $Q_1,\ldots,Q_5$. A separation $(A,B)$ consists of vertex sets covering $V(F)$ with no edge between $A\setminus B$ and $B\setminus A$. Its order is $|A\cap B|$. At order at most three, call $A$ the *small side* if every $Q_i$ disjoint from the separator lies in $B\setminus A$. Suppose $Y\subseteq V(F)$ is contained in no such small side of order at most three. Then $F$ has a $K_4$ model with its four bags containing four distinct vertices of $Y$, one apiece.

**Proof.** At least two of the five bags avoid a separator of order at most three. Each lies wholly in an open side by connectivity. All lie in the same open side by pairwise adjacency, so exactly one side is small. Every bag meeting the small side must meet the separator, even if it also has vertices on the other side. Choose one edge for each of the ten unordered pairs of bags. A small side of order $j\le3$ contains both ends of at most $\binom j2\le3$ of these ten edges, since it meets at most $j$ bags. Thus three small sides cannot together cover all ten edges, where covering an edge requires both ends in one side.

Call a $k$-element set $X$ free if no small side of order less than $k$ contains it, for $0\le k\le4$. We show that $Y$ contains a free four-element set. It has at least four vertices, since otherwise $(Y,V(F))$ exhibits a small side of order $|Y|$. Start with the empty set. Let $X\subset Y$ be free of order $k<4$ and suppose no element of $Y\setminus X$ extends it. For every $s\in Y\setminus X$ there is a separation of order exactly $k$ with $X\cup\{s\}$ in the small side.

Consider two such order-$k$ separations $(A,B)$ and $(A',B')$ with $X$ in their small sides. Their two corner separations are

\[
 (A\cap A',B\cup B'),\qquad (A\cup A',B\cap B').
\]

They are separations because the original open sides have no cross edge. Their orders add to at most $2k$, by counting the contribution of each vertex to the two separators. If the first corner had order below $k$, its first side would be small. Indeed a whole bag in $B\setminus A$ lies on its second open side and misses its separator. This would put $X$ in a small side of order below $k$. The second corner therefore has order at most $k$. Its first side is small as well. Otherwise $A$, $A'$ and $B\cap B'$ would be three small sides covering every edge of $F$. To see coverage, any edge not contained in $A$ has both ends in $B$, and any edge not contained in $A'$ has both ends in $B'$. This contradicts the count of the ten chosen edges. Since $A\cup A'$ contains $X$, its separation has order exactly $k$. Repeating the union for all $s$ gives a small side of order $k$ containing $Y$. This proves the extension and, after four steps, gives four free roots.

Suppose $F$ has no $K_4$ model rooted at those four vertices. Theorem 15 of Fabila-Monroy and Wood embeds $F$ as a spanning subgraph of one of six graphs with the prescribed roots. In each class, there is a planar graph $H$ containing all four roots. The additional vertices form disjoint cliques $X_T$, one for each triangle $T$ of $H$, with $N(X_T)\setminus X_T\subseteq T$. For classes A, B and C, the displayed starting graphs are planar. In classes E and F the extra degree-two roots can be drawn along the indicated boundary edges of the planar graph. Class D already has all four roots on the boundary of its planar graph. [Fabila-Monroy and Wood, *Rooted* $K_4$-*Minors*, definition of $H^+$ on p. 2, classes A–F and Theorem 15 on pp. 6–7](https://arxiv.org/pdf/1102.3760)

If every $Q_i$ met $H$, the traces $Q_i\cap V(H)$ would give a $K_5$ model in $H$. Indeed, a segment of a bag path through $X_T$ has its two ends in the clique $T$ when it returns to $H$, so the trace remains connected in $H$. For an adjacency realised by an edge inside $X_T$, both traces meet $T$ by connectivity. The same holds when one endpoint belongs to $X_T$ and the other to $T$. The two traces have distinct vertices there and hence are adjacent in $H$. An adjacency with both endpoints in $H$ already belongs to $H$. This contradicts planarity. Thus an entire connected bag lies in one $X_T$. In the separation $(V(F)\setminus X_T,T\cup X_T)$ that bag lies in the second open side. The first side is consequently small, has separator of order three, and contains all four roots in $H$. This contradicts their freeness. ∎

## Completing the five bags in the original graph

**Proof of the theorem.** Fix a $K_5$ model in $J-C$. Under hypothesis 1, its connected union lies in one component of $J-S_0$. Let $E$ be another component of $J-S_0$. Put $S=N_J(E)$, the set of all vertices outside $E$ adjacent to it. Thus $S\subseteq S_0\subseteq C$, every vertex of $S$ has a neighbour in $E$, and $J-S$ still separates $E$ from the five model bags. Five-connectivity gives $|S|\ge5$. Choose one vertex $c\in S$. Let $D$ be the component of $J-S$ containing the five model bags, set $Y=S\setminus\{c\}$, and take $F=J[D\cup Y]$.

If a small side $A$ of a separation $(A,B)$ of $F$ of order at most three contained $Y$, the nonempty open side $B\setminus A$ would lie in $D$. It contains the bags missing $A\cap B$. All its neighbours in $J$ outside itself lie in $(A\cap B)\cup\{c\}$, because $N_J(D)\subseteq S$. Deleting those at most four vertices separates it from $E$, contrary to five-connectivity. The lemma now supplies four disjoint pairwise adjacent connected bags in $F$, each containing a different root in $Y$.

Append $E\cup\{c\}$ as the fifth bag. It is connected because $c\in N_J(E)$, and is disjoint from all four rooted bags since $c$ was reserved and $E\cap V(F)=\varnothing$. Each of the four roots has a neighbour in $E$. The roots and $c$ are all in $C$, so all five bags touch both $x$ and $y$.

Under hypothesis 2, choose four distinct neighbours of $c$ in $C$ and nominate them as $Y$ in $F=J-c$. This graph is four-connected and still contains the fixed $K_5$ model in $J-C$. A small side of order at most three in $F$ has empty open side by four-connectivity, since the opposite open side contains at least two whole model bags. It contains at most three vertices and cannot contain $Y$. The lemma supplies a $K_4$ model rooted at the four nominated vertices. Append $\{c\}$ as the fifth bag. Its four edges to the roots supply the contacts with the other bags, and all five bags contain a common neighbour of $x,y$.

In either case, repeatedly add an unused vertex of $J$ to a bag containing one of its neighbours. Connectedness ensures that a choice exists until the five bags span $J$. Enlargement preserves the contacts with both poles and with all other bags. The resulting seven bags have exactly the claimed adjacencies between distinct bags. ∎

**Corollary for every pair on a nonsingleton shore.** Let $G$ be seven-connected and $K_7$-minor-free, and let a spanning $K_7^-$ model minimize the lexicographically sorted orders of its deficient shores. Choose any two distinct vertices $x,y$ on the same nonsingleton deficient shore $A$, and again write $J=G-\{x,y\}$ and $C=N_G(x)\cap N_G(y)$. Then $J-S_0$ is connected for every $S_0\subseteq C$. The induced graph $G[C]$ has maximum degree at most three, contains no $K_4$ minor, and is three-colourable.

**Proof.** The shore $A$ is an induced path. Choose two rows private to each of its two ends. Each of the four chosen rows has contacts with exactly one vertex of $A$, so none contains a common neighbour of $x,y$. The opposite shore is anticomplete to $A$. These five bags give a $K_5$ model in $J-C$. Removing $x,y$ leaves a five-connected graph. If either hypothesis of the theorem held, an adjacent pair $x,y$ would yield a $K_7$ minor. A nonadjacent pair would yield a spanning model with sorted pair $(1,1)$ in $G$, strictly below the chosen pair because $|A|\ge2$. This gives the connectedness assertion and the bound on degrees in $G[C]$. [Minimum spanning-model theorem](../results/hc7_spanning_deficient_shores.md)

Let $D=V(J)\setminus C$. It is nonempty since it contains the original five bags, and $J[D]$ is connected by the case $S_0=C$. Taking $S_0=C\setminus\{c\}$ shows that every $c\in C$ has a neighbour in $D$. Each of $x,y$ also has a neighbour in $D$. An endpoint of $A$ has a neighbour in one of its private rows, which misses the other chosen vertex. For an interior vertex, at least one of its two path neighbours is distinct from and nonadjacent to the other chosen vertex, as $A$ is an induced path. Thus it too has a neighbour in $D$.

If $G[C]$ contained a $K_4$ minor, its four bags would each see $D$ and both $x,y$. Add $D$ as a fifth bag. All five are connected and pairwise adjacent, and all touch both poles. Grow them to span $J$ as above. This again gives a $K_7$ model or a strict decrease of the sorted pair. Hence $G[C]$ has no $K_4$ minor. In particular it has no $K_4$ component, so Brooks' theorem gives a three-colouring of its subcubic components, including odd cycles. ∎

These constraints apply to all pairs on either nonsingleton deficient path. They leave open whether such a path can always be eliminated in a minimum counterexample.
