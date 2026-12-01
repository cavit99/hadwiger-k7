# Two adjacent roots over a complete join

**Status.** Written proof.

**Theorem.** Let $G$ be a finite simple three-connected graph, let $xy$ be an edge, and put $J=G-\{x,y\}$. Suppose $\chi(J)\le6$ and the complement of $J$ is disconnected. Then at least one of the following holds.

1. $G$ has a proper six-colouring.
2. $G$ has a $K_7$ minor.
3. $G$ has a spanning $K_7^-$ model whose two deficient bags are singletons.

The edge $xy$ can be chosen anywhere in $G$. In the third outcome the deficient vertices can differ from $x,y$.

We use Hadwiger's theorem through order six: a graph of chromatic number at least $k$ contains a $K_k$ minor for $1\le k\le6$. We also use Holroyd's theorem for $k\le3$ and Martinsson–Steiner's Theorem 1.3 for $k=4$. In a $k$-chromatic graph, if a vertex set meets all $k$ colours in every proper $k$-colouring, then it meets every bag of some $K_k$ model. We call such a vertex set *colourful*. [Robertson, Seymour and Thomas](https://doi.org/10.1007/BF01202354) · [Martinsson and Steiner, definition and Theorem 1.3, pp. 1–2](https://arxiv.org/pdf/2209.00594)

**Spanning observation.** Suppose nonadjacent vertices $u,v$ both touch each of five disjoint, connected, pairwise adjacent bags in $G-\{u,v\}$. Since $G-\{u,v\}$ is connected, the five bags can grow to span it by successively adding a neighbouring unused vertex. All required contacts remain. This proves outcome 3, with $u,v$ kept as singletons. Three-connectivity is used only here.

**Proof.** Write $J=P\vee H$, a complete join of two nonempty induced subgraphs, obtained by grouping the components of its complement into two nonempty parts. Write $p=\chi(P)$ and $q=\chi(H)$. The factor palettes in an optimal colouring of $J$ are disjoint and $p+q=\chi(J)$. Assume henceforth that $G$ is not six-colourable and has no $K_7$ minor. If $\chi(J)\le4$, assigning two fresh colours to $x,y$ would extend the colouring. We consider the two remaining chromatic numbers.

### Five colours on the join

Suppose $\chi(J)=5$. In every five-colouring of $J$, the common neighbours $C=N_G(x)\cap N_G(y)$ see all five colours. Otherwise take a missing colour $i$ on $C$, recolour all colour-$i$ neighbours of $x$ with a fresh sixth colour, and give $x$ colour $i$ and $y$ the sixth colour. The recoloured vertices were independent and none is adjacent to $y$, so the colouring is proper. This is the [common-neighbour saturation argument](../results/hc7_double_critical_edge_rooted_fan.md).

Every optimal colouring of either factor combines with any optimal colouring of the other. Hence $C\cap V(P)$ is colourful in $P$, and $C\cap V(H)$ is colourful in $H$. Since $p,q\le4$, the colourful-set theorem gives $p$ clique-minor bags in $P$ and $q$ in $H$, each containing a vertex of $C$. They combine to five pairwise adjacent bags which all touch both $x$ and $y$. The singleton bags $\{x\},\{y\}$ complete a $K_7$ model. We may therefore assume $p+q=6$.

### The factor which admits both roots

A factor $F$ *admits* $r\in\{x,y\}$ if some optimal colouring of $F$ extends to $r$ in the same palette. If $F$ does not admit $r$, its neighbours in $F$ see every colour in every optimal factor colouring, and $\chi(G[V(F)\cup\{r\}])=\chi(F)+1$.

Whenever $F$ fails to admit $r$, choose a $K_{\chi(F)+1}$ model in $G[V(F)\cup\{r\}]$, using $\chi(F)+1\le6$. If all its bags meet $F$, add an ordinary clique minor of order equal to the other factor's chromatic number in that other factor. Cross edges between factors give a $K_7$ model. In the remaining case the chosen model includes the singleton $\{r\}$ and its other $\chi(F)$ bags are wholly in $F$, pairwise adjacent, and all touch $r$. We will use these latter bags several times.

If neither factor admitted $r$, their six resulting ordinary bags and $\{r\}$ would give $K_7$. If different factors admitted the respective roots, optimal witnessing colourings in disjoint palettes would colour $G$, including the edge $xy$. Thus, after interchanging the factor names if needed, $P$ admits both roots and $H$ admits neither. Write $P^+=G[V(P)\cup\{x,y\}]$ and $L=G[V(H)\cup\{x,y\}]$.

If $P^+$ were $p$-colourable, combining it with an optimal colouring of $H$ would colour $G$. Hence $P^+$ contains a $K_{p+1}$ model. If every bag meets $P$, adding $q$ ordinary clique bags in $H$ gives $K_7$. If exactly one bag misses $P$, choose a root $r$ in that bag. It can contain either one root or both. The $q$ ordinary bags in $H$ that touch $r$ are adjacent to this bag. They are also adjacent through the join to each of the other $p$ bags, giving $K_7$. In the remaining case the two bags missing $P$ are the two distinct singletons $\{x\},\{y\}$. The other $p-1$ bags are wholly in $P$, form a clique model there, and each touches both roots. In particular, $q$ clique bags wholly in $H$ touching both roots would now give $K_7$.

If $p=1$, any vertex $s$ of $P$ is nonadjacent to both roots: each root must be able to take the sole factor colour. Choose either root $r$. The $q=5$ ordinary bags in $H$ touching $r$ also touch $s$ by the join. The spanning observation gives outcome 3 with $r,s$. Henceforth $p\ge2$ and $q\le4$.

### At most three colours on the other factor

We have $\chi(L)\ge q+1$, since $H$ fails to admit $x$. First suppose $\chi(L)\ge q+2$. Here $q+2\le6$, so take a $K_{q+2}$ model in $L$. If at most one of its bags misses $H$, take $q+1$ bags meeting $H$ and append $p$ ordinary clique bags in $P$, giving $K_7$. If two bags miss $H$, they are exactly $\{x\},\{y\}$. Thus the other $q$ bags are wholly in $H$ and touch both roots. Together with the $p-1$ bags in $P$ and the two singletons they give $K_7$.

Consequently $\chi(L)=q+1$. The set $V(H)$ is colourful in $L$: if a $(q+1)$-colouring used only $q$ colours on $H$, each root would see all those colours in $H$, forcing both adjacent roots to use the one remaining colour. For $q\le3$ the colourful-set theorem in $L$ gives $q+1$ clique bags all meeting $H$. The join with $p$ ordinary bags in $P$ gives $K_7$. This leaves exactly $p=2$, $q=4$ and $\chi(L)=5$.

### A bipartite factor and a four-chromatic factor

For each root $r$, a witnessing two-colouring of $P$ places all its neighbours in $P$ in just one colour class, or it has no neighbours there. If $r$ has a neighbour $w$ of positive degree in $P$, choose an adjacent vertex $s$ of $w$ in $P$. Then $s$ is nonadjacent to $r$. Use the four ordinary clique bags in $H$ touching $r$, and append $\{w\}$. The join supplies all its contacts with $H$, and the five bags all see $r$ and $s$. The spanning observation applies. If $r$ has at least two distinct neighbours $s_1,s_2$ in $P$, they are nonadjacent to one another. Both are complete to $H$ and adjacent to $r$. Therefore they both touch all bags of any $K_5$ model in $G[V(H)\cup\{r\}]$, and again the spanning observation applies.

It remains that each root has at most one neighbour in $P$, and each such neighbour is isolated in $P$. Unless the two neighbours coincide, $P^+$ is bipartite. Its components containing edges of $P$ keep their bipartite colourings; the edge $xy$ with at most one distinct isolated neighbour of $P$ attached at each end is a tree. This would colour $P^+$ with $p=2$ colours, a case already excluded. Thus $x$ and $y$ share exactly one neighbour $t$ in $P$, isolated there. Choose any edge $uv$ of $P$, which exists because $p=2$. Both $u,v$ are anticomplete to $\{x,y,t\}$ and complete to $H$.

The graph induced by $V(L)\cup\{v\}$ has chromatic number at least six. Indeed, in a five-colouring its restriction to $L$ would use all five colours on $H$, whereas $v$ is complete to $H$. Take a $K_6$ model in this induced graph. If at most one bag misses $H$, retain five bags meeting $H$. All touch both $u$ and $t$ by the join, and $u,t$ are nonadjacent. The spanning observation gives outcome 3. Otherwise the bags disjoint from $H$ lie in $\{v,x,y\}$, where $v$ is isolated and $xy$ is the only edge. The only two disjoint connected subsets of these three vertices that are adjacent to one another are $\{x\}$ and $\{y\}$. Hence the four remaining bags all meet $H$ and all touch both $x,y$. Appending $\{t\}$ to the six bags gives $K_7$, since $t$ sees $x,y$ and every vertex in $H$. This finishes the proof. ∎

**Global corollary.** Let $G$ be a minimum counterexample to Hadwiger's conjecture at seven, chosen first by order and then by number of edges. Then either $G$ has a spanning $K_7^-$ model with two singleton deficient bags, or the complement of $G$ is three-connected.

**Proof.** The critical host is seven-connected, has order at least seven, and every proper minor is six-colourable. These are the minimum-host properties used here. If deleting two distinct vertices $x,y$ disconnects the complement, then $\overline{G-\{x,y\}}$ is disconnected. For adjacent $x,y$ the theorem gives the model. For nonadjacent $x,y$, five colours on $G-\{x,y\}$ would extend to $G$ by giving both the same fresh colour. Its chromatic number is therefore six, and the nonadjacent-root theorem gives a six-colouring or a $K_7$ minor, both impossible in this host. Finally, a cut of size zero or one in the complement could be extended to a two-vertex deletion by retaining a witness vertex in each of two different components. Thus in the absence of the singleton model the complement is three-connected. If a previously chosen spanning model had a nonsingleton deficient bag, the new sorted pair $(1,1)$ is strictly smaller. [Minimum-host properties and sorted rank](../results/hc7_spanning_deficient_shores.md) · [Nonadjacent-root theorem](../results/hc7_two_root_join_reduction.md) ∎

At rank $(1,1)$ the two singleton vertices still require a $K_7$ construction or a six-colouring of the host. The corollary gives no contradiction from their existence alone.
