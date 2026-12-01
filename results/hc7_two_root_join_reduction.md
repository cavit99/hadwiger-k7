# Two nonadjacent roots over a complete join

**Status.** Written proof. The only external input is Hadwiger's theorem through order six. For each $1\le t\le6$, a graph of chromatic number at least $t$ has a $K_t$ minor. The order-six case is due to [Robertson, Seymour and Thomas](https://doi.org/10.1007/BF01202354).

**Theorem.** Let $a,b$ be nonadjacent vertices of a finite simple graph $G$. Suppose $J=G-\{a,b\}$ has chromatic number six and its complement is disconnected. Then $G$ has a proper six-colouring or contains a $K_7$ minor. Both root neighbourhoods are arbitrary.

**Proof.** Partition $J$ into nonempty induced graphs $H,F$ with every possible edge between them. Write $p=\chi(H)$ and $q=\chi(F)$. The complete join gives $p+q=6$, so $p,q,p+1,q+1\le6$. In particular $H$ has a $K_p$ minor and $F$ a $K_q$ minor. If either side alone has a clique minor one larger than this, combining it with the other side's minor gives seven disjoint, pairwise adjacent connected bags. Hence assume neither side has the larger minor.

For $t\in\{a,b\}$, say that a side *admits* $t$ if some optimal colouring of that side extends to $t$ using the same palette. Equivalently, some colour class in that colouring misses $N_G(t)$. If neither side admits $t$, then $G[V(H)\cup\{t\}]$ has chromatic number $p+1$ and $G[V(F)\cup\{t\}]$ has chromatic number $q+1$. Take corresponding clique minor models by the order-six theorem and its lower-order cases. Each model uses $t$, since the larger minor is absent from the side alone. Unite the two bags containing $t$. They intersect at $t$, so the new bag is connected and retains every old contact. The other $p+q$ bags are disjoint and every bag from $H$ sees every bag from $F$. This gives a $K_7$ minor.

We can therefore assume that each root is admitted by at least one side. If different sides admit the two roots, take witnessing optimal colourings of those sides with disjoint palettes. Extend each root in its own palette to obtain a proper six-colouring of $G$. This leaves only the case in which both roots are admitted solely by the same side, say $H$.

If $G[V(H)\cup\{a,b\}]$ has a $p$-colouring, combine it with an optimal colouring of $F$ in a disjoint palette. Otherwise that induced graph has a $K_{p+1}$ model. A bag of this model disjoint from $H$ is a singleton root by connectivity. At most one such bag occurs because $a,b$ are nonadjacent. If all bags meet $H$, add the $q$ bags of a $K_q$ model in $F$, obtaining a $K_7$ model.

In the remaining case let $\{t\}$ be the singleton root bag. The side $F$ does not admit $t$, so $G[V(F)\cup\{t\}]$ has a $K_{q+1}$ model. It uses $t$, by the initial assumption on $F$. Replace $\{t\}$ by the bag containing $t$ in this model and add its other $q$ bags. The enlarged bag retains its contacts in the first model and sees all the new bags in the second. Each other old bag meets $H$, so it sees every new bag in $F$. The only vertex shared by the models is $t$. This constructs all seven bags in $G$. ∎

**Corollary.** If $G$ is a minimum counterexample to $HC_7$, deleting the ends of any edge of the complement leaves the complement connected.

Indeed, for any nonadjacent $a,b$, the proper minor $G-\{a,b\}$ is six-colourable. Five colours there would extend to $G$ by one fresh colour on both roots. Its chromatic number is thus exactly six, and the theorem applies. In particular, this excludes every singleton-shore model whose six-chromatic core is a nontrivial complete join, at arbitrary order and for every choice of its five row bags.
