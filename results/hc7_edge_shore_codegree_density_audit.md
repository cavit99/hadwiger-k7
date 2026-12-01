# Independent audit of the edge-codegree density bound

## Verdict

GREEN.

The [written proof](hc7_edge_shore_codegree_density.md) has SHA-256

    0675f41d271ea384eb7e5e32ffc4a7227cd142eee32a49f52ca018a1a9fc7761

I reconstructed both counts and checked the rooted theorem against the primary statement. The conclusions hold at arbitrary order under the stated connectivity and two excluded model hypotheses.

## Prescribed roots and the rank conclusion

Dvořák's Theorem 2 counts all edges on all $j$ vertices of an ordinary five-connected graph with five nominated roots. Equality at $4j-10$ suffices. In a rooted clique model each nominated vertex lies in its own connected bag. Deleting any two distinct poles from the seven-connected host leaves a five-connected graph, since a separator of order at most four there would give a separator of order at most six in the host. Five common neighbours stay in the deletion and can be nominated regardless of adjacency between the poles. [Dvořák, *Extremal function for rooted* $K_5$ *minors*, Theorem 2 and the root definition in Section 1](https://arxiv.org/html/2609.13818v1#S1)

Every resulting bag has an edge to each of the two untouched pole singletons. Adjacent poles supply the twenty-first model edge. For nonadjacent poles, as long as vertices of the connected deletion remain unassigned, an edge joins the union of the five bags to such a vertex. Assigning it to the bag on that edge preserves disjointness and connectedness and all previous adjacencies. This gives the excluded spanning partition of the original graph. Thus every pair of codegree at least five leaves at most $4j-11$ edges, including pairs that do not belong to the chosen deficient shore.

## Minimum degree eight

Let $W$ be the sum of the excesses of degrees over eight and let $i$ indicate pole adjacency. Twice the number of edges in the deletion is $8n+W-2(d(a)+d(b))+2i$. The rooted bound gives at most $8(n-2)-22$. Substituting $d(v)=8+s(v)$ shows that the two pole excesses sum to at least $W/2+3+i$. Two disjoint qualifying pairs would account for more than the total $W$, since all excesses are nonnegative. To check the classification, if $ab$ and $ac$ qualify, the only pair avoiding $a$ and meeting both is $bc$. Once $bc$ qualifies as well, no pair using a vertex outside this triple can meet all three. The classification allows pairs of nonadjacent host vertices.

## Minimum degree nine

For an arbitrary qualifying pair, a common neighbour loses two incident edges on deletion of the poles, an exclusive neighbour loses one, and every other vertex keeps its degree. With $S$ the total degree excess over nine among the remaining vertices, the doubled edge count becomes $7c+8p+9q+S$. The rooted upper bound therefore forces $c\ge q+S+22$. For each outside vertex $v$, all terms in $S$ are nonnegative, giving $S\ge d(v)-9$. Since both poles have at least $c$ neighbours, each exceeds $d(v)$ by at least thirteen. For two different unordered pairs, choose a vertex in each that is absent from the other. Applying the two degree-gap statements would make each of these vertices larger in degree than the other. This proves uniqueness, including for intersecting pairs.

Now fix a qualifying **edge** $xy$. For another vertex $v$, each of its neighbours in $C,P,Q$ contributes two, one, or zero to $k(x,v)+k(y,v)$. Each neighbour among $x,y$ contributes one through the opposite endpoint of the edge. Compared with $d(v)$ the total difference is consequently $d_C(v)-d_Q(v)$. Uniqueness makes each of these two codegrees at most four, since $v$ is outside $xy$. Thus, writing $s(v)=d(v)-9$, the difference identity gives $d_Q(v)-d_C(v)\ge1+s(v)$ at every vertex of the deletion.

Double-count incidences with ends in $Q$ and $C$. Summed over the deletion, the left side is $9q+S_Q-7c-S_C$, with internal edges in either class counted twice. The lower bound sums to $c+p+q+S$. Rearrangement gives $p\le8(q-c)-S+S_Q-S_C\le-176-8S$, using $q-c\le-22-S$ and $S_Q-S_C\le S$. This contradicts the nonnegative size of $P$. The extra pole contribution above uses $xy\in E(G)$, as required in this part.

## Chromatic application and remaining assumptions

If a colour in a five-colouring of $G-\{x,y\}$ is missing from the common neighbours, all neighbours of $x$ of that colour are independent and miss $y$. A sixth colour on this set and on $y$ frees its former colour for $x$ and properly colours the original host. Thus a five-chromatic deletion forces five distinct common neighbours. A minimum rank of $(1,2)$ or $(2,2)$ excludes every spanning singleton-pair model, so the hypotheses of the count apply. It excludes a five-chromatic deletion at minimum degree nine and excludes two disjoint such edges at minimum degree eight.

For a six-chromatic deletion and a six-colouring of $G/xy$, the contracted vertex's colour must still occur in the deletion. Its vertices there form an independent set $I$ avoiding both pole neighbourhoods. For any $z\in Q$, a violation of $d_Q(z)\ge d_C(z)+d(z)-8$ in the edge identity makes $k(x,z)+k(y,z)>8$. The necessary qualifying pair contains $z$ and one pole, so distinct exceptional $z$ would require distinct qualifying pairs. Therefore at most one $z\in Q$ is exceptional. For $z\in I$ all neighbours counted by $d_Q(z)$ belong to $Q-I$. If $Q$ is independent, every one of its vertices violates the lower bound because $d(z)\ge9$. Since $I$ is nonempty, this forces $|Q|=1$.

Write $Q=\{z\}$ under this independent-set assumption. The violation at $z$ uses up the unique qualifying pair, which is $xz$ or $yz$. For any $v\in J-z$ the two pairs $xv,yv$ are distinct from that one. Their codegrees sum to at most eight, whence the edge identity forces $d_Q(v)\ge d(v)-8+d_C(v)\ge1$. The singleton $z$ consequently sees every vertex of $J-z$.

The graph $G-\{x,z\}$ is six-colourable as a proper minor. A five-colouring would give all of $G$ six colours by assigning the same fresh colour to the nonadjacent vertices $x,z$. Its chromatic number is therefore exactly six. The theorem of Robertson, Seymour and Thomas together with the Four Colour Theorem supplies six clique-minor bags in this deletion. Each bag meeting $J-z$ has a neighbour of $z$, so if all six do, $\{z\}$ completes $K_7$. The only vertex available outside $J-z$ in this deletion is $y$. A bag avoiding $J-z$ must then be $\{y\}$, and the other five bags lie in $J-z$, see $z$, and touch $y$ through the clique model. The five bags can grow to span the connected graph $G-\{y,z\}$, including its initially unused vertex $x$. The literal deficient pair is $y,z$, which is nonadjacent by the definition of $Q$. Thus independence of $Q$ contradicts the two model exclusions. Every independent contracted colour class $I$ must miss at least one end of an edge in $Q$, so $I\subsetneq Q$. [Robertson, Seymour and Thomas, primary statement and its consequence for five-colourability](https://collaborate.princeton.edu/en/publications/hadwigers-conjecture-for-ksub6sub-free-graphs/)

The proof makes no transfer of chromatic criticality to a minor. The external rooted theorem is the only non-elementary input to the count. The final application also uses Hadwiger's theorem for six colours in the equivalent form that every six-chromatic graph contains a $K_6$ minor. I found no unresolved inference in the stated result. The general edge-shore cases and $HC_7$ remain open.
