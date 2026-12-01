# Three rooted responses at the triangle of the degree-seven neighbourhood H₂

**Status.** Written proof. The theorem has no bound on the order of the host.

**Theorem.** Let $G$ be a finite simple graph with a vertex $u$ whose seven neighbours are $A\cup\{3,4,5,6\}$, where $A=\{0,1,2\}$. Suppose $A$ is a clique, both $3$ and $4$ are complete to $A$, and $35,56,64$ are edges. For each $i\in A$, suppose there is a choice $h_i\in\{5,6\}$ such that $G-\{u,i,h_i\}$ contains a $K_5$ minor rooted at the other five neighbours of $u$. The choices of $h_i$ and of the five bags may depend on $i$.

Let $R$ be obtained from $G-(A\cup\{u\})$ by contracting $56$ to $b$ and suppressing loops and parallel edges. Then $G$ contains a $K_7$ minor or $R+34$ is nonplanar. Here $R+34$ means that the edge is added if absent. In the exact neighbourhood $H_2$ each $i\in A$ has only $5,6$ as nonneighbours, so coverage of those three vertices supplies the hypotheses.

More precisely, the models give three $3$–$4$ paths $P_i$ in $R-b$ and three trees $L_i$ in $R$, where $L_i$ contains $b$, misses $P_i$ and has contacts with both members of $A-\{i\}$ in the original graph. For **every** choice of paths and trees with these properties, let $U$ be their union, using just their edges. If $G$ has no $K_7$ minor, $U+34$ is nonplanar. Thus the three responses already witness the required nonplanarity together, even when their union has cutvertices or is disconnected.

### Two facial paths

**Lemma.** Let $R$ be a finite simple graph with distinct nonadjacent vertices $s,t$ and a third vertex $b$. Suppose $R+st$ is planar and $R-b$ contains an $s$–$t$ path. There are two fixed $s$–$t$ paths in $R$ with the following property. For every $s$–$t$ path $P$ in $R-b$, the component of $b$ in $R-V(P)$ is disjoint from at least one of the two fixed paths. In particular it is contained in the component of $b$ after deleting that fixed path.

**Proof.** Embed $R+st$ in the sphere. In the connected component containing $st$, that edge lies on a cycle and has two different incident faces. Walk the boundary of each of these faces starting along $st$. Each walk uses $st$ just once, since the other edge side belongs to a different face. The rest of each walk contains a simple $s$–$t$ path in $R$. Fix one from each walk. For any $P$ as in the statement, $P+st$ is a Jordan curve. The component containing $b$ after deleting $P$ lies entirely in one open side, since it misses every vertex of $P$ and the interior of the added edge. At an interior point of $st$, the two incident faces of the embedded component are on opposite sides of the curve. The open face on the other side is connected and disjoint from the curve, so its boundary is in the closure of that other side. Its fixed path misses the component of $b$. This reasoning also applies when $b$ belongs to another connected component of $R$. ∎

### From three models to seven bags

**Proof of the theorem.** Put $C=V(G)-N[u]$. For a vertex set $D$ of $R$ containing $b$, write $D^*$ for its preimage in $G[C\cup\{3,4,5,6\}]$, with both $5,6$ replacing $b$. A connected $D$ has connected preimage because $56$ is an edge. Its contacts with $A$ are the vertices of $A$ with a neighbour in $D^*$.

Fix $i\in A$ and write $k$ for the member of $\{5,6\}$ different from $h_i$. In the model for $i,h_i$, take a $3$–$4$ path inside the two adjacent bags rooted at $3,4$. It misses $A$ and both $5,6$, since $i,h_i$ were deleted and the other three roots own separate bags. It therefore gives a path $P_i$ of $R-b$. The bag at $k$ touches each of the two bags at $j\in A-\{i\}$. In each such bag follow a path from its contact endpoint to $j$. Adjoin to the bag at $k$ every vertex of that path except $j$. The resulting connected set contains $k$, touches both $j$'s and misses $P_i$ and all of $A$. Adjoin $h_i$ along $56$ and contract that edge. A spanning tree of the resulting connected subgraph gives $L_i$. This argument uses only one rooted model at a time.

If some $3$–$4$ path $P$ avoiding $b$ leaves a component $D$ at $b$ with all three contacts, take the three singleton bags of $A$, the singleton $u$, the bag $D^*$, and the two nonempty pieces of $P$ obtained by cutting one path edge. The pieces are adjacent at that edge and respectively contain $3,4$. Each sees all of $A$ and $u$ at its root, and sees $D^*$ through $35$ or $46$. The bag $D^*$ sees $u$ at $5$ and touches $A$ by construction. These seven bags are disjoint and all their edges of contact belong to $G$.

Choose any paths and trees as in the statement and form $U$. If $34$ is already an edge of $G$, use that edge as $P$. Deleting its two vertices leaves all three trees intact. Their union is connected at $b$ and has every contact.

Otherwise suppose $U+34$ is planar. Apply the lemma in $U$ with $s=3,t=4$. Assign each $P_i$ to a fixed facial path disjoint from its residual component at $b$, which contains $L_i$. Some fixed path is assigned two distinct indices $i,j$. It avoids $b$, and the component of $b$ after deleting it contains both trees. Its contacts include $(A-\{i\})\cup(A-\{j\})=A$. This path and component also lie in $R$, so the seven bags above give the required minor. Finally $U+34$ is a subgraph of $R+34$, proving the first assertion as well. ∎
