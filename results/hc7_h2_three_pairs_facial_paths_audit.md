# Independent audit of the three rooted responses at the H₂ triangle

## Verdict

GREEN for the [three-response theorem and facial-path lemma](hc7_h2_three_pairs_facial_paths.md) at SHA-256 `e379042c3fc650361cc5285f9cc8d9cfecbff628651e0d07991ed9006643c5ed`. I independently reconstructed both arguments on this revision. In a finite simple host with the stated local edges and three rooted responses, exclusion of a seven-clique minor forces nonplanarity of every specified union of paths and trees after adding edge 34. The host may have arbitrary connectivity.

## What each response preserves

Fix one omitted triangle vertex $i$ and its chosen $h_i$. The two bags at $3,4$ are connected and adjacent, so their union supplies the required path. Neither bag can contain a different surviving root. Together with the deletions of $u,i,h_i$, this ensures the path misses all of $A$ and both ends of $56$.

Let $k$ be the surviving end of $56$. For each $j$ in $A-\{i\}$, take an edge from the bag at $k$ to the bag at $j$. If the second endpoint is $j$, the original edge already supplies the contact. Otherwise take the part of a path from that endpoint to $j$ up to its predecessor. Both such additions attach to the bag at $k$ and avoid the path from $3$ to $4$. They also avoid the roots $j$ themselves, which must be free for later use as singletons. Restoring $h_i$ along $56$ now gives a connected subset of the original host seeing both required vertices of $A$. A spanning tree of its image under contraction keeps every contact vertex, including $b$ when the contact is through $5$ or $6$. This construction works separately for either choice of $h_i$ at each index.

## The two faces and the common component

Fix any allowed union $U$ and suppose $34$ is absent from the host. In a spherical embedding of $U+34$, restrict attention to the connected component $W$ containing the new edge. The response paths ensure that $34$ lies on a cycle. Its two sides therefore belong to different faces of $W$. Each incident face has a boundary walk traversing $34$ exactly once. The remainder of that walk joins its endpoints in $U$ and contains a simple path between them even when the walk repeats cutvertices. Choose one such path per face before considering any of the responses.

Given a response path, take the face of $W$ incident with the added edge on the side of the resulting Jordan curve away from $b$. The entire open face is on that side. Every vertex of its boundary walk is on the curve or on the same side as the open face. The residual component at $b$ is wholly in the opposite open side, because reaching the curve in the embedded graph requires a vertex of the deleted path. This remains true if $b$ belongs to another component of $U$. Consequently the fixed path chosen from the walk misses *every vertex* of the residual component. This also handles common boundary segments of the response path and the face.

With three indices and two faces, one fixed path misses the residual components of two distinct indices. Their trees both contain $b$. Their connected union therefore survives in a single component of the full quotient after deleting that fixed path, and their contacts cover $A$. This uses only the avoidance and contact properties specified for the selected paths and trees. No consistency of assignments between different models is needed. If $34$ was already an edge of the host, deleting just its endpoints retains all three trees because every tree avoids its own path with both those endpoints. This argument uses the host edge even if the chosen union omitted it.

## Lift to the host and scope

Expand $b$ in the common component to both endpoints of the actual edge $56$. Every incidence at the contracted vertex lifts to an incidence at one of these endpoints. The expanded component is connected and retains all three contacts. The chosen path avoids $b$, so it uses original edges, whether it follows a face boundary with the added edge removed or consists of the original edge $34$. Cutting one path edge gives adjacent nonempty bags containing $3$ and $4$ respectively. For the single-edge path these bags are the two singletons. They see the expanded component through $35,46$ and each sees $u$ and all of $A$. The expanded component sees $u$ through $5$. The four singletons $A\cup\{u\}$ form a clique, which accounts for all remaining contacts. The seven bags have disjoint vertex sets.

The union with edge 34 added is a subgraph of the augmented quotient, so its nonplanarity implies the claimed nonplanarity of the latter. The theorem leaves open the case where every permitted augmented union is nonplanar. No unresolved assumption or proof gap was found within the stated result. This is a separate internal audit.
