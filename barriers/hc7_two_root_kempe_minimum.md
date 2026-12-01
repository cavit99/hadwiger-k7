# A global minimum of one marked neighbour with all five two-colour paths

**Status.** Explicit counterexample to extracting a complete minor or decreasing the marked-neighbour count from the simultaneous locks below. The colouring counts and connectivity checks are computer-assisted finite results on one graph.

**Claim refuted.** Let a seven-connected graph have two singleton deficient bags $a,b$ of a spanning $K_7^-$ model. Write $J=G-\{a,b\}$. Over all pairs consisting of a six-colouring $\varphi$ of $J$ and a colour $f$ missing at $a$, minimize $|N(b)\cap\varphi^{-1}(f)|$. Even after also maximizing the size of the omitted colour class among the minimizers, a minimum of one, the ten locks avoiding $f$, both locks involving $f$ for each other colour, and five two-colour $a$–$b$ paths in that *same* minimizing colouring need not give a $K_7$ minor. No sequence of changes decreases this count while ending with a colour missing at $a$. A simultaneous extension with *different* root colours can nevertheless exist.

## The graph and its two roots

Start with the following 21-vertex plane graph $D$. Its labels are $0,\ldots,21$ except 16. The right column gives all neighbours of a vertex with a higher label. Omitted rows are empty.

| Vertex | Higher neighbours | Vertex | Higher neighbours |
|---|---|---|---|
| 0 | 1,2,5,9,11,20 | 9 | 10,20 |
| 1 | 2,11,21 | 10 | 19 |
| 2 | 6,7,20 | 11 | 15,21 |
| 3 | 4,7,8,9,10,12,20 | 12 | 13 |
| 4 | 8,10,14,19 | 13 | 14,18 |
| 5 | 9,10,11,15,18,19 | 14 | 18,19 |
| 6 | 7,12,13,17,18 | 15 | 17,18,21 |
| 7 | 12,20 | 17 | 18,21 |
| 8 | 12,13,14 | 18 | 19 |

Put $L=(6,17,21,1,2)$, $U=(22,23,24,25,26)$ and $V=(27,28,29,30,31)$. Add the cycles $U,V$. With subscripts modulo five, join $L_i$ to $U_i,U_{i-1}$, join $U_i$ to $V_i,V_{i-1}$, and join vertex 16 to every vertex of $V$. Call this planar graph $P$. Add adjacent vertices 32 and 33, complete to $P$ except for $\{22,23\}$ and $\{24,25\}$ respectively, to form $G$.

Take $a=18$ and $b=3$. The graph $G$ has 34 vertices and 151 edges. The connectivities of $P,G,J$ are respectively 5, 7 and 6. Five disjoint, connected, pairwise adjacent bags touching both roots are
\[
 \{5,9,10\},\quad\{4,8,13\},\quad\{2,6,20\},\quad\{32\},\quad\{33\}.
\]
They extend to a partition of the connected $J$ by absorbing adjacent unused vertices. A $K_7$ model in $G$ would leave five pairwise adjacent bags entirely in $P$, contradicting planarity. Every minor is six-colourable by deleting the at most two bags containing the added vertices, four-colouring the planar remainder and giving those two bags fresh colours.

For every independent $I\subseteq V(J)$, the complement of $J-I$ is connected. Indeed, $P-\{a,b\}$ has a matching of size 15 and maximum degree seven. After deleting $I$ at least 15 planar vertices survive. A nontrivial join of maximum degree seven has at most 14 vertices, since each of two mutually complete parts has size at most seven. Thus the surviving planar vertices are connected in the complement. Each surviving added vertex retains a complement neighbour since its two missed vertices form an edge of $J$.

## The extremal colouring

Use colours 0 through 5 and take $f=1$. In increasing label order starting at zero, the witness on $J$ is

```text
2 0 1 – 0 0 3 0 3 1 2 1 2 0 2 2 2 0 – 3 3 3 1 2 1 3 2 0 3 0 1 3 4 5
```

The dashes denote the deleted roots. Write $S=\varphi^{-1}(f)$ and $H=J-S$. The only colour missing at $a$ is $f$, and $z=9$ is its sole representative at $b$. In every six-colouring of $G$, vertices 32 and 33 use distinct colours absent from $D$. The remaining four colours on $D$ give 284 possible partitions up to colour permutation, all separating $a$ from $b$. A count of zero at the two roots of $J$ would extend by giving both roots the same colour, contradicting that enumeration. This proves global minimality over both the colouring and the omitted colour.

Among those minimizers the same witness maximizes $|S|$. The set $Q$ of vertices of $J$ adjacent to neither $a$ nor $b$ has 16 vertices and independence number five, as can be checked on its 8,008 six-subsets. Every omitted class meeting $N(b)$ just once has all its remaining vertices in $Q$, so its size is at most six. The displayed class is $S=\{2,9,11,22,24,30\}$.

The graph $D-\{a,b\}$ is not three-colourable. Joining it to vertices 32 and 33 inside $J$ shows $\chi(J)=6$, and deleting its colour class $S$ leaves $\chi(H)=5$. The graph $D-(S\cup\{a\})$ also has no three-colouring. Since both apices remain, $H+b$ requires six colours, so $N(b)\cap V(H)$ sees all five colours in every five-colouring of $H$. The complement of $H+b$ is connected.

For each distinct $c,d\ne f$ there is a $(c,d)$-component of $J$ containing neighbours of $b$ of both colours. For each $c\ne f$, write $A_c=N(a)\cap\varphi^{-1}(c)$ and $B_c=N(b)\cap\varphi^{-1}(c)$. In $J[\varphi^{-1}(\{f,c\})]$ both of the following hold.

- The component of $z$ meets $A_c$, giving an $a$–$b$ path in these two colours, with the root edges appended.
- Some component meets both $B_c$ and $A_c\cup\{z\}$.

These are the two locks for each of the five colours, with the first always realized by contact at $a$. For this colouring, switching *any subcollection* of the components of a single colour pair always leaves at least one root seeing all six colours.

Two successive single-component exchanges suffice. First switch 2 and 3 on $\{0,20\}$, then switch 1 and 3 on $\{8\}$. Colour 1 remains missing at $a$ at both steps. Now 3 is missing at $b$, so $a=1$, $b=3$ completes the colouring. This example therefore separates global minimization of the marked count from the existence of a joint extension. It leaves open the case where every joint extension is forbidden by seven-chromaticity.

## Verification

Run `uv run python3 active/hc7_two_root_kempe_minimum_verify.py`. The [verifier](../active/hc7_two_root_kempe_minimum_verify.py) checks all contacts, both exchanges, every one-pair component orientation, the connectivities and the required planar colouring counts. For each vertex in a fixed order it tries every legal colour already used and one new colour up to the palette limit. This enumerates each colour partition exactly once.
