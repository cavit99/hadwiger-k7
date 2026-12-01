# Independent audit of the adjacent-root join reduction

## Verdict

GREEN.

I reconstructed the join alternatives independently, then compared every
case of the [pinned proof](hc7_adjacent_root_join_reduction.md). Its
SHA-256 is

    df8f04a29da27f0497fcde3ea0b5cd77bd07561f91f72c18084bbb31529ca582

The three-way theorem holds for the stated finite three-connected host.
Its proof uses proper-minor six-colourability only in the subsequent
application to a minimum counterexample.

## Five colours and the external inputs

Grouping complement components produces a join of two nonempty induced
factors, with disjoint palettes and additive chromatic numbers. At most
four colours on the join leave two distinct pole colours. With five,
suppose a colour is absent among the common neighbours. Its occurrences
in the neighbourhood of $x$ form an independent set disjoint from
$N(y)$. Giving precisely these vertices the fresh sixth colour frees the
old colour for $x$ while keeping the sixth available at $y$. Thus each
factor's common-neighbour set is colourful in every optimal colouring
of that factor. The two resulting rooted models supply five mutually
adjacent bags touching both poles.

The colourful-set input applies to a **single set** meeting every colour
in every optimal colouring, and yields a clique model with one vertex of
that set in each bag. The source uses it through order four only. Ordinary
clique-minor existence is used through order six. [Martinsson and Steiner,
Theorem 1.3 and the lower-order results of Holroyd](https://arxiv.org/pdf/2209.00594)
· [Robertson, Seymour and Thomas, *Hadwiger's conjecture for $K_6$-free
graphs*](https://doi.org/10.1007/BF01202354)

## Six colours and placement of the poles

When a factor fails to admit a pole $r$ on its optimal palette, adding
$r$ raises its chromatic number by one. If every bag of the resulting
larger clique minor meets the factor, all bags see all clique bags of
the other factor and the total is seven. Otherwise the only bag outside
the factor is $\{r\}$. Removing it leaves the required factor model
whose every bag touches $r$. This also checks the possibility of a
five-chromatic factor, where a colourful-set theorem of order five
would exceed the supplied input.

Each root must be admitted somewhere, and two admissions in different
factors could be realised at the same time using disjoint palettes.
Consequently one factor $P$ admits both roots separately and the other
factor $H$ admits neither. Writing their chromatic numbers $p,q$, the
graph $P+x+y$ has a $K_{p+1}$ minor. If one bag misses $P$, it may
contain both poles. Rooting the $H$ model at either pole in that bag
supplies its contacts, and all other contacts use the join. If two bags
miss $P$, they are $\{x\},\{y\}$, leaving $p-1$ disjoint bags wholly
in $P$ that touch both. When $p=1$ every vertex of $P$ misses both
poles and all five bags in $H$ for either pole meet the two new roots.

For $p\ge2$, if $L=H+x+y$ has chromatic number at least $q+2$, an
ordinary minor supplies either $q+1$ bags meeting $H$, or $q$ bags in
$H$ touching the two singleton poles. The first choice combines with
$p$ bags in $P$. The second combines with the $p-1$ retained bags and
both poles. Otherwise $\chi(L)=q+1$. Every optimal colouring of $L$
uses all $q+1$ colours on $H$, since using only $q$ would force both
adjacent roots to take the single remaining colour. Applying the
colourful-set theorem to $V(H)$ inside $L$ is valid for $q\le3$.

## The remaining split of two and four colours

In a witnessing two-colouring of $P$ the neighbours of an admitted
root $r$ all lie in one independent class. If such a neighbour $w$
has a neighbour $s$ in $P$, then $s$ misses $r$. The singleton $w$
and the four bags in $H$ rooted at $N(r)$ all meet $s$ and $r$.
Alternatively two neighbours of $r$ in $P$ are nonadjacent and are
both adjacent to every bag of an ordinary $K_5$ model in $H+r$.

In the residual case each pole has at most one neighbour in $P$, which
is isolated there. Distinct neighbours or an absent neighbour leave
$P+x+y$ bipartite. Hence the poles share a single isolated vertex $t$.
An edge $uv$ of $P$ avoids $t$ and has both ends anticomplete to the
two poles. A five-colouring of $L+v$ would use all five colours on $H$,
which $v$ sees in full. Thus a $K_6$ model exists in $L+v$.

If five of its bags meet $H$, the two unused nonadjacent vertices
$u,t$ touch all five. Otherwise two of its bags lie in $\{v,x,y\}$.
The only edge there is $xy$. The only possible adjacent pair of
disjoint connected bags is therefore $\{x\},\{y\}$. The other four
bags meet $H$, so $t$ touches every one of the six bags. These
constructions retain the required vertices in the original graph.
In each singleton-pair outcome, deleting the two selected vertices
leaves a connected graph by three-connectivity, allowing the five
bags to grow to cover every remaining vertex.

## Global corollary and limits

For nonadjacent poles in the minimum host, five colours after deletion
would extend using one fresh common colour. Proper-minor colourability
therefore gives exactly six and permits the earlier nonadjacent-root
join theorem to apply. For adjacent poles the audited theorem applies
directly. A complement cut of order less than two can be extended to
two deleted vertices while keeping witnesses from distinct components,
since the host has at least seven vertices. This proves the claimed
alternative for three-connectivity of the complement. [Nonadjacent-root
join theorem](../results/hc7_two_root_join_reduction.md)

The singleton-pair model is an actual spanning model and constitutes a
strict decrease whenever the preceding model had a nonsingleton deficient
bag. The result leaves the singleton-pair completion problem and the
case of a three-connected complement open.
