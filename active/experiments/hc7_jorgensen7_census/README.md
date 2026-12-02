# Seven-connected graphs without a K₇ minor

This experiment examines Question 1.6 of Kawarabayashi, Luo, Niu and Zhang
at $k=7$. The two targets are a seven-connected $K_7$-minor-free graph
with no planar two-vertex deletion, and such a graph with minimum degree
at least eight. [Question 1.6 and its attribution](https://math.wvu.edu/~cqzhang/Publication-files/my-paper/EJC-2005-K_p.pdf#page=3)

[Findings and finite bounds](FINDINGS.md)

## Build

Run from the repository root with Clang, Boost.Graph headers, Z3, nauty
2.9.3 and plantri 5.8. Build nauty's stock `geng` target first to produce
the matching 32-bit object files. Build CaDiCaL at
`e4d9bd93af444c6575a908a24da2c4130cb2a1c7` using `./configure` and
`make -j16`. Keep dependency builds and logs in scratch space.
[nauty](https://pallini.di.uniroma1.it/) ·
[plantri](https://users.cecs.anu.edu.au/~bdm/plantri/) ·
[CaDiCaL](https://github.com/arminbiere/cadical)

```sh
src=active/experiments/hc7_jorgensen7_census
run=$(mktemp -d)
# Set CADICAL and NAUTY to the built source trees and BOOST to the include root.
sh "$src/build.sh" "$run" "$CADICAL" "$BOOST" "$NAUTY"
export UV_PROJECT_ENVIRONMENT="$run/venv" UV_CACHE_DIR="$run/uv-cache"
uv sync --frozen
uv run --frozen python3 "$src/verify.py" "$run/census" --geng "$run/geng-census" --timeout 90000
```

The self-test compares full vertex connectivity, every vertex-pair
planarity result and exact minor verdicts against NetworkX and an
independently encoded Z3 model. It validates the returned bags as vertex
sets in the input graph. It also runs the four original
[`verify_families.py` constructions](../hc7_s0_constant_tw_probe/verify_families.py).

## Exact small orders

```sh
uv run --frozen python3 "$src/small.py" "$NAUTY/geng" "$run/census" "$run/stock" 9 10 11 12
uv run --frozen python3 "$src/small.py" "$run/geng-census" "$run/census" "$run/pruned" 12 13 14
plantri -u -c5 12
```

For order $n\ge 9$, a possible counterexample has minimum degree at least
seven and at most $5n-15$ edges. Thus its complement has maximum degree
at most $n-8$ and between $\binom n2-(5n-15)$ and
$\binom n2-\lceil7n/2\rceil$ edges. The order-nine command also
enumerates all five complements of the form $mK_2+(9-2m)K_1$.
Mader's density bound is the case $5$ of Part II, (8), p. 164,
with the definition of $E_5$ on p. 161. The minimum-order hypothesis
$n\ge 7$ applies throughout the density screen.
[Mader, *Homomorphiesätze für Graphen*](https://link.springer.com/article/10.1007/BF01350657) ·
[Numbered statement in Rolek and Song, Theorem 2.1](https://sciences.ucf.edu/math/zxsong/wp-content/uploads/sites/13/2018/04/Coloring-graphs-with-forbidden-minors.pdf#page=6)

The pruned generator runs `geng` on the complement. Each augmenting
step adds a vertex and retains the previous graph as an induced subgraph.
A checked $K_7$ model in the complement of any prefix is therefore a
model in every host generated above that prefix. The callback compares
every claimed model against the prefix before pruning. Branch budget
exhaustion leaves the prefix in the search. The 16 residue runs partition
the canonical generation, and the driver checks generator exit status,
the terminal count and the degree and density bounds of the exported
residuals.

The native scanner uses the [hunter bitset graphs and Dinic
flows](../hc7_hunter/graph.hpp) and
[Boost Boyer–Myrvold planarity](../hc7_hunter/planar.cpp).
Connectivity uses vertex-split unit-capacity networks on nonedges.
The apex decision considers unordered pairs, with the planar edge
bound as a shortcut and an early return when it finds a planar
remainder. The cyclic/Cayley mode fixes the first deletion by vertex
transitivity. Inspection outputs an answer for every pair.

The contraction search may fill out a model to span one connected
component by repeatedly adjoining an unused vertex to a neighbouring
bag. In a spanning model, two nonadjacent quotient vertices cannot both
be singleton bags. The recursion tries contractions incident with
either endpoint. At least one such contraction lies inside a nonsingleton
bag, so this branch rule is complete. A contraction merges two connected
bags and retains their union of neighbours. At every positive leaf the
engine validates seven disjoint, nonempty, connected bags and all
21 pairwise contacts. The [hunter CaDiCaL solver](../hc7_hunter/solver.cpp)
uses a decreasing parent rank. The separate Z3 encoding instead
propagates reachability by distance layers, with unassigned vertices
permitted.

## Algebraic, named and structural campaigns

The shell commands below use pipe failure propagation. The named and
noncyclic Cayley generators are deterministic. Their labels and counts
refer to input descriptions, which can duplicate an isomorphism class.

```sh
set -o pipefail
uv run --frozen python3 "$src/families.py" cyclic |
    "$run/census" cyclic 16 30000 > "$run/cyclic.log"
uv run --frozen python3 "$src/families.py" cayley |
    "$run/census" cyclic 16 30000 > "$run/cayley.log"
uv run --frozen python3 "$src/families.py" named |
    "$run/census" scan 16 30000 > "$run/named.log"

uv run --frozen python3 "$src/structural.py" planar --cap 96 --trials 16 |
    "$run/census" shape 16 15000 > "$run/planar.log"
uv run --frozen python3 "$src/structural.py" surface --trials 24 |
    "$run/census" shape 16 15000 > "$run/surface.log"
uv run --frozen python3 "$src/structural.py" cuts --trials 64 |
    "$run/census" shape 16 15000 > "$run/cuts.log"
uv run --frozen python3 "$src/structural.py" anneal --trials 4 |
    "$run/census" anneal 16 512 2> "$run/anneal.stats" |
    "$run/census" shape 16 15000 > "$run/anneal.log"
```

- `cyclic` enumerates each inverse-closed step set of degrees 7, 8 and 9
  on cyclic groups of orders 10 through 36. `cayley` exhausts the listed
  dihedral and noncyclic abelian groups through order 20, then draws up to
  64 sets per group, degree and number of inverse pairs for the listed
  larger groups.
- `named` uses the named graphs in [the generator](families.py), their
  complements, squares, line graphs and canonical bipartite double covers,
  where the resulting order is in range. It takes one-apex joins,
  both two-apex joins, all single-edge additions and deletions to these hosts
  passing the degree and density filters, and up to six seeded edge trims
  per achievable degree floor on dense inputs. The Hoffman–Singleton graph
  and variants form a separate extension through order 52. Coxeter and
  7-valent Klein data follow [Sage's graph catalogue](https://doc.sagemath.org/html/en/reference/graphs/sage/graphs/generators/smallgraphs.html).
- `planar` takes at most 96 plantri bases per base order and connectivity
  threshold, at most 16 attachment recipes per base, and removes
  repeated labelled attachments to each base. `surface` checks the closed
  surface triangulations using vertex links, Euler characteristic and
  orientability. It uses rectangular flat Klein-bottle and torus meshes,
  cyclic torus meshes, and flips and splits of the antipodal quotient of
  the frequency-two icosahedral subdivision for the projective plane.
- `cuts` forbids edges across two prescribed nonempty shores outside a
  set of seven vertices, sampling at most 64 starts per floor, order and
  shore-size pair. `anneal` starts from analogous cut graphs, regular
  circulants and planar two-apex joins. Its proposals preserve the edge
  count, degree floor and any prescribed cut. Its score counts successful
  finds among eleven fixed contraction attempts. It submits improving
  records, periodic proposals and zero-hit proposals for exact screening.

Run `uv run --frozen python3 "$src/receipts.py" "$run"` to
reconcile the terminal receipts and print the count tables.

## Verify an individual input or residual

```sh
printf '%s\n' 'example F~~~w' | "$run/census" inspect 30000
printf '%s\n' 'example F~~~w' | "$run/census" sat 0
uv run --frozen python3 "$src/verify.py" "$run/census" --timeout 90000 \
    --records "$run/pruned/"*.scan "$run/"*.log
```

Inspection reads a label and a graph6 word of order at most 62. It emits
connectivity, the pair planarity bit string in graph6 pair order and a
minor verdict. The verdicts are `10` for a minor, `20` for exact
minor-freeness and `0` for unfinished search. A positive result lists
seven integer masks where bit $i$ represents vertex $i$.
`sat 0` runs CaDiCaL without a deadline. In campaign input, a label
beginning with `cert_` requests output of its positive model. The
residual checker reruns both SAT encodings and checks connectivity and
all pair deletions through NetworkX. If both solvers establish
minor-freeness, it emits the adjacency list, exact chromatic number and
a colouring.
