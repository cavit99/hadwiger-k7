# Native $K_7$ counterexample and structural oracles

**Status.** Bounded computer-assisted searches on 2 December 2026. The targets
were $HC_7$, Jørgensen's apex conjecture and the Kawarabayashi–Toft
two-apex conjecture. The diagnostic also tested the universal edge lock on
two-apex hosts and computed rooted $K_5$ coverage at degree-seven
neighbourhoods. The [research ledger](../../../RESEARCH_LEDGER.md) records the
standing of the unbounded problems.

## Build and run

From the repository root on OC2, export the existing repository fixtures and
sync the sources. All C++ compilation and campaigns run on Cavit's Mac.

```sh
ssh cavit-mbp 'mkdir -p ~/hc7-hunter/src ~/hc7-hunter/runs'
rsync -a active/experiments/hc7_hunter/ cavit-mbp:hc7-hunter/src/
uv run python3 active/experiments/hc7_hunter/fixtures.py |
  ssh cavit-mbp 'cat > ~/hc7-hunter/src/fixtures.txt'
ssh cavit-mbp
cd ~/hc7-hunter
export DEVELOPER_DIR=/Library/Developer/CommandLineTools
git clone --depth 1 https://github.com/arminbiere/cadical.git
cd cadical
./configure
make -j16
cd ../src
clang++ -O3 -march=native -std=c++20 -pthread -Wall -Wextra \
  -I../cadical/src -I/opt/homebrew/include \
  hc7_hunter.cpp solver.cpp planar.cpp ../cadical/build/libcadical.a \
  -o ../hc7_hunter

set -e
../hc7_hunter --selftest fixtures.txt
../hc7_hunter --1c fixtures.txt ../runs/1c 110 16 > ../runs/1c.txt
/usr/bin/time -p ../hc7_hunter --1b fixtures.txt ../runs/1b 360 16 > ../runs/1b.txt 2>&1
/usr/bin/time -p ../hc7_hunter --1a fixtures.txt ../runs/1a 405 16 > ../runs/1a.txt 2>&1
/usr/bin/time -p ../hc7_hunter --1a-sweep fixtures.txt ../runs/1a-sweep-resolved 95 16 > ../runs/1a-sweep-resolved.txt 2>&1
/usr/bin/time -p ../hc7_hunter --1a-minor-free fixtures.txt ../runs/1a-minor-free 35 16 > ../runs/1a-minor-free.txt 2>&1
../hc7_hunter --1a-surface fixtures.txt ../runs/1a-surface 25 16 > ../runs/1a-surface.txt
```

The run used Apple clang 21 on the 16-core M3 Max and Boost 1.90 headers.
CaDiCaL was built from `e4d9bd93af444c6575a908a24da2c4130cb2a1c7`. The
`DEVELOPER_DIR` export selects the installed Command Line Tools for this
shell. Each campaign requires a fresh output directory. The final runnable
binary is `cavit-mbp:~/hc7-hunter/hc7_hunter`.

For a single graph, the input format is `n m` followed by one zero-based
`u v` pair per edge.

```sh
../hc7_hunter --inspect graph.txt 30
../hc7_hunter --resolve graph.txt ../runs/candidate 7 30
../hc7_hunter --certificates fixtures.txt ../runs/certificates
python3 verify_certificates.py ../runs/certificates --samples ../runs/1c/tested.txt \
  --sweep-logs ../runs/1b.txt ../runs/1a-sweep-resolved.txt
```

`--inspect` reports the exact graph predicates and tests the applicable
neighbourhood pairs. The deadline covers its SAT calls jointly. `--resolve`
tries alternate contractions before raw SAT and writes a checked `.model`
on success or a DIMACS/LRAT pair from its SAT stage. A numeric answer is
`10` for yes, `20` for no and `0` for unknown. For `lock` the question is
whether the universal lock holds. Deadlines and conflict limits leave an
unknown answer.

## Encodings and finite checks

- The graph state uses one 64-bit adjacency mask per vertex. A greedy-colour
  bound prunes the maximum clique search. Applying it to the complement gives
  the independence number. For vertex connectivity, minimum-degree
  vertex (s) is either outside a minimum cut or has a neighbour in
  every surviving component of a minimal cut containing it. The code
  checks nonedges from (s) and nonedges within its neighbourhood using
  vertex-split Dinic flows.
- Planarity uses the simple planar edge bound followed by Boost's exact
  Boyer–Myrvold test. Apex tests try the relevant deletions. In a
  vertex-transitive Cayley graph, one representative vertex suffices for
  the first deletion. [Boost.Graph planarity documentation](https://www.boost.org/latest/libs/graph/doc/html/graph/algorithms/planar/planar_graphs.html)
- Greedy DSATUR can supply a proper colouring. The SAT formula uses a
  colour per vertex, edge inequalities and symmetry breaking on a
  maximum clique or a clique meeting the requested cutoff. Independent
  connected components are solved separately, and a colouring of each
  component combines directly.
- A successful greedy edge contraction or clique search yields a
  disjoint connected bag model, checked in the input graph. In the SAT
  stage every bag has one root and each assigned nonroot has a same-bag
  parent of strictly smaller rank. The maximum needed rank is $n-t$,
  since the other $t-1$ bags occupy at least $t-1$ vertices. A
  connected host permits a spanning assignment by enlarging bags one
  vertex at a time. The encoding orders interchangeable bags by first
  member in unrooted tests. Rooted tests place each prescribed terminal
  in its own bag. Each required contact has an actual edge witness.
- A certified planar deletion set supplies SAT clauses requiring each
  five-bag subfamily to meet the deletion set. In the rooted
  degree-seven test, four bags avoiding the deletion set already suffice
  when the removed centre survives the planar deletion. The centre
  sees their four roots, giving a forbidden fifth bag in the planar
  graph. The SAT routine independently checks every positive model after
  decoding, including disjointness, connectedness, contacts, root ownership
  and avoidance of the deleted vertices.
- Feasible quotient classes $S$ and five-colourings of
  $G-(S\cup\{x,y\})$ correspond to six-colourings of $G-xy$ with
  $x,y$ both colour 0. To witness failure of any of the five paths,
  rename its other colour to 1. The SAT formula asks for a cut in the
  subgraph on colours 0 and 1. Every edge of this subgraph has its
  endpoints on the same side, and $x,y$ are on opposite sides. A
  reachability check verifies the resulting colour word.

The structural targets mean 6-connected, $K_6$-minor-free and
non-apex for Jørgensen, and 7-connected, $K_7$-minor-free and
non-two-apex for Kawarabayashi–Toft. [Kawarabayashi, Norine, Thomas and Wollan](https://arxiv.org/abs/1203.2192) · [Kawarabayashi and Mohar, Conjecture 8.3](https://www.sfu.ca/~mohar/Reprints/2007/BM07_GC23_Kawarabayashi_GraphMinorTheory.pdf#page=36)

## Self-tests

Every campaign was gated by a passing `--selftest`. It exercises exact
solver answers in both directions, raw parent-rank SAT on small cases,
apex deductions on the repository barriers, exact planarity including
$K_{3,3}$, the two lock answers, Cayley orbit multiplicities and the
two surface seed embeddings. It verifies the repository's explicit
$K_8$ model and also finds a $K_8$ by contraction.

Times below are elapsed milliseconds from a passing remote run of the
final solver. Colour times include the lower- and upper-bound calls
when both apply. The clique/independence column measures both queries.

| Graph | Order | $(\kappa,\chi)$ | Clique/indep. ms | Flow ms | Colour ms | Apex ms | Tested minor and answer | Minor ms | Rooted ms |
| --- | ---: | --- | ---: | ---: | ---: | ---: | --- | ---: | ---: |
| $K_7$ | 7 | (6, 7) | 0.001 | 0.000 | 0.155 | — | $K_7$ yes | 0.448 | — |
| $K_7$ with one subdivided edge | 8 | (2, 6) | 0.001 | 0.041 | 0.334 | — | $K_7$ yes | 0.540 | — |
| $K_{2,2,2,2}$ | 8 | (6, 4) | 0.001 | 0.018 | 0.208 | — | $K_7$ no, $K_7^-$ no | 0.570 / 2.117 | — |
| $K_3\vee C_{12}$ | 15 | (5, 5) | 0.001 | 0.080 | 0.297 | 0.095 | $K_7$ no | 1.188 | — |
| $K_6$ | 6 | (5, 6) | 0.001 | 0.000 | 0.195 | — | $K_6$ yes | 0.224 | — |
| $K_1\vee$ icosahedron | 13 | (6, 5) | 0.001 | 0.082 | 0.241 | 0.032 | $K_6$ no | 1.173 | — |
| Octahedron | 6 | (4, 3) | 0.000 | 0.011 | 0.120 | 0.018 | $K_5$ no | 0.245 | — |
| H2 host | 27 | (7, 6) | 0.004 | 0.290 | 0.538 | 0.063 | $K_7$ no | 2.958 | 42.397 |
| H3 host | 27 | (7, 6) | 0.003 | 0.205 | 0.311 | 0.036 | $K_7$ no | 1.398 | 18.356 |
| H4 host | 27 | (7, 5) | 0.003 | 0.183 | 0.199 | 0.026 | $K_7$ no | 1.223 | 20.000 |
| Two-root barrier | 34 | (7, 6) | 0.006 | 0.260 | 0.292 | 0.030 | $K_7$ no | 2.249 | — |
| Fixed-edge barrier | 36 | (7, 6) | 0.006 | 0.280 | 0.302 | 0.030 | $K_7$ no | 2.222 | — |
| H2+H3 gluing | 47 | (7, —) | 0.016 | 0.431 | — | — | $K_7$ yes, $K_8$ yes | 0.010 / 0.022 | — |

The gluing at [the documented construction](../../hc7_c21_rooted_density_construction.md#three-rooted-responses-on-a-common-exterior)
has order 47. Two order-27 pieces share seven vertices. H4 has
(chi=5), with rooted coverage $5/10$. Its five rooted pairs are
`05 06 24 26 45`. The single colour word in the original H4 barrier
certifies its designated contraction-colouring pair. H2 and H3 each have
(chi=6) and rooted coverage $5/9$.

The [standard-library verifier](verify_certificates.py) checks the committed
[H4 certificate](H4_certificates.txt), the
[fixed-edge witness](fixed_edge_36_unlocked.txt) and the
[three resolved $K_7$ models](KT_followup_models.txt). It checks spherical
rotation systems through the face permutation and Euler characteristic.
For H4 it verifies the five branch-set models, independently exhausts
four-colour partitions and checks the planar-deletion obstruction for the
other five pairs.

## Campaign 1C

**Computer-assisted finite result.** The fixed 36-vertex barrier edge
$xy=(3,20)$ has codegree four. Its lock check took 0.276334 ms. It has an unlocked quotient colouring
with the word `123020312321030102120341451523232345`. In that word the
two-colour (0,1) subgraph separates (3) from (20).

| Generated family | Recipes screened | Distinct eligible hosts | Unlocked | Locked | Unknown |
| --- | ---: | ---: | ---: | ---: | ---: |
| Fixed planar base, varied apex omissions | 384 | 384 | 384 | 0 | 0 |
| Pentagonal annuli, planar flips and apex omissions | 384 | 298 | 298 | 0 | 0 |

For each eligible labelled host, one edge was selected with
$d(x)\le9$, $|N(x)\cap N(y)|\le4$ and
(chi(G-\{x,y\})=6). The host was seven-connected and two-apex.
The independent checker verified the unlocked word and missing path
for each of the 682 samples. The tested graph-and-colouring pairs are at
`cavit-mbp:~/hc7-hunter/runs/1c/tested.txt`. Whether every eligible
two-apex graph and edge admits an unlocked quotient class remains open.

## Campaign 1B

**Computer-assisted finite result.** The systematic sweeps exhaust all
inverse-closed, identity-excluding sets in the declared order and degree
windows. The product family uses every $2\le a\le b$ with $ab=n$ and
(gcd(a,b)>1). The cyclic family covers the coprime products. The
dihedral family at order $n=2m$ is $D_m$, with $m$ rotations and
$m$ reflections. Translating all reflection exponents uses a group
automorphism. The code evaluates the least mask in each orbit and
reports weighted generator-set counts. Different evaluated sets can
give isomorphic graphs.

| Target and family | Order, degrees | Sets swept | Representatives | Passed connectivity, density and nonapex filters | Verified target minors |
| --- | --- | ---: | ---: | ---: | ---: |
| Jørgensen, cyclic | 14–30, 6–7 | 4,030 | 4,030 | 3,765 | 3,765 |
| Jørgensen, product | 14–30, 6–7 | 3,698 | 3,698 | 3,148 | 3,148 |
| Jørgensen, dihedral | 14–30, 6–7 | 154,996 | 11,860 | 151,684 | 151,684 |
| Kawarabayashi–Toft, cyclic | 14–36, 7–9 | 28,716 | 28,716 | 28,135 | 28,135 |
| Kawarabayashi–Toft, product | 14–36, 7–9 | 50,938 | 50,938 | 47,756 | 47,756 |
| Kawarabayashi–Toft, dihedral | 14–36, 7–9 | 3,290,859 | 200,736 | 3,276,871 | 3,276,871 |

The Jørgensen sweeps applied $3n\le e\le4n-10$.
The structural phases used sixteen independent tabu-assisted
annealing trajectories with one-edge replacements and two-edge switches.
The reported counts are evaluations, and revisits can occur.

| Local target | Orders | Proposals | Accepted | Exact result |
| --- | --- | ---: | ---: | --- |
| Jørgensen | 14–22 | 2,356,358,207 | 1,847,608,617 | All 317,343 non-apex, 6-connected survivors of the initial heuristic had $K_6$ models |
| Kawarabayashi–Toft | 14–36 | 281,385,792 | 214,124,341 | All 302,736 non-two-apex, 7-connected survivors had $K_7$ models, including three resolved on follow-up |
| Rooted H2 and H3 | 27 | 615,892,890 | 470,973,847 | 9,057 seven-connected, $K_7$-minor-free evaluations reached the rooted test. Best verified coverage was 5/9. Seventeen pair calls reached their limit |

The three structural follow-ups used explicit unrooted $K_5$ models in
the core, with the two tested high-degree vertices as singleton bags.
The verifier checks the lifted $K_7$ models directly. Campaign 1B used
360.00 s across the structural Cayley and local phases. No structural
counterexample was found. The finite rooted search produced no graph
beating 5/9 among the models it verified.

## Campaign 1A

**Computer-assisted finite result.** The Cayley sweep tested order 19–55
and degrees 7–10. The target density window was $4n-2\le e\le5n-15$.
The shape filter was $\omega\le5$ and $\alpha\ge3$. Counts are weighted
by dihedral orbit size except for the representative and SAT-call
columns. Disconnected sets also passed through the direct chromatic
filters.

| Family | Sets swept | Representatives | Passed density | Passed density and shape | Six-colour SAT calls | $\chi\ge7$ | Connected with $\chi\ge7$ | Verified $K_7$ among the $\chi\ge7$ sets |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Cyclic | 949,368 | 949,368 | 257,486 | 256,332 | 4,668 | 79 | 18 | 79 |
| Product | 967,946 | 967,946 | 349,264 | 341,295 | 5,334 | 70 | 0 | 70 |
| Dihedral | 348,179,270 | 14,106,642 | 115,226,966 | 114,897,783 | 27,017 | 2,259 | 1,069 | 2,259 |
| Total | 350,096,584 | 16,023,956 | 115,833,716 | 115,495,410 | 37,019 | 2,408 | 1,087 | 2,408 |

All 2,408 qualifying sets with $\chi\ge7$ contained $K_7$. The initial
sweep left 55 weighted colouring calls open, all from five disconnected
order-52 representatives. A component of order 26 in each representative
gave six-colouring UNSAT in raw CaDiCaL. The final sweep uses this component
decomposition, took 3.09 s and left zero colouring or minor calls unresolved.
The independent checker verified all 295 stored representative $K_7$ models.

The surface phase checked the links, Euler characteristic and orientability
of the generated embeddings. A projective-planar seed comes from the
six-vertex projective-plane triangulation. A toroidal seed comes from
the seven-vertex torus triangulation. The seed constructions remove
one edge and two disjoint edges respectively, replacing each pair of
incident triangles by a four-triangle fan. Face subdivisions and flips
vary the base, with an exact five-chromatic test. The apices are adjacent.
The chosen omissions meet every literal base five-clique in at least one
apex neighbourhood complement. In the unflipped toroidal base the fan
paths can recover the removed edges by contraction, so a base minor
can survive all apex omissions.

| Surface of the base | Orders of hosts | Qualified bases and augmented hosts | $\chi\ge7$ | Verified $K_7$ |
| --- | --- | ---: | ---: | ---: |
| Projective plane | 19–36 | 540 | 5 | 540 |
| Torus | 19–36 | 540 | 8 | 540 |

Of the 1,080 augmented hosts, 149 met the direct clique and independence
filter. All 149 were six-colourable. The 13 six-colouring UNSAT
cases have checked $K_7$ models retained in the surface rerun directory.

The exploratory sixteen-worker local search at order 19–30 made
611,649,755 proposals and accepted 388,349,239. Within the degree,
density and shape screen, it made 11,480,519 six-colouring SAT calls.
There were 858 six-colouring UNSAT answers and eight timeouts. Of the
858, 673 met seven-connectivity and each had a verified $K_7$ model.
The maximum observed defect count after the six-colour repair heuristic
was five. These are search evaluations and can include revisits.

A 35.05 s follow-up kept accepted states in the exact search class
of seven-connected, $K_7$-minor-free graphs with the same density and
shape filters. It made 37,184,893 proposals, of which 19,064 were
certified eligible and 18,960 were accepted. All 19,064 were two-apex
and six-colourable, including 12,795 checked by SAT after the greedy
pass. Twenty-seven minor tests outside the certified search class
reached the limit, and those proposals were not accepted.

The exploratory 1A run took 405.03 s. Its Cayley retries and its local and
surface follow-ups brought the three campaigns to about 15 minutes of
remote compute. The direct Cayley and surface model files are in
`cavit-mbp:~/hc7-hunter/runs/1a-sweep-resolved/direct_models.txt` and
`cavit-mbp:~/hc7-hunter/runs/1a-surface/direct_models.txt`.

## Wave 2

**Computer-assisted finite results.** All five modules ran with sixteen
workers on `cavit-mbp`. The A–D searches are bounded by elapsed time.
E uses a quota of 10,000 distinct labelled hosts. The measured module
and follow-up sweep times sum to 18 min 24.66 s before verification
and replays. Graph counts denote
evaluations unless stated otherwise. Only exact six-colouring UNSAT
qualifies a graph for the chromatic target. A valid colouring rejects
it, and a connectivity flow or an exact planar deletion rejects a
structural target. All three targets use checked minor models or
CaDiCaL UNSAT. Proof-producing calls read a DIMACS file to reserve
original clause numbers before CaDiCaL preprocesses the formula.

Run from `~/hc7-hunter/src` after the build and fixture export above.
The result directories must be fresh.

```sh
../hc7_hunter --selftest fixtures.txt
../hc7_hunter --2-proof-selftest ../runs/wave2-proof
for module in a b c; do
  /usr/bin/time -p ../hc7_hunter --2$module fixtures.txt ../runs/wave2-$module 270 16 > ../runs/wave2-$module.txt 2>&1
done
/usr/bin/time -p ../hc7_hunter --2d fixtures.txt ../runs/wave2-d 240 16 > ../runs/wave2-d.txt 2>&1
/usr/bin/time -p ../hc7_hunter --2d-small fixtures.txt ../runs/wave2-d-small 16 16 > ../runs/wave2-d-small.txt 2>&1
/usr/bin/time -p ../hc7_hunter --2e fixtures.txt ../runs/wave2-lock 180 16 > ../runs/wave2-lock.txt 2>&1
/usr/bin/time -p ../hc7_hunter --2a-omissions fixtures.txt ../runs/wave2-a-omissions 30 16 > ../runs/wave2-a-omissions.txt 2>&1
/usr/bin/time -p ../hc7_hunter --2b-metacirculant fixtures.txt ../runs/wave2-b-metacirculant 25 16 > ../runs/wave2-b-metacirculant.txt 2>&1
```

If a run leaves timeouts, deduplicate identical pending instances and
keep the multiplicity in the replay. For locks, the replay produces the
missing colour word beside the original sample. Raw logs, DIMACS/LRAT
files and sample streams stay under `~/hc7-hunter/runs` on Cavit's Mac.

```sh
for module in a b c d a-omissions b-metacirculant; do
  python3 wave2_followup.py ../runs/wave2-$module ../runs/wave2-$module-pending
  ../hc7_hunter --2-replay ../runs/wave2-$module-pending ../runs/wave2-$module-replay 95 16 > ../runs/wave2-$module-replay.txt
done
python3 wave2_followup.py ../runs/wave2-lock
for pending in ../runs/wave2-lock/*.pending; do
  if [ -f "$pending" ]; then ../hc7_hunter --2-resolve-lock "$pending" 90; fi
done
python3 verify_certificates.py --proof-samples ../runs/wave2-proof \
  --wave2 ../runs/wave2-a ../runs/wave2-b ../runs/wave2-c ../runs/wave2-d \
  ../runs/wave2-lock ../runs/wave2-d-small ../runs/wave2-a-omissions ../runs/wave2-b-metacirculant \
  ../runs/wave2-a-replay ../runs/wave2-b-replay ../runs/wave2-c-replay \
  ../runs/wave2-d-replay ../runs/wave2-a-omissions-replay \
  ../runs/wave2-b-metacirculant-replay --jobs 16
```

The exact target counts below are after replay unless a column says
otherwise. A target survivor meets its chromatic condition (HC7) or
its connectivity and nonapex conditions (KT or Jørgensen).

### A. Voltage lifts and partial apex augmentations

The lift rows use right multiplication by the voltage on each oriented
base edge. Parallel base edges carry distinct voltages. The catalogue
includes orders 5–16 and all eight requested voltage groups, always
with the lift order at most 64. Augmentations use at most 64 vertices
and start from lift bases passing the clique and independence filter
with minimum degree at least five. The separate omission run attempts
to delete a whole contact of a checked $K_7$ model by removing at most
two apex-to-base edges. It screens the resulting host again.

| Partial apices | Evaluated | $\omega\le5,\alpha\ge3$ | Six-colour UNSAT | KT survivors | Jørgensen survivors |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 2,750,945 | 2,612,899 | 25,431 | 2,505,408 | 2,686,490 |
| 1 | 2,364,834 | 2,150,772 | 17,077 | 2,202,837 | 2,347,748 |
| 2 | 2,364,829 | 1,584,680 | 222,992 | 2,272,965 | 2,351,524 |
| Total | 7,480,608 | 6,348,351 | 265,500 | 6,981,210 | 7,385,762 |

The main sweep took 270.02 s. The four six-colouring timeouts gave
proper colourings on replay. Every survivor of each target had a
verified minor of the required order. The 30.01 s targeted omission
run changed a known minor model in 386,339 one-apex and 728,011
two-apex evaluations. The revised hosts gave 47,694 HC7, 1,075,482 KT
and 1,107,435 Jørgensen survivors, all with checked target minors.
The one colouring timeout yielded a six-colouring on replay.

### B. Nonabelian Cayley and other algebraic graphs

The Cayley suite uses 43 multiplication tables. It covers the named
permutation, matrix, extraspecial, quaternion and dihedral-product
groups, and affine or cyclic semidirect groups at the requested
orders. Some cyclic factors are composite and some actions are
nonfaithful. The two extraspecial groups have exponent three and nine.
Twenty group tables were exhausted at degrees 6–10, meeting exactly
30,694 conjugacy representatives. The other 23 used inverse-closed
sets deduplicated under inner conjugation. A representative denotes
a generator set in its labelled table. Isomorphic Cayley graphs
can occur across representatives or tables. The other families
include repeated evaluations.

| Main B sweep | Evaluated | $\omega\le5,\alpha\ge3$ | Six-colour UNSAT | KT survivors | Jørgensen survivors |
| --- | ---: | ---: | ---: | ---: | ---: |
| Cayley | 2,217,465 | 2,195,780 | 4,381 | 1,949,510 | 2,123,361 |
| Other algebraic and derived graphs | 2,773,675 | 1,420,702 | 1,517,885 | 1,924,615 | 2,150,977 |
| Total | 4,991,140 | 3,616,482 | 1,522,266 | 3,874,125 | 4,274,338 |

The main sweep took 270.16 s. All 2,308 colouring timeouts (76 distinct
labelled graphs) gave CaDiCaL UNSAT on replay and had explicit $K_7$
models. One triple Mycielski graph from the complement of a seven-cycle
accounted for 2,233 of those evaluations. Every structural survivor
had a verified target minor. The separate metacirculant sweep
exhausted its layer widths, multipliers, compatible twists and chord
counts, including complements. It evaluated 7,518 distinct labelled
graphs in 0.90 s. All 3,491 HC7, 6,188 KT and 7,374 Jørgensen
survivors had the required minor.

### C. Orientable genus two and nonorientable genus three

The starting surfaces come from removing a face from each summand
and identifying its boundary with the other summand's boundary. A
cyclic triangular grid supplies each torus, and the six-vertex
triangulation supplies the projective plane. Flips and vertex splits
preserve the triangulated surface. Each distinct labelled base
is checked for edge incidence, cyclic links, Euler characteristic
and orientability. The independent verifier checks sampled face lists.
Since $2e=6n+12$ on the double torus and $2e=6n+6$ on $N_3$, none of
the requested bare graphs at order at least 14 can have minimum
degree seven. Bare bases of minimum degree six and eligible partial
one-apex augmentations were screened.

| Base surface | Recipes | Distinct labelled bases | $\delta\ge6$ | $\delta\ge7$ | Embeddings retained |
| --- | ---: | ---: | ---: | ---: | ---: |
| Orientable genus two | 7,304,891 | 6,144,714 | 6,144,714 | 0 | 1,520 |
| Nonorientable genus three | 7,304,890 | 5,212,550 | 482,247 | 0 | 1,307 |

| Surface and augmentation | Evaluated | Six-colour UNSAT | KT survivors | Jørgensen survivors |
| --- | ---: | ---: | ---: | ---: |
| Orientable genus two, bare | 6,144,714 | 109,798 | 0 | 927,960 |
| Orientable genus two, one partial apex | 5,900,729 | 349,332 | 119,184 | 1,910,323 |
| Nonorientable genus three, bare | 482,247 | 0 | 0 | 470,730 |
| Nonorientable genus three, one partial apex | 4,747,990 | 120,357 | 29,168 | 2,423,695 |
| Total | 17,275,680 | 579,487 | 148,352 | 5,732,708 |

The sweep took 271.91 s. One orientable augmented graph reached
its six-colouring time limit and gave a six-colouring on replay.
Every target survivor had a verified minor of the required order.


### D. Rooted coverage

The H1 oracle deletes the centre and one root from each of the two
cliques, then asks for a rooted $K_5$ on the other five neighbours.
The 30-vertex control gives 12/12 with connectivity four.
[Split-clique control](../../../barriers/hc7_split_clique_all_responses.md)

An exact H1 frame in a seven-connected graph rules out a two-apex
deletion. The planar remainder would be five-connected and hence
$K_4$-free. The cliques consisting of the centre and either side
of the split force that deletion to contain the centre. At least
twelve vertices of a planar remainder of minimum degree five have
degree five by Euler's inequality. Every one must have both apices
as neighbours in the host, which is impossible for a degree-seven
centre. The search therefore checks non-two-apex seeds, including
repairs of the four-connected control and perturbations of
near-planar constructions.

For H2 and H3 the two-apex coverage bound is five at every order.
The centre survives the deletion by the same Euler argument. Its
planar neighbours induce a subgraph of the cyclic order about
the centre, since a nonfacial triangle would give a three-cut.
The checker exhausts removal of up to two roots and all cyclic
orders of those left. Each admissible two-apex deletion leaves
exactly five missing pairs disjoint from it. A pair meeting an
apex cannot be covered, since four of its five bags would avoid
both apices and form a planar $K_5$ minor with the centre.
The order-27 certificates attain five.
[Technical frontier](../../hc7_c21_rooted_density_construction.md#which-supergraphs-of-the-four-minimal-neighbourhoods-are-excluded)

| Exact neighbourhood | Recipes | Seven-connected | With a checked $K_7$ | Two-apex and $K_7$-free | Rooted pairs yes / no / unknown | Best in eligible hosts |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| H1, every order 20–40 | 103,993 | 78,748 | 78,748 | 0 | — | No eligible host |
| H2, even orders 20–40 | 103,996 | 87,417 | 41,461 | 45,956 | 229,755 / 183,824 / 25 | 5/9 |
| H3, even orders 20–40 | 103,984 | 88,902 | 41,631 | 47,271 | 236,336 / 189,084 / 19 | 5/9 |

The main D run took 240.22 s. All seven-connected non-two-apex
evaluations had checked $K_7$ models. For each family and order, the
oracle also retained the pair results on one host with a $K_7$ model
as a control. Both H2 and H3 attained 5/9 at every tested even order
22–40. The order-20 follow-up planted the two frames at degree-five
vertices of planar triangulations on 18 vertices. It took 16.00 s
and found no eligible order-20 host in 495,986 recipes for each
frame. The 44 unresolved pair calls in eligible two-apex hosts
cannot raise the five-response ceiling. The seven-connected H1
maximum remains undetermined. The 12/12 control and two 22-vertex
5/9 witnesses are retained in the repository.
[Rooted witness file](wave2_rooted_witnesses.txt)


### E. All-quotient-classes edge lock

The planar bases are triangulated annuli of width five, six or seven,
with caps, splits and edge flips. The pentagonal seed extends the
icosahedral annulus. The base orders are 16–42, starting at 17 for width five. Varied apex
omissions create codegree-two edges. Each retained host has one
selected edge of each exact codegree, a degree-at-most-nine
endpoint and a six-chromatic two-vertex deletion. Feasible
quotients are required before testing the lock.

| Annulus width | Recipes | Distinct eligible hosts | Codegree 2 unlocked | Codegree 4 unlocked | Locked | Unknown after replay |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 5 | 15,697 | 3,334 | 3,334 | 3,334 | 0 | 0 |
| 6 | 16,551 | 3,333 | 3,333 | 3,333 | 0 | 0 |
| 7 | 17,799 | 3,333 | 3,333 | 3,333 | 0 | 0 |
| Total | 50,047 | 10,000 | 10,000 | 10,000 | 0 | 0 |

The quota took 5.44 s. The initial run left one codegree-two lock
timeout. Its replay produced an unlock witness. The independent
verifier checked all 10,000 planar rotations and connectivity tests,
each deletion's six-chromaticity and all 20,000 colour words with
a missing two-colour path. The result is limited to the sampled
hosts and edges.

The final independent check took 30.58 s and verified 2,425,274
retained unrooted models, 2,827 surface embeddings, 64 rooted
records and six replayed six-colourings in addition to the lock
witnesses. It also checked the three proof-producing controls by
regenerating their formulas and validating LRAT. No HC7,
Kawarabayashi–Toft or Jørgensen counterexample was found.
