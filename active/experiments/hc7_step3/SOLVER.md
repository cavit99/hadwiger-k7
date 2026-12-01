# Replaying the two-root attachment search

**Computer-assisted finite result.** Each dossier covers every labelled pair of root neighbourhoods for its specified core and its specified spanning five-bag model, at the stated connectivity threshold. The final proof rules out an admissible attachment left uncovered by the stored witnesses. Candidate counts measure iterations of this search. The cores and five-bag partitions are supplied in [cores.json](cores.json).

## Reproduction

Run these commands from the repository root. The pinned dependencies are NetworkX 3.6.1 and Python-SAT 1.9.dev25. The SAT search is serial. A C99 compiler speeds up replay of the two largest addition-only proofs. The Python checker also supports DRAT proofs with deletions.

```sh
export UV_CACHE_DIR=/tmp/hadwiger-k7-uv-cache
step=active/experiments/hc7_step3
uv run python3 "$step/test_solver.py"
uv run python3 "$step/solver.py" replay "$step/cores.json" "$step/witnesses"
```

To regenerate the dossiers in an empty directory, run the following commands sequentially. `--core NAME` restricts generation or replay to the named core and may be repeated. `--max-steps N` stops after the first `N` proposals per core. Rerunning with a larger limit resumes from the saved JSONL. Only a final `exhausted` record together with a checked contradiction proves coverage.

```sh
out=/tmp/hc7-step3-generated-witnesses
uv run python3 "$step/solver.py" run "$step/cores.json" "$out" --connectivity 6
uv run python3 "$step/solver.py" run "$step/cores.json" "$out" --connectivity 7
uv run python3 "$step/solver.py" examples "$step/cores.json" "$out"
uv run python3 "$step/solver.py" replay "$step/cores.json" "$out"
```

## What the checker accepts

Core vertices have labels `0` through `m−1`. The two new vertices are `a=m` and `b=m+1`, with no edge between them. Each named core has order `11 ≤ m ≤ 26`, has chromatic number six and is at least five-connected. The five rows partition its vertex set into connected nonempty bags with all ten pairwise contacts.

The master formula requires both roots to meet every row, minimum degree at least seven, an independent triple, and `ceil(7n/2) ≤ |E(G)| ≤ 5n−15` for `n=m+2`. It enforces `α(G[N(v)]) ≤ d(v)−5` at every vertex. At a root `r`, this is equivalent to `|N(r) ∖ I| ≥ 5` for every maximal independent set `I` of the core. At an old vertex the master fixes its two attachment bits in turn and excludes every independent set of `d(v)−4` neighbours, allowing either or both new vertices to belong to this set.

Each `NAME.k6.jsonl.gz` or `NAME.k7.jsonl.gz` begins with the SHA-256 of the labelled input and a six-colouring of the core. Its candidate records contain full attachment lists `a` and `b`. The checker rebuilds the accumulated master, verifies that the proposal satisfies it, and checks its graph directly.

- A `colors` list is a proper six-colouring of the host. Its core restriction extends whenever each root misses a colour class. The learned condition requires at least one of the roots to meet all six classes in every remaining proposal.
- A `bags` list is an explicit seven-bag minor. The complete oracle assigns disjoint connected bags to vertices and permits unused vertices. Its ranking of parent edges supplies a forest reaching the minimum vertex of each bag. It requires an actual host edge for each of the 21 bag contacts. A small-bag shortcut may produce an explicit model first. The unsatisfiability decision always uses the complete encoding. The checker verifies each saved model by elementary graph searches.
- The pair `support` lists just the root edges needed for these particular bags. The checker deletes each retained edge in turn and requires that it destroys the model on the reduced graph. Every superset of the support has that minor. This tests inclusion-minimality for the saved bags.
- `root_colors` lists a six-colouring of `J+a`, followed by one of `J+b`, or `null` for a non-six-colourable deletion. Each single-root graph labels its remaining root `m`. Replay checks each positive colouring and re-solves any negative claim. The field `kappa` records the exact vertex connectivity of a non-six-colourable proposal. If it lies below the threshold, `cut` gives a separator and a nonempty shore. The learned clause includes **every** potential attachment edge joining opposite shores outside the separator, from either root.

For each exhausted family the final JSON record contains the DIMACS digest, clause and variable counts, and a compressed logical contradiction. Replay reconstructs the same formula and checks the proof additions by propagation. All saved master proofs use addition-only reverse unit propagation. Large traces are checked by the standalone [C checker](rup.c) when available. The separate [semantic checker](check_coverage.py) constructs its own master and tests coverage against the stored graph witnesses.

Each planted example records one independent triple, the intersections with all five bags, exact connectivity, a proper seven-colouring, and the outcomes for both single-root deletions. Under each threshold it identifies a stored minor with support contained in the planted graph. Replay checks those inclusions and the minor directly on the graph.

- The matched-clique graph contains a seven-clique after one of its roots is deleted. [Matched-clique witness](witnesses/icosahedron-matched-clique.example.json)
- The double-torus graph and its rerouted variant each admit six-colourings after either root is deleted. Each full host has a separate checked proof that a six-colouring is impossible. [Double-torus witness](witnesses/double-torus-apex.example.json) · [Rerouted witness](witnesses/double-torus-rerouted.example.json)

For both double-torus cores there is also a shorter proof covering every attachment that meets the rows and attains minimum degree seven. Row `{1}` forces both roots to see vertex 1. Core vertex 7 has precisely the six neighbours `0, 4, 5, 6, 8, 9`, so some root `r` sees 7. The following seven bags give a minor using only root edges `r–1` and `r–7`.

```text
{0}, {1}, {9}, {2,4}, {3,5}, {6,8}, {7,r}
```

The fixture in `test_solver.py` verifies the row, degree and every branch-set contact on both labelled cores.
