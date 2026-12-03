# Lean formalisation of Paper 2

[Theorem 1.1](Paper2/Parameters.lean) assembles the high-tangle and
bounded-treewidth conclusions at the manuscript threshold
`N₀ (max 1 (3 * θ - 1))`. Both conclusions are explicit fields of
`PaperObligations`. The treewidth-to-tangle implication is proved using
Robertson–Seymour's Graph Minors X (5.2) from GraphMinor, which suffices in
place of the manuscript's application of bramble duality.

The proofs of [Corollaries 1.2 and 1.3](Paper2/Corollaries.lean) and
[Corollary 1.4](Paper2/Extremal.lean) take the resulting large-order
theorem at that same threshold. They prove the degree bound after
deletion, the colouring extension, and the edge bound and equality case.
The equality case records the actual two vertices of the join in the
host and proves five-connectivity of the induced remainder. The
converse proves seven-connectivity and the exact edge count for the
join, and extracts a five-bag minor in the remainder from a hypothetical
seven-bag model. The finite-representative lemma applies to both
strict order bounds.

[ExternalInputs](Paper2/External.lean) gives the introduction's literature
boundary. It contains the planar Euler bound and its triangulation case
(`Euler`), the exclusion of a five-clique minor in planar graphs
(`Wagner1937`), the Four Colour Theorem (`RSST1997`), Mader's Satz 6
specialised to the seven-colour case (`Mader1968b`), and Mader's
all-order edge bound for `K₇`-minor-free graphs (`Mader1968a`). The
last field records the statement after Corollary 1.4 and is independent
of its proof. Sections 2–5 still require formalisation, including their
remaining literature interfaces.

## Reproduction

The manifest pins GraphMinor at
`438ee57351039d9a115ab6df0b7f29e9a6923e92`, Mathlib at
`56a005855ea17e0b0958f73ec801ae140b0a1679`, and Lean at `v4.35.0`.
From this directory, materialise the pinned packages and download the
targeted Mathlib cache before building.

```sh
export LEAN_NUM_THREADS=6
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update --keep-toolchain
xargs lake exe cache get < cache-roots.txt
lake --fail-fast build
lake env lean -j 1 Verify.lean
```

Lake 5.0.0 rejects `lake build -j 6`. The runtime setting above caps
the worker threads. The default build targets are `Paper2` and `Verify`.
[Verify.lean](Verify.lean) prints the trust dependencies. The introduction's
theorems use only `propext`, `Classical.choice` and `Quot.sound`.

## GraphMinor dependency

The import counts below include each requested root module and its
transitive GraphMinor source files. Mathlib archives are cached separately.

| Root | GraphMinor files |
| --- | ---: |
| `GraphMinor.Statement` | 1 |
| `GraphMinor.Minor.Model` | 3 |
| `GraphMinor.Menger.Basic` | 3 |
| `GraphMinor.Menger.SimpleGraph` | 2 |
| `GraphMinor.Thomas.LeanDecomp` | 8 |
| `GraphMinor.GM10.TreeWidth` | 11 |
| `GraphMinor.HP25.Web` | 5 |
| `GraphMinor.Planar.Defs` | 178 |
| `GraphMinor.Crossing.PlanarEuler` | 253 |

The introduction uses `GM10.TreeWidth` and the topological plane
embeddings and face definitions of `HP25.Web`. It uses the finite
hypergraph conversion in `Minor.Model` and defines branch sets directly
on Mathlib's simple graphs. Menger and the lean decomposition theorem
also built successfully as targeted modules. The wider planarity and
Euler developments have larger transitive dependencies, including
`Compute` modules for the latter. The project imports only the light
modules above that its proofs use. [GraphMinor source](https://github.com/mahdi-jfri/GraphMinor/tree/438ee57351039d9a115ab6df0b7f29e9a6923e92).
