# Large seven-connected graphs with no $K_7$ minor are two-apex

**Author:** Cavit Erginsoy. **Date:** 3 December 2026.

[LaTeX entry point](main.tex) · [PDF](main.pdf) · [separate internal audit](main_audit.md) · [Research ledger](../../RESEARCH_LEDGER.md).

Every sufficiently large seven-connected graph with no $K_7$ minor becomes
planar upon deleting at most two vertices (Theorem 1.1). This establishes the
$t=7$ case of the large-graph structural theorem announced by Norin and Thomas,
without using well-quasi-ordering. Immediate corollaries are:

- **Finiteness at $\delta\geq8$ (Corollary 1.2):** only finitely many
  seven-connected $K_7$-minor-free graphs have minimum degree at least $8$.
- **Bounded order for $\mathrm{HC}_7$ (Corollary 1.3):** via the Four Colour
  Theorem, every minor-minimal non-six-colourable $K_7$-minor-free graph has
  fewer than $N_7$ vertices.
- **Sharp asymptotic extremal family (Corollary 1.4):** every sufficiently large
  seven-connected $K_7$-minor-free graph has at most $5n-15$ edges, with
  equality if and only if $G\cong K_2\vee H$ for a five-connected planar
  triangulation $H$.

All proofs in the manuscript are human-readable and computation-free.

## Source map and provenance

| File | Contents |
|---|---|
| [main.tex](main.tex) | Title, abstract, Theorem 1.1, Corollaries 1.2–1.4, proof overview and AI-use note. |
| [preliminaries.tex](preliminaries.tex) | Tangles, surfaces, societies, Lemma 2.1 (four-vertex common neighbours and low-contact components) and Lemma 2.2 (nested-annulus orthogonalisation). |
| [surfaces.tex](surfaces.tex) | Klein-bottle triangulation exclusion, tangle-preserving vortex surgery, projective-plane triangulation exclusion and sphere-only high-order arrangements. |
| [high_tangle.tex](high_tangle.tex) | Two and one dispersed apices, unlabelled clean disc, anchored internally four-connected torso, deletion-robust short stars, spider packing, $104$-rung circular ladder and Theorem 4.9. |
| [bounded_tw.tex](bounded_tw.tex) | Lean chain, printed (L6) counterexample remark, cylindrical portions, direct bridge normalisation, self-contained Return Lemma, auxiliary graph, path closure (Theorem 5.7) and proof of Theorem 1.1. |
| [references.bib](references.bib) | Primary bibliography with theorem and section citations. |

The manuscript synthesises the five cold-audited structural theorems in
`results/`:
[Klein-bottle tangle elimination](../../results/hc7_klein_bottle_tangle_elimination.md),
[projective-plane tangle elimination](../../results/hc7_projective_plane_tangle_elimination.md),
[constant treewidth and dispersed-apex reductions](../../results/hc7_constant_treewidth_and_bounded_order.md),
[high-order spherical tangles](../../results/hc7_high_order_tangle_two_apex.md),
and
[bounded-treewidth two-apex planarity](../../results/hc7_bounded_treewidth_two_apex.md).

## Build

From this directory, keeping intermediate build files outside the repository:

```sh
mkdir -p /tmp/hc7-nt-k7-build
tectonic main.tex --outdir /tmp/hc7-nt-k7-build --keep-logs
```

After any source edit, rebuild, inspect the rendered pages and renew the audit
hashes before updating `main.pdf`.
