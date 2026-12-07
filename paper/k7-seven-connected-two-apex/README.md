# Large seven-connected graphs with no $K_7$ minor are two-apex

**Author:** Cavit Erginsoy. **Date:** 4 December 2026.

[arXiv:2612.07532](https://arxiv.org/abs/2612.07532) · [LaTeX entry point](main.tex) · [PDF (44 pp., 6 figs.)](main.pdf) · [separate internal audit](main_audit.md) · [Lean 4 verification guide](lean/README.md) · [Research ledger](../../RESEARCH_LEDGER.md).

Every sufficiently large seven-connected graph with no $K_7$ minor becomes
planar upon deleting at most two vertices (Theorem 1.1). This establishes the
$t=7$ case of the large-graph structural theorem announced by Norin and Thomas,
settling Conjecture 8.12 of Kawarabayashi and Mohar without using
well-quasi-ordering. Immediate corollaries are:

- **Degree-seven structure and $\delta\geq8$ finiteness (Corollary 1.2):** every
  such large graph is not $1$-apex and admits a planarising pair $\{a,b\}$ with
  at least twelve common neighbours of degree exactly $7$; in particular, only
  finitely many seven-connected $K_7$-minor-free graphs have minimum degree at
  least $8$.
- **Bounded order for $\mathrm{HC}_7$ (Corollary 1.3):** via the Four Colour
  Theorem, every minor-minimal non-six-colourable $K_7$-minor-free graph has
  fewer than $N_7 = N_0(\max\{7, 3\Theta - 1\})$ vertices.
- **Sharp asymptotic extremal family (Corollary 1.4):** every sufficiently large
  seven-connected $K_7$-minor-free graph has at most $5n-15$ edges, with
  equality if and only if $G\cong K_2\vee H$ for a five-connected planar
  triangulation $H$.

The proofs in the manuscript do not rely on computer verification. In addition,
Theorem 1.1 and all three corollaries (including the Four Colour Theorem in
Corollary 1.3 via the pinned `FourColorPlanarity` dependency) are
unconditionally formalised end-to-end in Lean 4.35 (`34,945` first-party
declarations audited under `--trust=0`, strictly `[propext, Classical.choice,
Quot.sound]`, zero `sorry`s, plus `leanchecker` replay); see
[lean/README.md](lean/README.md).

## Source map and provenance

| File | Contents |
|---|---|
| [main.tex](main.tex) | Title, abstract, Theorem 1.1, Corollaries 1.2–1.4, proof overview, formal-verification summary and AI-use note. |
| [preliminaries.tex](preliminaries.tex) | Tangles, surfaces, societies, Lemma 2.1 (four-vertex common neighbours and low-contact components) and Lemma 2.2 (nested-annulus orthogonalisation). |
| [surfaces.tex](surfaces.tex) | Klein-bottle triangulation exclusion (including Remark 3.3 on $T_4$), single-vortex surgery (Lemma 3.5) and tangle-preserving vortex cut (Proposition 3.6), projective-plane exclusion and sphere-only high-order arrangements (Theorem 3.10). |
| [high_tangle.tex](high_tangle.tex) | Two dispersed apices (Theorem 4.2), KNTW forest/five-port lemma (Lemma 4.3), one dispersed apex with concentric ring schematic (Figure 1, Proposition 4.4), unlabelled clean disc (Lemma 4.5), $d=5$ anchored torso (Lemma 4.6), quantitative Euler surplus (Lemma 4.7), deletion-robust short stars (Lemma 4.8), spider packing and $104$-rung ladder (Lemmas 4.9–4.10) and Theorem 4.11. |
| [bounded_tw.tex](bounded_tw.tex) | Lean chain (Lemma 5.1), printed (L6) counterexample (Remark 5.2), drawn cylindrical portions (Theorem 5.3), direct bridge normalisation (Lemma 5.4), Return Lemma (Lemma 5.5), auxiliary graph and three-handoff construction (Lemma 5.6), path closure with cap crosses and facial-cycle sector diagram (Figures 5–6, Theorem 5.7) and proof of Theorem 1.1. |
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
