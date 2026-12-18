# Graphs with No K₇ or K₇⁻ Minor and Hadwiger's Conjecture at t = 7

Research on graph-minor structure, contraction-critical connectivity, six- and seven-colourability, and extremal edge bounds for graphs excluding $K_7$ or $K_7^-$ as a minor, by Cavit Erginsoy.

**Principal papers**

- **[Seven-vertex cuts in $7$-contraction-critical graphs (PDF)](paper/seven-cuts-k7/main.pdf)** · [Zenodo DOI: 10.5281/zenodo.25396435](https://doi.org/10.5281/zenodo.25396435) · [LaTeX source](paper/seven-cuts-k7/main.tex) · [RUP supplement & Lean 4 guide](paper/seven-cuts-k7/README.md) · [Main Lean theorem](paper/seven-cuts-k7/lean/Section6Pilot/PaperFourMain.lean)
- **[Every graph with no $K_7$ minor is seven-colourable (PDF)](paper/k7-seven-colour/main.pdf)** · [Zenodo DOI: 10.5281/zenodo.25137601](https://doi.org/10.5281/zenodo.25137601) · [LaTeX source](paper/k7-seven-colour/main.tex) · [Finite check and Lean 4 guide](paper/k7-seven-colour/README.md) · [Theorem and hypotheses](paper/k7-seven-colour/lean/SevenColour.lean)
- **[Large seven-connected graphs with no $K_7$ minor are two-apex (PDF)](paper/k7-seven-connected-two-apex/main.pdf)** · [arXiv:2612.07532](https://arxiv.org/abs/2612.07532) · [LaTeX Source](paper/k7-seven-connected-two-apex/main.tex) · [Internal Audit](paper/k7-seven-connected-two-apex/main_audit.md) · [Lean 4 Verification Guide](paper/k7-seven-connected-two-apex/lean/README.md)
- **[Every graph with no $K_7^-$ minor is six-colourable (PDF)](paper/k7minus-six-colour/main.pdf)** · [arXiv:2612.04223](https://arxiv.org/abs/2612.04223) · [Zenodo DOI: 10.5281/zenodo.24781664](https://doi.org/10.5281/zenodo.24781664) · [LaTeX Source](paper/k7minus-six-colour/main.tex) · [Internal Audit](paper/k7minus-six-colour/main_audit.md) · [Lean 4 Companion](paper/k7minus-six-colour/lean/README.md)

[All Manuscripts](paper/README.md) · [Research Ledger](RESEARCH_LEDGER.md)

## Principal Results

The seven-cut and seven-colour proofs include finite computer-assisted checks alongside Lean 4 formalisations. The two earlier manuscripts have computation-free proofs and separate internal audits. The Lean companions differ in which external theorems they assume. Internal checks do not constitute external peer review.

### Seven-vertex cuts in $7$-contraction-critical graphs

The [37-page preprint](paper/seven-cuts-k7/main.pdf) refines Mader's $7$-connectivity theorem at the sharp boundary $k = 7$ (resolving the sole remaining case beside $8$-connectivity for $k \ge 8$): every seven-vertex cut in a $7$-contraction-critical graph leaves two components, one of which is a single vertex of degree seven. Consequently, every $7$-contraction-critical graph with $\delta(G) \ge 8$ is $8$-connected, and in the non-complete case contracting an edge preserves $7$-connectivity if and only if its ends have no common neighbour of degree seven. We also prove that for $k \ge 7$, every separating set $T$ of size at most $k$ satisfies $\alpha(G[T]) \le |T| - 4$.

**Formal verification.** The [Section 6 supplement](paper/seven-cuts-k7/supplement/README.md) replays all 103 RUP certificates and 7 minor-model checks in ~17 seconds in Python. The [Lean 4.35 formalisation](paper/seven-cuts-k7/README.md) (`1,429` modules, zero `sorry`s, standard axioms only) verifies Theorem 1.1, both connectivity corollaries, and the palette bound conditional on explicit cited external theorems, independently kernel-replayed via `leanchecker --fresh`.

### Seven colours at every order

The [19-page preprint](paper/k7-seven-colour/main.pdf) proves that every finite simple graph with no $K_7$ minor admits a proper colouring with at most seven colours. This improves the eight-colour bound and answers the question of Rolek, Song and Thomas. Hadwiger's conjecture at $t=7$ asks whether six colours always suffice.

In a minor-minimal counterexample, the neighbourhood of a degree-nine vertex outside all five-cliques has one of 44 candidate types. The proof bounds interference between contractions on induced four-cycles and uses Hall's theorem and cyclic averaging to finish the count. The argument is independent of the two earlier principal results below.

**Formal verification.** [Lean 4.19.0](paper/k7-seven-colour/README.md) checks the deduction from seven explicit literature hypotheses, including the finite enumeration. The [standalone Python checker](paper/k7-seven-colour/finite/replay_links.py) reproduces the 44 cases without Lean.

### Large seven-connected graphs with no $K_7$ minor are two-apex

The 44-page, six-figure [manuscript](paper/k7-seven-connected-two-apex/main.pdf) establishes the $t = 7$ case of the large-graph structural theorem announced by Norin and Thomas, settling Conjecture 8.12 of Kawarabayashi and Mohar without using well-quasi-ordering:

1. **Two-apex structure (Theorem 1.1):** There exists an absolute constant $N_7$ such that every seven-connected $K_7$-minor-free graph on at least $N_7$ vertices becomes planar upon deleting at most two vertices.
2. **Degree-seven structure and $\delta \ge 8$ finiteness (Corollary 1.2):** Every such large graph is not $1$-apex and admits a planarising pair $\{a, b\}$ with at least twelve common neighbours of degree exactly $7$; in particular, only finitely many seven-connected $K_7$-minor-free graphs have minimum degree at least $8$.
3. **WQO-free order bound for $\mathrm{HC}_7$ (Corollary 1.3):** By the Four Colour Theorem, every seven-connected $K_7$-minor-free graph on at least $N_7$ vertices is six-colourable, and every minor-minimal non-six-colourable $K_7$-minor-free graph has fewer than $N_7 = N_0(\max\{7, 3\Theta - 1\})$ vertices.
4. **Sharp asymptotic extremal family (Corollary 1.4):** Every seven-connected $K_7$-minor-free graph on $n \ge N_7$ vertices has at most $5n - 15$ edges, with equality if and only if $G \cong K_2 \vee H$ for a five-connected planar triangulation $H$.

**Formal verification (100% unconditional end-to-end in Lean 4.35.0):** Built on Mathlib, `GraphMinor`, and the pinned `FourColorPlanarity` formalisation of Gonthier's proof of the Four Colour Theorem (adapted to `GraphMinor`'s plane embeddings in `Paper2/ExtBridges/FourColor/`), **Theorem 1.1 and all three corollaries (including Corollary 1.3 with the Four Colour Theorem discharged internally)** compile unconditionally with zero external theorem premises. Running `lake env lean --trust=0 VerifyIntegrated.lean` audits **34,945 first-party declarations** (under the repository library namespace `Paper2`) with zero `sorry`s, zero custom axioms, and dependencies restricted strictly to `[propext, Classical.choice, Quot.sound]`, together with four non-vacuity sanity witnesses and an independent `leanchecker` replay of the four-colour bridge and assembly; see the [verification guide](paper/k7-seven-connected-two-apex/lean/README.md).

### Graphs with no $K_7^-$ minor

Write $K_7^-$ for $K_7$ with one edge deleted. Building on the rooted-density and reducible-fragment machinery of [Dvořák](https://arxiv.org/abs/2609.13818v1) and [Dvořák, Norin and Rahman](https://arxiv.org/abs/2609.17760v1), the 16-page [manuscript](paper/k7minus-six-colour/main.pdf) establishes:

1. **Six-colourability (Norin–Totschnig Conjecture 21):** Every finite simple graph with no $K_7^-$ minor is six-colourable, strengthening the six-colourability theorems for $K_7^\vee$ ([Norin–Totschnig 2025](https://arxiv.org/abs/2507.03244v1)) and $K_7^=$ ([Dvořák–Norin–Rahman 2026](https://arxiv.org/abs/2609.17760v1)).
2. **Sharp 4-bilight density bound (Dvořák–Norin–Rahman Conjecture 1.5):** Every 4-bilight graph on $n \ge 3$ vertices with at least $4n-7$ edges contains a $K_7^-$ minor; for every $n \ge 8$, 4-bilight graphs with $4n-8$ edges avoid $K_7^-$ ([note](results/hc7minus_sharp_bilight_density.md)).
3. **Exact five-connected extremal characterisation:** Every five-connected graph on $n \ge 6$ vertices with at least $4n-8$ edges contains a $K_7^-$ minor unless it is isomorphic to $K_{2,2,2,2}$ ($24$ edges on $8$ vertices). Outside $K_{2,2,2,2}$, the maximum number of edges in a five-connected graph with no $K_7^-$ minor is $4n-9$ at every order $n \ge 6$, attained by $K_3 \vee C_{n-3}$ — one edge above the $4n-9$ threshold for $K_7^=$ ([Chang–Deng–Tang–Yang 2026](https://arxiv.org/abs/2609.26041v1); [source](paper/k7minus-six-colour/fiveconnected.tex)).

**Formal verification:** The [Lean 4 companion](paper/k7minus-six-colour/lean/README.md) (85 modules, `0` `sorry`s, `0` `axiom`s) formally verifies all four main theorems of the manuscript — six-colourability (Theorem 1.1), the five-connected $4n-8$ characterisation with unique exception $K_{2,2,2,2}$ (Theorem 1.2), the sharp $4$-bilight $4n-7$ bound (Theorem 2.1), and the five-rooted two-helper theorem (Theorem 4.1) — together with both all-order sharpness families, finite vertex Menger, and Mader's atom theorem, taking only the named published external literature theorems as explicit parameters (with three finite certificate checks via `native_decide`).

## Independent Specialist Paper

See [paper/README.md](paper/README.md) for scope reviews, additional parked drafts and preserved precursors.

- **[A matroid proof of bipartite contractibility](paper/bipartite-contractibility/main.pdf)** · [Zenodo DOI: 10.5281/zenodo.24784253](https://doi.org/10.5281/zenodo.24784253) ([TeX](paper/bipartite-contractibility/main.tex)) — A six-page computation-free proof via Edmonds' matroid union theorem that every scheme of every finite simple bipartite graph $H$ contains an $H$ minor rooted at all prescribed terminals, with a sharp intrinsic-radius-two refinement for paths of length at most three (answering Kündgen–Pelsmajer–Ramamurthi Section 8, proving Kriesell–Mohr property $(*)$ for all bipartite graphs, and repairing Biswal–Lee–Rao Lemma 3.2).

## Open Target: Hadwiger's Conjecture for t = 7 (`HC_7`)

**Status:** Conjectural target.

`HC_7` is not proved: whether every finite simple graph with no $K_7$ minor is six-colourable remains open. Counterexamples to the general Hadwiger conjecture for large $t$ ([Lean formalisation](https://github.com/EdouardBonnet/hadwiger-counterexample) · [review](archive/openai_math_review_2026-10-07/README.md)) satisfy $\alpha(G) \le 2$ and contain $K_7$ at large orders, while seven-connected double-apex planar triangulations reach $5n-15$ edges without a $K_7$ minor, placing `HC_7` beyond $4n-O(1)$ edge-density methods alone. Using C21 to supply spanning $K_7^-$ models in a hypothetical minimum counterexample, audited reductions restrict any nonsingleton deficient shore to an induced path over a three-connected complement with two fifth-row interior gates and subcubic common neighbourhoods with no $K_4$ minor; see the [research ledger](RESEARCH_LEDGER.md) and [active index](active/INDEX.md).

## Repository Structure & Verification

| Path | Role |
|---|---|
| [RESEARCH_LEDGER.md](RESEARCH_LEDGER.md) | Sole authoritative record of claim status, scope and audit pins |
| [active/INDEX.md](active/INDEX.md) | Navigation map for active `HC_7` targets and conditional routes |
| [paper/](paper/README.md) | Principal and specialist LaTeX manuscripts, PDFs and manuscript audits |
| [results/](results/README.md) | Promoted theorem proofs paired with hash-pinned `_audit.md` reviews |
| [barriers/](barriers/) | Explicit constructions refuting intermediate conjectures or mechanisms |
| [archive/](archive/) | Preserved historical snapshots, superseded routes and provenance |
| [AGENTS.md](AGENTS.md) | Research workflow, claim-labelling rules and verification standards |

Python tooling runs through [uv](https://docs.astral.sh/uv/) (documented in [tools/README.md](tools/README.md)):

```sh
uv sync --locked
uv run python3 tools/research_index.py check
uv run python3 tools/research_index.py report
```

## Licence

[MIT](LICENSE) applies to the code. See the [seven-vertex cuts preprint](paper/seven-cuts-k7/README.md#manuscript-licences--checksums) and the [seven-colour preprint](paper/k7-seven-colour/README.md#manuscript-and-provenance) for the scope of CC BY 4.0 in those directories.
