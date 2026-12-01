# Graphs with No K₇⁻ Minor and Hadwiger's Conjecture at t = 7

Research on six-colourability and extremal edge bounds for graphs excluding $K_7$ and its spanning subgraphs as minors, by Cavit Erginsoy.

**[Principal Paper (PDF)](paper/k7minus-six-colour/main.pdf)** · [Zenodo DOI: 10.5281/zenodo.24720654](https://doi.org/10.5281/zenodo.24720654) · [LaTeX Source](paper/k7minus-six-colour/main.tex) · [Internal Audit](paper/k7minus-six-colour/main_audit.md) · [Lean 4 Companion](paper/k7minus-six-colour/lean/README.md) · [All Manuscripts](paper/README.md) · [Research Ledger](RESEARCH_LEDGER.md)

## Principal Results: Graphs with No K₇⁻ Minor

**Status:** Written computation-free proofs with hash-pinned separate internal audits (not external peer review).

Write $K_7^-$ for $K_7$ with one edge deleted. Building on the rooted-density and reducible-fragment machinery of [Dvořák](https://arxiv.org/abs/2609.13818v1) and [Dvořák, Norin and Rahman](https://arxiv.org/abs/2609.17760v1), the 16-page [principal manuscript](paper/k7minus-six-colour/main.pdf) establishes:

1. **Six-colourability (Norin–Totschnig Conjecture 21):** Every finite simple graph with no $K_7^-$ minor is six-colourable, strengthening the six-colourability theorems for $K_7^\vee$ ([Norin–Totschnig 2025](https://arxiv.org/abs/2507.03244v1)) and $K_7^=$ ([Dvořák–Norin–Rahman 2026](https://arxiv.org/abs/2609.17760v1)).
2. **Sharp 4-bilight density bound (Dvořák–Norin–Rahman Conjecture 1.5):** Every 4-bilight graph on $n \ge 3$ vertices with at least $4n-7$ edges contains a $K_7^-$ minor; for every $n \ge 8$, 4-bilight graphs with $4n-8$ edges avoid $K_7^-$ ([note](results/hc7minus_sharp_bilight_density.md)).
3. **Exact five-connected extremal characterisation:** Every five-connected graph on $n \ge 6$ vertices with at least $4n-8$ edges contains a $K_7^-$ minor unless it is isomorphic to $K_{2,2,2,2}$ ($24$ edges on $8$ vertices). Outside $K_{2,2,2,2}$, the maximum number of edges in a five-connected graph with no $K_7^-$ minor is $4n-9$ at every order $n \ge 6$, attained by $K_3 \vee C_{n-3}$ — one edge above the $4n-9$ threshold for $K_7^=$ ([Chang–Deng–Tang–Yang 2026](https://arxiv.org/abs/2609.26041v1); [source](paper/k7minus-six-colour/fiveconnected.tex)).

**Formal verification:** The [Lean 4 companion](paper/k7minus-six-colour/lean/README.md) (85 modules, `0` `sorry`s, `0` `axiom`s) formally verifies all four main theorems of the manuscript — six-colourability (Theorem 1.1), the five-connected $4n-8$ characterisation with unique exception $K_{2,2,2,2}$ (Theorem 1.2), the sharp $4$-bilight $4n-7$ bound (Theorem 2.1), and the five-rooted two-helper theorem (Theorem 4.1) — together with both all-order sharpness families, finite vertex Menger, and Mader's atom theorem, taking only the named published external literature theorems as explicit parameters (with three finite certificate checks via `native_decide`).

## Independent Specialist Papers

Both manuscripts have self-contained computation-free proofs and separate internal audits; see [paper/README.md](paper/README.md) for scope reviews and preserved precursors.

- **[A matroid proof of bipartite contractibility](paper/bipartite-contractibility/main.pdf)** ([TeX](paper/bipartite-contractibility/main.tex)) — Proves via matroid union that every scheme of every finite simple bipartite graph $H$ contains an $H$ minor rooted at all prescribed terminals, with a sharp intrinsic-radius-two refinement for paths of length at most three (answering Kündgen–Pelsmajer–Ramamurthi Section 8 and repairing Biswal–Lee–Rao Lemma 3.2).
- **[Paired clique minors from connected regions](paper/paired-clique-regions/main.pdf)** ([TeX](paper/paired-clique-regions/main.tex)) — Establishes sharp necessary and sufficient conditions and a polynomial-time construction for $K_t$ minors whose branch sets each pair vertices across two prescribed terminal sets.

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

[MIT](LICENSE).
