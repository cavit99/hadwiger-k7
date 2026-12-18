# Seven-vertex cuts in 7-contraction-critical graphs

**Cavit Erginsoy · Verification materials · Version 1 · 18 December 2026**

Theorem 1.1 proves that every seven-vertex cut in a $7$-contraction-critical graph leaves two components, one of which is a single vertex of degree seven — refining Mader's $7$-connectivity theorem for $k=7$ and resolving the sole boundary case left by $8$-connectivity for $k \ge 8$. As consequences, every $7$-contraction-critical graph with minimum degree at least eight is $8$-connected (Corollary 1.2), and in the non-complete case contracting an edge $xy$ preserves $7$-connectivity if and only if $x$ and $y$ have no common neighbour of degree seven (Corollary 1.3). We also prove that for $k \ge 7$, every separating set $T$ of size at most $k$ in a $k$-contraction-critical graph satisfies $\alpha(G[T]) \le |T| - 4$ (Theorem 1.4).

The Section 6 disjoint-triple elimination has an independently replayable RUP + minor-model supplement (`103` proof certificates, `7` minor-model files, ~17 seconds in Python). Theorem 1.1, Corollaries 1.2–1.3, and Theorem 1.4 have also been formally verified in Lean 4.35 conditional on the cited external theorems listed below, and independently kernel-replayed via `leanchecker --fresh`.

## Quick start

[Read the paper](main.pdf) · [Zenodo DOI: 10.5281/zenodo.25396435](https://doi.org/10.5281/zenodo.25396435) · [LaTeX source](main.tex) · [Main Lean theorem](lean/Section6Pilot/PaperFourMain.lean) · [Lean replay receipt](logs/PaperFourMain.fresh.replay) · [Supplement receipt](logs/supplement-check.txt)

From the repository root, run `cd paper/seven-cuts-k7`. The [verification ZIP on Zenodo](https://zenodo.org/records/25396435/files/seven-cuts-k7-verification.zip) bundles the same manuscript source, RUP supplement, Lean 4.35 closure, and replay receipts. See also the [research ledger](../../RESEARCH_LEDGER.md).

### 1. Replay the Section 6 RUP + minor-model supplement (~17 s)

Requires Python 3 and `python-sat` (no network, witness finder, or SAT solver search needed for replay):

```sh
cd supplement
python3 -B check.py > checked && cmp checked manifest
```

Expected result: exit status `0`, 103 matching rows (`85` local, `9` paired, `2` ordered, `7` joint), identical to [logs/supplement-check.txt](logs/supplement-check.txt). See [supplement/README.md](supplement/README.md) for full format documentation and optional certificate regeneration from scratch using `joint_models.cpp` and CaDiCaL.

### 2. Replay the Lean 4.35 formalisation

Install [Elan](https://lean-lang.org/install/) (`leanprover/lean4:v4.35.0`, pinned in [lean/lean-toolchain](lean/lean-toolchain)) and build the repository's shared Lean 4.35 environment in [paper/k7-seven-connected-two-apex/lean](../k7-seven-connected-two-apex/lean/README.md) once (which provides Mathlib and the five imported `Paper2.*` base modules: `Paper2.Basic`, `Paper2.Corollaries`, `Paper2.ExtBridges.MaderFinite`, `Paper2.ExtMader.ComponentColouring`, and `Paper2.ExtMader.Mader1968b`).

Then from `paper/seven-cuts-k7/lean`:

```sh
./replay.sh
```

This compiles all **1,429 local transitive modules** (`917` `PaperFour`, `491` `Section6Pilot`, `17` `C21`, plus `MaderEdgeBound`, `SevenColour`, `DNRConnectivity`, `Paper2Adapters`) with `lean -j1 --trust=0` and runs `leanchecker --fresh -v Section6Pilot.PaperFourMain`. All 1,429 modules contain zero `sorry`, `admit`, `axiom`, `native_decide`, or `implemented_by` declarations. Reference receipts:

- [logs/PaperFourMain.replay](logs/PaperFourMain.replay): `#print axioms` reports strictly `[propext, Classical.choice, Quot.sound]` for both `paper4_seven_cut_theorem` and `paper4_both_corollaries`, and `leanchecker -v` returns `PASS`.
- [logs/PaperFourMain.fresh.replay](logs/PaperFourMain.fresh.replay): `leanchecker --fresh -v Section6Pilot.PaperFourMain` from an empty kernel environment returns `FRESH_PASS`.

## Explicit Literature Premises (`PaperFour.DenseLiterature.Literature G`)

Mader (1968, Satz 6) and finite vertex Menger's theorem are proved internally (`Paper2.ExtMader.Mader1968b`, `C21.Linkage.menger`); planarity uses Wagner's (1937) forbidden-minor characterisation. Theorem 1.1 and Corollaries 1.2–1.3 take the following cited external theorems as explicit hypotheses (distinct from Lean's foundational axioms):

| Hypothesis field | Cited external theorem |
|---|---|
| `route.web` | Fabila-Monroy & Wood (2013, Lem. 2) / Seymour–Thomassen Two Paths web |
| `route.euler` | Planar edge bound $\|E\| + 6 \le 3\|V\|$ ($\|V\| \ge 3$) |
| `route.four` | Robertson, Sanders, Seymour & Thomas (1997), Four Colour Theorem |
| `route.rst` | Robertson, Seymour & Thomas (1993, (3.4)–(3.5)), 3-pin legless tripod |
| `fmw6` | Fabila-Monroy & Wood (2013, Thm. 6) + Tutte/Whitney peripheral facial cycles |
| `niuzhang` | Niu & Zhang (2009, Thm. 1.10, $k=5$) |
| `kriesell_mohr` | Kriesell & Mohr (2022, Def. 1 & Thm. 7) |
| `martinsson_steiner` | Martinsson & Steiner (2024, Thm. 1.3) |
| `whitney_faces`, `planar_deg5_rot`, `whitney_paste`, `disk_glue5` | Whitney (1932) / standard planar-embedding topology |

Theorem 1.4 (`thm:palette`) is verified separately in [lean/PaperFour/PaletteCriticalSixBound.lean](lean/PaperFour/PaletteCriticalSixBound.lean) ($k = 7$) and [lean/PaperFour/PaletteBoundOnConnectedCut.lean](lean/PaperFour/PaletteBoundOnConnectedCut.lean) (general $k \ge 7$ assuming $7$-connectivity).

## Manuscript, licences & checksums

- [main.tex](main.tex), [references.bib](references.bib), and [main.bbl](main.bbl) accompany [main.pdf](main.pdf) (37 pages). To rebuild without modifying the tracked PDF, run `tectonic main.tex --outdir "$(mktemp -d)"`.
- The article, manuscript source, guide, logs, and proof certificates are released under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The Lean, Python, shell, and C++ code in this directory is released under the [MIT License](LICENSE-MIT.txt).
- To verify every file in this release directory: `shasum -a 256 -c SHA256SUMS` (macOS) or `sha256sum -c SHA256SUMS` (Linux).
