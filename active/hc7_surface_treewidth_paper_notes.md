# Held Draft Notes: Surface Obstructions, Logarithmic Treewidth, and Vortex Bounds for $HC_7$

**Status:** Concept bullets only (held — not writing manuscript yet; waiting for a stronger Rung 2 / $N_2$–$N_1$ structural advance). All listed theorems below are audited `GREEN` on `main`.

## Core Storyline (Banked `GREEN` Ingredients)

1. **Low-genus colouring & deletion obstructions** (`results/hc7_surface_precolouring_and_treewidth.md`):
   - `HC_7` holds unconditionally if deleting $\le 1$ vertex leaves Euler genus $\le 2$, or deleting an arbitrary independent set leaves a projective-planar graph.
   - Every 6-chromatic 2-vertex deletion (in particular every nonedge) of a minimum host leaves Euler genus $\ge 3$.
   - Deletion transversals ($\tau_{K_6} \ge 2$, $\tau_{K_5} \ge 4$, $\tau_{K_6^-} \ge 3$, $\tau_{K_{3,4}} \ge 3$) and global adjacent-apex cap $\Delta(G[N(a) \cap N(b)]) \le 3$ (Proposition 4).
   - Surface precolouring + equal-pattern path-contraction reduction (Theorem 3, Corollary 3.2).

2. **Unconditional logarithmic treewidth** (`results/hc7_unconditional_log_treewidth.md`):
   - Adjacent-apex planar-disk bound $|W| \le 109|C| - 324$ at all $\delta(G) \ge 7$ via 8-line Two-Star Contraction (forbidding adjacent interior degree-5 pairs) + two-hop discharging (Theorem 1; verified by `hc7_rung1_discharging_check.py`).
   - Closes Corollary 3.2(ii) unconditionally: **$\operatorname{tw}(G) \le c_0 \log(n+1)$ for every $n$-vertex minimum $HC_7$ host** (Corollary 1.1).
   - Explicit lean-tree-decomposition order bound $|V(G)| \le N(W)$ at bounded width $W$ (Theorem 3).

3. **All-surfaces linear piece-to-vortex bound & crossing bounds** (`results/hc7_spherical_piece_and_vortex_bounds.md`, `hc7_unconditional_log_treewidth.md`):
   - Dvořák–Thomas Theorem 12 non-null surfaces lie in $\{S_0, N_1, N_2\}$ with $\le 2$ major apices on $S_0$ and $0$ on $N_1, N_2$.
   - Every nondegenerate piece has $X_i \neq \varnothing$ and linear embedded order in $|X_i|$: $|V(F_i)| \le 7|X_i|$ on $N_1, N_2$ and $|V(F_i)| \le \max\{650, 2\beta(\beta+1)\}|X_i|$ on $S_0$ (via Theorem 12(d) + planar bipartite $|U| \le |X|$ + global discharging Lemma 1.1).
   - Explicit linear order bounds for minimum hosts after deleting $b$ edges or $\le 2$ vertices + $k$ crossings on Euler genus $g \le 2$.

4. **Complete Klein-bottle tangle elimination & bounded independent deletions** (`results/hc7_klein_bottle_tangle_elimination.md`):
   - Fixed 4-connected flat Klein-bottle triangulation $T$: every weakly 4-connected host with a $T$ minor embeds in $N_2$ or contains $K_7$ (via Hegde–Thomas Theorem 2.1 + Koman 1-crossing drawing; Types 1, 3, 5 only).
   - No 7-connected $K_7$-minor-free graph has any sufficiently representative Klein-bottle minor; every sufficiently high-order Dvořák–Thomas Theorem 28 tangle arrangement lives strictly on **$\{S_0, N_1\}$ (Euler genus $\le 1$)**.
   - Bounded order $|V(G)| \le N(g, h, k)$ for minimum hosts embedding in arbitrary fixed Euler genus $g$ after deleting an independent set of size $\le h$ and $\le k$ edges.
   - Sharp 4-connected $N_1 + 1$ edge one-enlargement barrier & conditional two-defect $N_1$ closure.

5. **Sharp boundaries & explicit barriers:**
   - Sharp $(3,2,1)$ metric-separated exterior-path thresholds on $(S_0, N_1, N_2)$ (including $N_1 + 1$ edge obstruction).
   - Tight local flat-torus equality characterization (`active/experiments/hc7_rung1_disk_probe/curvature.md`), mixed-list parity-strip & padded degree-floor barriers, 14-vertex 7-connected $K_2 \vee I_{12}$ multicuff/cross-packing-1 barrier, unrooted high-face-width $N_2$ cross barrier, and arbitrarily deep degree-9 forced-trace disk barrier (proving fixed-trace local reductions cannot beat $\Theta(\log n)$).

## What Would Elevate This to a Landmark Paper
- Eliminating $N_1$ high-order tangles too (forcing **every** high-order tangle onto the sphere $S_0$!), OR closing constant treewidth $\operatorname{tw}(G) \le C$ (Rung 2).
