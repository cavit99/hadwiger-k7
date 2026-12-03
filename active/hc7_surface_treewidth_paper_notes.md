# Held Draft Notes: Surface Obstructions, Logarithmic Treewidth, and Vortex Bounds for $HC_7$

**Status:** Concept bullets only (held until paper architecture decision: split into Paper A [Pure Structure: $N_2 + N_1 \to S_0$] + Paper B [$HC_7$ Logarithmic Treewidth & Piece Bounds], or one combined flagship paper). All listed theorems below are audited `GREEN` on `main`.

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

4. **Complete non-spherical tangle elimination — Klein bottle ($N_2$) AND projective plane ($N_1$) $\implies$ sphere-only ($S_0$) high-order tangles** (`results/hc7_klein_bottle_tangle_elimination.md`, `results/hc7_projective_plane_tangle_elimination.md`):
   - **Klein bottle ($N_2$):** Fixed 4-connected flat Klein-bottle triangulation $T$: every weakly 4-connected host with a $T$ minor embeds in $N_2$ or contains $K_7$ (via Hegde–Thomas Theorem 2.1 + Koman 1-crossing drawing; Types 1, 3, 5 only). Excludes high-representativity $N_2$ minors for all weakly 4-connected $K_7$-minor-free graphs with $\delta \ge 7$.
   - **Projective plane ($N_1$):** Fixed projective-plane triangulation $P$: **every 7-connected graph with a $P$ minor contains $K_7$** (Theorem A), giving a fixed representativity threshold $R_1$ (via $97 \cdot 2^{|A|}$ low-contact component bound, Möbius-band rooted $K_5$ + Liu–Thomas Theorems 5.2 & 5.8, projective Euler diameter collapse, and Thilikos–Wiederrecht Lemmas 28 & 31 tangle-preserving vortex surgery; finite cuff model checked by `verify_cuff_model.py`).
   - **Combined Sphere-Only Tangle Theorem:** **Every sufficiently high-order Dvořák–Thomas Theorem 28 tangle arrangement of every 7-connected $K_7$-minor-free graph (and every minimum $HC_7$ host) has surface strictly $S_0$** (Theorem B) — structurally sharp by $K_2 \vee H$ for 5-connected cylindrical planar triangulations $H$ of unbounded treewidth.
   - **Bounded independent deletions:** $|V(G)| \le N(g, h, k)$ for minimum hosts embedding in arbitrary fixed Euler genus $g$ after deleting an independent set of size $\le h$ and $\le k$ edges.

5. **WQO-free computable constant treewidth & bounded order for $HC_7$, plus structural $\delta \ge 8$ treewidth bound and dispersed two-apex planarity** (`results/hc7_constant_treewidth_and_bounded_order.md`):
   - **Theorem A (WQO-free, unconditionally computable $C, N$):** Every minor-minimal counterexample to $HC_7$ (at all minimum degrees, including $\delta(G) = 7$) satisfies $\operatorname{tw}(G) \le C$ and $|V(G)| \le N$, via anchored internally 4-connected plane torso + Fabila-Monroy–Wood Theorem 9 facial cover (Lemma A.1), multi-pair two-star discharging with exact $2|S|$ Euler face-length cancellation (Lemma A.2), and an Arnon-free effective initial portrayal from GSW Flat Mesh Theorem 6.2 + KTW 11.4 post-Claim-1 (verified by `verify_charges.py` and `verify_families.py`).
   - **Corollary A.3 (purely structural):** Every 7-connected $K_7$-minor-free graph with $\delta(G) \ge 8$ satisfies $\operatorname{tw}(G) \le C$.
   - **Theorem 3 (purely structural):** Two dispersed apices on $S_0$ force global 2-apex planarity ($G - \{a, b_0\}$ planar); accompanied by linear nested-triangle two-apex patch bounds (Theorem 1), 4-vertex common-neighbour cap $97$ (Proposition 4), and the single-dispersed-vertex dichotomy (Theorem 9).

6. **Complete Norin–Thomas for $K_7$ (purely structural, WQO-free) & finiteness of $\delta \ge 8$** (`results/hc7_high_order_tangle_two_apex.md`, `results/hc7_bounded_treewidth_two_apex.md`):
   - **High-order tangle half (`hc7_high_order_tangle_two_apex.md`):** Every 7-connected $K_7$-minor-free graph with tangle order $\ge \Theta$ (equivalently $\operatorname{tw}(G) \ge 3\Theta$) is globally 2-apex planar, via annular minimal separators + DeVos–Seymour disk bounds, deletion-robust Euler curvature, Liu–Thomas spider packing + flow augmentation, and a 104-rung circular ladder into Norin–Thomas Theorem (10.2) (verified by `verify_collar.py` and `verify_pinwheel_routing.py`).
   - **Bounded-treewidth half & Full Norin–Thomas for $K_7$ (`hc7_bounded_treewidth_two_apex.md`):** Explicit WQO-free bound $N_0(w)$ such that every 7-connected $K_7$-minor-free graph with $\operatorname{tw}(G) \le w$ and $|V(G)| \ge N_0(w)$ is 2-apex planar (Main Theorem, bypassing printed KNTW (L6) with a self-contained return lemma; verified by `verify_models.py`), giving **finiteness of $\delta \ge 8$ 7-connected $K_7$-minor-free graphs** (Corollary 4), 4CT bounded-order $HC_7$ (Corollary 5), and **Full Norin–Thomas for $K_7$**: every 7-connected $K_7$-minor-free graph on $\ge N_7 = N_0(\max\{1, 3\Theta - 1\})$ vertices is 2-apex planar (Corollary 6).
   - **Finite census (`active/experiments/hc7_jorgensen7_census/FINDINGS.md`):** Exhaustively certifies zero counterexamples to all-order $K_7$-Jørgensen through $n \le 14$ (only the two icosahedral joins among all $\delta \ge 7$ $K_7$-minor-free graphs), zero $\delta \ge 8$ through $n \le 15$, and zero counterexamples across 172,458 targeted graphs.

7. **Sharp boundaries & explicit barriers:**
   - Sharp $(3,2,1)$ metric-separated exterior-path thresholds on $(S_0, N_1, N_2)$ (including $N_1 + 1$ edge obstruction), 4-connected $N_1 + 1$ edge one-enlargement barrier, and twin-freeness counterexample.
   - Tight local flat-torus equality characterization (`active/experiments/hc7_rung1_disk_probe/curvature.md`), mixed-list parity-strip & padded degree-floor barriers, 14-vertex 7-connected $K_2 \vee I_{12}$ multicuff/cross-packing-1 barrier, unrooted high-face-width $N_2$ cross barrier, and arbitrarily deep degree-9 forced-trace disk barrier (proving fixed-trace local reductions cannot beat $\Theta(\log n)$).

## Recommended Publication Architecture
- **Paper A (Purely Structural — Ready & Structurally Sharp):** *High-order tangles of 7-connected $K_7$-minor-free graphs are spherical* ($N_2$ + $N_1$ exclusions $\implies S_0$-only high-order tangles + $K_2 \vee H$ sharpness; zero colouring/discharging dependencies).
- **Paper B (Chromatic / $HC_7$ Treewidth — Hold if pushing Rung 2 further on $S_0$):** *Unconditional logarithmic treewidth and spherical piece bounds for minimum counterexamples to Hadwiger's conjecture for $K_7$* (citing Paper A cleanly).
- *(Alternative: combine Paper A + Paper B into one flagship JCTB submission if pausing the spherical Rung 2 colouring attack here.)*
