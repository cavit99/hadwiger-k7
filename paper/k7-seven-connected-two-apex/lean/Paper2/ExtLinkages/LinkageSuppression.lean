module

public import Paper2.ExtLinkages.DegreeTwoWidth
public import Paper2.ExtLinkages.IrrelevantVertex

/-! Series reduction for prescribed linkages. These reductions are used on
the auxiliary width graph, so a ring in the original drawing need not be
shortened when the irrelevant vertex lies on it. -/

@[expose] public section

namespace Paper2.ExtLinkages

open Set SimpleGraph GraphMinor GraphMinor.GM05

variable {V : Type} {H : (⊤ : SimpleGraph V).Subgraph} {v : V}

private theorem compress_walk {x y : V} (W : H.spanningCoe.Walk x y)
    (hx : x ∈ H.verts \ {v}) (hy : y ∈ H.verts \ {v}) :
    ∃ U : (eliminateVertex H v).spanningCoe.Walk x y, U.support ⊆ W.support := by
  classical
  suffices ∀ n {x y : V} (W : H.spanningCoe.Walk x y), W.length = n →
      x ∈ H.verts \ {v} → y ∈ H.verts \ {v} →
      ∃ U : (eliminateVertex H v).spanningCoe.Walk x y, U.support ⊆ W.support from
    this W.length W rfl hx hy
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x y W hn hx hy
    cases W with
    | nil => exact ⟨.nil, fun _ h => h⟩
    | @cons _ z _ hxz T =>
      by_cases hz : z = v
      · subst z
        cases T with
        | nil => exact (hy.2 rfl).elim
        | @cons _ t _ hvt R =>
          have ht : t ∈ H.verts \ {v} := ⟨H.edge_vert hvt.symm, hvt.ne.symm⟩
          have hlt : R.length < n := by rw [← hn]; simp
          obtain ⟨U, hU⟩ := ih R.length hlt R rfl ht hy
          by_cases hxt : x = t
          · subst t
            exact ⟨U, fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hU h))⟩
          · have he : (eliminateVertex H v).spanningCoe.Adj x t :=
              ⟨hxt, hx, ht, Or.inr ⟨hxz.symm, hvt⟩⟩
            refine ⟨.cons he U, ?_⟩
            intro w hw
            rcases List.mem_cons.mp hw with rfl | hw
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hU hw))
      · have hz' : z ∈ H.verts \ {v} := ⟨H.edge_vert hxz.symm, hz⟩
        have hlt : T.length < n := by rw [← hn]; simp
        obtain ⟨U, hU⟩ := ih T.length hlt T rfl hz' hy
        have he : (eliminateVertex H v).spanningCoe.Adj x z :=
          ⟨hxz.ne, hx, hz', Or.inl hxz⟩
        refine ⟨.cons he U, ?_⟩
        intro w hw
        exact List.mem_cons.mpr ((List.mem_cons.mp hw).imp id (fun h => hU h))

private theorem expand_walk {x y : V} (W : (eliminateVertex H v).spanningCoe.Walk x y)
    (hx : x ≠ v) :
    ∃ U : H.spanningCoe.Walk x y, (∀ z ∈ U.support, z ∈ W.support ∨ z = v) ∧
      (v ∈ U.support → ∃ z ∈ W.support, ∃ t ∈ W.support, z ≠ t ∧ H.Adj v z ∧ H.Adj v t) := by
  classical
  induction W with
  | @nil x =>
    exact ⟨.nil, fun z hz => Or.inl hz, fun hz => (hx (List.mem_singleton.mp hz).symm).elim⟩
  | @cons x z y he T ih =>
    obtain ⟨U, hU, hvU⟩ := ih he.2.2.1.2
    rcases he.2.2.2 with h | ⟨hvx, hvz⟩
    · refine ⟨.cons h U, ?_, ?_⟩
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact Or.inl List.mem_cons_self
        · exact (hU _ ht).imp (List.mem_cons_of_mem _) id
      · intro hv
        have hv' : v ∈ U.support := (List.mem_cons.mp hv).resolve_left hx.symm
        obtain ⟨p, hp, q, hq, hpq, hvp, hvq⟩ := hvU hv'
        exact ⟨p, List.mem_cons_of_mem _ hp, q, List.mem_cons_of_mem _ hq, hpq, hvp, hvq⟩
    · refine ⟨.cons hvx.symm (.cons hvz U), ?_, fun _ => ?_⟩
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact Or.inl List.mem_cons_self
        · rcases List.mem_cons.mp ht with rfl | ht
          · exact Or.inr rfl
          · exact (hU _ ht).imp (List.mem_cons_of_mem _) id
      · exact ⟨x, List.mem_cons_self, z, List.mem_cons_of_mem _ T.start_mem_support,
          he.1, hvx, hvz⟩

/-- Suppression away from the terminals retains a linkage with the same
pairing and uses only vertices of the original linkage. -/
theorem PairedLinkage.compress_at {k : ℕ} {a b : Fin k → V}
    (P : PairedLinkage H.spanningCoe a b)
    (ht : terminals a b ⊆ H.verts \ {v}) :
    ∃ Q : PairedLinkage (eliminateVertex H v).spanningCoe a b, Q.support ⊆ P.support := by
  classical
  choose W hW using fun i =>
    compress_walk (P.walk i) (ht (Or.inl (mem_range_self i))) (ht (Or.inr (mem_range_self i)))
  let Q : PairedLinkage (eliminateVertex H v).spanningCoe a b := {
    walk := fun i => (W i).bypass
    isPath := fun i => (W i).bypass_isPath
    disjoint := fun i j hij => (P.disjoint hij).mono
      (fun _ hx => hW i ((W i).support_bypass_subset_support hx))
      (fun _ hx => hW j ((W j).support_bypass_subset_support hx)) }
  exact ⟨Q, fun _ ⟨i, hx⟩ => ⟨i, hW i ((W i).support_bypass_subset_support hx)⟩⟩

/-- A linkage lifts through degree-two suppression. The only additional
vertex it can use is the suppressed vertex, even if a parallel edge was
coalesced during suppression. -/
theorem PairedLinkage.expand_at [Finite V] {k : ℕ} {a b : Fin k → V}
    (P : PairedLinkage (eliminateVertex H v).spanningCoe a b)
    (hd : (H.neighborSet v).ncard ≤ 2) (ha : ∀ i, a i ≠ v) :
    ∃ Q : PairedLinkage H.spanningCoe a b, Q.support ⊆ insert v P.support := by
  classical
  choose W hW hv using fun i => expand_walk (P.walk i) (ha i)
  have hD : Pairwise fun i j => Disjoint {z | z ∈ (W i).support} {z | z ∈ (W j).support} := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro z hi hj
    by_cases he : z = v
    · subst z
      obtain ⟨p, hp, q, hq, hpq, hvp, hvq⟩ := hv i hi
      obtain ⟨t, ht, _, _, _, hvt, _⟩ := hv j hj
      have hpt : p ≠ t := fun e => Set.disjoint_left.mp (P.disjoint hij) hp (e.symm ▸ ht)
      have hqt : q ≠ t := fun e => Set.disjoint_left.mp (P.disjoint hij) hq (e.symm ▸ ht)
      have hs : ({p, q, t} : Set V) ⊆ H.neighborSet v := by
        rintro _ (rfl | rfl | rfl)
        · exact hvp
        · exact hvq
        · exact hvt
      have hc := (ncard_le_ncard hs (toFinite _)).trans hd
      rw [ncard_insert_of_notMem (by simp [hpq, hpt]), ncard_pair hqt] at hc
      omega
    · exact Set.disjoint_left.mp (P.disjoint hij) ((hW i z hi).resolve_right he)
        ((hW j z hj).resolve_right he)
  let Q : PairedLinkage H.spanningCoe a b := {
    walk := fun i => (W i).bypass
    isPath := fun i => (W i).bypass_isPath
    disjoint := fun i j hij => (hD hij).mono
      (fun _ hx => (W i).support_bypass_subset_support hx)
      (fun _ hx => (W j).support_bypass_subset_support hx) }
  refine ⟨Q, ?_⟩
  rintro z ⟨i, hz⟩
  exact (hW i z ((W i).support_bypass_subset_support hz)).elim
    (fun h => Or.inr ⟨i, h⟩) Or.inl

private theorem support_inside {x y : V} (W : H.spanningCoe.Walk x y) (hx : x ∈ H.verts) :
    ∀ z ∈ W.support, z ∈ H.verts := by
  induction W with
  | nil => intro z hz; exact (List.mem_singleton.mp hz).symm ▸ hx
  | cons he T ih =>
    intro z hz
    exact (List.mem_cons.mp hz).elim (fun h => h.symm ▸ hx) (ih (H.edge_vert he.symm) _)

private theorem width_of_subgraph_coe [Finite V] (H : (⊤ : SimpleGraph V).Subgraph)
    {w : ℕ} (hw : Treewidth H.coe ≤ w) : TreeWidthLE H w := by
  let K := asHypergraph H.coe
  obtain ⟨I, hI, T, τ, hT, hτ⟩ := GM10.exists_treeDecomposition_eq_treeWidthPlusOne K
  let χ (i : I) : Set V := Subtype.val '' (τ i).vertexSet
  refine ⟨I, hI, T, χ, ⟨hT.isTree, ?_, ?_, ?_⟩, ?_⟩
  · ext v
    constructor
    · rintro hv
      obtain ⟨i, x, _, rfl⟩ := mem_iUnion.mp hv
      exact x.property
    · intro hv
      have hx : (⟨v, hv⟩ : H.verts) ∈ K.vertexSet := mem_univ _
      obtain ⟨i, hi⟩ := hT.vertex_mem_iff.mp hx
      exact mem_iUnion.mpr ⟨i, ⟨⟨v, hv⟩, hi, rfl⟩⟩
  · intro x y hxy
    let u : H.verts := ⟨x, H.edge_vert hxy⟩
    let v : H.verts := ⟨y, H.edge_vert hxy.symm⟩
    have he : s(u, v) ∈ K.edgeSet := hxy
    have hl : (Graph.ofSimpleGraph H.coe).IsLink s(u, v) u v := by
      rw [Graph.ofSimpleGraph_isLink]
      exact ⟨rfl, hxy⟩
    obtain ⟨i, hi⟩ := hT.edge_mem_iff.mp he
    exact ⟨i, ⟨u, hT.ends_subset_vertexSet_of_edge_mem hi hl.inc_left, rfl⟩,
      ⟨v, hT.ends_subset_vertexSet_of_edge_mem hi hl.inc_right, rfl⟩⟩
  · intro i j k hp z ⟨⟨u, hu, hu'⟩, ⟨v, hv, hv'⟩⟩
    have he : v = u := Subtype.ext (hv'.trans hu'.symm)
    subst v
    exact ⟨u, (hT.inter_le hp).vertexSet_subset ⟨hu, hv⟩, hu'⟩
  · intro i
    rw [Set.ncard_image_of_injective _ Subtype.val_injective]
    apply (GM10.ncard_vertexSet_le_treeDecompWidthPlusOne τ i).trans
    unfold Treewidth GM10.treeWidth at hw
    change (GM10.treeWidthPlusOne K : ℤ) - 1 ≤ w at hw
    omega

private theorem width_of_unavoidable_host [Finite V] {k l w : ℕ} {a b : Fin k → V}
    (H : (⊤ : SimpleGraph V).Subgraph) (pins : Fin l ↪ V)
    (ht : PairedLinkage.terminals a b ∪ range pins ⊆ H.verts)
    (P : PairedLinkage H.spanningCoe a b) (hd : Disjoint P.support (range pins))
    (hcover : ∀ Q : PairedLinkage H.spanningCoe a b, Disjoint Q.support (range pins) →
      H.verts ⊆ Q.support ∪ range pins)
    (hirr : ∀ {U : Type} [Finite U] {J : SimpleGraph U} {x y : Fin k → U}
      (p : Fin l ↪ U) (P : PairedLinkage J x y), (w : ℤ) ≤ Treewidth J →
      Disjoint P.support (range p) →
      ∃ v ∉ range p, ∃ Q : PairedLinkage J x y, Disjoint Q.support (range p) ∧ v ∉ Q.support) :
    TreeWidthLE H w := by
  classical
  let f := H.coeEmbeddingSpanningCoe.toHom
  let a' (i : Fin k) : H.verts := ⟨a i, ht (Or.inl (Or.inl (mem_range_self i)))⟩
  let b' (i : Fin k) : H.verts := ⟨b i, ht (Or.inl (Or.inr (mem_range_self i)))⟩
  let pins' : Fin l ↪ H.verts := ⟨fun i => ⟨pins i, ht (Or.inr (mem_range_self i))⟩,
    fun _ _ h => pins.injective (congrArg Subtype.val h)⟩
  let W (i : Fin k) : H.coe.Walk (a' i) (b' i) :=
    (P.walk i).induce H.verts (support_inside (P.walk i) (a' i).property)
  have hW (i) : (W i).map f = P.walk i := Walk.map_induce ..
  have hmem (i : Fin k) {x : H.verts} (hx : x ∈ (W i).support) : x.val ∈ (P.walk i).support := by
    have hi : x.val ∈ ((W i).map f).support :=
      (Walk.support_map f (W i)).symm ▸ List.mem_map.mpr ⟨x, hx, rfl⟩
    exact hW i ▸ hi
  let P' : PairedLinkage H.coe a' b' := {
    walk := W
    isPath := fun i => ((hW i).symm ▸ P.isPath i).of_map
    disjoint := fun i j hij => Set.disjoint_left.mpr fun _ hi hj =>
      Set.disjoint_left.mp (P.disjoint hij) (hmem i hi) (hmem j hj) }
  apply width_of_subgraph_coe H
  by_contra! hw
  have hd' : Disjoint P'.support (range pins') := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨i, h⟩ ⟨j, rfl⟩
    exact Set.disjoint_left.mp hd ⟨i, hmem i h⟩ (mem_range_self j)
  obtain ⟨v, hv, Q, hQ, hvQ⟩ := hirr pins' P' (le_of_lt hw) hd'
  let Q' : PairedLinkage H.spanningCoe a b := {
    walk := fun i => (Q.walk i).map f
    isPath := fun i => (Q.isPath i).map Subtype.val_injective
    disjoint := by
      intro i j hij
      apply Set.disjoint_left.mpr
      intro z hi hj
      change z ∈ ((Q.walk i).map f).support at hi
      change z ∈ ((Q.walk j).map f).support at hj
      rw [Walk.support_map f (Q.walk i), List.mem_map] at hi
      rw [Walk.support_map f (Q.walk j), List.mem_map] at hj
      obtain ⟨x, hx, rfl⟩ := hi
      obtain ⟨y, hy, hyx⟩ := hj
      have he : y = x := Subtype.ext hyx
      exact Set.disjoint_left.mp (Q.disjoint hij) hx (he ▸ hy) }
  have hmem' {x : H.verts} (hx : x.val ∈ Q'.support) : x ∈ Q.support := by
    obtain ⟨i, hi⟩ := hx
    change x.val ∈ ((Q.walk i).map f).support at hi
    obtain ⟨y, hy, hyx⟩ := List.mem_map.mp (Walk.support_map f (Q.walk i) ▸ hi)
    exact ⟨i, (Subtype.ext hyx : y = x) ▸ hy⟩
  have hdQ : Disjoint Q'.support (range pins) := by
    apply Set.disjoint_left.mpr
    rintro _ hx ⟨i, rfl⟩
    exact Set.disjoint_left.mp hQ (hmem' (x := pins' i) hx) (mem_range_self i)
  rcases hcover Q' hdQ v.property with hv' | ⟨i, hi⟩
  · exact hvQ (hmem' hv')
  · exact hv ⟨i, Subtype.ext hi⟩

/-- Pins and the vertices of degree at least three suffice for applying the
irrelevant-vertex theorem. The other vertices are suppressed in the width
argument, and any new linkage lifts back to the original graph. -/
theorem width_of_unavoidable_linkage_anchors (K : ℕ) :
    ∃ w : ℕ, ∀ {V : Type} [Finite V] {k l : ℕ} {a b : Fin k → V}
      (H : (⊤ : SimpleGraph V).Subgraph) (pins : Fin l ↪ V) (A : Set V)
      (P : PairedLinkage H.spanningCoe a b),
      k + l ≤ K → PairedLinkage.terminals a b ∪ range pins ⊆ A → A ⊆ H.verts →
      Disjoint P.support (range pins) → (∀ v ∈ H.verts \ A, (H.neighborSet v).ncard ≤ 2) →
      (∀ Q : PairedLinkage H.spanningCoe a b, Disjoint Q.support (range pins) →
        A ⊆ Q.support ∪ range pins) → TreeWidthLE H (max 2 w) := by
  obtain ⟨w, hw⟩ := kw2010_irrelevant_vertex_with_pins K
  refine ⟨w, ?_⟩
  intro V _ k l a b H pins A P hk ht hA hd hdeg hcover
  have step (n : ℕ) : ∀ (J : (⊤ : SimpleGraph V).Subgraph),
      J.verts.ncard = n → A ⊆ J.verts →
      (∀ v ∈ J.verts \ A, (J.neighborSet v).ncard ≤ 2) →
      (P : PairedLinkage J.spanningCoe a b) → Disjoint P.support (range pins) →
      (∀ Q : PairedLinkage J.spanningCoe a b, Disjoint Q.support (range pins) →
        A ⊆ Q.support ∪ range pins) → TreeWidthLE J (max 2 w) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro J hn hAJ hDJ R hR hC
      by_cases he : J.verts = A
      · have hwidth := width_of_unavoidable_host (w := w) J pins (ht.trans hAJ) R hR
          (fun Q hQ => he ▸ hC Q hQ)
          (fun p S hW hS => hw p S hk hW hS)
        obtain ⟨I, hI, T, χ, hT, hχ⟩ := hwidth
        exact ⟨I, hI, T, χ, hT, fun t => (hχ t).trans
          (Nat.add_le_add_right (le_max_right _ _) _)⟩
      · obtain ⟨v, hv, hvA⟩ := not_subset.mp (fun h => he (h.antisymm hAJ))
        let J' := eliminateVertex J v
        have hJA : A ⊆ J'.verts := fun z hz => ⟨hAJ hz, fun e => hvA (e ▸ hz)⟩
        have hlt : J'.verts.ncard < n := hn ▸ ncard_sdiff_singleton_lt_of_mem hv (toFinite _)
        have hDv := hDJ v ⟨hv, hvA⟩
        obtain ⟨R', hR'⟩ := R.compress_at (v := v) (subset_union_left.trans (ht.trans hJA))
        suffices h : TreeWidthLE J' (max 2 w) by
          simpa only [← max_assoc, max_self] using treeWidthLE_restore_degree_two hv hDv h
        apply ih _ hlt J' rfl hJA
          (fun u hu => (neighbour_card_eliminate_le (x := u) hDv).trans
            (hDJ u ⟨hu.1.1, hu.2⟩)) R'
          (hR.mono_left hR')
        intro Q hQ
        obtain ⟨L, hL⟩ := Q.expand_at hDv (fun i => (hJA (ht (Or.inl (Or.inl (mem_range_self i))))).2)
        have hLd : Disjoint L.support (range pins) := by
          apply Set.disjoint_left.mpr
          intro z hz hp
          rcases hL hz with e | hz'
          · exact hvA (ht (Or.inr (e ▸ hp)))
          · exact Set.disjoint_left.mp hQ hz' hp
        intro z hz
        rcases hC L hLd hz with h | h
        · exact Or.inl ((hL h).resolve_left (fun e => hvA (e ▸ hz)))
        · exact Or.inr h
  exact step _ H rfl hA hdeg P hd hcover

private theorem reroute_without_vertex {k : ℕ} {a b : Fin k → V}
    (P : PairedLinkage H.spanningCoe a b) (hv : v ∉ P.support) :
    ∃ Q : PairedLinkage (H.deleteVerts {v}).spanningCoe a b, Q.support = P.support := by
  have he (i : Fin k) (e : Sym2 V) (h : e ∈ (P.walk i).edges) :
      e ∈ (H.deleteVerts {v}).spanningCoe.edgeSet := by
    obtain ⟨x, y⟩ := e
    change (H.deleteVerts {v}).Adj x y
    have hx : x ≠ v := fun e' => hv ⟨i, e' ▸ (P.walk i).fst_mem_support_of_mem_edges h⟩
    have hy : y ≠ v := fun e' => hv ⟨i, e' ▸ (P.walk i).snd_mem_support_of_mem_edges h⟩
    have ha : H.Adj x y := (P.walk i).edges_subset_edgeSet h
    exact ⟨⟨H.edge_vert ha, hx⟩, ⟨H.edge_vert ha.symm, hy⟩, ha⟩
  let W (i : Fin k) := (P.walk i).transfer _ (he i)
  have hW (i : Fin k) : (W i).support = (P.walk i).support := Walk.support_transfer ..
  refine ⟨{ walk := W, isPath := fun i => (P.isPath i).transfer (he i), disjoint := ?_ }, ?_⟩
  · intro i j hij
    change Disjoint {z | z ∈ (W i).support} {z | z ∈ (W j).support}
    rw [hW i, hW j]
    exact P.disjoint hij
  · ext z
    change (∃ i, z ∈ (W i).support) ↔ _
    simp only [hW]
    rfl

/-- A fixed graph of maximum degree two and a bounded linkage with pins
have a bounded-width union after rerouting and pruning. The fixed graph
is retained as a subgraph on its original vertices and edges. -/
theorem bounded_width_linkage_extension (K : ℕ) :
    ∃ w : ℕ, ∀ {V : Type} [Finite V] {k l : ℕ} {a b : Fin k → V}
      (B H : (⊤ : SimpleGraph V).Subgraph) (pins : Fin l ↪ V)
      (P : PairedLinkage H.spanningCoe a b),
      k + l ≤ K → B ≤ H → (∀ v, (B.neighborSet v).ncard ≤ 2) →
      PairedLinkage.terminals a b ∪ range pins ⊆ H.verts →
      Disjoint P.support (range pins) →
      ∃ J : (⊤ : SimpleGraph V).Subgraph, B ≤ J ∧ J ≤ H ∧ TreeWidthLE J w ∧
        PairedLinkage.terminals a b ∪ range pins ⊆ J.verts ∧
        ∃ Q : PairedLinkage J.spanningCoe a b, Disjoint Q.support (range pins) := by
  classical
  obtain ⟨w, hw⟩ := width_of_unavoidable_linkage_anchors K
  refine ⟨max 2 w, ?_⟩
  intro V _ k l a b B H pins P hk hBH hB ht hd
  let U := PairedLinkage.terminals a b ∪ range pins
  let valid (J : (⊤ : SimpleGraph V).Subgraph) :=
    B ≤ J ∧ J ≤ H ∧ U ⊆ J.verts ∧
      ∃ R : PairedLinkage J.spanningCoe a b, Disjoint R.support (range pins)
  have hex : ∃ n : ℕ, ∃ J, valid J ∧ J.edgeSet.ncard = n :=
    ⟨_, H, ⟨hBH, le_rfl, ht, P, hd⟩, rfl⟩
  obtain ⟨J, ⟨hBJ, hJH, hUJ, Q, hQ⟩, hmin⟩ := Nat.find_spec hex
  refine ⟨J, hBJ, hJH, ?_, hUJ, Q, hQ⟩
  let A := U ∪ {v | ∃ x, J.Adj v x ∧ ¬ B.Adj v x}
  have hA : A ⊆ J.verts := by
    rintro x (h | ⟨y, hy, _⟩)
    · exact hUJ h
    · exact J.edge_vert hy
  apply hw J pins A Q hk subset_union_left hA hQ
  · intro v hv
    exact (ncard_le_ncard (show J.neighborSet v ⊆ B.neighborSet v from
      fun x hx => by_contra fun h => hv.2 (Or.inr ⟨x, hx, h⟩))).trans (hB v)
  · intro R hR v hv
    by_contra hv'
    have hvR : v ∉ R.support := fun h => hv' (Or.inl h)
    have hvP : v ∉ range pins := fun h => hv' (Or.inr h)
    have hvU : v ∉ U := by
      rintro (h | h)
      · exact hvR (R.terminals_subset_support h)
      · exact hvP h
    obtain ⟨x, hx, hBx⟩ := hv.resolve_left hvU
    let J' := B ⊔ J.deleteVerts {v}
    have hJJ : J' ≤ J := sup_le hBJ Subgraph.deleteVerts_le
    have hlt : J'.edgeSet.ncard < J.edgeSet.ncard := by
      apply ncard_lt_ncard (ssubset_of_subset_of_ne (Subgraph.edgeSet_mono hJJ) ?_) (toFinite _)
      intro h
      have he : J'.Adj v x := (J'.mem_edgeSet).mp (h.symm ▸ (J.mem_edgeSet.mpr hx))
      rcases he with hb | hz
      · exact hBx hb
      · exact hz.1.2 rfl
    obtain ⟨T, hT⟩ := reroute_without_vertex R hvR
    let hle : (J.deleteVerts {v}).spanningCoe ≤ J'.spanningCoe :=
      Subgraph.spanningCoe_le_of_le le_sup_right
    let R' : PairedLinkage J'.spanningCoe a b := {
      walk := fun i => (T.walk i).mapLe hle
      isPath := fun i => (T.isPath i).mapLe hle
      disjoint := by
        intro i j hij
        simpa only [Walk.support_mapLe_eq_support] using T.disjoint hij }
    have hR' : R'.support = T.support := by
      ext z
      simp only [PairedLinkage.support, R', mem_ofPred_eq, Walk.support_mapLe_eq_support]
    have hU' : U ⊆ J'.verts := fun z hz =>
      Or.inr ⟨hUJ hz, fun he => hvU (he ▸ hz)⟩
    have hvalid : valid J' := ⟨le_sup_left, hJJ.trans hJH, hU', R', (hR'.trans hT).symm ▸ hR⟩
    have hle' : Nat.find hex ≤ J'.edgeSet.ncard := Nat.find_min' hex ⟨J', hvalid, rfl⟩
    exact (Nat.not_lt_of_ge hle') (hmin ▸ hlt)

private theorem width_sup_fixed [Finite V] (J F : (⊤ : SimpleGraph V).Subgraph)
    {w t : ℕ} (h : TreeWidthLE J w) (ht : F.verts.ncard ≤ t) : TreeWidthLE (J ⊔ F) (w + t) := by
  obtain ⟨I, hI, T, χ, hD, hχ⟩ := h
  let _ : Fintype I := hI
  obtain ⟨i₀⟩ := hD.isTree.connected.nonempty
  refine ⟨I, hI, T, (fun i => χ i ∪ F.verts), ⟨hD.isTree, ?_, ?_, ?_⟩, ?_⟩
  · rw [Subgraph.verts_sup, ← hD.iUnion_eq]
    ext x
    constructor
    · intro hx
      obtain ⟨i, h | h⟩ := mem_iUnion.mp hx
      · exact Or.inl (mem_iUnion.mpr ⟨i, h⟩)
      · exact Or.inr h
    · rintro (h | h)
      · obtain ⟨i, hi⟩ := mem_iUnion.mp h
        exact mem_iUnion.mpr ⟨i, Or.inl hi⟩
      · exact mem_iUnion.mpr ⟨i₀, Or.inr h⟩
  · rintro x y (h | h)
    · obtain ⟨i, hx, hy⟩ := hD.adj_mem h
      exact ⟨i, Or.inl hx, Or.inl hy⟩
    · exact ⟨i₀, Or.inr (F.edge_vert h), Or.inr (F.edge_vert h.symm)⟩
  · intro i j k hpath x hx
    rw [← inter_union_distrib_right] at hx
    exact hx.imp (fun h => hD.inter_subset hpath h) id
  · intro i
    exact (ncard_union_le _ _).trans (by have := hχ i; omega)

/-- Keep the fixed arms of a branched target while rerouting the linkage
between those arms. The bound increases by the number of vertices used
by the fixed arms. The rerouted paths still avoid all the pins. -/
theorem bounded_width_linkage_with_fixed_arms (K : ℕ) :
    ∃ w : ℕ, ∀ {V : Type} [Finite V] {k l t : ℕ} {a b : Fin k → V}
      (B F H : (⊤ : SimpleGraph V).Subgraph) (pins : Fin l ↪ V)
      (P : PairedLinkage H.spanningCoe a b),
      k + l ≤ K → B ≤ H → (∀ v, (B.neighborSet v).ncard ≤ 2) →
      F ≤ H → F.verts.ncard ≤ t →
      PairedLinkage.terminals a b ∪ range pins ⊆ H.verts →
      Disjoint P.support (range pins) →
      ∃ J : (⊤ : SimpleGraph V).Subgraph, B ≤ J ∧ F ≤ J ∧ J ≤ H ∧ TreeWidthLE J (w + t) ∧
        ∃ Q : PairedLinkage J.spanningCoe a b, Disjoint Q.support (range pins) := by
  obtain ⟨w, hw⟩ := bounded_width_linkage_extension K
  refine ⟨w, ?_⟩
  intro V _ k l t a b B F H pins P hk hBH hB hFH hF ht hd
  obtain ⟨J, hBJ, hJH, hJ, _, Q, hQ⟩ := hw B H pins P hk hBH hB ht hd
  let hle : J.spanningCoe ≤ (J ⊔ F).spanningCoe := Subgraph.spanningCoe_le_of_le le_sup_left
  let R : PairedLinkage (J ⊔ F).spanningCoe a b := {
    walk := fun i => (Q.walk i).mapLe hle
    isPath := fun i => (Q.isPath i).mapLe hle
    disjoint := by
      intro i j hij
      simpa only [Walk.support_mapLe_eq_support] using Q.disjoint hij }
  have hR : R.support = Q.support := by
    ext z
    simp only [PairedLinkage.support, R, mem_ofPred_eq, Walk.support_mapLe_eq_support]
  exact ⟨J ⊔ F, hBJ.trans le_sup_left, le_sup_right, sup_le hJH hFH,
    width_sup_fixed J F hJ hF, R, hR.symm ▸ hQ⟩

end Paper2.ExtLinkages
