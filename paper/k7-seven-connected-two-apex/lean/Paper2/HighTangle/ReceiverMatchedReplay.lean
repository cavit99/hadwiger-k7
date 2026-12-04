module

public import Paper2.HighTangle.ReceiverCutTemplate
public import Paper2.HighTangle.ReceiverReconstructedNest

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor.GM09

private theorem receiver_walk_in_subgraph {V : Type} {G : SimpleGraph V} {a b : V}
    (P : G.Walk a b) (S : G.Subgraph) (h : P.toSubgraph ≤ S) :
    let x := ⟨a, h.1 P.start_mem_verts_toSubgraph⟩
    let y := ⟨b, h.1 P.end_mem_verts_toSubgraph⟩
    ∃ Q : S.coe.Walk x y, Q.support.map Subtype.val = P.support := by
  intro x y
  let Q := P.mapToSubgraph.map (Subgraph.inclusion h)
  refine ⟨Q, ?_⟩
  change (P.mapToSubgraph.map (Subgraph.inclusion h)).support.map Subtype.val = _
  rw [Walk.support_map, List.map_map]
  have mapped := congrArg Walk.support P.map_mapToSubgraph_hom
  rwa [Walk.support_map] at mapped

/-- Reassemble the compact cut in the actual matched graph. The port is
represented by its exterior copy, and its extra interior copy belongs
to a single inward piece. The new paths meet only at the prescribed
common endpoints. -/
theorem ReceiverCutPieces.replay_matched {V I B : Type} {G : SimpleGraph V} {a b : I → V}
    {W : ∀ i, G.Walk (a i) (b i)} {out inside : G.Subgraph} {ports : Set V}
    (C : ReceiverCutPieces W out inside ports) (common : out.verts ∩ inside.verts = ports)
    (R : SimpleGraph B) (default : B) {n : ℕ} {H : SimpleGraph (Fin n)}
    (c : Fin n ↪ V) (inward : ∀ x, c x ∈ inside.verts)
    (p : ports ↪ Fin n) (portLabel : ∀ x, c (p x) = x.val)
    (e : H →g R) (inj : Function.Injective e)
    (walks : ∀ j : {j : C.index // (C.walk j).toSubgraph ≤ inside}, ∃ x y, ∃ P : H.Walk x y,
      c x = C.first j.val ∧ c y = C.last j.val ∧ P.IsPath ∧
      ∀ z, z ∈ P.support ↔ c z ∈ (C.walk j.val).support)
    (unique : ∀ x : ports, ∃ y, ∀ z, inside.Adj x.val z ↔ z = y) :
    let l : ports ↪ out.verts :=
      ⟨fun x => ⟨x.val, (common.symm ▸ x.property : x.val ∈ out.verts ∩ inside.verts).1⟩,
        fun _ _ h => Subtype.ext (congrArg (fun u : out.verts => u.val) h)⟩
    let r : ports ↪ B := p.trans ⟨e, inj⟩
    let J := receiverMatchedSum out.coe R l r
    ∃ f : V → out.verts ⊕ B, InjOn f (out.verts ∪ range c) ∧
      (∀ x : out.verts, f x.val = Sum.inl x) ∧
      (∀ x : Fin n, c x ∉ out.verts → f (c x) = Sum.inr (e x)) ∧
      InjOn f (ports ∪ (range a ∪ range b)) ∧
      ∃ P : ∀ i, J.Walk (f (a i)) (f (b i)), (∀ i, (P i).IsPath) ∧
        (∀ i x, x ∈ out.verts ∪ range c →
          (f x ∈ (P i).support ↔ x ∈ (W i).support)) ∧
        (∀ i, walkVertices (P i) ⊆ range Sum.inl ∪ range (Sum.inr ∘ e)) ∧
        ∀ i k, i ≠ k → walkVertices (P i) ∩ walkVertices (P k) =
          f '' (walkVertices (W i) ∩ walkVertices (W k)) := by
  classical
  intro l r J
  let f (x : V) : out.verts ⊕ B :=
    if h : x ∈ out.verts then Sum.inl ⟨x, h⟩
    else if he : ∃ u, c u = x then Sum.inr (e he.choose) else Sum.inr default
  have fLeft (x : out.verts) : f x.val = Sum.inl x := by simp only [f, dite_eq_left x.2]
  have fRight (x : Fin n) (h : c x ∉ out.verts) : f (c x) = Sum.inr (e x) := by
    have labelExists : ∃ u, c u = c x := ⟨x, rfl⟩
    simp only [f, dite_eq_right h, dite_eq_left labelExists, c.injective labelExists.choose_spec]
  have fInj : InjOn f (out.verts ∪ range c) := by
    intro x hx y hy eq
    by_cases xo : x ∈ out.verts <;> by_cases yo : y ∈ out.verts
    · rw [fLeft ⟨x, xo⟩, fLeft ⟨y, yo⟩] at eq
      exact congrArg Subtype.val (Sum.inl.inj eq)
    · obtain ⟨u, rfl⟩ := hy.resolve_left yo
      rw [fLeft ⟨x, xo⟩, fRight u yo] at eq
      exact (Sum.inl_ne_inr eq).elim
    · obtain ⟨u, rfl⟩ := hx.resolve_left xo
      rw [fRight u xo, fLeft ⟨y, yo⟩] at eq
      exact (Sum.inr_ne_inl eq).elim
    · obtain ⟨u, rfl⟩ := hx.resolve_left xo
      obtain ⟨v, rfl⟩ := hy.resolve_left yo
      rw [fRight u xo, fRight v yo] at eq
      exact congrArg c (inj (Sum.inr.inj eq))
  let outsideTrace (j : C.index) : Set (out.verts ⊕ B) :=
    Sum.inl '' {x : out.verts | x.val ∈ (C.walk j).support}
  let insideTrace (j : C.index) : Set (out.verts ⊕ B) :=
    (Sum.inr ∘ e) '' {x | c x ∈ (C.walk j).support} ∪ {f (C.first j), f (C.last j)}
  have fPort (x : ports) : f x.val = Sum.inl (l x) := fLeft (l x)
  have possible (j : C.index) : ∃ Q : J.Walk (f (C.first j)) (f (C.last j)), Q.IsPath ∧
      ((C.walk j).toSubgraph ≤ out ∧ walkVertices Q = outsideTrace j ∨
        (C.walk j).toSubgraph ≤ inside ∧ walkVertices Q = insideTrace j) := by
    rcases C.shore j with outJ | inJ
    · obtain ⟨Q, mapped⟩ := receiver_walk_in_subgraph (C.walk j) out outJ
      let g : out.coe →g J := ⟨Sum.inl, fun h => h⟩
      have path : Q.IsPath := (Walk.isPath_def Q).2
        (List.Nodup.of_map Subtype.val (mapped.symm ▸ (C.isPath j).support_nodup))
      let x : out.verts := ⟨_, outJ.1 (C.walk j).start_mem_verts_toSubgraph⟩
      let y : out.verts := ⟨_, outJ.1 (C.walk j).end_mem_verts_toSubgraph⟩
      let Q' := (Q.map g).copy (fLeft x).symm (fLeft y).symm
      refine ⟨Q', (Walk.isPath_copy _ _ _).2 (path.map Sum.inl_injective), Or.inl ⟨outJ, ?_⟩⟩
      ext z
      change z ∈ Q'.support ↔ _
      rw [Walk.support_copy, Walk.support_map, List.mem_map]
      have hs : (C.walk j).support = Q.support.map Subtype.val := mapped.symm
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨v, hs.symm ▸ List.mem_map_of_mem hv, rfl⟩
      · rintro ⟨v, hv, rfl⟩
        obtain ⟨u, hu, eq⟩ := List.mem_map.1 (hs ▸ hv)
        exact ⟨u, hu, congrArg Sum.inl (Subtype.ext eq)⟩
    · obtain ⟨x, y, P, hx, hy, simple, support⟩ := walks ⟨j, inJ⟩
      have endFits (t : Fin n) (u : V) (h : c t = u) :
          f u = Sum.inr (e t) ∨ ∃ i : ports, f u = Sum.inl (l i) ∧ e t = r i := by
        by_cases ho : u ∈ out.verts
        · have hp : u ∈ ports := common ▸ ⟨ho, h ▸ inward t⟩
          let i : ports := ⟨u, hp⟩
          exact Or.inr ⟨i, fPort i, congrArg e (c.injective (h.trans (portLabel i).symm))⟩
        · exact Or.inl (h ▸ fRight t (h.symm ▸ ho))
      have ne : f (C.first j) ≠ f (C.last j) := fun eq => C.distinct j
        (fInj (Or.inr ⟨x, hx⟩) (Or.inr ⟨y, hy⟩) eq)
      obtain ⟨Q, path, verts⟩ := receiver_matched_inward_piece out.coe R l r (P.map e) (simple.map inj)
        _ _ ne (endFits x _ hx) (endFits y _ hy)
      refine ⟨Q, path, Or.inr ⟨inJ, verts.trans ?_⟩⟩
      have mapped : walkVertices (P.map e) = e '' walkVertices P := by
        ext z
        change z ∈ (P.map e).support ↔ _
        rw [Walk.support_map, List.mem_map]
        rfl
      rw [mapped, image_image]
      exact congrArg (fun s : Set (out.verts ⊕ B) => s ∪ {f (C.first j), f (C.last j)})
        (congrArg (image (Sum.inr ∘ e)) (Set.ext support))
  choose Q simple shape using possible
  let retained := out.verts ∪ range c
  have endLabels (j : C.index) : C.first j ∈ retained ∧ C.last j ∈ retained := by
    rcases C.shore j with h | h
    · exact ⟨Or.inl (h.1 (C.walk j).start_mem_verts_toSubgraph),
        Or.inl (h.1 (C.walk j).end_mem_verts_toSubgraph)⟩
    · obtain ⟨x, y, _, hx, hy, _, _⟩ := walks ⟨j, h⟩
      exact ⟨Or.inr ⟨x, hx⟩, Or.inr ⟨y, hy⟩⟩
  have allEnds : ports ∪ (range a ∪ range b) ⊆ retained := by
    refine union_subset (fun x h => Or.inl (common.symm ▸ h : x ∈ out.verts ∩ inside.verts).1)
      (C.retains_junctions (X := range c) fun j h => ?_)
    obtain ⟨x, y, _, hx, hy, _, _⟩ := walks ⟨j, h⟩
    exact ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  have portEdge (j : C.index) (h : (C.walk j).toSubgraph ≤ inside)
      (x : ports) (hx : x.val ∈ (C.walk j).support) (y : V)
      (hy : ∀ z, inside.Adj x.val z ↔ z = y) :
      s(x.val, y) ∈ (C.walk j).edgeSet := by
    obtain ⟨ed, he, hxe⟩ :=
      (Walk.mem_support_iff_exists_mem_edges_of_not_nil ((C.walk j).not_nil_of_ne (C.distinct j))).1 hx
    obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.1 hxe
    obtain rfl := (hy z).1 (h.2 (Walk.adj_toSubgraph_iff_mem_edges.2 he))
    exact he
  have noSharedPort (j k : C.index) (ne : j ≠ k) (hj : (C.walk j).toSubgraph ≤ inside)
      (hk : (C.walk k).toSubgraph ≤ inside) (x : ports)
      (jx : x.val ∈ (C.walk j).support) (kx : x.val ∈ (C.walk k).support) : False := by
    obtain ⟨y, hy⟩ := unique x
    exact disjoint_left.1 (C.edgeApart ne) (portEdge j hj x jx y hy) (portEdge k hk x kx y hy)
  have leftMember (j : C.index) (u : out.verts) (hu : Sum.inl u ∈ walkVertices (Q j)) :
      u.val ∈ (C.walk j).support := by
    rcases shape j with ⟨_, eq⟩ | ⟨_, eq⟩
    · obtain ⟨v, hv, e'⟩ := eq ▸ hu
      exact Sum.inl.inj e' ▸ hv
    · rcases eq ▸ hu with ⟨v, _, ev⟩ | hf | hl
      · exact (Sum.inr_ne_inl ev).elim
      · have h := fInj (endLabels j).1 (Or.inl u.2) (hf.symm.trans (fLeft u).symm)
        exact h ▸ (C.walk j).start_mem_support
      · have h := fInj (endLabels j).2 (Or.inl u.2) (hl.symm.trans (fLeft u).symm)
        exact h ▸ (C.walk j).end_mem_support
  have rightMember (j : C.index) (v : B) (hv : Sum.inr v ∈ walkVertices (Q j)) :
      (C.walk j).toSubgraph ≤ inside ∧ ∃ t, e t = v ∧ c t ∈ (C.walk j).support := by
    rcases shape j with ⟨_, eq⟩ | ⟨h, eq⟩
    · obtain ⟨_, _, e'⟩ := eq ▸ hv
      exact (Sum.inl_ne_inr e').elim
    · refine ⟨h, ?_⟩
      have fromEnd {u : V} (hu : u ∈ retained) (hs : u ∈ (C.walk j).support) (hf : Sum.inr v = f u) :
          ∃ t, e t = v ∧ c t ∈ (C.walk j).support := by
        have notOut : u ∉ out.verts := fun ho => Sum.inr_ne_inl (hf.trans (fLeft ⟨u, ho⟩))
        obtain ⟨t, rfl⟩ := hu.resolve_left notOut
        exact ⟨t, Sum.inr.inj ((fRight t notOut).symm.trans hf.symm), hs⟩
      rcases eq ▸ hv with ⟨t, ht, ev⟩ | hf | hl
      · exact ⟨t, Sum.inr.inj ev, ht⟩
      · exact fromEnd (endLabels j).1 (C.walk j).start_mem_support hf
      · exact fromEnd (endLabels j).2 (C.walk j).end_mem_support hl
  have registered (j : C.index) {x : V} (hx : x ∈ retained) :
      f x ∈ walkVertices (Q j) ↔ x ∈ (C.walk j).support := by
    constructor
    · intro h
      by_cases xo : x ∈ out.verts
      · exact leftMember j ⟨x, xo⟩ ((fLeft ⟨x, xo⟩) ▸ h)
      · obtain ⟨t, rfl⟩ := hx.resolve_left xo
        obtain ⟨_, u, eq, hu⟩ := rightMember j (e t) (fRight t xo ▸ h)
        exact inj eq ▸ hu
    · intro hs
      rcases shape j with ⟨h, eq⟩ | ⟨h, eq⟩
      · let u : out.verts := ⟨x, h.1 ((C.walk j).mem_verts_toSubgraph.2 hs)⟩
        exact eq.symm ▸ (show f x ∈ outsideTrace j from ⟨u, hs, (fLeft u).symm⟩)
      · rw [eq]
        by_cases xo : x ∈ out.verts
        · have xp : x ∈ ports := common ▸ ⟨xo, h.1 ((C.walk j).mem_verts_toSubgraph.2 hs)⟩
          have he := C.noInteriorPort j ⟨hs, xp⟩
          exact Or.inr (he.imp (congrArg f) (congrArg f))
        · obtain ⟨t, rfl⟩ := hx.resolve_left xo
          exact Or.inl ⟨t, hs, (fRight t xo).symm⟩
  have labels (j k : C.index) (ne : j ≠ k) {z : out.verts ⊕ B}
      (hz : z ∈ walkVertices (Q j) ∩ walkVertices (Q k)) :
      ∃ x, f x = z ∧ x ∈ (C.walk j).support ∧ x ∈ (C.walk k).support := by
    rcases z with u | v
    · exact ⟨u.val, fLeft u, leftMember j u hz.1, leftMember k u hz.2⟩
    · obtain ⟨hj, t, eq, ht⟩ := rightMember j v hz.1
      obtain ⟨hk, u, eq', hu⟩ := rightMember k v hz.2
      have same : u = t := inj (eq'.trans eq.symm)
      subst u
      have xo : c t ∉ out.verts := fun ho =>
        noSharedPort j k ne hj hk ⟨c t, common ▸ ⟨ho, inward t⟩⟩ ht hu
      exact ⟨c t, (fRight t xo).trans (congrArg Sum.inr eq), ht, hu⟩
  have meetings (j k : C.index) (ne : j ≠ k) :
      walkVertices (Q j) ∩ walkVertices (Q k) ⊆
        {f (C.first j), f (C.last j)} ∩ {f (C.first k), f (C.last k)} := by
    intro z hz
    obtain ⟨x, rfl, hj, hk⟩ := labels j k ne hz
    have h := C.meet j k ne ⟨hj, hk⟩
    exact ⟨h.1.imp (congrArg f) (congrArg f), h.2.imp (congrArg f) (congrArg f)⟩
  choose Q' path qv _ using fun j => receiver_path_of_walk (K := Graph.ofSimpleGraph J)
    (Q j) (simple j) (fun v _ => mem_univ v) (fun {_ _} _ adj => ⟨rfl, J.mem_edgeSet.2 adj⟩)
  choose P' packed pv _ using C.replay (Graph.ofSimpleGraph J) f (fInj.mono allEnds) Q' path
    (fun j k ne => by rw [qv, qv]; exact meetings j k ne)
  choose P hp pV _ using fun i => receiver_literal_chain_walk (packed i)
  have reconstructed (i : I) :
      walkVertices (P i) = ⋃ j, ⋃ (_ : C.parent j = i), walkVertices (Q j) := by
    change {y | y ∈ (P i).support} = _
    rw [pV, pv]
    simp only [qv]
    rfl
  refine ⟨f, fInj, fLeft, fRight, fInj.mono allEnds, P, hp, ?_, ?_, ?_⟩
  · intro i x hx
    change f x ∈ walkVertices (P i) ↔ x ∈ walkVertices (W i)
    rw [reconstructed, ← C.vertices i]
    simp only [mem_iUnion]
    exact exists_congr fun j => exists_congr fun _ => registered j hx
  · intro i z hz
    obtain ⟨j, _, h⟩ := mem_iUnion₂.1 (reconstructed i ▸ hz)
    rcases z with u | v
    · exact Or.inl (mem_range_self u)
    · obtain ⟨_, t, eq, _⟩ := rightMember j v h
      exact Or.inr ⟨t, congrArg Sum.inr eq⟩
  · intro i k ne
    ext z
    rw [reconstructed i, reconstructed k, ← C.vertices i, ← C.vertices k]
    constructor
    · rintro ⟨hi, hk⟩
      obtain ⟨j, hj, hi⟩ := mem_iUnion₂.1 hi
      obtain ⟨l, hl, hk⟩ := mem_iUnion₂.1 hk
      have different : j ≠ l := fun h => ne (hj.symm.trans (h ▸ hl))
      obtain ⟨x, eq, hi, hk⟩ := labels j l different ⟨hi, hk⟩
      exact ⟨x, ⟨mem_iUnion₂.2 ⟨j, hj, hi⟩, mem_iUnion₂.2 ⟨l, hl, hk⟩⟩, eq⟩
    · rintro ⟨x, ⟨hi, hk⟩, rfl⟩
      obtain ⟨j, hj, hi⟩ := mem_iUnion₂.1 hi
      obtain ⟨l, hl, hk⟩ := mem_iUnion₂.1 hk
      have different : j ≠ l := fun h => ne (hj.symm.trans (h ▸ hl))
      have hx : x ∈ retained := ((C.meet j l different ⟨hi, hk⟩).1).elim
        (fun h => h.symm ▸ (endLabels j).1) (fun h => h.symm ▸ (endLabels j).2)
      exact ⟨mem_iUnion₂.2 ⟨j, hj, (registered j hx).2 hi⟩,
        mem_iUnion₂.2 ⟨l, hl, (registered l hx).2 hk⟩⟩

end Paper2.HighTangle
