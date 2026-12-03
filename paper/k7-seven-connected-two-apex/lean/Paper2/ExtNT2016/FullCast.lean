module

public import Paper2.ExtNT2016.RungBags

/-! Bridge enlargement for the two-hub cast, as in Norin–Thomas (9.2),
arXiv:1402.1999v3. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V}

abbrev ExteriorComponent (G : SimpleGraph V) (T : Set V) :=
  (delete G T).ConnectedComponent

def componentVerts {T : Set V} (C : ExteriorComponent G T) : Set V :=
  Subtype.val '' C.supp

theorem componentVerts_outside {T : Set V} (C : ExteriorComponent G T) :
    componentVerts C ⊆ Tᶜ := by
  rintro _ ⟨x, _, rfl⟩
  exact x.property

theorem componentVerts_connected {T : Set V} (C : ExteriorComponent G T) :
    (G.induce (componentVerts C)).Connected := by
  let f : C.toSimpleGraph →g G.induce (componentVerts C) :=
    ⟨fun x => ⟨x.val.val, ⟨x.val, x.property, rfl⟩⟩, fun h => h⟩
  apply C.connected_toSimpleGraph.map f
  rintro ⟨x, y, hy, rfl⟩
  exact ⟨⟨y, hy⟩, rfl⟩

private theorem connected_in_component {T X : Set V} (hX : X ⊆ Tᶜ)
    (hc : (G.induce X).Connected) :
    ∃ C : ExteriorComponent G T, X ⊆ componentVerts C := by
  obtain ⟨x⟩ := hc.nonempty
  let f : G.induce X →g delete G T := ⟨fun y => ⟨y.val, hX y.property⟩, fun h => h⟩
  refine ⟨(delete G T).connectedComponentMk (f x), ?_⟩
  intro y hy
  exact ⟨f ⟨y, hy⟩, ConnectedComponent.sound ((hc.preconnected ⟨y, hy⟩ x).map f), rfl⟩

private theorem component_eq_of_mem {T : Set V} {C D : ExteriorComponent G T} {x : V}
    (hx : x ∈ componentVerts C) (hy : x ∈ componentVerts D) : C = D := by
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, he⟩ := hy
  have ht : v = u := Subtype.ext he
  subst v
  exact (ConnectedComponent.mem_supp_iff C u).mp hu |>.symm.trans
    ((ConnectedComponent.mem_supp_iff D u).mp hv)

/-- A component bridge contains every edge within the component and
every edge from the component to the boundary. -/
def componentBridge {T : Set V} (C : ExteriorComponent G T) : G.Subgraph where
  verts := componentVerts C ∪ {x | x ∈ T ∧ ∃ y ∈ componentVerts C, G.Adj x y}
  Adj u v := G.Adj u v ∧
    ((u ∈ componentVerts C ∧ v ∈ componentVerts C ∪ T) ∨
      (v ∈ componentVerts C ∧ u ∈ componentVerts C ∪ T))
  adj_sub h := h.1
  edge_vert := by
    rintro u v ⟨hadj, (⟨hu, _⟩ | ⟨hv, hu | hu⟩)⟩
    · exact Or.inl hu
    · exact Or.inl hu
    · exact Or.inr ⟨hu, v, hv, hadj⟩
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩

/-- The complete bridges over the boundary are the single boundary
edges outside the carrier and the component bridges. -/
def FullLink (S : G.Subgraph) (Z : Set V) (B : G.Subgraph) : Prop :=
  (∃ (u v : V) (h : G.Adj u v), u ∈ S.verts ∪ Z ∧ v ∈ S.verts ∪ Z ∧
    ¬ S.Adj u v ∧ B = G.subgraphOfAdj h) ∨
    ∃ C : ExteriorComponent G (S.verts ∪ Z), B = componentBridge C

private theorem fullLink_isMouldLink {S B : G.Subgraph} {Z : Set V}
    (h : FullLink S Z B) : IsMouldLink S Z B := by
  rcases h with h | ⟨C, rfl⟩
  · exact Or.inl h
  · let K := (⊤ : G.Subgraph).induce (componentVerts C)
    refine Or.inr ⟨K, connected_induce_iff.mp (componentVerts_connected C),
      Set.disjoint_left.2 (fun _ hx hy => componentVerts_outside C hx hy),
      ⟨subset_union_left, fun u v h => ⟨h.2.2, Or.inl ⟨h.1, Or.inl h.2.1⟩⟩⟩,
      ?_, ?_⟩
    · rintro u v ⟨h, (⟨hu, hv | hv⟩ | ⟨hv, hu | hu⟩)⟩
      · exact Or.inl ⟨hu, hv, h⟩
      · exact Or.inr (Or.inl ⟨hu, hv⟩)
      · exact Or.inl ⟨hu, hv, h⟩
      · exact Or.inr (Or.inr ⟨hv, hu⟩)
    · rintro u (hu | ⟨hu, v, hv, h⟩)
      · exact Or.inl hu
      · exact Or.inr ⟨v, hv, h, Or.inr ⟨hv, Or.inr hu⟩⟩

private structure Enlargement (S : G.Subgraph) (Z : Set V) (B : G.Subgraph) where
  link : G.Subgraph
  full : FullLink S Z link
  le_link : B ≤ link
  original : ∀ x ∈ link.verts, x ∉ S.verts ∪ Z →
    ∃ C : ExteriorComponent G (S.verts ∪ Z),
      x ∈ componentVerts C ∧ (B.verts ∩ componentVerts C).Nonempty

private theorem enlargement_exists {S B : G.Subgraph} {Z : Set V} (h : IsMouldLink S Z B) :
    Nonempty (Enlargement S Z B) := by
  rcases h with he | ⟨K, hK, hD, hle, hA, hV⟩
  · refine ⟨⟨B, Or.inl he, le_rfl, ?_⟩⟩
    obtain ⟨u, v, h, hu, hv, _, rfl⟩ := he
    intro x hx hT
    simp only [subgraphOfAdj_verts, mem_insert_iff, mem_singleton_iff] at hx
    exact (hT (hx.elim (fun h => h ▸ hu) (fun h => h ▸ hv))).elim
  · obtain ⟨C, hKC⟩ := connected_in_component
      (fun x hx hT => Set.disjoint_left.1 hD hx hT) hK.induce_verts
    obtain ⟨x, hx⟩ := (Subgraph.connected_iff.mp hK).2
    refine ⟨⟨componentBridge C, Or.inr ⟨C, rfl⟩, ⟨?_, ?_⟩, ?_⟩⟩
    · intro u hu
      rcases hV u hu with hu | ⟨v, hv, huv⟩
      · exact Or.inl (hKC hu)
      · rcases hA u v huv with hk | ⟨hu, _⟩ | ⟨_, hu⟩
        · exact Or.inl (hKC (K.edge_vert hk))
        · exact Or.inl (hKC hu)
        · exact Or.inr ⟨hu, v, hKC hv, B.adj_sub huv⟩
    · intro u v huv
      refine ⟨B.adj_sub huv, ?_⟩
      rcases hA u v huv with hk | ⟨hu, hv⟩ | ⟨hv, hu⟩
      · exact Or.inl ⟨hKC (K.edge_vert hk), Or.inl (hKC (K.edge_vert hk.symm))⟩
      · exact Or.inl ⟨hKC hu, Or.inr hv⟩
      · exact Or.inr ⟨hKC hv, Or.inr hu⟩
    · rintro u (hu | ⟨hu, _, _, _⟩) hT
      · exact ⟨C, hu, x, hle.1 hx, hKC hx⟩
      · exact (hT hu).elim

variable {S : LadderSubdivision G} {hubs : Fin 2 ↪ V}

/-- Two different rungs use the same exterior component. -/
def United (M : FeasibleMould S hubs) : Prop :=
  ∃ (C : ExteriorComponent G (S.carrier.verts ∪ range hubs)) (i j : Fin 52),
    i ≠ j ∧ ∃ a b, ((M.link i a).verts ∩ componentVerts C).Nonempty ∧
      ((M.link j b).verts ∩ componentVerts C).Nonempty

private noncomputable def enlarge {S B : G.Subgraph} {Z : Set V}
    (h : IsMouldLink S Z B) : Enlargement S Z B :=
  Classical.choice (enlargement_exists h)

private theorem enlarge_eq {J B₁ B₂ : G.Subgraph} {Z : Set V}
    (h₁ : IsMouldLink J Z B₁) (h₂ : IsMouldLink J Z B₂) (he : B₁ = B₂) :
    (enlarge h₁).link = (enlarge h₂).link := by
  subst B₂
  rfl

/-- If no exterior component is used by distinct rungs, every link
can be enlarged to a complete bridge simultaneously. -/
theorem exists_fullCast_of_not_united (M : FeasibleMould S hubs) (h : ¬ United M) :
    ∃ N : FeasibleMould S hubs, (∀ i a, FullLink S.carrier (range hubs) (N.link i a)) ∧
      ∀ i a, M.link i a ≤ N.link i a := by
  let L (i : Fin 52) (a : Fin 2) := enlarge (M.isLink i a)
  let N : FeasibleMould S hubs := {
    outside := M.outside
    link := fun i a => (L i a).link
    isLink := fun i a => fullLink_isMouldLink (L i a).full
    hub_mem := fun i a => (L i a).le_link.1 (M.hub_mem i a)
    separated := by
      intro i j hij a b x hx
      by_contra hx'
      obtain ⟨C, hC, hI⟩ := (L i a).original x hx.1 hx'
      obtain ⟨D, hD, hJ⟩ := (L j b).original x hx.2 hx'
      obtain rfl := component_eq_of_mem hC hD
      exact h ⟨C, i, j, hij, a, b, hI, hJ⟩
    attachment := by
      intro i a
      rcases M.attachment i a with ⟨x, hx, hx'⟩ | ⟨hs, ht, heq⟩
      · exact Or.inl ⟨x, hx, (L i a).le_link.1 hx'⟩
      · exact Or.inr ⟨(L i a).le_link.1 hs, (L i a).le_link.1 ht,
          fun b => enlarge_eq (M.isLink i a) (M.isLink i b) (heq b)⟩ }
  exact ⟨N, fun i a => (L i a).full, fun i a => (L i a).le_link⟩

theorem united_or_fullCast (M : FeasibleMould S hubs) :
    United M ∨ ∃ N : FeasibleMould S hubs,
      (∀ i a, FullLink S.carrier (range hubs) (N.link i a)) ∧
      ∀ i a, M.link i a ≤ N.link i a := by
  classical
  exact (em (United M)).imp_right (exists_fullCast_of_not_united M)

/-- An exterior connected vertex set can meet vane regions at only
one rung unless the cast is united. -/
theorem exterior_piece_meets_at_most_one (M : FeasibleMould S hubs) (hn : ¬ United M)
    {D : Set V} (hD : D ⊆ (S.carrier.verts ∪ range hubs)ᶜ) (hc : (G.induce D).Connected)
    {i j : Fin 52} (hi : (D ∩ vaneRegion M i).Nonempty)
    (hj : (D ∩ vaneRegion M j).Nonempty) : i = j := by
  by_contra hne
  obtain ⟨C, hC⟩ := connected_in_component hD hc
  obtain ⟨x, hx, hxR⟩ := hi
  obtain ⟨y, hy, hyR⟩ := hj
  rcases hxR with hxR | ⟨_, a, ha⟩
  · exact hD hx (Or.inl (S.interior_subset _ hxR))
  rcases hyR with hyR | ⟨_, b, hb⟩
  · exact hD hy (Or.inl (S.interior_subset _ hyR))
  exact hn ⟨C, i, j, hne, a, b, ⟨x, ha, hC hx⟩, ⟨y, hb, hC hy⟩⟩

/-- Reserve a family of exterior connected pieces by omitting at most
one vane per piece. Empty pieces may be included. -/
theorem exists_omitted_vanes (M : FeasibleMould S hubs) (hn : ¬ United M)
    {n : ℕ} (D : Fin n → Set V) (hD : ∀ k, D k ⊆ (S.carrier.verts ∪ range hubs)ᶜ)
    (hc : ∀ k, (D k).Nonempty → (G.induce (D k)).Connected) :
    ∃ omitted : Finset (Fin 52), omitted.card ≤ n ∧
      ∀ i ∉ omitted, ∀ k, Disjoint (D k) (vaneRegion M i) := by
  classical
  let hits (k : Fin n) := Finset.univ.filter fun i => (D k ∩ vaneRegion M i).Nonempty
  have hcard (k : Fin n) : (hits k).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    exact exterior_piece_meets_at_most_one M hn (hD k)
      (hc k (hi'.mono inter_subset_left)) hi' hj'
  refine ⟨Finset.univ.biUnion hits, ?_, ?_⟩
  · simpa using Finset.card_biUnion_le_card_mul Finset.univ hits 1 (fun k _ => hcard k)
  · intro i hi k
    exact Set.disjoint_left.2 (fun x hx hy => hi (Finset.mem_biUnion.mpr
      ⟨k, Finset.mem_univ k, Finset.mem_filter.mpr ⟨Finset.mem_univ i, x, hx, hy⟩⟩))

end Paper2.ExtNT2016
