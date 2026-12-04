module

public import Paper2.HighTangle.ReceiverCombChains
public import Paper2.HighTangle.ReceiverCutTemplate
public import Paper2.HighTangle.ReceiverRailedAnnulus
import Paper2.HighTangle.ReceiverForestPorts

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor

/-- Apply combing to the registered forest chains and split the actual
result at the central ring. Every piece remembers its original chain.
The annulus must avoid each chain junction and every neighbour of one. -/
theorem receiver_comb_and_split_at_inward_ports (gst : GST2022_middleFive) (k : ℕ) :
    ∃ p₀ q₀ : ℕ, 5 ≤ p₀ ∧ 3 ≤ q₀ ∧
      ∀ {I V : Type} [Finite I] [Finite V] {G : SimpleGraph V} {p q : ℕ}
        (_hp : p₀ ≤ p) (_hq : q₀ ≤ q) (A : RailedAnnulus G p q)
        (a b : I → V) (P : ∀ i, G.Walk (a i) (b i)), Nat.card I ≤ k →
        (∀ i, (P i).IsPath) → (∀ i, a i ≠ b i) →
        Function.Injective (fun i => s(a i, b i)) →
        (∀ i j, i ≠ j → walkVertices (P i) ∩ walkVertices (P j) ⊆ {a i, b i} ∩ {a j, b j}) →
        (Disjoint (range a ∪ range b) A.compass.verts) →
        (∀ u ∈ range a ∪ range b, ∀ v ∈ A.compass.verts, ¬ G.Adj u v) →
        (∀ j, A.start j ∈ (A.ring ⟨0, by have := A.rings_ge; omega⟩).toSubgraph.verts) →
        (∀ j, A.finish j ∈ (A.ring ⟨p - 1, by have := A.rings_ge; omega⟩).toSubgraph.verts) →
        ∃ (W : ∀ i, G.Walk (a i) (b i)) (out inside : G.Subgraph) (ports : Set V),
          (∀ i, (W i).IsPath) ∧ out ⊔ inside = (⨆ i, (W i).toSubgraph) ∧
          out.verts ∩ inside.verts = ports ∧ ports.ncard ≤ q ∧ Nonempty (ReceiverCutPieces W out inside ports) ∧
          (∀ i, walkVertices (W i) ∩ (range a ∪ range b) = {a i, b i}) ∧
          (∀ i j, i ≠ j → walkVertices (W i) ∩ walkVertices (W j) ⊆ {a i, b i} ∩ {a j, b j}) ∧
          let middle : Fin p := ⟨p / 2, by have := A.rings_ge; omega⟩
          let F := A.drawing.cycleImage (A.ring middle).support.dropLast
          let side := A.interiorPart.verts ∪ {v ∈ A.compass.verts | A.drawing.pt v ∈ Surface.inner F}
          Disjoint out.edgeSet inside.edgeSet ∧ ports ⊆ (A.ring middle).toSubgraph.verts ∧
          Disjoint out.verts side ∧ inside.verts ⊆ side ∪ ports ∧
          ((⨆ i, (W i).toSubgraph) ≤ (⨆ i, (P i).toSubgraph) ⊔ A.compass) ∧
          (∀ ⦃u v⦄, inside.Adj u v → u ∈ side ∨ v ∈ side) ∧
          ∃ rail : ports ↪ Fin q, ∀ x : ports, ∃ y ∉ out.verts, y ∈ side \ (A.ring middle).toSubgraph.verts ∧
            (A.rail (rail x)).toSubgraph.Adj x.val y ∧ ∀ z, inside.Adj x.val z ↔ z = y := by
  obtain ⟨p₀, q₀, hp₀, hq₀, comb⟩ := receiver_comb_chain_family gst k
  refine ⟨p₀, q₀, hp₀, hq₀, ?_⟩
  intro I V _ _ G p q hp hq A a b P count path ne ends meet clear pad start finish
  classical
  let active := {i | ¬ Disjoint (walkVertices (P i)) A.compass.verts}
  have endpoint (i : I) : a i ∉ A.compass.verts ∧ b i ∉ A.compass.verts :=
    ⟨disjoint_left.1 clear (Or.inl (mem_range_self i)),
      disjoint_left.1 clear (Or.inr (mem_range_self i))⟩
  have padding (i : I) (hi : i ∈ active) : 3 ≤ (P i).length ∧
      (P i).getVert 1 ∉ A.compass.verts ∧ (P i).getVert ((P i).length - 1) ∉ A.compass.verts := by
    have pos := Walk.not_nil_iff_lt_length.1 ((P i).not_nil_of_ne (ne i))
    have first : G.Adj (a i) ((P i).getVert 1) := by
      simpa only [Walk.getVert_zero, Nat.zero_add] using (P i).adj_getVert_succ (i := 0) pos
    have last : G.Adj (b i) ((P i).getVert ((P i).length - 1)) := by
      have e := ((P i).adj_getVert_succ (i := (P i).length - 1) (by omega)).symm
      rwa [Nat.sub_add_cancel (Nat.succ_le_of_lt pos), Walk.getVert_length] at e
    have h₁ : (P i).getVert 1 ∉ A.compass.verts := fun h => pad _ (Or.inl (mem_range_self i)) _ h first
    have h₂ : (P i).getVert ((P i).length - 1) ∉ A.compass.verts :=
      fun h => pad _ (Or.inr (mem_range_self i)) _ h last
    obtain ⟨v, hv, hc⟩ := not_disjoint_iff.1 hi
    obtain ⟨n, rfl, hn⟩ := Walk.mem_support_iff_exists_getVert.1 hv
    have n0 : n ≠ 0 := fun h => (endpoint i).1 ((h ▸ (P i).getVert_zero) ▸ hc)
    have n1 : n ≠ 1 := fun h => h₁ (h ▸ hc)
    have nlast : n ≠ (P i).length := fun h => (endpoint i).2 ((h ▸ (P i).getVert_length) ▸ hc)
    exact ⟨by omega, h₁, h₂⟩
  obtain ⟨W, simple, _, registered, intersections, combed, contained⟩ := comb hp hq A a b P count path ne meet clear active
    (fun _ hi => Classical.not_not.1 hi) padding
  have edgeApart : Pairwise fun i j => Disjoint (W i).edgeSet (W j).edgeSet := by
    intro i j hij
    refine disjoint_left.2 ?_
    intro e hei hej
    induction e using Sym2.inductionOn with
    | _ u v =>
      have eu := intersections i j hij ⟨Walk.mem_support_of_mem_edges hei (Sym2.mem_mk_left _ _),
        Walk.mem_support_of_mem_edges hej (Sym2.mem_mk_left _ _)⟩
      have ev := intersections i j hij ⟨Walk.mem_support_of_mem_edges hei (Sym2.mem_mk_right _ _),
        Walk.mem_support_of_mem_edges hej (Sym2.mem_mk_right _ _)⟩
      have uv := (G.mem_edgeSet.1 ((W i).edges_subset_edgeSet hei)).ne
      have pair {x y : V} (hu : u ∈ ({x, y} : Set V)) (hv : v ∈ ({x, y} : Set V)) : s(u, v) = s(x, y) := by
        rcases hu with h | h <;> rcases hv with h' | h'
        · exact (uv (h.trans h'.symm)).elim
        · exact Sym2.eq_iff.2 (Or.inl ⟨h, h'⟩)
        · exact Sym2.eq_iff.2 (Or.inr ⟨h, h'⟩)
        · exact (uv (h.trans h'.symm)).elim
      exact hij (ends ((pair eu.1 ev.1).symm.trans (pair eu.2 ev.2)))
  let middle : Fin p := ⟨p / 2, by omega⟩
  let F := A.drawing.cycleImage (A.ring middle).support.dropLast
  let side := A.interiorPart.verts ∪ {v ∈ A.compass.verts | A.drawing.pt v ∈ Surface.inner F}
  let ports := {v | v ∉ side ∧ ∃ w ∈ side, (⨆ i, (W i).toSubgraph).Adj v w}
  obtain ⟨out, inside, cover, cutApart, exterior, interior, common, rim, bound, rail, next⟩ :=
    A.cut_combed_middle_ring (hp₀.trans hp) combed start finish
  have off : Disjoint (range a ∪ range b) ports := clear.mono_right (rim.trans (A.ring_embedded middle).1)
  obtain ⟨pieces⟩ := receiver_split_combed_witness W simple ne intersections edgeApart out inside ports
    common off cover.ge
  refine ⟨W, out, inside, ports, simple, cover, common, bound, ⟨pieces⟩, registered, intersections,
    cutApart, rim, ?_, ?_, contained, ?_, rail, ?_⟩
  · exact disjoint_left.2 (fun v hv hs => (exterior ▸ hv).2 hs)
  · rw [interior]
    exact union_subset_union inter_subset_right Subset.rfl
  · intro u v e
    by_cases hu : u ∈ side
    · exact Or.inl hu
    have hp : u ∈ ports := by
      have h := inside.edge_vert e
      rw [interior] at h
      exact h.resolve_left (fun h' => hu h'.2)
    obtain ⟨y, hy, _, unique⟩ := next ⟨u, hp⟩
    exact Or.inr (((unique v).1 e).symm ▸ hy.1)
  ·
    intro x
    obtain ⟨y, hy, edge, unique⟩ := next x
    exact ⟨y, fun h => (show y ∈ (⨆ i, (W i).toSubgraph).verts \ side from exterior ▸ h).2 hy.1,
      hy, edge, unique⟩

/-- The inward neighbours of ports in one exterior component are
distinct in the full witness forest. Its leaf bound therefore controls
the number of those ports. -/
theorem receiver_cut_component_ports_le {V : Type} [Finite V] {G : SimpleGraph V}
    {B out : G.Subgraph} (outLe : out ≤ B) (forest : B.spanningCoe.IsAcyclic)
    (leaves : ∀ C : B.spanningCoe.ConnectedComponent,
      {v ∈ C.supp | Paper2.degree B.spanningCoe v = 1}.ncard ≤ 5)
    {W ports : Set V} (sub : W ⊆ out.verts) (conn : (out.spanningCoe.induce W).Connected)
    (next : ports → V) (away : ∀ i, next i ∉ out.verts) (edge : ∀ i, B.Adj i.val (next i)) :
    {i : ports | i.val ∈ W}.ncard ≤ 5 := by
  classical
  let L := B.spanningCoe
  let A : Set ports := {i | i.val ∈ W}
  have outToFull : out.spanningCoe ≤ L := fun _ _ e => outLe.2 e
  have connFull : (L.induce W).Connected := SimpleGraph.Connected.mono (fun _ _ e => outToFull e) conn
  have reaches : MapsTo next A (boundary L W) := fun i hi => ⟨fun h => away i (sub h), i.val, hi, (edge i).symm⟩
  have inj : InjOn next A := by
    intro i hi j hj eq
    by_contra different
    let e := s(i.val, next i)
    let f : out.spanningCoe.induce W →g L.deleteEdges {e} := ⟨Subtype.val, fun {u v} h => by
      have link : out.Adj u.val v.val := h
      apply deleteEdges_adj.2
      refine ⟨outToFull link, fun he => ?_⟩
      rcases Sym2.eq_iff.1 (mem_singleton_iff.1 he) with ⟨_, h⟩ | ⟨h, _⟩
      · exact away i (h ▸ out.edge_vert link.symm)
      · exact away i (h ▸ out.edge_vert link)⟩
    have route : (L.deleteEdges {e}).Reachable i.val j.val := (conn.preconnected ⟨_, hi⟩ ⟨_, hj⟩).map f
    have finish : (L.deleteEdges {e}).Adj j.val (next i) := by
      apply deleteEdges_adj.2
      refine ⟨eq.symm ▸ edge j, fun he => ?_⟩
      rcases Sym2.eq_iff.1 (mem_singleton_iff.1 he) with ⟨same, _⟩ | ⟨same, _⟩
      · exact different (Subtype.ext same.symm)
      · exact away i (same ▸ sub hj)
    exact isBridge_iff.1 (isAcyclic_iff_forall_adj_isBridge.1 forest (edge i)) (route.trans finish.reachable)
  have count := (ncard_le_ncard_of_injOn next reaches inj).trans
    (boundary_count_le_reachable_leaves forest connFull)
  obtain ⟨x⟩ := connFull.nonempty
  let C := L.connectedComponentMk x.val
  refine count.trans ((ncard_le_ncard (s := {y | Paper2.degree L y = 1 ∧ ∃ u ∈ W, L.Reachable u y})
    (t := {y ∈ C.supp | Paper2.degree L y = 1}) ?_).trans (leaves C))
  rintro y ⟨deg, u, hu, reach⟩
  have fromRoot : L.Reachable x.val u :=
    (connFull.preconnected x ⟨u, hu⟩).map (SimpleGraph.Embedding.induce W).toHom
  exact ⟨(ConnectedComponent.sound (fromRoot.trans reach)).symm, deg⟩

/-- The literal exterior of the combed forest provides precisely the
acyclicity and per-component port bound used by the marked model. -/
theorem receiver_cut_exterior_forest {V : Type} [Finite V] {G : SimpleGraph V}
    {B out : G.Subgraph} (outLe : out ≤ B) (forest : B.spanningCoe.IsAcyclic)
    (leaves : ∀ C : B.spanningCoe.ConnectedComponent,
      {v ∈ C.supp | Paper2.degree B.spanningCoe v = 1}.ncard ≤ 5)
    {ports : Set V} (onOut : ports ⊆ out.verts)
    (next : ports → V) (away : ∀ i, next i ∉ out.verts) (edge : ∀ i, B.Adj i.val (next i)) :
    let l : ports ↪ out.verts :=
      ⟨fun x => ⟨x.val, onOut x.2⟩,
        fun _ _ h => Subtype.ext (congrArg (fun x : out.verts => x.val) h)⟩
    out.coe.IsAcyclic ∧
    ∀ C : out.coe.ConnectedComponent, {i | out.coe.connectedComponentMk (l i) = C}.ncard ≤ 5 := by
  intro l
  let f : out.coe →g B.spanningCoe := ⟨Subtype.val, fun h => outLe.2 h⟩
  refine ⟨forest.comap f Subtype.val_injective, fun C => ?_⟩
  let W := Subtype.val '' C.supp
  have sub : W ⊆ out.verts := by rintro _ ⟨x, _, rfl⟩; exact x.2
  let g : out.coe.induce C.supp →g out.spanningCoe.induce W :=
    ⟨fun x => ⟨x.val.val, mem_image_of_mem _ x.2⟩, fun h => h⟩
  have conn : (out.spanningCoe.induce W).Connected :=
    C.maximal_connected_induce_supp.1.map g (by rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩)
  have identify : {i | out.coe.connectedComponentMk (l i) = C} = {i : ports | i.val ∈ W} := by
    ext i
    constructor
    · intro h
      exact ⟨l i, h, rfl⟩
    · rintro ⟨x, hx, h⟩
      exact (congrArg out.coe.connectedComponentMk (Subtype.ext h)).symm.trans hx
  rw [identify]
  exact receiver_cut_component_ports_le outLe forest leaves sub conn next away edge

end Paper2.HighTangle
