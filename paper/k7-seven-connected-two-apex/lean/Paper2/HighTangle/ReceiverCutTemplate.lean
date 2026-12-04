module

public import Paper2.HighTangle.ReceiverWitnessChains
public import Paper2.HighTangle.ReceiverPortCut
public import Paper2.HighTangle.ReceiverCompressedDrawing
public import Paper2.HighTangle.ReceiverMatchingDrawing
import Mathlib.Data.Set.Card.Arithmetic
import Paper2.HighTangle.CleanDiscSubdivision

@[expose] public section

namespace Paper2.HighTangle

open Set GraphMinor.GM09 SimpleGraph
open GraphMinor.HP25 GraphMinor.Surface

variable {V I : Type} {G : SimpleGraph V}

private def cutGraphWalk {a b : V} (W : G.Walk a b) : GraphWalk (Graph.ofSimpleGraph G) a b :=
  match W with
  | .nil => .nil (mem_univ _)
  | .cons e P => .cons ⟨rfl, G.mem_edgeSet.2 e⟩ (cutGraphWalk P)

private theorem cutGraphWalk_labels {a b : V} (W : G.Walk a b) :
    (cutGraphWalk W).support = W.support ∧ (cutGraphWalk W).edges = W.edges := by
  induction W with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ P ih => exact ⟨congrArg (List.cons _) ih.1, congrArg (List.cons _) ih.2⟩

private theorem walk_stays_shore {a b : V} (W : G.Walk a b) (hW : W.IsPath) (nontrivial : a ≠ b)
    (out inside : G.Subgraph) (ports : Set V) (meet : out.verts ∩ inside.verts = ports)
    (cover : W.toSubgraph ≤ out ⊔ inside)
    (ends : ∀ v ∈ W.support, v ∈ ports → v = a ∨ v = b) :
    W.toSubgraph ≤ out ∨ W.toSubgraph ≤ inside := by
  have pos := Walk.not_nil_iff_lt_length.1 (W.not_nil_of_ne nontrivial)
  have avoids (n : ℕ) (hn : 0 < n) (ht : n < W.length) : W.getVert n ∉ ports := by
    intro port
    rcases ends _ (W.getVert_mem_support n) port with eq | eq
    · exact hn.ne' (hW.getVert_injOn ht.le (Nat.zero_le _) (eq.trans W.getVert_zero.symm))
    · exact ht.ne (hW.getVert_injOn ht.le (show W.length ≤ W.length from le_rfl)
        (eq.trans W.getVert_length.symm))
  have each (n : ℕ) (hn : n < W.length) :
      out.Adj (W.getVert n) (W.getVert (n + 1)) ∨ inside.Adj (W.getVert n) (W.getVert (n + 1)) :=
    Subgraph.sup_adj.1 (cover.2 (W.toSubgraph_adj_getVert hn))
  have initial (L R : G.Subgraph) (hLR : L.verts ∩ R.verts = ports)
      (choice : ∀ n < W.length,
        L.Adj (W.getVert n) (W.getVert (n + 1)) ∨ R.Adj (W.getVert n) (W.getVert (n + 1)))
      (first : L.Adj (W.getVert 0) (W.getVert 1)) : W.toSubgraph ≤ L := by
    have all (n : ℕ) (hn : n < W.length) : L.Adj (W.getVert n) (W.getVert (n + 1)) := by
      induction n with
      | zero => exact first
      | succ n ih =>
        refine (choice (n + 1) hn).resolve_right fun e => ?_
        have both : W.getVert (n + 1) ∈ L.verts ∩ R.verts :=
          ⟨L.edge_vert (ih (Nat.lt_of_succ_lt hn)).symm, R.edge_vert e⟩
        exact avoids (n + 1) (Nat.succ_pos n) hn (hLR ▸ both)
    apply (Walk.toSubgraph_le_iff (W.not_nil_of_ne nontrivial)).2
    intro e he
    induction e using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨n, hn, eq⟩ := W.mk_mem_edges_iff_exists.1 he
      exact eq ▸ L.mem_edgeSet.2 (all n hn)
  exact (each 0 pos).imp (initial out inside meet each)
    (initial inside out ((inter_comm _ _).trans meet) (fun n hn => (each n hn).symm))

/-- Pieces of the combed witness after cutting at every active port.
Each piece belongs to its original chain and to one shore of the cut. -/
structure ReceiverCutPieces {a b : I → V} (W : ∀ i, G.Walk (a i) (b i))
    (out inside : G.Subgraph) (ports : Set V) where
  index : Type
  finiteIndex : Finite index
  parent : index → I
  first : index → V
  last : index → V
  walk : ∀ j, G.Walk (first j) (last j)
  isPath : ∀ j, (walk j).IsPath
  distinct : ∀ j, first j ≠ last j
  ends : ∀ j, first j ∈ ports ∪ {a (parent j), b (parent j)} ∧
    last j ∈ ports ∪ {a (parent j), b (parent j)}
  meet : ∀ j k, j ≠ k → walkVertices (walk j) ∩ walkVertices (walk k) ⊆
    {first j, last j} ∩ {first k, last k}
  edgeApart : Pairwise fun j k => Disjoint (walk j).edgeSet (walk k).edgeSet
  vertices : ∀ i, (⋃ j, ⋃ (_ : parent j = i), walkVertices (walk j)) = walkVertices (W i)
  edges : ∀ i, (⋃ j, ⋃ (_ : parent j = i), (walk j).edgeSet) = (W i).edgeSet
  shore : ∀ j, (walk j).toSubgraph ≤ out ∨ (walk j).toSubgraph ≤ inside
  noInteriorPort : ∀ j, walkVertices (walk j) ∩ ports ⊆ {first j, last j}
  noInteriorMarked : ∀ j, walkVertices (walk j) ∩ (ports ∪ {a (parent j), b (parent j)}) ⊆
    {first j, last j}
  count : Nat.card index ≤ Nat.card I + ports.ncard
  replay : ∀ {U F : Type} (H : Graph U F) (f : V → U), InjOn f (ports ∪ (range a ∪ range b)) →
    ∀ Q : index → Graph U F,
    (∀ j, IsGraphPathWithEnds H (Q j) (f (first j)) (f (last j))) →
    (∀ j k, j ≠ k → (Q j).vertexSet ∩ (Q k).vertexSet ⊆
      {f (first j), f (last j)} ∩ {f (first k), f (last k)}) →
    ∀ i, ∃ R, IsGraphPathWithEnds H R (f (a i)) (f (b i)) ∧
      R.vertexSet = (⋃ j, ⋃ (_ : parent j = i), (Q j).vertexSet) ∧
      R.edgeSet = (⋃ j, ⋃ (_ : parent j = i), (Q j).edgeSet)

/-- Every original junction is retained on one of the two shores.
An inward junction appears among the labels of the compact witnesses. -/
theorem ReceiverCutPieces.retains_junctions {a b : I → V} {W : ∀ i, G.Walk (a i) (b i)}
    {out inner : G.Subgraph} {ports : Set V} (C : ReceiverCutPieces W out inner ports)
    {X : Set V}
    (compact : ∀ j, (C.walk j).toSubgraph ≤ inner → C.first j ∈ X ∧ C.last j ∈ X) :
    range a ∪ range b ⊆ out.verts ∪ X := by
  intro x hx
  obtain ⟨i, xOn, marked⟩ : ∃ i, x ∈ walkVertices (W i) ∧ x ∈ ({a i, b i} : Set V) := by
    rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨i, (W i).start_mem_support, Or.inl rfl⟩
    · exact ⟨i, (W i).end_mem_support, Or.inr rfl⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 ((C.vertices i).symm ▸ xOn)
  obtain ⟨eq, hOn⟩ := mem_iUnion.1 hj
  rcases C.shore j with h | h
  · exact Or.inl (h.1 ((C.walk j).mem_verts_toSubgraph.2 hOn))
  · have ends := compact j h
    exact Or.inr ((C.noInteriorMarked j ⟨hOn, Or.inr (eq ▸ marked)⟩).elim
      (fun e => e.symm ▸ ends.1) (fun e => e.symm ▸ ends.2))

/-- Split the actual combed paths at the active ports. Since the ports
avoid the original junctions, each adds at most one piece in total. -/
theorem receiver_split_combed_witness [Finite I] [Finite V] {a b : I → V}
    (W : ∀ i, G.Walk (a i) (b i)) (hW : ∀ i, (W i).IsPath) (hn : ∀ i, a i ≠ b i)
    (meet : ∀ i j, i ≠ j → walkVertices (W i) ∩ walkVertices (W j) ⊆ {a i, b i} ∩ {a j, b j})
    (edgeApart : Pairwise fun i j => Disjoint (W i).edgeSet (W j).edgeSet)
    (out inside : G.Subgraph) (ports : Set V) (rim : out.verts ∩ inside.verts = ports)
    (junctions : Disjoint (range a ∪ range b) ports)
    (cover : (⨆ i, (W i).toSubgraph) ≤ out ⊔ inside) :
    Nonempty (ReceiverCutPieces W out inside ports) := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  let P (i : I) := walkSubgraph (cutGraphWalk (W i))
  have vertices (i : I) : (P i).vertexSet = walkVertices (W i) := by
    rw [vertexSet_walkSubgraph, (cutGraphWalk_labels (W i)).1]
    rfl
  have edges (i : I) : (P i).edgeSet = (W i).edgeSet := by
    rw [edgeSet_walkSubgraph, (cutGraphWalk_labels (W i)).2]
    rfl
  have path (i : I) : IsGraphPathWithEnds (Graph.ofSimpleGraph G) (P i) (a i) (b i) :=
    isGraphPathWithEnds_walkSubgraph (show (cutGraphWalk (W i)).support.Nodup from
      (cutGraphWalk_labels (W i)).1.symm ▸ (hW i).support_nodup)
  let marks (i : I) := (P i).vertexSet ∩ ports
  let R (i : I) := Classical.choice (receiver_split_path_at_marks (path i) (hn i) (marks i))
  let _ (i : I) : Finite (R i).index := (R i).finiteIndex
  let J := Σ i, (R i).index
  let first (j : J) := (R j.1).first j.2
  let last (j : J) := (R j.1).last j.2
  let piece (j : J) := (R j.1).piece j.2
  have below (j : J) : piece j ≤ P j.1 := ((R j.1).path j.2).le
  have packed (j : J) : IsGraphPathWithEnds (Graph.ofSimpleGraph G) (piece j) (first j) (last j) :=
    ((R j.1).path j.2).mono (path j.1).le
  choose Q simple qV qE using fun j => receiver_literal_chain_walk (packed j)
  have qv (j : J) : walkVertices (Q j) = (piece j).vertexSet := qV j
  have qe (j : J) : (Q j).edgeSet = (piece j).edgeSet := qE j
  have union {U : Type} (S : J → Set U) (i : I) :
      (⋃ j, ⋃ (_ : j.1 = i), S j) = ⋃ j : (R i).index, S ⟨i, j⟩ := by
    refine subset_antisymm ?_ ?_
    · intro x hx
      obtain ⟨⟨k, j⟩, hj⟩ := mem_iUnion.1 hx
      obtain ⟨eq, hm⟩ : ∃ (_ : k = i), x ∈ S ⟨k, j⟩ := mem_iUnion.1 hj
      subst k
      exact mem_iUnion.2 ⟨j, hm⟩
    · intro x hx
      obtain ⟨j, hj⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨⟨i, j⟩, mem_iUnion.2 ⟨rfl, hj⟩⟩
  have support (j : J) : walkVertices (Q j) ⊆ walkVertices (W j.1) := by
    rw [qv, ← vertices]
    exact (below j).vertexSet_mono
  have ownership (j : J) : (Q j).edgeSet ⊆ (W j.1).edgeSet := by
    rw [qe, ← edges]
    exact (below j).edgeSet_mono
  have marked (j : J) {v : V} (hv : v ∈ walkVertices (Q j))
      (hm : v ∈ ports ∪ {a j.1, b j.1}) : v ∈ ({first j, last j} : Set V) :=
    (R j.1).inside j.2 ⟨qv j ▸ hv, hm.imp (fun h => ⟨(below j).vertexSet_mono (qv j ▸ hv), h⟩) id⟩
  refine ⟨⟨J, inferInstance, Sigma.fst, first, last, Q, simple, (fun j => (R j.1).nontrivial j.2),
    ?_, ?_, ?_, ?_, ?_, ?_, (fun j _ h => marked j h.1 (Or.inl h.2)),
    (fun j _ h => marked j h.1 h.2), ?_, ?_⟩⟩
  · intro j
    exact ((R j.1).end_labels j.2).imp (fun h => h.imp And.right id) (fun h => h.imp And.right id)
  · intro j k h v hv
    by_cases eq : j.1 = k.1
    · rcases j with ⟨i, j⟩
      rcases k with ⟨k, l⟩
      change i = k at eq
      subst k
      have first : v ∈ walkVertices (Q ⟨i, j⟩) := hv.1
      have last : v ∈ walkVertices (Q ⟨i, l⟩) := hv.2
      exact (R i).meetings j l (fun e => h (congrArg (Sigma.mk i) e))
        ⟨qv ⟨i, j⟩ ▸ first, qv ⟨i, l⟩ ▸ last⟩
    · obtain ⟨e, f⟩ := meet j.1 k.1 eq ⟨support j hv.1, support k hv.2⟩
      exact ⟨marked j hv.1 (Or.inr e), marked k hv.2 (Or.inr f)⟩
  · intro j k h
    by_cases eq : j.1 = k.1
    · rcases j with ⟨i, j⟩
      rcases k with ⟨k, l⟩
      change i = k at eq
      subst k
      rw [qe, qe]
      exact (R i).edgeApart (fun e => h (congrArg (Sigma.mk i) e))
    · exact (edgeApart eq).mono (ownership j) (ownership k)
  · intro i
    simp only [union, qv]
    exact (R i).vertices.trans (vertices i)
  · intro i
    simp only [union, qe]
    exact (R i).edges.trans (edges i)
  · intro j
    have below : (Q j).toSubgraph ≤ (W j.1).toSubgraph :=
      (Walk.toSubgraph_le_iff ((Q j).not_nil_of_ne ((R j.1).nontrivial j.2))).2
        (by rw [Walk.edgeSet_toSubgraph]; exact ownership j)
    exact walk_stays_shore (Q j) (simple j) ((R j.1).nontrivial j.2) out inside ports rim
      (below.trans ((le_iSup (fun i => (W i).toSubgraph) j.1).trans cover))
      (fun v hv hp => marked j hv (Or.inl hp))
  · have disjoint : Pairwise fun i j => Disjoint (marks i) (marks j) := by
      intro i j ne
      refine disjoint_left.2 fun v hi hj => ?_
      have h := (meet i j ne ⟨vertices i ▸ hi.1, vertices j ▸ hj.1⟩).1
      exact disjoint_left.1 junctions (h.elim (fun e => Or.inl ⟨i, e.symm⟩)
        (fun e => Or.inr ⟨i, e.symm⟩)) hi.2
    have count : ∑ i, (marks i).ncard ≤ ports.ncard := by
      rw [← finsum_eq_sum_of_fintype, ← ncard_iUnion_of_finite (fun _ => toFinite _) disjoint]
      exact ncard_le_ncard (iUnion_subset (fun _ => inter_subset_right))
    change Nat.card (Σ i, (R i).index) ≤ _
    rw [Nat.card_sigma]
    apply (Finset.sum_le_sum (fun i _ => (R i).count)).trans
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, ← Nat.card_eq_fintype_card, add_comm]
    exact Nat.add_le_add_left count _
  · intro X F H f inj P path meet i
    have small : marks i ∪ {a i, b i} ⊆ ports ∪ (range a ∪ range b) := by
      rintro z (h | h | h)
      · exact Or.inl h.2
      · exact Or.inr (Or.inl ⟨i, h.symm⟩)
      · exact Or.inr (Or.inr ⟨i, h.symm⟩)
    obtain ⟨Q, hQ, hv, he⟩ := (R i).replay H f (inj.mono small) (fun j => P ⟨i, j⟩)
      (fun j => path ⟨i, j⟩) (fun j k h => meet ⟨i, j⟩ ⟨i, k⟩
        (fun e => h (eq_of_heq (Sigma.mk.inj_iff.1 e).2)))
    exact ⟨Q, hQ, hv.trans (union (fun j => (P j).vertexSet) i).symm,
      he.trans (union (fun j => (P j).edgeSet) i).symm⟩

private def cutSubgraphDrawing (B : G.Subgraph) (d : PlaneEmbedding B.spanningCoe B.verts) :
    PlaneEmbedding B.coe univ where
  pt v := d.pt v.val
  line u v := d.line u.val v.val
  finite := finite_univ_iff.2 d.finite.to_subtype
  injOn := fun u _ v _ eq => Subtype.ext (d.injOn u.2 v.2 eq)
  line_comm := fun _ _ => d.line_comm _ _
  isLine := fun u _ v _ e => d.isLine u.val u.2 v.val v.2 e
  inter := by
    intro u _ v _ w _ z _ e e' hne y hy
    obtain ⟨p, ⟨hp, hp'⟩, hy⟩ := d.inter u.val u.2 v.val v.2 w.val w.2 z.val z.2 e e'
      (fun he => hne (Sym2.map.injective Subtype.val_injective he)) hy
    have hB : p ∈ B.verts := hp.elim (fun he => he.symm ▸ u.2) (fun he => he.symm ▸ v.2)
    exact ⟨⟨p, hB⟩, ⟨hp.imp Subtype.ext Subtype.ext, hp'.imp Subtype.ext Subtype.ext⟩, hy⟩
  avoid := fun u _ v _ e w _ h => (d.avoid u.val u.2 v.val v.2 e w.val w.2 h).imp Subtype.ext Subtype.ext

private theorem cutSubgraphDrawing_within (B : G.Subgraph) (d : PlaneEmbedding B.spanningCoe B.verts) :
    (cutSubgraphDrawing B d).U ⊆ d.U := by
  rintro z (⟨v, _, rfl⟩ | he)
  · exact d.pt_mem_U v.2
  · obtain ⟨u, _, hu⟩ := mem_iUnion₂.1 he
    obtain ⟨v, _, hv⟩ := mem_iUnion₂.1 hu
    obtain ⟨e, he⟩ := mem_iUnion.1 hv
    exact d.line_subset_U u.2 v.2 e he

/-- Compress the actual receiver-side pieces on their host labels.
Each active port keeps its original point, and every replacement path
retains its original cut piece and the edges belonging to that piece. -/
theorem ReceiverCutPieces.draw_inside [Finite V] {a b : I → V} {W : ∀ i, G.Walk (a i) (b i)}
    {out inner : G.Subgraph} {ports : Set V} (C : ReceiverCutPieces W out inner ports)
    (d : PlaneEmbedding inner.spanningCoe inner.verts) {A : Set ℂ}
    (confined : d.U ⊆ interior A ∪ d.pt '' ports)
    (inner_le : inner ≤ ⨆ i, (W i).toSubgraph) (apart : Disjoint out.edgeSet inner.edgeSet)
    (portNeighbor : ∀ x : ports, ∃ w ∉ ports, ∀ z, inner.Adj x.val z ↔ z = w) :
    ∃ n ≤ 3 * (Nat.card I + ports.ncard), ∃ H : SimpleGraph (Fin n),
      ∃ (S : TemplateSubdivision H inner.coe) (D : PlaneEmbedding H univ) (p : ports ↪ Fin n)
        (owner : TemplateEdge H → {j : C.index // (C.walk j).toSubgraph ≤ inner}),
        (∀ x : ports, (S.vertex (p x)).val = x.val) ∧
        (∀ u, D.pt u = d.pt (S.vertex u).val) ∧ D.U ⊆ d.U ∧ D.U ⊆ interior A ∪ D.pt '' range p ∧
        (∃ next : ports → Fin n, (∀ x, next x ∉ range p) ∧ ∀ x z, H.Adj (p x) z ↔ z = next x) ∧
        (∀ j, (⋃ e, ⋃ (_ : owner e = j), ((S.path e).map inner.hom).edgeSet) = (C.walk j.val).edgeSet) ∧
        (∀ j, (⋃ e, ⋃ (_ : owner e = j), walkVertices ((S.path e).map inner.hom)) =
          walkVertices (C.walk j.val)) ∧
        ∀ j, ∃ x y, ∃ Q : H.Walk x y,
          (S.vertex x).val = C.first j.val ∧ (S.vertex y).val = C.last j.val ∧ Q.IsPath ∧
          (∀ e : TemplateEdge H, s(e.val.1, e.val.2) ∈ Q.edges ↔ owner e = j) ∧
          ∀ u, u ∈ Q.support ↔ (S.vertex u).val ∈ (C.walk j.val).support := by
  classical
  let _ : Finite C.index := C.finiteIndex
  choose contact contactOutside contact_edge using portNeighbor
  let J := {j : C.index // (C.walk j).toSubgraph ≤ inner}
  have port_edge (x : ports) : ∃ j : J, (C.walk j.val).toSubgraph.Adj x.val (contact x) := by
    have he := (contact_edge x (contact x)).2 rfl
    obtain ⟨i, hi⟩ := Subgraph.iSup_adj.1 (inner_le.2 he)
    have edge : s(x.val, contact x) ∈ (W i).edgeSet := Walk.adj_toSubgraph_iff_mem_edges.1 hi
    obtain ⟨j, hj⟩ := mem_iUnion.1 ((C.edges i).symm ▸ edge)
    obtain ⟨_, hj⟩ := mem_iUnion.1 hj
    have hEdge : (C.walk j).toSubgraph.Adj x.val (contact x) := Walk.adj_toSubgraph_iff_mem_edges.2 hj
    have inside : (C.walk j).toSubgraph ≤ inner := (C.shore j).resolve_left fun h =>
      disjoint_left.1 apart (out.mem_edgeSet.2 (h.2 hEdge)) (inner.mem_edgeSet.2 he)
    exact ⟨⟨j, inside⟩, hEdge⟩
  let left (j : J) : inner.verts :=
    ⟨C.first j.val, j.2.1 (C.walk j.val).start_mem_verts_toSubgraph⟩
  let right (j : J) : inner.verts :=
    ⟨C.last j.val, j.2.1 (C.walk j.val).end_mem_verts_toSubgraph⟩
  let P (j : J) : inner.coe.Walk (left j) (right j) :=
    (C.walk j.val).mapToSubgraph.map (Subgraph.inclusion j.2)
  have forget (j : J) : (P j).map inner.hom = C.walk j.val := by
    rw [show (P j).map inner.hom = ((C.walk j.val).mapToSubgraph).map
      ((inner.hom).comp (Subgraph.inclusion j.2)) from Walk.map_map ..]
    exact (C.walk j.val).map_mapToSubgraph_hom
  have simple (j : J) : (P j).IsPath :=
    (Walk.isPath_map_iff_of_injective Subtype.val_injective).1 (forget j ▸ C.isPath j.val)
  have ends (j : J) : left j ≠ right j := fun h => C.distinct j.val (congrArg Subtype.val h)
  have erasedV (j : J) {u : inner.verts} (hu : u ∈ (P j).support) :
      u.val ∈ (C.walk j.val).support := by
    have hm : u.val ∈ ((P j).map inner.hom).support := by
      rw [Walk.support_map]
      exact List.mem_map.2 ⟨u, hu, rfl⟩
    exact forget j ▸ hm
  have meet (j k : J) (hne : j ≠ k) (u : inner.verts)
      (hu : u ∈ (P j).support) (hu' : u ∈ (P k).support) :
      (u = left j ∨ u = right j) ∧ (u = left k ∨ u = right k) := by
    obtain ⟨h, h'⟩ := C.meet j.val k.val (fun e => hne (Subtype.ext e)) ⟨erasedV j hu, erasedV k hu'⟩
    exact ⟨h.imp Subtype.ext Subtype.ext, h'.imp Subtype.ext Subtype.ext⟩
  have edgeApart : Pairwise fun j k : J => Disjoint {e | e ∈ (P j).edges} {e | e ∈ (P k).edges} := by
    intro j k ne
    refine disjoint_left.2 fun e h h' => ?_
    have mem (i : J) (he : e ∈ (P i).edges) : Sym2.map Subtype.val e ∈ (C.walk i.val).edgeSet := by
      have hm : Sym2.map Subtype.val e ∈ ((P i).map inner.hom).edgeSet := by
        rw [Walk.edgeSet_map]
        exact ⟨e, he, rfl⟩
      exact forget i ▸ hm
    exact disjoint_left.1 (C.edgeApart (fun eq => ne (Subtype.ext eq))) (mem j h) (mem k h')
  obtain ⟨K⟩ := compress_receiver_path_family left right P simple ends meet edgeApart
  let e := cutSubgraphDrawing inner d
  obtain ⟨n, size, H, S, D, vertices, point, trace, id, preserves, paths⟩ := K.draw e
  have actualEnd (x : ports) : ∃ v ∈ range left ∪ range right, (v : V) = x.val := by
    obtain ⟨i, he⟩ := port_edge x
    have hp : x.val ∈ (C.walk i.val).support := Walk.mem_support_of_adj_toSubgraph he
    have leftOrRight : x.val = (left i).val ∨ x.val = (right i).val := C.noInteriorPort i.val ⟨hp, x.2⟩
    rcases leftOrRight with hl | hr
    · exact ⟨left i, Or.inl (mem_range_self i), hl.symm⟩
    · exact ⟨right i, Or.inr (mem_range_self i), hr.symm⟩
  have initial (x : ports) : ∃ v : Fin n, (S.vertex v).val = x.val := by
    obtain ⟨u, hu, eq⟩ := actualEnd x
    obtain ⟨v, hv⟩ := vertices.symm ▸ K.ends_le hu
    exact ⟨v, (congrArg Subtype.val hv).trans eq⟩
  choose f hf using initial
  let p : ports ↪ Fin n := ⟨f, fun x y h => Subtype.ext ((hf x).symm.trans ((congrArg (Subtype.val ∘ S.vertex) h).trans (hf y)))⟩
  have mark (x : ports) : (S.vertex (p x)).val = x.val := hf x
  have subset : D.U ⊆ e.U := by
    rw [trace]
    refine union_subset (fun z ⟨v, _, h⟩ => h ▸ e.pt_mem_U (mem_univ v)) (iUnion_subset fun j => ?_)
    exact e.pathImage_subset_U (PlaneEmbedding.isPathList_support (K.path j) (fun _ _ => mem_univ _))
  have placement : D.U ⊆ interior A ∪ D.pt '' range p := by
    intro z hz
    rcases confined (cutSubgraphDrawing_within inner d (subset hz)) with hz | ⟨v, hv, rfl⟩
    · exact Or.inl hz
    · exact Or.inr ⟨p ⟨v, hv⟩, mem_range_self _, (point _).trans (congrArg d.pt (hf ⟨v, hv⟩))⟩
  have bound : n ≤ 3 * (Nat.card I + ports.ncard) := size.trans
    (Nat.mul_le_mul_left _ ((Nat.card_le_card_of_injective (Subtype.val : J → C.index)
      Subtype.val_injective).trans C.count))
  let owner : TemplateEdge H → J := K.parent ∘ id
  have selected {X : Type} (U : K.index → Set X) (j : J) :
      (⋃ k, ⋃ (_ : owner k = j), U (id k)) = ⋃ k, ⋃ (_ : K.parent k = j), U k := by
    refine subset_antisymm ?_ ?_
    · intro x hx
      obtain ⟨k, h⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨id k, h⟩
    · intro x hx
      obtain ⟨k, h⟩ := mem_iUnion.1 hx
      obtain ⟨u, rfl⟩ := id.surjective k
      exact mem_iUnion.2 ⟨u, h⟩
  have preserveE (j : J) : (⋃ e, ⋃ (_ : owner e = j), ((S.path e).map inner.hom).edgeSet) =
      (C.walk j.val).edgeSet := by
    have unite := (selected (fun k => (K.walk k).edgeSet) j).trans (K.owned_edges j)
    simp only [Walk.edgeSet_map, (preserves _).2.1, ← image_iUnion, unite]
    have mapped : ((P j).map inner.hom).edgeSet = Sym2.map inner.hom '' (P j).edgeSet := Walk.edgeSet_map ..
    exact mapped.symm.trans (congrArg (fun T : G.Walk (C.first j.val) (C.last j.val) => T.edgeSet) (forget j))
  have preserveV (j : J) : (⋃ e, ⋃ (_ : owner e = j), walkVertices ((S.path e).map inner.hom)) =
      walkVertices (C.walk j.val) := by
    have image (e : TemplateEdge H) : walkVertices ((S.path e).map inner.hom) =
        Subtype.val '' walkVertices (K.walk (id e)) := by
      ext x
      rw [← (preserves e).2.2]
      change x ∈ ((S.path e).map inner.hom).support ↔ _
      rw [Walk.support_map, List.mem_map]
      rfl
    have unite := (selected (fun k => walkVertices (K.walk k)) j).trans (K.owned_vertices j)
    simp only [image, ← image_iUnion, unite]
    have mapped : walkVertices ((P j).map inner.hom) = Subtype.val '' walkVertices (P j) := by
      ext x
      change x ∈ ((P j).map inner.hom).support ↔ x ∈ Subtype.val '' walkVertices (P j)
      rw [Walk.support_map, List.mem_map]
      rfl
    exact mapped.symm.trans (congrArg (fun T : G.Walk (C.first j.val) (C.last j.val) => walkVertices T) (forget j))
  have edge_at (x : ports) : ∃ v, H.Adj (p x) v := by
    obtain ⟨j, hj⟩ := port_edge x
    have he : s(x.val, contact x) ∈ (C.walk j.val).edgeSet := Walk.adj_toSubgraph_iff_mem_edges.1 hj
    obtain ⟨e, h⟩ := mem_iUnion.1 ((preserveE j).symm ▸ he)
    obtain ⟨_, h⟩ := mem_iUnion.1 h
    have hx : x.val ∈ ((S.path e).map inner.hom).support :=
      Walk.mem_support_of_mem_edges h (Sym2.mem_mk_left _ _)
    rw [Walk.support_map, List.mem_map] at hx
    obtain ⟨v, hv, eq⟩ := hx
    have eq' : v = S.vertex (p x) := Subtype.ext (eq.trans (hf x).symm)
    rcases S.branches e _ (eq' ▸ hv) (mem_range_self (p x)) with ha | ha
    · exact ⟨e.val.2, (S.vertex.injective ha).symm ▸ e.2.2⟩
    · exact ⟨e.val.1, (S.vertex.injective ha).symm ▸ e.2.2.symm⟩
  have neighbor (x : ports) {z : Fin n} (edge : H.Adj (p x) z) :
      (S.replacement edge).snd.val = contact x := by
    have neigh := (S.replacement edge).adj_snd ((S.replacement edge).not_nil_of_ne (S.vertex.injective.ne edge.ne))
    have he : inner.Adj (S.vertex (p x)).val (S.replacement edge).snd.val := neigh
    rw [mark x] at he
    exact (contact_edge x _).1 he
  have next_unique (x : ports) {z w : Fin n} (e : H.Adj (p x) z) (e' : H.Adj (p x) w) : z = w := by
    by_contra ne
    have different : templateEdgeIndex e ≠ templateEdgeIndex e' := by
      intro eq
      have same : s(p x, z) = s(p x, w) := (templateEdgeIndex_pair e).symm.trans
        ((congrArg (fun k : TemplateEdge H => s(k.val.1, k.val.2)) eq).trans (templateEdgeIndex_pair e'))
      rcases Sym2.eq_iff.1 same with ⟨_, he⟩ | ⟨_, he⟩
      · exact ne he
      · exact e.ne he.symm
    let v := (S.replacement e).snd
    have common : v = (S.replacement e').snd := Subtype.ext ((neighbor x e).trans (neighbor x e').symm)
    have vMem : v ∈ (S.replacement e).support := (S.replacement e).getVert_mem_support 1
    have vMem' : v ∈ (S.replacement e').support := common.symm ▸ (S.replacement e').getVert_mem_support 1
    obtain ⟨u, hu⟩ := S.disjoint _ _ different v ((S.mem_replacement e).1 vMem) ((S.mem_replacement e').1 vMem')
    have notPort : u ≠ p x := fun h => contactOutside x (by
      have hu' := congrArg Subtype.val hu
      change (S.vertex u).val = (S.replacement e).snd.val at hu'
      rw [h, mark x, neighbor x e] at hu'
      exact hu' ▸ x.2)
    have zu := ((S.branch_mem_replacement e).1 (hu.symm ▸ vMem)).resolve_left notPort
    have wu := ((S.branch_mem_replacement e').1 (hu.symm ▸ vMem')).resolve_left notPort
    exact ne (zu.symm.trans wu)
  have atEnd (x : ports) : S.vertex (p x) ∈ range left ∪ range right := by
    obtain ⟨u, hu, eq⟩ := actualEnd x
    exact Subtype.ext (eq.trans (hf x).symm) ▸ hu
  have neighbor_not_port (x : ports) {v : Fin n} (edge : H.Adj (p x) v) : v ∉ range p := by
    rintro ⟨y, rfl⟩
    let e := templateEdgeIndex edge
    have eq : s(S.vertex (p x), S.vertex (p y)) = s(K.first (id e), K.last (id e)) :=
      ((congrArg (Sym2.map S.vertex) (templateEdgeIndex_pair edge)).symm.trans (preserves e).1)
    have both : K.first (id e) ∈ range left ∪ range right ∧ K.last (id e) ∈ range left ∪ range right := by
      rcases Sym2.eq_iff.1 eq with ⟨h, h'⟩ | ⟨h, h'⟩
      · exact ⟨h ▸ atEnd x, h' ▸ atEnd y⟩
      · exact ⟨h' ▸ atEnd y, h ▸ atEnd x⟩
    have literal := (K.walk (id e)).edges_subset_edgeSet (K.literal_edge (id e) both.1 both.2)
    have adj : inner.Adj (S.vertex (p x)).val (S.vertex (p y)).val := inner.coe.mem_edgeSet.1 (eq.symm ▸ literal)
    rw [mark x, mark y] at adj
    exact contactOutside x (((contact_edge x y.val).1 adj) ▸ y.2)
  choose next next_edge using edge_at
  refine ⟨n, bound, H, S, D, p, owner, hf, point, subset.trans (cutSubgraphDrawing_within inner d),
    placement, ⟨next, fun x => neighbor_not_port x (next_edge x),
      fun x z => ⟨fun h => next_unique x h (next_edge x), fun h => h.symm ▸ next_edge x⟩⟩,
    preserveE, preserveV, ?_⟩
  intro j
  obtain ⟨x, y, Q, hx, hy, path, edges⟩ := paths j
  have ne : x ≠ y := fun eq => ends j (hx.symm.trans ((congrArg S.vertex eq).trans hy))
  refine ⟨x, y, Q, congrArg Subtype.val hx, congrArg Subtype.val hy, path, edges, fun u => ⟨?_, ?_⟩⟩
  · intro hu
    obtain ⟨edge, he, hui⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil (Q.not_nil_of_ne ne)).1 hu
    induction edge using Sym2.inductionOn with
    | _ a b =>
      have ha : H.Adj a b := H.mem_edgeSet.1 (Q.edges_subset_edgeSet he)
      let e := templateEdgeIndex ha
      have ep : s(e.val.1, e.val.2) = s(a, b) := templateEdgeIndex_pair ha
      have he' : owner e = j := (edges e).1 (ep.symm ▸ he)
      have eu := Sym2.mem_iff.1 (ep.symm ▸ hui)
      have support : S.vertex u ∈ (S.path e).support := eu.elim
        (fun eq => eq.symm ▸ (S.path e).start_mem_support) (fun eq => eq.symm ▸ (S.path e).end_mem_support)
      have lifted : (S.vertex u).val ∈ walkVertices ((S.path e).map inner.hom) := by
        change (S.vertex u).val ∈ ((S.path e).map inner.hom).support
        rw [Walk.support_map]
        exact List.mem_map.2 ⟨S.vertex u, support, rfl⟩
      change (S.vertex u).val ∈ walkVertices (C.walk j.val)
      exact preserveV j ▸ mem_iUnion.2 ⟨e, mem_iUnion.2 ⟨he', lifted⟩⟩
  · intro hu
    change (S.vertex u).val ∈ walkVertices (C.walk j.val) at hu
    obtain ⟨e, he⟩ := mem_iUnion.1 ((preserveV j).symm ▸ hu)
    obtain ⟨he', hv⟩ := mem_iUnion.1 he
    change (S.vertex u).val ∈ ((S.path e).map inner.hom).support at hv
    rw [Walk.support_map, List.mem_map] at hv
    obtain ⟨v, hv, hlabel⟩ := hv
    have heq : v = S.vertex u := Subtype.ext hlabel
    have endp := S.branches e _ (heq ▸ hv) (mem_range_self u)
    exact Walk.mem_support_of_mem_edges ((edges e).2 he')
      (Sym2.mem_iff.2 (endp.imp (fun eq => S.vertex.injective eq) (fun eq => S.vertex.injective eq)))

/-- Replay a receiver-side piece in the matched graph. At each port its
matching edge reaches the exterior copy of the old vertex. The only
exterior vertices on the new path are these prescribed endpoints. -/
theorem receiver_matched_inward_piece {U X J : Type} (L : SimpleGraph U) (R : SimpleGraph X)
    (left : J ↪ U) (right : J ↪ X) {a b : X} (P : R.Walk a b) (simple : P.IsPath)
    (u v : U ⊕ X) (different : u ≠ v)
    (first : u = Sum.inr a ∨ ∃ j, u = Sum.inl (left j) ∧ a = right j)
    (last : v = Sum.inr b ∨ ∃ j, v = Sum.inl (left j) ∧ b = right j) :
    ∃ Q : (receiverMatchedSum L R left right).Walk u v, Q.IsPath ∧
      walkVertices Q = Sum.inr '' walkVertices P ∪ {u, v} := by
  let H := receiverMatchedSum L R left right
  let embed : R →g H := ⟨Sum.inr, fun h => h⟩
  let A := P.map embed
  have sA : A.IsPath := simple.map Sum.inr_injective
  have support : walkVertices A = Sum.inr '' walkVertices P := by
    ext z
    change z ∈ (P.map embed).support ↔ _
    rw [Walk.support_map, List.mem_map]
    rfl
  have avoids (x : U) : Sum.inl x ∉ A.support := by
    intro hx
    have himage : Sum.inl x ∈ Sum.inr '' walkVertices P := support ▸ hx
    obtain ⟨_, _, impossible⟩ := himage
    exact Sum.inr_ne_inl impossible
  rcases first with rfl | ⟨i, rfl, rfl⟩ <;> rcases last with rfl | ⟨j, rfl, rfl⟩
  · refine ⟨A, sA, ?_⟩
    rw [← support]
    have ends : ({Sum.inr a, Sum.inr b} : Set (U ⊕ X)) ⊆ walkVertices A := by
      rintro _ (rfl | rfl)
      · exact A.start_mem_support
      · exact A.end_mem_support
    exact (union_eq_left.2 ends).symm
  · let crossing : H.Adj (Sum.inr (right j)) (Sum.inl (left j)) := ⟨j, rfl, rfl⟩
    refine ⟨A.concat crossing, sA.concat (avoids _) crossing, ?_⟩
    rw [← support]
    ext w
    change w ∈ (A.concat crossing).support ↔ w ∈ walkVertices A ∪ {Sum.inr a, Sum.inl (left j)}
    rw [Walk.support_concat, List.mem_append, List.mem_singleton]
    exact ⟨fun h => h.imp id Or.inr,
      fun h => h.elim Or.inl (fun h => h.elim (fun eq => Or.inl (eq.symm ▸ A.start_mem_support)) Or.inr)⟩
  · let crossing : H.Adj (Sum.inl (left i)) (Sum.inr (right i)) := ⟨i, rfl, rfl⟩
    refine ⟨.cons crossing A, sA.cons (avoids _), ?_⟩
    rw [← support]
    ext w
    change w ∈ (Walk.cons crossing A).support ↔ w ∈ walkVertices A ∪ {Sum.inl (left i), Sum.inr b}
    rw [Walk.support_cons, List.mem_cons]
    exact ⟨fun h => h.elim (fun h => Or.inr (Or.inl h)) Or.inl,
      fun h => h.elim Or.inr (fun h => h.elim Or.inl (fun eq => Or.inr (eq.symm ▸ A.end_mem_support)))⟩
  · let e : H.Adj (Sum.inl (left i)) (Sum.inr (right i)) := ⟨i, rfl, rfl⟩
    let f : H.Adj (Sum.inr (right j)) (Sum.inl (left j)) := ⟨j, rfl, rfl⟩
    have notLast : Sum.inl (left j) ∉ (Walk.cons e A).support := by
      rw [Walk.support_cons, List.mem_cons, not_or]
      exact ⟨different.symm, avoids _⟩
    refine ⟨(Walk.cons e A).concat f, (sA.cons (avoids _)).concat notLast f, ?_⟩
    rw [← support]
    ext w
    change w ∈ ((Walk.cons e A).concat f).support ↔
      w ∈ walkVertices A ∪ {Sum.inl (left i), Sum.inl (left j)}
    rw [Walk.support_concat, List.mem_append, Walk.support_cons, List.mem_cons, List.mem_singleton]
    exact ⟨fun h => h.elim (fun h => h.elim (fun h => Or.inr (Or.inl h)) Or.inl)
      (fun h => Or.inr (Or.inr h)), fun h => h.elim (fun h => Or.inl (Or.inr h))
      (fun h => h.elim (fun h => Or.inl (Or.inl h)) Or.inr)⟩

end Paper2.HighTangle
