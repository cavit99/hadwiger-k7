module

public import Paper2.HighTangle.ReceiverCompression
import Paper2.HighTangle.WheelSubdivisionTransfer
import Paper2.HighTangle.CleanDiscSubdivision
import GraphMinor.HP25.Embedding
import GraphMinor.Surface.ArcTools

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor.HP25 GraphMinor.Surface

variable {ι V : Type} {G : SimpleGraph V}

private theorem receiver_piece_image_isLine (D : PlaneEmbedding G univ) {x y : V}
    (P : G.Walk x y) (path : P.IsPath) (hne : x ≠ y) :
    IsLineWithEnds (D.pathImage P.support) (D.pt x) (D.pt y) := by
  cases P with
  | nil => exact (hne rfl).elim
  | @cons x z y e Q =>
    have list : IsPathList G univ (Walk.cons e Q).support :=
      PlaneEmbedding.isPathList_support path (fun _ _ => mem_univ _)
    have line := D.isLine_pathImage Q.support_ne_nil list
    rw [Q.getLast_support] at line
    exact line

private theorem receiver_piece_edges_disjoint {a b : ι → V} {P : ∀ i, G.Walk (a i) (b i)}
    (C : ReceiverCompressedPieces a b P) {i j : C.index} (hne : i ≠ j) :
    Disjoint {e | e ∈ (C.walk i).edges} {e | e ∈ (C.walk j).edges} := by
  refine disjoint_left.2 ?_
  intro e hi hj
  induction e using Sym2.inductionOn with
  | _ x y =>
    have hxy := (G.mem_edgeSet.1 ((C.walk i).edges_subset_edgeSet hi)).ne
    have eq (k : C.index) (hx : x = C.first k ∨ x = C.last k)
        (hy : y = C.first k ∨ y = C.last k) : s(x, y) = s(C.first k, C.last k) := by
      rcases hx with h | h <;> rcases hy with h' | h'
      · exact (hxy (h.trans h'.symm)).elim
      · exact Sym2.eq_iff.2 (Or.inl ⟨h, h'⟩)
      · exact Sym2.eq_iff.2 (Or.inr ⟨h, h'⟩)
      · exact (hxy (h.trans h'.symm)).elim
    have atEnds {z : V} (hz : z ∈ s(x, y)) :
        (z = C.first i ∨ z = C.last i) ∧ (z = C.first j ∨ z = C.last j) := by
      have wi : z ∈ (C.walk i).support := Walk.mem_support_iff_exists_mem_edges.2 (Or.inr ⟨_, hi, hz⟩)
      have wj : z ∈ (C.walk j).support := Walk.mem_support_iff_exists_mem_edges.2 (Or.inr ⟨_, hj, hz⟩)
      have hv := C.meetings i j hne z wi wj
      exact ⟨C.meets_vertices i z wi hv, C.meets_vertices j z wj hv⟩
    have hx := atEnds (Sym2.mem_mk_left x y)
    have hy := atEnds (Sym2.mem_mk_right x y)
    exact hne (C.uniquely_named ((eq i hx.1 hy.1).symm.trans (eq j hx.2 hy.2)))

private theorem edge_mem_of_zip_walk {x y : V} (P : G.Walk x y) {e : V × V}
    (h : e ∈ P.support.zip P.support.tail) : s(e.1, e.2) ∈ P.edges := by
  rcases e with ⟨u, v⟩
  obtain ⟨i, hi, hu, hv⟩ := mem_zip_tail_iff.1 h
  have len := P.length_support
  have hi' : i < P.length := by omega
  have hu' : P.getVert i = u := (P.getVert_eq_support_getElem hi'.le).trans hu
  have hv' : P.getVert (i + 1) = v := (P.getVert_eq_support_getElem (Nat.succ_le_of_lt hi')).trans hv
  exact (P.mk_mem_edges_iff_exists).2 ⟨i, hi', congrArg₂ (fun x y => s(x, y)) hu' hv'⟩

/-- Draw the bounded simple template by joining the lines along each
piece. All retained vertices stay at their original points and the
template drawing has exactly the chosen path traces. -/
theorem ReceiverCompressedPieces.draw {a b : ι → V} {P : ∀ i, G.Walk (a i) (b i)}
    (C : ReceiverCompressedPieces a b P) (D : PlaneEmbedding G univ) :
    ∃ n ≤ 3 * Nat.card ι, ∃ (H : SimpleGraph (Fin n)) (S : TemplateSubdivision H G)
      (d : PlaneEmbedding H univ),
      range S.vertex = C.vertices ∧ (∀ v, d.pt v = D.pt (S.vertex v)) ∧
      d.U = D.pt '' C.vertices ∪ (⋃ j, D.pathImage (C.walk j).support) ∧
      ∃ owner : TemplateEdge H ≃ C.index,
        (∀ e, s(S.vertex e.val.1, S.vertex e.val.2) = s(C.first (owner e), C.last (owner e)) ∧
          (S.path e).edgeSet = (C.walk (owner e)).edgeSet ∧
          walkVertices (S.path e) = walkVertices (C.walk (owner e))) ∧
        ∀ i, ∃ x y, ∃ Q : H.Walk x y, S.vertex x = a i ∧ S.vertex y = b i ∧ Q.IsPath ∧
          ∀ e : TemplateEdge H, s(e.val.1, e.val.2) ∈ Q.edges ↔ C.parent (owner e) = i := by
  classical
  let n := C.vertices.ncard
  let : Finite C.vertices := C.finite.to_subtype
  let labels : Fin n ≃ C.vertices := (Finite.equivFinOfCardEq (Nat.card_coe_set_eq C.vertices)).symm
  let vertex : Fin n ↪ V := labels.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  let first (j : C.index) := labels.symm ⟨C.first j, C.first_mem j⟩
  let last (j : C.index) := labels.symm ⟨C.last j, C.last_mem j⟩
  have firstPt (j : C.index) : vertex (first j) = C.first j :=
    congrArg Subtype.val (labels.apply_symm_apply ⟨C.first j, C.first_mem j⟩)
  have lastPt (j : C.index) : vertex (last j) = C.last j :=
    congrArg Subtype.val (labels.apply_symm_apply ⟨C.last j, C.last_mem j⟩)
  have vertexRange : range vertex = C.vertices := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact (labels i).property
    · intro hx
      exact ⟨labels.symm ⟨x, hx⟩, congrArg Subtype.val (labels.apply_symm_apply ⟨x, hx⟩)⟩
  have pairInjective : Function.Injective (fun j : C.index => s(first j, last j)) := by
    intro i j eq
    apply C.uniquely_named
    simpa only [Sym2.map_mk, firstPt, lastPt] using congrArg (Sym2.map vertex) eq
  let H : SimpleGraph (Fin n) := {
    Adj := fun u v => ∃ j, s(u, v) = s(first j, last j)
    symm := ⟨fun _ _ ⟨j, eq⟩ => ⟨j, Sym2.eq_swap.trans eq⟩⟩
    loopless := ⟨fun _ ⟨j, eq⟩ => by
      obtain ⟨h₁, h₂⟩ | ⟨h₂, h₁⟩ := Sym2.eq_iff.1 eq
      · exact C.nontrivial j ((firstPt j).symm.trans ((congrArg vertex (h₁.symm.trans h₂)).trans (lastPt j)))
      · exact C.nontrivial j ((firstPt j).symm.trans ((congrArg vertex (h₁.symm.trans h₂)).trans (lastPt j)))⟩ }
  let index {u v : Fin n} (e : H.Adj u v) :=
    (show ∃ j, s(u, v) = s(first j, last j) from e).choose
  have pairIndex {u v : Fin n} (e : H.Adj u v) : s(u, v) = s(first (index e), last (index e)) :=
    (show ∃ j, s(u, v) = s(first j, last j) from e).choose_spec
  have pairHost {u v : Fin n} (e : H.Adj u v) :
      s(vertex u, vertex v) = s(C.first (index e), C.last (index e)) := by
    simpa only [Sym2.map_mk, firstPt, lastPt] using congrArg (Sym2.map vertex) (pairIndex e)
  have endpoints {u v : Fin n} (e : H.Adj u v) {x : V} :
      (x = C.first (index e) ∨ x = C.last (index e)) ↔ (x = vertex u ∨ x = vertex v) := by
    constructor <;> intro h
    · exact Sym2.mem_iff.1 ((pairHost e).symm ▸ Sym2.mem_iff.2 h)
    · exact Sym2.mem_iff.1 (pairHost e ▸ Sym2.mem_iff.2 h)
  have noTagCollision (e f : TemplateEdge H) (hne : e ≠ f) : index e.2.2 ≠ index f.2.2 := by
    intro eq
    have hpair := congrArg (fun j => s(first j, last j)) eq
    have hp := (pairIndex e.2.2).trans (hpair.trans (pairIndex f.2.2).symm)
    rcases Sym2.eq_iff.1 hp with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact hne (Subtype.ext (Prod.ext h₁ h₂))
    · have hgt : e.val.2 < e.val.1 := by rw [h₁, h₂]; exact f.2.1
      exact e.2.1.asymm hgt
  have ownerSurj : Function.Surjective (fun e : TemplateEdge H => index e.2.2) := by
    intro j
    have ne : first j ≠ last j := fun eq => C.nontrivial j
      ((firstPt j).symm.trans ((congrArg vertex eq).trans (lastPt j)))
    rcases lt_or_gt_of_ne ne with h | h
    · let e : TemplateEdge H := ⟨(first j, last j), h, ⟨j, rfl⟩⟩
      exact ⟨e, pairInjective (pairIndex e.2.2).symm⟩
    · let e : TemplateEdge H := ⟨(last j, first j), h, ⟨j, Sym2.eq_swap⟩⟩
      exact ⟨e, pairInjective ((pairIndex e.2.2).symm.trans Sym2.eq_swap)⟩
  let owner : TemplateEdge H ≃ C.index := Equiv.ofBijective (fun e => index e.2.2)
    ⟨fun e f eq => Classical.byContradiction (fun h => noTagCollision e f h eq), ownerSurj⟩
  have possible (e : TemplateEdge H) :
      ∃ Q : G.Walk (vertex e.val.1) (vertex e.val.2), Q.IsPath ∧
        (∀ x, x ∈ Q.support ↔ x ∈ (C.walk (index e.2.2)).support) ∧
        Q.edgeSet = (C.walk (index e.2.2)).edgeSet := by
    let j := index e.2.2
    rcases Sym2.eq_iff.1 (pairHost e.2.2) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · refine ⟨(C.walk j).copy h₁.symm h₂.symm, ?_, ?_, ?_⟩
      · exact (Walk.isPath_copy ..).2 (C.path j)
      · intro x
        rw [Walk.support_copy]
      · ext w
        change (w ∈ ((C.walk j).copy _ _).edges) ↔ w ∈ (C.walk j).edges
        rw [Walk.edges_copy]
    · refine ⟨(C.walk j).reverse.copy h₁.symm h₂.symm, ?_, ?_, ?_⟩
      · exact (Walk.isPath_copy ..).2 (C.path j).reverse
      · intro x
        rw [Walk.support_copy, Walk.support_reverse, List.mem_reverse]
      · ext w
        change (w ∈ ((C.walk j).reverse.copy _ _).edges) ↔ w ∈ (C.walk j).edges
        rw [Walk.edges_copy, Walk.edges_reverse, List.mem_reverse]
  choose walks isPath support edgeSet using possible
  let S : TemplateSubdivision H G := {
    vertex := vertex
    path := walks
    simple := isPath
    branches := fun e x hx hv => (endpoints e.2.2).1
      (C.meets_vertices _ x ((support e x).1 hx) (vertexRange ▸ hv))
    disjoint := fun e f hne x he hf => vertexRange.symm ▸ C.meetings _ _ (noTagCollision e f hne)
      x ((support e x).1 he) ((support f x).1 hf) }
  let line (u v : Fin n) :=
    if e : H.Adj u v then D.pathImage (C.walk (index e)).support else ∅
  have lineOf {u v : Fin n} (e : H.Adj u v) :
      line u v = D.pathImage (C.walk (index e)).support := by simp [line, e]
  have pathList (j : C.index) : IsPathList G univ (C.walk j).support :=
    PlaneEmbedding.isPathList_support (C.path j) (fun _ _ => mem_univ _)
  let d : PlaneEmbedding H univ := {
    pt := D.pt ∘ vertex
    line := line
    finite := Set.toFinite _
    injOn := fun u _ v _ eq => vertex.injective (D.injOn (mem_univ (vertex u)) (mem_univ (vertex v)) eq)
    line_comm := by
      intro u v
      by_cases e : H.Adj u v
      · have same : index e = index e.symm := pairInjective
          ((pairIndex e).symm.trans (Sym2.eq_swap.trans (pairIndex e.symm)))
        rw [lineOf e, lineOf e.symm, same]
      · have rev : ¬ H.Adj v u := fun h => e h.symm
        simp [line, e, rev]
    isLine := by
      intro u _ v _ e
      rw [lineOf e]
      have proof := receiver_piece_image_isLine D (C.walk (index e)) (C.path _) (C.nontrivial _)
      rcases Sym2.eq_iff.1 (pairHost e) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · simpa only [Function.comp_apply, h₁, h₂] using proof
      · simpa only [Function.comp_apply, h₁, h₂] using proof.symm
    inter := by
      intro u _ v _ w _ z _ e f hne x hx
      rw [lineOf e, lineOf f] at hx
      have distinct : index e ≠ index f := by
        intro he
        have hpair := congrArg (fun j => s(first j, last j)) he
        exact hne ((pairIndex e).trans (hpair.trans (pairIndex f).symm))
      have apart := receiver_piece_edges_disjoint C distinct
      have neg (p : V × V) (hp : p ∈ (C.walk (index e)).support.zip (C.walk (index e)).support.tail)
          (q : V × V) (hq : q ∈ (C.walk (index f)).support.zip (C.walk (index f)).support.tail) :
          s(p.1, p.2) ≠ s(q.1, q.2) := fun he =>
        disjoint_left.1 apart (edge_mem_of_zip_walk _ hp) (he.symm ▸ edge_mem_of_zip_walk _ hq)
      obtain ⟨y, ⟨hy, hy'⟩, hxy⟩ := D.pathImage_inter_pathImage (pathList _) (pathList _) neg hx
      have hT := C.meetings _ _ distinct y hy hy'
      obtain ⟨i, hi⟩ := vertexRange.symm ▸ hT
      have endVertex {p q : Fin n} (h : H.Adj p q) (hy' : y ∈ (C.walk (index h)).support) :
          i = p ∨ i = q :=
        ((endpoints h).1 (C.meets_vertices _ y hy' hT)).imp
          (fun eq => vertex.injective (hi.trans eq)) (fun eq => vertex.injective (hi.trans eq))
      exact ⟨i, ⟨endVertex e hy, endVertex f hy'⟩, (congrArg D.pt hi).trans hxy⟩
    avoid := by
      intro u _ v _ e w _ hw
      rw [lineOf e] at hw
      have onPath := D.mem_of_pt_mem_pathImage (pathList (index e)) (mem_univ (vertex w)) hw
      have hT : vertex w ∈ C.vertices := vertexRange ▸ mem_range_self w
      rcases (endpoints e).1 (C.meets_vertices _ _ onPath hT) with hu | hv
      · exact Or.inl (vertex.injective hu)
      · exact Or.inr (vertex.injective hv) }
  refine ⟨n, C.card_le, H, S, d, vertexRange, fun _ => rfl, subset_antisymm ?_ ?_,
    owner, (fun e => ⟨pairHost e.2.2, edgeSet e, Set.ext (support e)⟩), ?_⟩
  · rintro _ (⟨u, _, rfl⟩ | h)
    · exact Or.inl ⟨vertex u, vertexRange ▸ mem_range_self u, rfl⟩
    · obtain ⟨u, _, hu⟩ := mem_iUnion₂.1 h
      obtain ⟨v, _, hv⟩ := mem_iUnion₂.1 hu
      obtain ⟨e, he⟩ := mem_iUnion.1 hv
      change _ ∈ line u v at he
      rw [lineOf e] at he
      exact Or.inr (mem_iUnion.2 ⟨index e, he⟩)
  · rintro x (⟨v, hv, rfl⟩ | h)
    · obtain ⟨u, hu⟩ := vertexRange.symm ▸ hv
      exact (congrArg D.pt hu) ▸ (d.pt_mem_U (mem_univ u))
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      have adj : H.Adj (first j) (last j) := ⟨j, rfl⟩
      have same : index adj = j := pairInjective (pairIndex adj).symm
      apply d.line_subset_U (mem_univ (first j)) (mem_univ (last j)) adj
      change x ∈ line (first j) (last j)
      rwa [lineOf adj, same]
  · have edge (j : C.index) : H.Adj (first j) (last j) := ⟨j, rfl⟩
    have names (e : TemplateEdge H) (j : C.index) :
        s(e.val.1, e.val.2) = s(first j, last j) ↔ owner e = j := by
      constructor
      · intro eq
        exact pairInjective ((pairIndex e.2.2).symm.trans eq)
      · intro eq
        exact (pairIndex e.2.2).trans (congrArg (fun k : C.index => s(first k, last k)) eq)
    intro i
    rcases C.route i with ⟨j, hstart, hfinish, selected⟩ | ⟨j, k, hstart, hmid, hfinish, selected⟩
    · refine ⟨first j, last j, (edge j).toWalk, (firstPt j).trans hstart, (lastPt j).trans hfinish,
        (edge j).isPath_toWalk, fun e => ?_⟩
      rw [Adj.edges_toWalk, List.mem_singleton, names, selected]
    · have eq : last j = first k := vertex.injective ((lastPt j).trans (hmid.trans (firstPt k).symm))
      let tail := (edge k).toWalk.copy eq.symm rfl
      let Q : H.Walk (first j) (last k) := .cons (edge j) tail
      have pt₀ := (firstPt j).trans hstart
      have pt₁ := (lastPt k).trans hfinish
      have tailSimple : tail.IsPath := (Walk.isPath_copy ..).2 (edge k).isPath_toWalk
      have avoid : first j ∉ tail.support := by
        change first j ∉ ((edge k).toWalk.copy eq.symm rfl).support
        rw [Walk.support_copy, Adj.support_toWalk, List.mem_cons, List.mem_singleton]
        rintro (h | h)
        · exact (edge j).ne (h.trans eq.symm)
        · exact C.parent_distinct i (pt₀.symm.trans ((congrArg vertex h).trans pt₁))
      refine ⟨first j, last k, Q, pt₀, pt₁, tailSimple.cons avoid, fun e => ?_⟩
      change s(e.val.1, e.val.2) ∈ s(first j, last j) :: ((edge k).toWalk.copy eq.symm rfl).edges ↔ _
      rw [Walk.edges_copy, Adj.edges_toWalk, List.mem_cons, List.mem_singleton, names, names, selected]

end Paper2.HighTangle
