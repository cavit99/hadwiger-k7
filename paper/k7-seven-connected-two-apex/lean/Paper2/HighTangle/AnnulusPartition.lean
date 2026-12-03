module

public import Paper2.HighTangle.AnnulusQuotient

@[expose] public section

namespace Paper2.HighTangle

open SimpleGraph Set

variable {V : Type} {G : SimpleGraph V}

private theorem shared_edge_on_arm {X Y : Set V} (P : SourceLinkage G X Y)
    {x : X} {u v : V} (hu : u ∈ (P.walk x).support) (he : s(u, v) ∈ P.edges) :
    s(u, v) ∈ (P.walk x).edges := by
  obtain ⟨y, hy⟩ := mem_iUnion.1 he
  have hxy : x = y := by
    by_contra hn
    exact Set.disjoint_left.1 (P.disjoint hn) hu ((P.walk y).fst_mem_support_of_mem_edges hy)
  exact hxy.symm ▸ hy

private theorem path_edge_crossing_cut {X Y : Set V} (P : SourceLinkage G X Y)
    {x : X} {r : ℕ} (hr : r < (P.walk x).length)
    {v w : V} (hw : w ∈ (P.walk x).getVert '' Iic r)
    (hv : v ∉ (P.walk x).getVert '' Iic r) (he : s(w, v) ∈ P.edges) :
    w = (P.walk x).getVert r ∧ v = (P.walk x).getVert (r + 1) := by
  let p := P.walk x
  obtain ⟨j, hj, rfl⟩ := hw
  have hp := shared_edge_on_arm P (x := x) (p.getVert_mem_support j) he
  obtain ⟨i, hi, he'⟩ := (p.mk_mem_edges_iff_exists).1 hp
  have hj' : j ≤ p.length := (show j ≤ r from hj).trans hr.le
  rcases Sym2.eq_iff.1 he' with ⟨hij, hiv⟩ | ⟨hiv, hij⟩
  · have h := (P.isPath x).getVert_injOn hi.le hj' hij
    subst j
    have hir : i ≤ r := hj
    have hir' : ¬ i + 1 ≤ r := fun hle => hv ⟨i + 1, hle, hiv⟩
    have hirEq : i = r := by omega
    subst i
    exact ⟨rfl, hiv.symm⟩
  · have h := (P.isPath x).getVert_injOn (show i + 1 ≤ p.length by omega) hj' hij
    have hir : i ≤ r := by have : j ≤ r := hj; omega
    exact (hv ⟨i, hir, hiv⟩).elim

/-- The components of any subgraph of a disjoint linkage meet each arm
in intervals. In particular the components formed by shared ring edges
can be contracted without reversing or repeating a segment of an arm. -/
theorem linkage_subgraph_component_interval {X Y : Set V} (P : SourceLinkage G X Y)
    {K : SimpleGraph V} (hK : K.edgeSet ⊆ P.edges) (x : X)
    {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (hk : k ≤ (P.walk x).length)
    (hconn : K.Reachable ((P.walk x).getVert i) ((P.walk x).getVert k)) :
    K.Reachable ((P.walk x).getVert i) ((P.walk x).getVert j) := by
  let p := P.walk x
  obtain ⟨q⟩ := hconn
  have hgap (r : ℕ) (hir : i ≤ r) (hrk : r < k) :
      K.Adj (p.getVert r) (p.getVert (r + 1)) := by
    let S := p.getVert '' Iic r
    have hiS : p.getVert i ∈ S := ⟨i, hir, rfl⟩
    have hkS : p.getVert k ∉ S := by
      rintro ⟨l, hl, he⟩
      have hEq := (P.isPath x).getVert_injOn (show l ≤ p.length from
        (show l ≤ r from hl).trans (hrk.le.trans hk)) hk he
      have : l ≤ r := hl
      omega
    obtain ⟨v, _, hv, w, hw, hvw⟩ := boundary_meets_connected_set q.connected_induce_support
      (D := S) ⟨_, q.start_mem_support, hiS⟩ ⟨_, q.end_mem_support, hkS⟩
    obtain ⟨hw', hv'⟩ := path_edge_crossing_cut P (x := x) (hrk.trans_le hk) hw hv
      (hK (K.mem_edgeSet.2 hvw.symm))
    exact hw' ▸ hv' ▸ hvw.symm
  clear q
  induction j, hij using Nat.le_induction with
  | base => exact .rfl
  | succ j hij ih =>
    exact (ih (by omega)).trans (hgap j hij (by omega)).reachable


private theorem linkage_support_closed {X Y : Set V} (P : SourceLinkage G X Y)
    {K : SimpleGraph V} (hK : K.edgeSet ⊆ P.edges) (x : X)
    {u v : V} (h : K.Reachable u v) (hu : u ∈ (P.walk x).support) :
    v ∈ (P.walk x).support := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact hu
  | cons h p ih =>
    exact ih ((P.walk x).snd_mem_support_of_mem_edges
      (shared_edge_on_arm P hu (hK (K.mem_edgeSet.2 h))))

/-- When the rings are connected and every off-linkage vertex lies on
a ring, contract the shared path edges and attach each component outside
the linkage at one of its contacts. This preserves the relative order
of each path, as well as the shores of every ring. -/
theorem minimum_annular_linkage_no_return [Finite V] (dkw : DKW2012_5_1)
    {X Y : Set V} (P : SourceLinkage G X Y)
    (hbij : Function.Bijective (fun x : X => (⟨P.finish x, P.finish_mem x⟩ : Y)))
    (E : Set (Sym2 V)) (hEG : E ⊆ G.edgeSet) (hhost : ∀ e ∈ G.edgeSet, e ∈ P.edges ∨ e ∈ E)
    (hmin : ∀ Q : SourceLinkage G X Y,
      Function.Bijective (fun x : X => (⟨Q.finish x, Q.finish_mem x⟩ : Y)) →
      (P.edges ∪ E).ncard ≤ (Q.edges ∪ E).ncard)
    (hReach : ∀ v : V, ∃ x : X, ∃ u ∈ (P.walk x).support, (fromEdgeSet E).Reachable v u)
    (hTerm : ∀ v ∈ X ∪ Y, ∀ u, (fromEdgeSet E).Adj v u → False)
    (C I : Fin (X.ncard + 2) → Set V)
    (hC : ∀ i, (G.induce (C i)).Connected) (hCC : Pairwise fun i j => Disjoint (C i) (C j))
    (hIC : ∀ i, Disjoint (I i) (C i)) (hsep : ∀ i, boundary G (I i) ⊆ C i)
    (hX : ∀ i, X ⊆ I i) (hY : ∀ i, Disjoint Y (I i ∪ C i))
    (hZones : ∀ i u v, (fromEdgeSet E).Adj u v → (u ∈ C i ↔ v ∈ C i) ∧ (u ∈ I i ↔ v ∈ I i))
    (x : X) {k l : ℕ} (hkl : k < l) (hl : l ≤ (P.walk x).length)
    (hout : ∀ i, (P.walk x).getVert k ∉ I i ∪ C i) (hin : ∀ i, (P.walk x).getVert l ∈ I i) :
    False := by
  classical
  let U : Set V := ⋃ y : X, walkVertices (P.walk y)
  let K := fromEdgeSet E
  let J := fromEdgeSet (P.edges ∩ E)
  have hKG : K ≤ G := (fromEdgeSet_le G).2 (sdiff_subset.trans hEG)
  have hJK : J ≤ K := fromEdgeSet_mono inter_subset_right
  have hJP : J.edgeSet ⊆ P.edges := by
    change (fromEdgeSet (P.edges ∩ E)).edgeSet ⊆ P.edges
    rw [edgeSet_fromEdgeSet]
    exact sdiff_subset.trans inter_subset_left
  have hU (v : V) : ∃ u ∈ U, K.Reachable v u := by
    obtain ⟨y, u, hu, h⟩ := hReach v
    exact ⟨u, mem_iUnion.2 ⟨y, hu⟩, h⟩
  let B := Paper2.delete K U
  have contact (c : B.ConnectedComponent) :
      ∃ b ∈ U, ∃ v ∈ componentVertices c, K.Adj b v := by
    obtain ⟨v, hv⟩ := c.nonempty_supp
    have hvC : v.val ∈ componentVertices c := ⟨v, hv, rfl⟩
    obtain ⟨u, hu, ⟨p⟩⟩ := hU v.val
    have huC : u ∉ componentVertices c := by
      rintro ⟨w, _, rfl⟩
      exact w.property hu
    obtain ⟨w, _, hw⟩ := boundary_meets_connected_set p.connected_induce_support
      ⟨_, p.start_mem_support, hvC⟩ ⟨_, p.end_mem_support, huC⟩
    exact ⟨w, componentVertices_boundary_subset c hw, hw.2⟩
  choose root hr port hport hlink using contact
  let r (v : V) : V := if h : v ∈ U then v else root (B.connectedComponentMk ⟨v, h⟩)
  have hrU (v) : r v ∈ U := by
    by_cases h : v ∈ U
    · simp [r, h]
    · simpa only [r, dite_eq_right h] using hr (B.connectedComponentMk ⟨v, h⟩)
  have hrSelf {v} (h : v ∈ U) : r v = v := by simp [r, h]
  have hrOff (c : B.ConnectedComponent) {v : V} (hv : v ∈ componentVertices c) : r v = root c := by
    obtain ⟨w, hw, rfl⟩ := hv
    simp only [r, dite_eq_right w.property, show B.connectedComponentMk w = c from hw]
  have hrPath (v : V) : ∃ p : K.Walk v (r v), ∀ z ∈ p.support, r z = r v := by
    by_cases h : v ∈ U
    · have he := hrSelf h
      exact ⟨(Walk.nil : K.Walk v v).copy rfl he.symm, by simp⟩
    let c := B.connectedComponentMk ⟨v, h⟩
    have hv : v ∈ componentVertices c := ⟨⟨v, h⟩, rfl, rfl⟩
    have hrEq := hrOff c hv
    obtain ⟨p⟩ := (componentVertices_connected c).preconnected ⟨v, hv⟩ ⟨port c, hport c⟩
    let inc : K.induce (componentVertices c) →g K := ⟨Subtype.val, fun he => he⟩
    refine ⟨((p.map inc).append (hlink c).symm.toWalk).copy rfl hrEq.symm, ?_⟩
    intro z hz
    rw [Walk.support_copy, Walk.support_append, List.mem_append] at hz
    rcases hz with hz | hz
    · rw [Walk.support_map] at hz
      obtain ⟨w, _, rfl⟩ := List.mem_map.1 hz
      exact (hrOff c w.property).trans hrEq.symm
    · have he : z = root c := by simpa [Adj.toWalk] using hz
      rw [he, hrSelf (hr c), hrEq]
  let W := {c : J.ConnectedComponent // ∃ u ∈ U, J.connectedComponentMk u = c}
  let _ := Finite.of_surjective J.connectedComponentMk (fun c => c.exists_rep)
  let f (v : V) : W := ⟨J.connectedComponentMk (r v), r v, hrU v, rfl⟩
  have fConn {u v : V} (he : f u = f v) : J.Reachable (r u) (r v) :=
    ConnectedComponent.exact (congrArg Subtype.val he)
  have fReach {u v : V} (he : f u = f v) : K.Reachable u v := by
    obtain ⟨p, _⟩ := hrPath u
    obtain ⟨q, _⟩ := hrPath v
    exact p.reachable.trans (((fConn he).mono hJK).trans q.reachable.symm)
  have fFibre (w : W) : (G.induce (f ⁻¹' {w})).Connected := by
    have hne : Nonempty ↥(f ⁻¹' {w}) := by
      obtain ⟨u, hu, huc⟩ := w.property
      exact ⟨⟨u, Subtype.ext ((congrArg J.connectedComponentMk (hrSelf hu)).trans huc)⟩⟩
    let _ := hne
    constructor
    intro u v
    have hRoot (z : ↥(f ⁻¹' {w})) : f (r z.val) = w :=
      (Subtype.ext (congrArg J.connectedComponentMk (hrSelf (hrU z.val)))).trans z.property
    have reachToRoot (z : ↥(f ⁻¹' {w})) :
        (G.induce (f ⁻¹' {w})).Reachable z ⟨r z.val, hRoot z⟩ := by
      obtain ⟨p, hp⟩ := hrPath z.val
      refine ⟨((p.mapLe hKG).induce _ fun y hy => ?_)⟩
      change f y = w
      rw [Walk.support_mapLe_eq_support] at hy
      exact (Subtype.ext (congrArg J.connectedComponentMk (hp y hy))).trans z.property
    obtain ⟨p⟩ := fConn ((show f u.val = w from u.property).trans v.property.symm)
    obtain ⟨a, ha⟩ : ∃ a : X, r u.val ∈ (P.walk a).support := mem_iUnion.1 (hrU u.val)
    have hpF : ∀ y ∈ (p.mapLe (hJK.trans hKG)).support, y ∈ f ⁻¹' {w} := by
      intro y hy
      rw [Walk.support_mapLe_eq_support] at hy
      obtain ⟨q, _, _⟩ := Walk.mem_support_iff_exists_append.1 hy
      have hq := q.reachable
      have hyU : y ∈ U := mem_iUnion.2 ⟨a, linkage_support_closed P hJP a hq ha⟩
      change f y = w
      exact (Subtype.ext ((congrArg J.connectedComponentMk (hrSelf hyU)).trans
        (ConnectedComponent.sound hq).symm)).trans u.property
    exact (reachToRoot u).trans
      ((Walk.reachable ((p.mapLe (hJK.trans hKG)).induce _ hpF)).trans (reachToRoot v).symm)
  have fTerminal {A : Set V} (hA : A ⊆ X ∪ Y) : Set.InjOn f A := by
    intro u hu v _ h
    obtain ⟨p⟩ := fReach h
    cases p with
    | nil => rfl
    | cons e _ => exact (hTerm u (hA hu) _ e).elim
  have fSpan : (⋃ y : X, f '' walkVertices (P.walk y)) = univ := by
    refine eq_univ_of_forall ?_
    intro w
    obtain ⟨u, hu, he⟩ := w.property
    obtain ⟨y, hy⟩ := mem_iUnion.1 hu
    exact mem_iUnion.2 ⟨y, u, hy, Subtype.ext ((congrArg J.connectedComponentMk (hrSelf hu)).trans he)⟩
  have fDis : Pairwise fun u v : X => Disjoint (f '' walkVertices (P.walk u)) (f '' walkVertices (P.walk v)) := by
    intro u v huv
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, he⟩
    have hu : a ∈ U := mem_iUnion.2 ⟨u, ha⟩
    have hv : b ∈ U := mem_iUnion.2 ⟨v, hb⟩
    have h := fConn he.symm
    rw [hrSelf hu, hrSelf hv] at h
    exact Set.disjoint_left.1 (P.disjoint huv) (linkage_support_closed P hJP u h ha) hb
  have fInt (a : X) (i j k : ℕ) (hij : i ≤ j) (hjk : j ≤ k) (hk : k ≤ (P.walk a).length)
      (he : f ((P.walk a).getVert i) = f ((P.walk a).getVert k)) :
      f ((P.walk a).getVert j) = f ((P.walk a).getVert i) := by
    have hv (n : ℕ) : (P.walk a).getVert n ∈ U := mem_iUnion.2 ⟨a, (P.walk a).getVert_mem_support n⟩
    have h := fConn he
    rw [hrSelf (hv i), hrSelf (hv k)] at h
    apply Subtype.ext
    change J.connectedComponentMk (r ((P.walk a).getVert j)) =
      J.connectedComponentMk (r ((P.walk a).getVert i))
    rw [hrSelf (hv j), hrSelf (hv i)]
    exact (ConnectedComponent.sound (linkage_subgraph_component_interval P hJP a hij hjk hk h)).symm
  have fEdge (u v : V) (hP : s(u, v) ∈ P.edges) (hE : s(u, v) ∈ E) : f u = f v := by
    obtain ⟨a, ha⟩ := mem_iUnion.1 hP
    have hu : u ∈ U := mem_iUnion.2 ⟨a, (P.walk a).fst_mem_support_of_mem_edges ha⟩
    have hv : v ∈ U := mem_iUnion.2 ⟨a, (P.walk a).snd_mem_support_of_mem_edges ha⟩
    apply Subtype.ext
    change J.connectedComponentMk (r u) = J.connectedComponentMk (r v)
    rw [hrSelf hu, hrSelf hv]
    have hg : G.Adj u v := G.mem_edgeSet.1 (hEG hE)
    exact ConnectedComponent.sound ((show J.Adj u v from ⟨⟨hP, hE⟩, hg.ne⟩).reachable)
  have fZones (i) (u v : V) (h : f u = f v) : (u ∈ C i ↔ v ∈ C i) ∧ (u ∈ I i ↔ v ∈ I i) := by
    obtain ⟨p⟩ := fReach h
    clear h
    induction p with
    | nil => exact ⟨Iff.rfl, Iff.rfl⟩
    | cons e p ih =>
      exact ⟨(hZones i _ _ e).1.trans ih.1, (hZones i _ _ e).2.trans ih.2⟩
  exact quotient_linkage_no_return dkw P hbij E hhost hmin f fFibre
    (fTerminal subset_union_left) (fTerminal subset_union_right) fSpan fDis fInt fEdge
    C I hC hCC hIC hsep hX hY fZones x hkl hl hout hin

end Paper2.HighTangle
