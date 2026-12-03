module

public import Paper2.HighTangle.PlaneFaceRim
public import Paper2.HighTangle.ShortStar
import GraphMinor.HP25.SplitTools
import GraphMinor.Surface.SurfaceGraph
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

@[expose] public section

namespace Paper2.HighTangle

open GraphMinor.HP25 GraphMinor.Surface Set SimpleGraph

variable {V : Type} {G : SimpleGraph V}

/-- A drawn edge lies on a literal cycle exactly when the cycle traverses it. -/
theorem line_subset_cycleImage_iff_edge_mem_walk (d : PlaneEmbedding G univ)
    {a u v : V} (C : G.Walk a a) (hC : C.IsCycle) (h : G.Adj u v) :
    d.line u v ⊆ d.cycleImage C.support.dropLast ↔ s(u, v) ∈ C.edges := by
  rw [PlaneEmbedding.line_subset_cycleImage_iff (φ := d) (cycle_list_of_walk C hC)
    (fun _ _ => mem_univ _) (mem_univ _) (mem_univ _) h]
  rw [← cycle_edges_of_walk C hC]
  constructor
  · rintro ⟨p, hp, he⟩
    exact List.mem_map.2 ⟨p, hp, he.symm⟩
  · intro he
    obtain ⟨p, hp, he⟩ := List.mem_map.1 he
    exact ⟨p, hp, he.symm⟩

/-- The geometric trace of a simple cycle contains precisely the points of
its own vertices. -/
theorem pt_mem_cycleImage_iff (d : PlaneEmbedding G univ) {a : V}
    (C : G.Walk a a) (hC : C.IsCycle) (v : V) :
    d.pt v ∈ d.cycleImage C.support.dropLast ↔ v ∈ C.support.dropLast := by
  have hlist := cycle_list_of_walk C hC
  constructor
  · intro hv
    obtain ⟨⟨u, w⟩, h, hline⟩ := mem_iUnion₂.1 hv
    have e := hlist.2.2 (u, w) h
    rcases d.avoid u (mem_univ _) w (mem_univ _) e v (mem_univ _) hline with rfl | rfl
    · exact (List.of_mem_zip h).1
    · exact List.mem_rotate.1 (List.of_mem_zip h).2
  · exact d.pt_mem_cycleImage hlist (fun _ _ => mem_univ _)

private theorem cycle_trace_eq_of_edges (d : PlaneEmbedding G univ) {a b : V}
    (P : G.Walk a a) (Q : G.Walk b b) (hP : P.IsCycle) (hQ : Q.IsCycle)
    (heq : ∀ e, e ∈ P.edges ↔ e ∈ Q.edges) :
    d.cycleImage P.support.dropLast = d.cycleImage Q.support.dropLast := by
  have hsub {a b : V} (A : G.Walk a a) (B : G.Walk b b) (hA : A.IsCycle) (hB : B.IsCycle)
      (h : ∀ e ∈ A.edges, e ∈ B.edges) :
      d.cycleImage A.support.dropLast ⊆ d.cycleImage B.support.dropLast := by
    intro z hz
    obtain ⟨⟨u, v⟩, hp, hz⟩ := mem_iUnion₂.1 hz
    have ha := (cycle_list_of_walk A hA).2.2 (u, v) hp
    apply (line_subset_cycleImage_iff_edge_mem_walk d B hB ha).2 _ hz
    apply h
    rw [← cycle_edges_of_walk A hA]
    exact List.mem_map.2 ⟨(u, v), hp, rfl⟩
  exact (hsub P Q hP hQ (fun e => (heq e).1)).antisymm
    (hsub Q P hQ hP (fun e => (heq e).2))

/-- In a three-connected simple graph each edge belongs to a simple cycle. -/
theorem exists_cycle_through_edge [Finite V] (hc : IsKConnected 3 G) {x y : V} (e : G.Adj x y) :
    ∃ (a : V) (C : G.Walk a a), C.IsCycle ∧ s(x, y) ∈ C.edges := by
  classical
  by_contra! hn
  have hb : G.IsBridge s(x, y) :=
    (isBridge_iff_forall_cycle_notMem (G.mem_edgeSet.2 e)).2 (fun _ P hP => hn _ P hP)
  let H := G.deleteEdges {s(x, y)}
  let A := {z | H.Reachable x z}
  have hx : x ∈ A := Reachable.rfl
  have hy : y ∉ A := isBridge_iff.1 hb
  have cross {u v : V} (hu : u ∈ A) (hv : v ∉ A) (h : G.Adj u v) :
      s(u, v) = s(x, y) := by
    by_contra hne
    have hd : H.Adj u v := deleteEdges_adj.2 ⟨h, fun he => hne (mem_singleton_iff.1 he)⟩
    exact hv (hu.trans hd.reachable)
  have hA : (A \ {x}).Nonempty := by
    have hne : ¬ G.neighborSet x ⊆ {y} := by
      intro h
      have hs := ncard_le_ncard h
      have hd := minDegree_of_connected hc x
      rw [ncard_singleton] at hs
      unfold Paper2.degree at hd
      omega
    obtain ⟨z, hz, hzy⟩ := not_subset.1 hne
    refine ⟨z, ?_, hz.ne.symm⟩
    by_contra hza
    have he := cross hx hza hz
    rcases Sym2.eq_iff.1 he with ⟨_, hz'⟩ | ⟨hxy, _⟩
    · exact hzy hz'
    · exact e.ne hxy
  have hn' : ∀ u ∈ A \ {x}, ∀ v ∈ Aᶜ, ¬ G.Adj u v := by
    intro u hu v hv h
    rcases Sym2.eq_iff.1 (cross hu.1 hv h) with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hu.2 rfl
    · exact hy hu.1
  have hcut : ((A \ {x}) ∪ Aᶜ)ᶜ ⊆ {x} := by
    intro u hu
    by_contra hux
    by_cases hua : u ∈ A
    · exact hu (Or.inl ⟨hua, hux⟩)
    · exact hu (Or.inr hua)
  have hs := ncard_le_ncard hcut (finite_singleton x)
  have hl := hc.2 _ _ hA ⟨y, hy⟩ (disjoint_compl_right.mono_left sdiff_subset) hn'
  rw [ncard_singleton] at hs
  omega

/-- The incident faces of a three-connected plane drawing have rooted
facial cycles, and their number is the degree of the vertex. -/
theorem rooted_plane_face_cycles_and_degree [Finite V] (d : PlaneEmbedding G univ) (x : V)
    (hc : IsKConnected 3 G) :
    let I := {q : Set ℂ // q ∈ d.faces ∧ d.pt x ∈ frontier q}
    Nat.card I = Paper2.degree G x ∧
      ∀ q : I, ∃ (C : G.Walk x x), C.IsCycle ∧ frontier q.val = d.cycleImage C.support.dropLast := by
  classical
  obtain ⟨F, hF, hFc⟩ := plane_face_cycles_of_three_connected d hc
  let I := {q : Set ℂ // q ∈ d.faces ∧ d.pt x ∈ frontier q}
  let N := G.neighborSet x
  let _ : Finite I := ((hF ▸ F.finite_toSet : d.faces.Finite).subset (fun _ h => h.1)).to_subtype
  let _ : Fintype I := Fintype.ofFinite I
  let _ : Fintype N := Fintype.ofFinite N
  have rootedFace (q : I) : ∃ (C : G.Walk x x), C.IsCycle ∧
      frontier q.val = d.cycleImage C.support.dropLast := by
    have hq : q.val ∈ (F : Set (Set ℂ)) := hF.symm ▸ q.2.1
    obtain ⟨a, C, hC, hfr⟩ := hFc q.val hq
    have hxC := (pt_mem_cycleImage_iff d C hC x).1 (hfr ▸ q.2.2)
    have hxS := List.mem_of_mem_dropLast hxC
    let Q := C.rotate x hxS
    have hQ : Q.IsCycle := hC.rotate hxS
    have heq : ∀ e, e ∈ C.edges ↔ e ∈ Q.edges := fun e =>
      ((C.rotate_edges x hxS).perm.mem_iff (a := e)).symm
    exact ⟨Q, hQ, hfr.trans (cycle_trace_eq_of_edges d C Q hC hQ heq)⟩
  choose C hC hfrontier using rootedFace
  let faceAll (v : N) : Set I := {q | d.line x v.val ⊆ frontier q.val}
  let edgeAll (q : I) : Set N := {v | d.line x v.val ⊆ frontier q.val}
  have nFaces (v : N) : (faceAll v).ncard = 2 := by
    obtain ⟨f, hf, g, hg, hLf, hLg, hfg, hdistinct⟩ := d.edge_faces (mem_univ _) (mem_univ _) v.2
    have hxL := (d.isLine x (mem_univ _) v.val (mem_univ _) v.2).left_mem
    let q : I := ⟨f, hf, hLf hxL⟩
    let r : I := ⟨g, hg, hLg hxL⟩
    obtain ⟨a, P, hP, he⟩ := exists_cycle_through_edge hc v.2
    have hline := (line_subset_cycleImage_iff_edge_mem_walk d P hP v.2).2 he
    have hlist := cycle_list_of_walk P hP
    have hne := hdistinct _ (isJordanParts (d.isOArc_cycleImage hlist (fun _ _ => mem_univ _)).some)
      (d.cycleImage_subset_U hlist (fun _ _ => mem_univ _)) hline
    have heq : faceAll v = {q, r} := by
      ext t
      constructor
      · intro ht
        obtain ⟨z, hz, hzx, hzv⟩ := exists_inner_point (d.isLine x (mem_univ _) v.val (mem_univ _) v.2)
        exact (hfg t.val t.2.1 z hz hzx hzv (frontier_subset_closure (ht hz))).imp Subtype.ext Subtype.ext
      · rintro (rfl | rfl)
        · exact hLf
        · exact hLg
    rw [heq, ncard_pair (fun h => hne (congrArg Subtype.val h))]
  have nEdges (q : I) : (edgeAll q).ncard = 2 := by
    have heq : Subtype.val '' edgeAll q = (C q).toSubgraph.neighborSet x := by
      ext v
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact Walk.adj_toSubgraph_iff_mem_edges.2
          ((line_subset_cycleImage_iff_edge_mem_walk d (C q) (hC q) u.2).1 ((hfrontier q) ▸ hu))
      · intro hv
        have e : G.Adj x v := hv.adj_sub
        have hl : d.line x v ⊆ d.cycleImage (C q).support.dropLast :=
          (line_subset_cycleImage_iff_edge_mem_walk d (C q) (hC q) e).2 (Walk.adj_toSubgraph_iff_mem_edges.1 hv)
        exact ⟨⟨v, e⟩, show d.line x v ⊆ frontier q.val from (hfrontier q).symm ▸ hl, rfl⟩
    rw [← ncard_image_of_injective _ Subtype.val_injective, heq]
    exact (hC q).ncard_neighborSet_toSubgraph_eq_two (C q).start_mem_support
  let inc (q : I) (v : N) : ℕ := if d.line x v.val ⊆ frontier q.val then 1 else 0
  have sumE (q : I) : ∑ v, inc q v = 2 := by
    have he : ∑ v, inc q v = (Finset.univ.filter (fun v : N => d.line x v.val ⊆ frontier q.val)).card := by
      simp [inc]
    rw [he, ← ncard_coe_finset, Finset.coe_filter]
    simpa only [Finset.mem_univ, true_and] using nEdges q
  have sumF (v : N) : ∑ q, inc q v = 2 := by
    have he : ∑ q, inc q v = (Finset.univ.filter (fun q : I => d.line x v.val ⊆ frontier q.val)).card := by
      simp [inc]
    rw [he, ← ncard_coe_finset, Finset.coe_filter]
    simpa only [Finset.mem_univ, true_and] using nFaces v
  have hs : 2 * Fintype.card I = 2 * Fintype.card N := calc
    _ = ∑ q, ∑ v, inc q v := by simp [sumE, Nat.mul_comm]
    _ = ∑ v, ∑ q, inc q v := Finset.sum_comm
    _ = _ := by simp [sumF, Nat.mul_comm]
  have hcard : Nat.card I = Paper2.degree G x := by
    change Nat.card I = N.ncard
    rw [Nat.card_eq_fintype_card, ← Set.fintypeCard_eq_ncard]
    omega
  exact ⟨hcard, fun q => ⟨C q, hC q, hfrontier q⟩⟩

/-- A degree-five vertex whose incident faces are bounded and short has
the five facial cycles and literal rim of a short closed star. -/
theorem short_closed_star_with_cavity_of_three_connected [Finite V] (d : PlaneEmbedding G univ) (x : V)
    (hc : IsKConnected 3 G) (hdeg : Paper2.degree G x = 5)
    (hbounded : ∀ q ∈ d.faces, d.pt x ∈ frontier q → Bornology.IsBounded q)
    (hshort : ∀ q ∈ d.faces, ∀ (C : G.Walk x x), C.IsCycle →
      frontier q = d.cycleImage C.support.dropLast → C.length ≤ 5) :
    ∃ S : ShortClosedStar d x,
      inner (d.cycleImage S.rim) ∈ (induced_plane_drawing d ({x}ᶜ : Set V)).faces ∧
        d.pt x ∈ inner (d.cycleImage S.rim) := by
  classical
  obtain ⟨F, hF, _⟩ := plane_face_cycles_of_three_connected d hc
  let I := {q : Set ℂ // q ∈ d.faces ∧ d.pt x ∈ frontier q}
  let _ : Finite I := ((hF ▸ F.finite_toSet : d.faces.Finite).subset (fun _ h => h.1)).to_subtype
  let _ : Fintype I := Fintype.ofFinite I
  obtain ⟨hcard, hface⟩ := rooted_plane_face_cycles_and_degree d x hc
  change Nat.card I = Paper2.degree G x at hcard
  let e : Fin 5 ≃ I := (Fintype.equivFinOfCardEq (by
    rw [← Nat.card_eq_fintype_card, hcard, hdeg])).symm
  choose C hC hfrontier using hface
  obtain ⟨rim, hRim, hDisc, hbd, hcavity, hcenter⟩ := star_disc_with_cavity_of_three_connected d x hc hbounded
  have hUnion : (⋃ i, closure (e i).val) = ⋃ q : I, closure q.val := by
    exact e.surjective.iUnion_comp (fun q : I => closure q.val)
  exact ⟨⟨hdeg, e, fun i => C (e i), fun i => hC (e i),
    fun i => hshort (e i).val (e i).2.1 (C (e i)) (hC (e i)) (hfrontier (e i)),
    fun i => hfrontier (e i), hUnion.symm ▸ hDisc, rim, hRim, hUnion.symm ▸ hbd⟩, hcavity, hcenter⟩

/-- A degree-five vertex whose incident faces are bounded and short has a
short closed star with a literal rim cycle. -/
theorem short_closed_star_of_three_connected [Finite V] (d : PlaneEmbedding G univ) (x : V)
    (hc : IsKConnected 3 G) (hdeg : Paper2.degree G x = 5)
    (hbounded : ∀ q ∈ d.faces, d.pt x ∈ frontier q → Bornology.IsBounded q)
    (hshort : ∀ q ∈ d.faces, ∀ (C : G.Walk x x), C.IsCycle →
      frontier q = d.cycleImage C.support.dropLast → C.length ≤ 5) :
    Nonempty (ShortClosedStar d x) := by
  obtain ⟨S, _, _⟩ := short_closed_star_with_cavity_of_three_connected d x hc hdeg hbounded hshort
  exact ⟨S⟩

end Paper2.HighTangle
