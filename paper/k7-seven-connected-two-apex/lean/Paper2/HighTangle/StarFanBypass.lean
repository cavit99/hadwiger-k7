module

public import Paper2.HighTangle.PlaneFaceRim
public import Paper2.HighTangle.StarBypass
public import Paper2.HighTangle.Fans
import GraphMinor.HP25.SplitTools

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor.HP25 GraphMinor.Surface

variable {V : Type} {G : SimpleGraph V}

private theorem walk_of_vertex_chain (x : V) (L : List V) (hL : (x :: L).IsChain G.Adj) :
    ∃ y : V, ∃ P : G.Walk x y, P.support = x :: L := by
  induction L generalizing x with
  | nil => exact ⟨x, .nil, rfl⟩
  | cons a L ih =>
    obtain ⟨hxa, htail⟩ := List.isChain_cons_cons.1 hL
    obtain ⟨y, P, hP⟩ := ih a htail
    exact ⟨y, Walk.cons hxa P, by rw [Walk.support_cons, hP]⟩

/-- A literal cyclic vertex list can be read as a cycle walk in its
specified order. -/
theorem cycle_walk_of_list {L : List V} (hL : IsCycleList G L) :
    ∃ x : V, ∃ C : G.Walk x x, C.IsCycle ∧ C.support.dropLast = L := by
  cases L with
  | nil => have h := hL.1; simp at h
  | cons x L =>
    have hchain : (x :: L ++ [x]).IsChain G.Adj := by
      apply isChain_iff_zip.2
      rw [← zip_rotate_one_cons]
      exact hL.2.2
    obtain ⟨y, C, hC⟩ := walk_of_vertex_chain x (L ++ [x]) hchain
    have hyd : y = x := by
      have hlast := (List.getLast?_eq_getLast_of_ne_nil C.support_ne_nil).trans
        (congrArg some C.getLast_support)
      have hlast' : ((x :: L) ++ [x]).getLast? = some y := by
        change (x :: (L ++ [x])).getLast? = some y
        rwa [← hC]
      have hxlast : ((x :: L) ++ [x]).getLast? = some x := by
        rw [List.getLast?_eq_getLast_of_ne_nil (by simp), List.getLast_append_singleton]
      exact Option.some.inj (hlast'.symm.trans hxlast)
    subst y
    have hlen : C.length = (x :: L).length := by
      apply Nat.add_right_cancel (m := 1)
      calc
        C.length + 1 = C.support.length := (Walk.length_support C).symm
        _ = ((x :: L) ++ [x]).length := congrArg List.length hC
        _ = (x :: L).length + 1 := by rw [List.length_append]; rfl
    have hn : ¬ C.Nil := by
      intro h
      have hc := hL.1
      rw [← hlen, h.length_eq_zero] at hc
      omega
    have hdrop : C.support.dropLast = x :: L := by
      rw [hC, ← List.cons_append, List.dropLast_append_cons, List.dropLast_singleton, List.append_nil]
    refine ⟨x, C, Walk.isCycle_iff_isPath_dropLast_and_le_length.2 ⟨?_, hlen.symm ▸ hL.1⟩, hdrop⟩
    rw [Walk.isPath_def, Walk.support_dropLast hn, hdrop]
    exact hL.2.1

/-- No edge of the drawing with the centre removed enters its cavity. -/
theorem path_exterior_of_star_cavity (d : PlaneEmbedding G univ) {x a b : V} {L : List V}
    (cavity : inner (d.cycleImage L) ∈ (induced_plane_drawing d ({x}ᶜ : Set V)).faces)
    (P : G.Walk a b) (hx : x ∉ P.support) :
    d.pathImage P.support ⊆ (inner (d.cycleImage L))ᶜ := by
  let F : Set V := {x}ᶜ
  let d' := induced_plane_drawing d F
  intro z hz hinner
  obtain ⟨⟨u, v⟩, huv, hzuv⟩ := mem_iUnion₂.1 hz
  have hu : u ∈ F := fun h => hx (h.symm ▸ (List.of_mem_zip huv).1)
  have hv : v ∈ F := fun h => hx (h.symm ▸ (List.mem_of_mem_tail (List.of_mem_zip huv).2))
  have huv' : (G.induce F).Adj ⟨u, hu⟩ ⟨v, hv⟩ := isChain_iff_zip.1 P.isChain_adj_support _ huv
  exact (d'.isOpen_of_mem_faces cavity).2.2 hinner (d'.line_subset_U (mem_univ _) (mem_univ _) huv' hzuv)

/-- Each neighbour of the centre is a vertex of its literal cavity rim. -/
theorem neighbor_on_star_cavity_rim (d : PlaneEmbedding G univ) {x v : V} {L : List V}
    (hL : IsCycleList G L) (e : G.Adj x v)
    (cavity : inner (d.cycleImage L) ∈ (induced_plane_drawing d ({x}ᶜ : Set V)).faces)
    (hcentre : d.pt x ∈ inner (d.cycleImage L)) : v ∈ L := by
  let F : Set V := {x}ᶜ
  let d' := induced_plane_drawing d F
  obtain ⟨q, hq, hxq, hn⟩ := face_at_deleted_vertex d d' (fun _ => rfl) (fun _ _ _ => rfl)
    (show x ∉ F from fun h => h rfl)
  have hq' := d'.eq_of_mem_faces hq cavity hxq hcentre
  have hv : d.pt v ∈ frontier (inner (d.cycleImage L)) :=
    hq' ▸ hn ⟨v, e.ne.symm⟩ e.symm
  let J := isJordanParts (d.isOArc_cycleImage hL (fun _ _ => mem_univ _)).some
  rw [J.frontier_inner] at hv
  obtain ⟨⟨a, b⟩, hab, hvline⟩ := mem_iUnion₂.1 hv
  rcases d.avoid a (mem_univ _) b (mem_univ _) (hL.2.2 _ hab) v (mem_univ _) hvline with rfl | rfl
  · exact (List.of_mem_zip hab).1
  · exact List.mem_rotate.1 (List.of_mem_zip hab).2

/-- Use the face exposed by the deleted centre to bypass the outside arms
of a fan on its literal rim. The return path is on the working cycle. -/
theorem Fan.bypass_of_star_cavity [Finite V] {x : V} {Y : Set V} {k : ℕ}
    (P : Fan G x Y k) (d : PlaneEmbedding G univ) {C : List V} (hc : IsCycleList G C)
    (cavity : inner (d.cycleImage C) ∈ (induced_plane_drawing d ({x}ᶜ : Set V)).faces)
    (hcentre : d.pt x ∈ inner (d.cycleImage C))
    {l m r : Fin k} (hlm : l ≠ m) (hlr : l ≠ r) (hrm : r ≠ m)
    (hlen : ∀ i, 2 ≤ (P.walk i).support.length)
    (O : G.Walk (P.last l) (P.last r)) (hO : O.IsPath) (hlenO : 2 ≤ O.support.length)
    (hOx : x ∉ O.support) (hOM : Disjoint (walkVertices O) (walkVertices (P.walk m))) :
    ∃ v : V, ∃ B : G.Walk (P.last l) (P.last r), ∃ Q : G.Walk v (P.last m),
      B.IsPath ∧ Q.IsPath ∧ x ∈ walkInterior Q ∧ walkVertices B ∩ walkVertices Q = {v} ∧
      Disjoint (walkVertices B) (walkVertices (P.walk m)) ∧
      walkVertices B ⊆ P.vertices ∪ {a | a ∈ C} ∧ walkVertices Q ⊆ P.vertices := by
  classical
  obtain ⟨c, T, hT, hTc⟩ := cycle_walk_of_list hc
  have hTV : walkVertices T = {a | a ∈ C} := by
    have hd : T.dropLast.support = C := (Walk.support_dropLast hT.not_nil).trans hTc
    have hcC : c ∈ C := hd ▸ T.dropLast.start_mem_support
    ext a
    change a ∈ T.support ↔ a ∈ C
    rw [← Walk.support_dropLast_concat hT.not_nil, List.mem_append, hd, List.mem_singleton]
    exact ⟨fun h => h.elim id (fun ha => ha.symm ▸ hcC), Or.inl⟩
  have spoke (i : Fin k) : P.first i ∈ walkVertices T :=
    hTV.symm ▸ neighbor_on_star_cavity_rim d hc (P.edge i) cavity hcentre
  let D := T.rotate (P.first l) (spoke l)
  have hD := hT.rotate (spoke l)
  have hDV : walkVertices D = walkVertices T :=
    Set.ext fun a => Walk.mem_support_rotate_iff T (P.first l) (spoke l)
  have hTrace : d.cycleImage D.support.dropLast = d.cycleImage C :=
    (cycle_image_rotate_walk d T hT (spoke l)).trans (congrArg d.cycleImage hTc)
  have hDx : x ∉ walkVertices D := by
    intro hx
    have hx' := hTV ▸ hDV ▸ hx
    exact (isJordanParts (d.isOArc_cycleImage hc (fun _ _ => mem_univ _)).some).inner_subset_compl
      hcentre (d.pt_mem_cycleImage hc (fun _ _ => mem_univ _) hx')
  obtain ⟨j, hj, hjr⟩ : P.first r ∈ D.getVert '' Iio D.length :=
    cycle_support D hD ▸ hDV.symm ▸ spoke r
  have h0 : D.getVert 0 = P.first l := Walk.getVert_zero D
  have hj0 : 0 < j := by
    by_contra! h
    have hej : j = 0 := by omega
    have he : P.first l = P.first r := h0.symm.trans (hej ▸ hjr)
    exact Set.disjoint_left.1 (P.disjoint hlr) (P.walk l).start_mem_support
      (he.symm ▸ (P.walk r).start_mem_support)
  let L := (P.walk l).copy h0.symm rfl
  let R := (P.walk r).copy hjr.symm rfl
  have eL : G.Adj x (D.getVert 0) := h0.symm ▸ P.edge l
  have eR : G.Adj x (D.getVert j) := hjr.symm ▸ P.edge r
  have hLs : L.support = (P.walk l).support := Walk.support_copy ..
  have hRs : R.support = (P.walk r).support := Walk.support_copy ..
  have hlP : (L.cons eL).IsPath :=
    ((P.walk l).isPath_copy _ _).2 (P.isPath l) |>.cons (hLs.symm ▸ P.center_avoided l)
  have hmP : ((P.walk m).cons (P.edge m)).IsPath := (P.isPath m).cons (P.center_avoided m)
  have hrP : (R.cons eR).IsPath :=
    ((P.walk r).isPath_copy _ _).2 (P.isPath r) |>.cons (hRs.symm ▸ P.center_avoided r)
  have tail {a b : V} (W : G.Walk a b) (h : x ∉ W.support) :
      d.pathImage W.support ⊆ (inner (d.cycleImage D.support.dropLast))ᶜ := by
    rw [hTrace]
    exact path_exterior_of_star_cavity d cavity W h
  have hLR : Disjoint (walkVertices L) (walkVertices R) := by
    simpa only [walkVertices, hLs, hRs] using P.disjoint hlr
  have hLM : Disjoint (walkVertices L) (walkVertices (P.walk m)) := by
    simpa only [walkVertices, hLs] using P.disjoint hlm
  have hRM : Disjoint (walkVertices R) (walkVertices (P.walk m)) := by
    simpa only [walkVertices, hRs] using P.disjoint hrm
  obtain ⟨v, B, Q, hb, hq, hxq, hmeet, hbM, hbSub, hqSub⟩ :=
    local_bypass_from_exterior_return d D hD (cycle_list_of_walk D hD) hj0 hj hDx
      L (P.walk m) R O eL (P.edge m) eR hlP hmP hrP hO hLR hLM hRM hOM
      (hLs.symm ▸ hlen l) (hlen m) (hRs.symm ▸ hlen r) hlenO
      (tail L (hLs.symm ▸ P.center_avoided l)) (tail (P.walk m) (P.center_avoided m))
      (tail R (hRs.symm ▸ P.center_avoided r)) (tail O hOx)
  have arm {i : Fin k} {a b : V} (W : G.Walk a b) (e : G.Adj x a) (hs : W.support = (P.walk i).support) :
      walkVertices (W.cons e) ⊆ P.vertices := by
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact Or.inl rfl
    · exact Or.inr (mem_iUnion.2 ⟨i, hs ▸ hz⟩)
  have hLsub := arm L eL hLs
  have hMsub := arm (P.walk m) (P.edge m) rfl
  have hRsub := arm R eR hRs
  refine ⟨v, B, Q, hb, hq, hxq, hmeet, hbM.mono_right ?_, hbSub.trans ?_,
    hqSub.trans (union_subset hLsub hMsub)⟩
  · exact fun _ h => List.mem_cons_of_mem _ h
  · rw [hDV, hTV]
    exact union_subset (union_subset (hLsub.trans subset_union_left) subset_union_right)
      (hRsub.trans subset_union_left)

end Paper2.HighTangle
