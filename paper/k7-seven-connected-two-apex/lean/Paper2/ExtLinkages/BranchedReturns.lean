module

public import Paper2.ExtLinkages.ExcursionWidth
import Paper2.ExtLinkages.BranchRerouting

/-! The edge-minimality argument for a shortcut spanning a trivalent junction. -/

@[expose] public section

namespace Paper2.ExtLinkages

open Set Graph GraphMinor.GM09 GraphMinor.Surface

/-- If a third return arm enters the open pocket between two arms at
the same junction, replacing one of the old arms gives a strictly smaller
pocket through that junction. -/
theorem smaller_ear_of_third_arm_inside {D X Y Z L A B L' A' B' : Set EuclideanPlane}
    {x y z w : EuclideanPlane}
    (old : EarData D (X ∪ Y) L A B x y) (next : EarData D (X ∪ Z) L' A' B' x z)
    (hX : IsLineWithEnds X w x) (hZ : IsLineWithEnds Z w z)
    (hXZ : X ∩ Z = {w}) (hYZ : Y ∩ Z = {w}) (hw : w ∉ D)
    (hit : ((Z \ {w, z}) ∩ interior L).Nonempty) : L' ⊂ L := by
  have only_z {p : EuclideanPlane} (hp : p ∈ Z) (hD : p ∈ D) : p = z := by
    rcases next.inter_c ⟨Or.inr hp, hD⟩ with h | h
    · have he : p = w := mem_singleton_iff.mp
        (hXZ ▸ (show p ∈ X ∩ Z from ⟨h.symm ▸ hX.right_mem, hp⟩))
      exact (hw (he ▸ hD)).elim
    · exact h
  have hd : Disjoint (Z \ {w, z}) (discBd L) := by
    rw [old.bdL, disjoint_left]
    rintro p ⟨hp, hne⟩ (hpA | hpX | hpY)
    · exact hne (Or.inr (only_z hp (discBd_subset _ (old.A_subset hpA))))
    · exact hne (Or.inl (hXZ ▸ ⟨hpX, hp⟩ : p ∈ ({w} : Set EuclideanPlane)))
    · exact hne (Or.inl (hYZ ▸ ⟨hpY, hp⟩ : p ∈ ({w} : Set EuclideanPlane)))
  have hzL : Z \ {w, z} ⊆ interior L := by
    rcases subset_interior_or_compl old.disc hZ.isPreconnected_diff hd with hin | hout
    · exact hin
    · obtain ⟨p, hp, hpi⟩ := hit
      exact (hout hp (interior_subset hpi)).elim
  have hZL : Z ⊆ L := hZ.subset_closure_diff.trans
    (closure_minimal (hzL.trans interior_subset) old.disc.isCompact.isClosed)
  have hsub : L' ⊆ L := old.subset_of_open_subset next
    (sdiff_subset.trans (union_subset (subset_union_left.trans old.c_subset_L) hZL))
  refine ssubset_iff_subset_ne.mpr ⟨hsub, fun he => ?_⟩
  have heq : X ∪ Y = X ∪ Z := old.c_eq (he ▸ next)
  obtain ⟨p, hp, hpi⟩ := hit
  have hpbd : p ∈ discBd L := old.bdL ▸ (Or.inr (heq.symm ▸ Or.inr hp.1))
  rw [interior_eq_discInt_plane old.disc] at hpi
  exact hpi.2 hpbd

/-- A pocket minimal among returns through exactly one of two centres
cannot contain the second centre if its boundary path meets the return
only on the inner cuff. Such a path would supply a strictly smaller
pocket through the second centre. -/
theorem minimal_special_return_avoids_second_centre {V E : Type}
    {S T : Society V E} {N : Neighborhood V E} (hcomp : S.IsComposition T N)
    {D : Presentation N} (hclean : IsCleanPresentation D) (P : InnerReturn D)
    {F R : Graph V E} {a b x y : V}
    (hmin : ∀ Q : InnerReturn D, Q.graph ≤ F →
      ((a ∈ V(Q.graph) \ {Q.a, Q.b} ∧ b ∉ V(Q.graph) \ {Q.a, Q.b}) ∨
        (b ∈ V(Q.graph) \ {Q.a, Q.b} ∧ a ∉ V(Q.graph) \ {Q.a, Q.b})) →
      Q.pocket ⊆ P.pocket → P.pocket ⊆ Q.pocket)
    (hR : IsGraphPathWithEnds S.G R x y) (hRF : R ≤ F) (ha : a ∉ V(R))
    (hb : b ∈ V(R)) (hbN : b ∈ V(N.G))
    (hx : x ∈ V(N.G) → vertexPt D.Γ x ∉ interior P.pocket)
    (hy : y ∈ V(N.G) → vertexPt D.Γ y ∉ interior P.pocket)
    (hi : V(P.graph) ∩ V(R) ⊆ N.Ω₀.bar) (he : Disjoint E(P.graph) E(R)) :
    vertexPt D.Γ b ∉ interior P.pocket := by
  intro hbI
  have hb₀ : b ∉ N.Ω₀.bar := fun h => disjoint_left.mp P.ear.disjoint_interior hbI
    (discBd_subset _ (hclean.vertexPt_mem_discBd h))
  obtain ⟨Q, u, v, hQR, hbQ, hQ, huv, hu, hv, hd, L, A, B, ear, hsub, hopen⟩ :=
    exists_nested_return_of_path_outside_pocket hcomp hclean P.path.le P.ear hR hx hy hi he hb hbN hbI
  let I : InnerReturn D := ⟨Q, u, v, hQ, huv, hu, hv, hd, L, A, B, ear,
    hsub.trans P.pocket_inside⟩
  have hbi : b ∈ V(Q) \ {u, v} := ⟨hbQ, by
    rintro (rfl | rfl)
    · exact hb₀ hu
    · exact hb₀ hv⟩
  have hincl := hmin I (hQR.trans hRF) (Or.inr ⟨hbi, fun h => ha (hQR.vertexSet_mono h.1)⟩) hsub
  obtain ⟨p, hp⟩ := P.ear.nonempty_open
  have hbd : p ∈ discBd P.pocket := P.ear.bdL ▸ Or.inr hp.1
  have hpI : p ∈ interior P.pocket := hopen
    ⟨hincl (discBd_subset _ hbd), disjoint_left.mp P.ear.disjoint_open hp⟩
  rw [interior_eq_discInt_plane P.ear.disc] at hpI
  exact hpI.2 hbd

/-- A three-arm subtree anchored at `a`, `b` and `c`. Its other
vertices avoid the marked set. All of it avoids the surrounding
paths except at the three anchors. -/
structure TrivalentSubtree {V E : Type} (G : Graph V E) (marked surrounding : Set V)
    (w a b c : V) (A B C : Graph V E) : Prop where
  left : IsGraphPathWithEnds G A w a
  right : IsGraphPathWithEnds G B w b
  third : IsGraphPathWithEnds G C w c
  left_right : V(A) ∩ V(B) = {w}
  left_third : V(A) ∩ V(C) = {w}
  right_third : V(B) ∩ V(C) = {w}
  avoids : (V(A) ∪ V(B) ∪ V(C)) ∩ (marked ∪ surrounding) ⊆ {a, b, c}

/-- A ring shortcut spanning the junction of an edge-minimal subtree
must meet some vertex outside the two shortcut ends. The measure
counts only edges off the rings. The third arm can be a singleton,
which allows the junction to start at a marked toe. -/
theorem minimum_trivalent_subtree_blocks_shortcut {V E : Type}
    {G A B C Q I : Graph V E} {w a b c x y : V} {marked surrounding : Set V} {rings : Set E}
    (hfin : E(G).Finite) (h : TrivalentSubtree G marked surrounding w a b c A B C)
    (hmin : ∀ {w' : V} {A' B' C' : Graph V E},
      TrivalentSubtree G marked surrounding w' a b c A' B' C' →
      ((E(A) ∪ E(B) ∪ E(C)) \ rings).ncard ≤ ((E(A') ∪ E(B') ∪ E(C')) \ rings).ncard)
    (hI : IsGraphPathWithEnds A I w x) (hy : y ∈ V(B)) (hxw : x ≠ w) (hyw : y ≠ w)
    (hQ : IsGraphPathWithEnds G Q x y) (hQe : E(Q) ⊆ rings)
    (hmark : Disjoint V(Q) marked) (hedge : (E(I) \ rings).Nonempty) :
    ∃ z ∈ V(Q) \ {x, y}, z ∈ V(A) ∪ V(B) ∪ V(C) ∪ surrounding := by
  classical
  by_contra hnone
  have hQavoid : V(Q) ∩ (V(A) ∪ V(B) ∪ V(C)) ⊆ {x, y} := by
    rintro z ⟨hzQ, hz⟩
    by_contra hbad
    exact hnone ⟨z, ⟨hzQ, hbad⟩, Or.inl hz⟩
  obtain ⟨A', B', C', hA', hB', hC', hAB', hAC', hBC', hV', hE', J, hJ, hdJ⟩ :=
    reroute_trivalent_junction_removes_prefix h.left h.right h.third h.left_right
      h.left_third h.right_third (hI.le.vertexSet_mono hI.right_mem) hy hxw hyw hQ hQavoid
  have hnew : TrivalentSubtree G marked surrounding y a b c A' B' C' := by
    refine ⟨hA', hB', hC', hAB', hAC', hBC', ?_⟩
    rintro z ⟨hz, hm | hs⟩
    · rcases hV' hz with hOld | hq
      · exact h.avoids ⟨hOld, Or.inl hm⟩
      · exact (disjoint_left.mp hmark hq hm).elim
    · rcases hV' hz with hOld | hq
      · exact h.avoids ⟨hOld, Or.inr hs⟩
      · by_cases hzxy : z ∈ ({x, y} : Set V)
        · rcases hzxy with rfl | rfl
          · exact h.avoids ⟨Or.inl (Or.inl (hI.le.vertexSet_mono hI.right_mem)), Or.inr hs⟩
          · exact h.avoids ⟨Or.inl (Or.inr hy), Or.inr hs⟩
        · exact (hnone ⟨z, ⟨hq, hzxy⟩, Or.inr hs⟩).elim
  have heq : J = I :=
    eq_of_isGraphPathWithEnds_le h.left (hJ.mono h.left.le) hJ.le (hI.mono h.left.le) hI.le
  obtain ⟨e, hei, her⟩ := hedge
  have heA := hI.le.edgeSet_mono hei
  have hstrict : ((E(A') ∪ E(B') ∪ E(C')) \ rings) ⊂ ((E(A) ∪ E(B) ∪ E(C)) \ rings) := by
    refine ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · rintro f ⟨hf, hfr⟩
      exact ⟨(hE' hf).resolve_right (fun h => hfr (hQe h)), hfr⟩
    · intro hEq
      have heOld : e ∈ (E(A) ∪ E(B) ∪ E(C)) \ rings := ⟨Or.inl (Or.inl heA), her⟩
      exact disjoint_left.mp hdJ (heq.symm ▸ hei) (hEq.symm ▸ heOld :
        e ∈ (E(A') ∪ E(B') ∪ E(C')) \ rings).1
  have hold : ((E(A) ∪ E(B) ∪ E(C)) \ rings).Finite := hfin.subset
    (sdiff_subset.trans (union_subset (union_subset h.left.le.edgeSet_mono h.right.le.edgeSet_mono)
      h.third.le.edgeSet_mono))
  exact (not_lt_of_ge (hmin hnew)) (ncard_lt_ncard hstrict hold)

end Paper2.ExtLinkages
