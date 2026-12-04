module

public import Paper2.ExtKNTW18Leaps
import GraphMinor.GM09.EarUnion

@[expose] public section

namespace Paper2.ExtKNTW18Nest

open Set Graph GraphMinor GraphMinor.Surface GraphMinor.GM09 Paper2.ExtKNTW18Leaps

variable {V E : Type} {G : Graph V E}

/-- An edge of the drawing may run along a normal boundary. Every edge
interior that meets the boundary lies entirely on it. -/
def IsNormal (Γ : GraphDrawing G EuclideanPlane) (D : Set EuclideanPlane) : Prop :=
  ∀ e ∈ E(G), (graphDrawingEdgeSet Γ e ∩ frontier D).Nonempty →
    graphDrawingEdgeSet Γ e ⊆ frontier D

/-- An open edge on a disc frontier stays on one bank when the bank ends
are drawn vertices. -/
theorem edge_in_bank (Γ : GraphDrawing G EuclideanPlane)
    {D L : Set EuclideanPlane} (hD : IsClosedDisc D) {x y : EuclideanPlane}
    (hL : IsLineWithEnds L x y) (hne : x ≠ y) (hLD : L ⊆ discBd D)
    (hfeet : {x, y} ⊆ Γ.drawing.V) {e : E} (he : e ∈ E(G))
    (hE : graphDrawingEdgeSet Γ e ⊆ discBd D)
    (hmeet : (graphDrawingEdgeSet Γ e ∩ L).Nonempty) : graphDrawingEdgeSet Γ e ⊆ L := by
  obtain ⟨M, hM, hLM, hcover⟩ := exists_complement_line hD.isOArc_discBd hL hne hLD
  by_contra h
  obtain ⟨z, hz, hzL⟩ := not_subset.mp h
  have hsub : graphDrawingEdgeSet Γ e ⊆ L ∪ M := hcover ▸ hE
  have hconn := (graphDrawingEdgeSet_mem Γ he).2.2.1.isConnected.isPreconnected
  obtain ⟨w, hw, hw'⟩ := (isPreconnected_closed_iff.mp hconn) L M
    hL.isCompact.isClosed hM.isCompact.isClosed hsub hmeet ⟨z, hz, (hsub hz).resolve_left hzL⟩
  exact edgeSet_disjoint_V Γ he hw (hfeet (hLM ▸ hw'))

/-- The two banks of an ear on normal boundaries form a normal disc. -/
theorem normal_of_ear (Γ : GraphDrawing G EuclideanPlane)
    {D R L A B c : Set EuclideanPlane} {x y : EuclideanPlane}
    (H : EarData D c L A B x y) (hR : IsClosedDisc R)
    (hnD : IsNormal Γ D) (hnR : IsNormal Γ R)
    (hcR : c ⊆ discBd R) (hfeet : {x, y} ⊆ Γ.drawing.V) : IsNormal Γ L := by
  rintro e he ⟨z, hze, hz⟩
  rw [frontier_eq_discBd_plane H.disc, H.bdL] at hz ⊢
  rcases hz with hz | hz
  · have hE : graphDrawingEdgeSet Γ e ⊆ discBd D := (frontier_eq_discBd_plane H.disc₀) ▸
      hnD e he ⟨z, hze, (frontier_eq_discBd_plane H.disc₀).symm ▸ H.A_subset hz⟩
    exact (edge_in_bank Γ H.disc₀ H.lineA H.ne H.A_subset hfeet he hE ⟨z, hze, hz⟩).trans
      subset_union_left
  · have hE : graphDrawingEdgeSet Γ e ⊆ discBd R := (frontier_eq_discBd_plane hR) ▸
      hnR e he ⟨z, hze, (frontier_eq_discBd_plane hR).symm ▸ hcR hz⟩
    exact (edge_in_bank Γ hR H.line H.ne hcR hfeet he hE ⟨z, hze, hz⟩).trans
      subset_union_right

/-- Cutting a cap from a normal disc along a bank on a normal ring
leaves a normal disc, provided the two ends of the bank are vertices. -/
theorem normal_of_ear_remainder (Γ : GraphDrawing G EuclideanPlane)
    {K R L c A B : Set EuclideanPlane} {x y : EuclideanPlane}
    (H : EarData K A L c B x y) (hR : IsClosedDisc R)
    (hn : IsNormal Γ (K ∪ L)) (hnR : IsNormal Γ R)
    (hc : c ⊆ discBd R) (hfeet : {x, y} ⊆ Γ.drawing.V) : IsNormal Γ K := by
  rintro e he ⟨z, hze, hz⟩
  rw [frontier_eq_discBd_plane H.disc₀, ← H.union] at hz ⊢
  rcases hz with hz | hz
  · have hd : graphDrawingEdgeSet Γ e ⊆ discBd R := (frontier_eq_discBd_plane hR) ▸
      hnR e he ⟨z, hze, (frontier_eq_discBd_plane hR).symm ▸ hc hz⟩
    exact (edge_in_bank Γ hR H.lineA H.ne hc hfeet he hd ⟨z, hze, hz⟩).trans subset_union_left
  · have hb : B ⊆ discBd (K ∪ L) := H.bdW.symm ▸ subset_union_left
    have hd : graphDrawingEdgeSet Γ e ⊆ discBd (K ∪ L) := (frontier_eq_discBd_plane H.discW) ▸
      hn e he ⟨z, hze, (frontier_eq_discBd_plane H.discW).symm ▸ hb hz⟩
    exact (edge_in_bank Γ H.discW H.lineB H.ne hb hfeet he hd ⟨z, hze, hz⟩).trans subset_union_right

/-- Inclusion-maximal ear discs cover all ears and meet only at
common endpoints. The starting family can contain nested ears. -/
theorem exists_covering_ear_family {ι : Type*} {D : Set EuclideanPlane} {I : Set ι}
    {c L A B : ι → Set EuclideanPlane} {x y : ι → EuclideanPlane} (hI : I.Finite)
    (hE : ∀ i ∈ I, EarData D (c i) (L i) (A i) (B i) (x i) (y i))
    (hdisj : I.Pairwise fun i j => Disjoint (c i \ {x i, y i}) (c j \ {x j, y j})) :
    ∃ J ⊆ I, EarFamily D J c L A B x y ∧ ∀ i ∈ I, ∃ j ∈ J, L i ⊆ L j := by
  let J := {i ∈ I | ∀ j ∈ I, L i ⊆ L j → L j ⊆ L i}
  have hJI : J ⊆ I := fun _ h => h.1
  refine ⟨J, hJI, ⟨hI.subset hJI, fun _ hi => hE _ hi.1, ?_⟩, ?_⟩
  · intro i hi j hj hij
    have hiE := hE i hi.1
    have hjE := hE j hj.1
    have hno : L i ≠ L j := by
      intro heq
      have hc : c i = c j := hiE.c_eq (heq.symm ▸ hjE)
      have hproper : (c i \ {x i, y i}).Nonempty := by
        by_contra! h
        have hsub := hiE.line.subset_closure_diff
        rw [h, closure_empty] at hsub
        exact (hsub hiE.left_mem_c).elim
      obtain ⟨z, hz⟩ := hproper
      have hout := Set.disjoint_left.mp hiE.disjoint_open hz
      have hends : {x j, y j} ⊆ D := by
        rintro z (rfl | rfl)
        · exact discBd_subset _ hjE.left_mem
        · exact discBd_subset _ hjE.right_mem
      exact Set.disjoint_left.mp (hdisj hi.1 hj.1 hij) hz ⟨hc ▸ hz.1, fun h => hout (hends h)⟩
    rcases hiE.nested_or_inter hjE (hdisj hi.1 hj.1 hij) with h | h | h
    · exact (hno ((hj.2 i hi.1 h).antisymm h)).elim
    · exact (hno (h.antisymm (hi.2 j hj.1 h))).elim
    · exact h
  · intro i hi
    let K := {j ∈ I | L i ⊆ L j}
    obtain ⟨j, hj⟩ := (hI.subset (show K ⊆ I from fun _ h => h.1)).exists_maximalFor L K
      ⟨i, hi, Subset.rfl⟩
    exact ⟨j, ⟨hj.prop.1, fun k hk hjk => hj.le_of_le ⟨hk, hj.prop.2.trans hjk⟩ hjk⟩, hj.prop.2⟩

private theorem ear_bank_on_union {ι : Type*} {D : Set EuclideanPlane} {I : Set ι}
    {c L A B : ι → Set EuclideanPlane} {x y : ι → EuclideanPlane}
    (F : EarFamily D I c L A B x y) {i : ι} (hi : i ∈ I)
    (hD : IsClosedDisc D) (hprev : IsClosedDisc (D ∪ ⋃ j ∈ I \ {i}, L j)) :
    (D ∪ ⋃ j ∈ I \ {i}, L j) ∩ L i = A i ∧
      A i ⊆ frontier (D ∪ ⋃ j ∈ I \ {i}, L j) := by
  let J := I \ {i}
  let D' := D ∪ ⋃ j ∈ J, L j
  have H := F.ear i hi
  have hisolated (z : EuclideanPlane) (hz : z ∈ L i) (hn : z ∉ ({x i, y i} : Set EuclideanPlane)) :
      z ∉ ⋃ j ∈ J, L j := by
    rintro hz'
    obtain ⟨j, hj, hjz⟩ := mem_iUnion₂.mp hz'
    exact hn (F.inter i hi j hj.1 (Ne.symm hj.2) ⟨hz, hjz⟩).1
  have hends : {x i, y i} ⊆ A i := by
    rintro z (rfl | rfl)
    · exact H.lineA.left_mem
    · exact H.lineA.right_mem
  have hint : D' ∩ L i = A i := by
    refine subset_antisymm ?_ (fun _ hz => ⟨Or.inl (discBd_subset _ (H.A_subset hz)), H.A_subset_L hz⟩)
    rintro z ⟨hz | hz, hzi⟩
    · exact H.L_inter ▸ ⟨hzi, hz⟩
    · by_cases h : z ∈ ({x i, y i} : Set EuclideanPlane)
      · exact hends h
      · exact (hisolated z hzi h hz).elim
  refine ⟨hint, H.lineA.subset_closure_diff.trans (closure_minimal ?_ isClosed_frontier)⟩
  rintro z ⟨hz, hn⟩
  rw [hprev.isCompact.isClosed.frontier_eq]
  refine ⟨Or.inl (discBd_subset _ (H.A_subset hz)), fun h => ?_⟩
  have hclosed : IsClosed (⋃ j ∈ J, L j) :=
    (F.finite.subset sdiff_subset).isClosed_biUnion fun _ hj =>
      (F.ear _ hj.1).disc.isCompact.isClosed
  have hzint : z ∈ interior D := mem_interior.mpr
    ⟨interior D' ∩ (⋃ j ∈ J, L j)ᶜ, fun _ hy => (interior_subset hy.1).resolve_right hy.2,
      isOpen_interior.inter hclosed.isOpen_compl, h, hisolated z (H.A_subset_L hz) hn⟩
  rw [interior_eq_discInt_plane hD] at hzint
  exact hzint.2 (H.A_subset hz)

/-- Pasting any subfamily of exterior ears preserves normality when the
ears run along a second normal boundary and end at drawn vertices. -/
theorem normal_union_of_ear_family (Γ : GraphDrawing G EuclideanPlane)
    {ι : Type*} {D R : Set EuclideanPlane} {I : Set ι}
    {c L A B : ι → Set EuclideanPlane} {x y : ι → EuclideanPlane}
    (F : EarFamily D I c L A B x y) (hD : IsClosedDisc D) (hR : IsClosedDisc R)
    (hnD : IsNormal Γ D) (hnR : IsNormal Γ R) (hc : ∀ i ∈ I, c i ⊆ discBd R)
    (hfeet : ∀ i ∈ I, {x i, y i} ⊆ Γ.drawing.V) : IsNormal Γ (D ∪ ⋃ i ∈ I, L i) := by
  classical
  have step : ∀ J : Set ι, J.Finite → J ⊆ I → IsNormal Γ (D ∪ ⋃ j ∈ J, L j) := by
    intro J hJ
    induction J, hJ using Set.Finite.induction_on with
    | empty =>
      intro _
      simpa using hnD
    | @insert i J hi _ ih =>
      intro hJI
      have hiI := hJI (mem_insert i J)
      have F' := F.mono hJI
      have hJi : insert i J \ {i} = J := by
        ext j
        simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
        exact ⟨fun h => h.1.resolve_left h.2, fun h => ⟨Or.inr h, fun he => hi (he ▸ h)⟩⟩
      have hprev := ((F.mono ((subset_insert i J).trans hJI)).isClosedDisc_union hD).1
      obtain ⟨hmeet, hA⟩ := ear_bank_on_union F' (mem_insert i J) hD (hJi.symm ▸ hprev)
      rw [hJi] at hmeet hA
      have H := F.ear i hiI
      have hnn := normal_of_ear Γ H hR hnD hnR (hc i hiI) (hfeet i hiI)
      have hw := union_normal_discs_along_bank Γ hprev H.disc H.lineA H.ne hmeet hA
        (fun z hz => (frontier_eq_discBd_plane H.disc).symm ▸ (H.bdL ▸ Or.inl hz))
        (hfeet i hiI) (ih ((subset_insert i J).trans hJI)) hnn
      rw [biUnion_insert, union_comm (L i), ← union_assoc]
      exact hw.2.2
  exact step I F.finite Subset.rfl

/-- Cover a second circuit disc by adding maximal exterior ears. The
enlarged disc is normal in the same drawing and its frontier uses only
the old boundary and the retained ears. -/
theorem exists_normal_ear_expansion (Γ : GraphDrawing G EuclideanPlane)
    {ι : Type*} {D R outer : Set EuclideanPlane} {I : Set ι}
    {c L A B : ι → Set EuclideanPlane} {x y : ι → EuclideanPlane}
    (hD : IsClosedDisc D) (hR : IsClosedDisc R) (ho : IsClosedDisc outer)
    (hDo : D ⊆ outer) (hRo : R ⊆ outer) (hnD : IsNormal Γ D) (hnR : IsNormal Γ R)
    (hI : I.Finite) (hE : ∀ i ∈ I, EarData D (c i) (L i) (A i) (B i) (x i) (y i))
    (hdisj : I.Pairwise fun i j => Disjoint (c i \ {x i, y i}) (c j \ {x j, y j}))
    (hc : ∀ i ∈ I, c i ⊆ discBd R) (hfeet : ∀ i ∈ I, {x i, y i} ⊆ Γ.drawing.V)
    (hcover : discBd R ⊆ D ∪ ⋃ i ∈ I, c i) :
    ∃ J ⊆ I, EarFamily D J c L A B x y ∧
      IsClosedDisc (D ∪ ⋃ j ∈ J, L j) ∧ IsNormal Γ (D ∪ ⋃ j ∈ J, L j) ∧
      R ⊆ D ∪ ⋃ j ∈ J, L j ∧ D ∪ ⋃ j ∈ J, L j ⊆ outer ∧
      discBd (D ∪ ⋃ j ∈ J, L j) ⊆ discBd D ∪ ⋃ j ∈ J, c j := by
  obtain ⟨J, hJI, F, hmax⟩ := exists_covering_ear_family hI hE hdisj
  obtain ⟨hdisc, hbd⟩ := F.isClosedDisc_union hD
  refine ⟨J, hJI, F, hdisc, normal_union_of_ear_family Γ F hD hR hnD hnR
    (fun j hj => hc j (hJI hj)) (fun j hj => hfeet j (hJI hj)), ?_, ?_, hbd⟩
  · apply subset_of_discBd_subset hdisc hR
    apply hcover.trans
    rintro z (hz | hz)
    · exact Or.inl hz
    · obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp hz
      obtain ⟨j, hj, hij⟩ := hmax i hi
      exact Or.inr (mem_iUnion₂.mpr ⟨j, hj, hij ((hE i hi).c_subset_L hzi)⟩)
  · refine union_subset hDo (iUnion₂_subset fun j hj => ?_)
    have H := F.ear j hj
    apply subset_of_discBd_subset ho H.disc
    rw [H.bdL]
    exact union_subset (H.A_subset.trans ((discBd_subset D).trans hDo))
      ((hc j (hJI hj)).trans ((discBd_subset R).trans hRo))

end Paper2.ExtKNTW18Nest
