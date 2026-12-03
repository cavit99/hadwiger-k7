module

public import GraphMinor.GM11.Defs
public import GraphMinor.Surface.DiscGrow
public import Paper2.ExtDT2014.NormalCurvePush
import GraphMinor.GM11.RadialCorners
import GraphMinor.GM11.Section6
import GraphMinor.GM11.Walks
import GraphMinor.GM19.Section10b
import GraphMinor.GM19.Section15c

@[expose] public section

namespace Paper2.ExtDT2014

open Set GraphMinor GraphMinor.GM11 GraphMinor.Surface

variable {Z : Type} [TopologicalSpace Z] [T2Space Z]

omit [T2Space Z] in
private theorem radial_edge_at_region (hZ : IsClosedSurface Z) {D K : Drawing Z}
    (hK : (PaintingOrDrawing.drawing D).IsRadialDrawing K)
    {R e : Set Z} (hR : R ∈ D.R) (he : e ∈ K.E) (hRmeet : (closure e ∩ R).Nonempty) :
    ∃ x ∈ D.V, ∃ q ∈ K.V ∩ R,
      closure e ∩ K.V = {x, q} ∧ e ⊆ R ∧ closure e = e ∪ {x, q} := by
  let : LocallyConnectedSpace Z := IsClosedSurface.locallyConnectedSpace hZ
  obtain ⟨x, hx, R', hR', q, hq, hqK, hends, hinside⟩ := spoke_ends ⟨hK.1, hK.2.1⟩ hZ he
  obtain ⟨y, hy, hyR⟩ := hRmeet
  obtain ⟨z, hzR, hze⟩ := mem_closure_iff.mp hy R (region_isOpen hR) hyR
  have heq := region_eq_of_mem hR' hR (hinside hze) hzR
  subst R'
  refine ⟨x, hx, q, ⟨hqK, hq⟩, hends, hinside, ?_⟩
  calc
    closure e = (closure e \ K.V) ∪ (closure e ∩ K.V) := by ext z; simp
    _ = e ∪ {x, q} := by rw [K.closure_diff_V he, hends]

omit [T2Space Z] in
/-- A radial subdrawing can meet an original face only if it contains
that face's hub. -/
theorem radial_subdrawing_disjoint_region_of_disjoint_vertices
    (hZ : IsClosedSurface Z) {D K C : Drawing Z}
    (hK : (PaintingOrDrawing.drawing D).IsRadialDrawing K) (hCK : C.IsSubdrawing K)
    {R : Set Z} (hR : R ∈ D.R) (hdis : Disjoint C.V R) : Disjoint C.U R := by
  refine disjoint_left.mpr ?_
  intro x hx hxR
  rw [C.U_eq] at hx
  rcases hx with hx | hx
  · exact disjoint_left.mp hdis hx hxR
  · obtain ⟨e, he, hxe⟩ := mem_iUnion₂.mp hx
    obtain ⟨_, _, w, hw, hends, _, _⟩ :=
      radial_edge_at_region hZ hK hR (hCK.2 he) ⟨x, hxe, hxR⟩
    have hwE : w ∈ closure e ∩ K.V := hends.symm ▸ mem_insert_of_mem _ rfl
    exact disjoint_left.mp hdis (GM19.mem_V_of_mem_U_sub hCK (C.closure_subset_U he hwE.1) hwE.2) hw.2

set_option maxHeartbeats 500000 in
/-- The part of a radial circuit inside a closed face with a simple boundary
uses the two spokes at the face hub. The spokes reach distinct boundary
vertices, even if other circuit vertices touch the face boundary. -/
theorem exists_cap_chord_trace_in_closed_face [ConnectedSpace Z]
    (hZ : IsClosedSurface Z) {D K C : Drawing Z}
    (hK : (PaintingOrDrawing.drawing D).IsRadialDrawing K)
    (hC : C.IsCircuit) (hCK : C.IsSubdrawing K)
    {B : Set Z} (hB : IsClosedDisc B) (hR : discInt B ∈ D.R)
    (hbD : discBd B ⊆ D.U) (hmeet : (C.U ∩ discInt B).Nonempty) :
    ∃ u ∈ D.V ∩ discBd B, ∃ v ∈ D.V ∩ discBd B, u ≠ v ∧
      ∃ q ∈ C.V ∩ discInt B, ∃ Q : Set Z, IsLineWithEnds Q u v ∧ Q ⊆ C.U ∩ B ∧ Q ∩ discBd B = {u, v} ∧
        C.U ∩ B ⊆ Q ∪ D.V := by
  let R := discInt B
  obtain ⟨q, hq, _⟩ := hK.2.1.2.2.1 R hR
  have hqC : q ∈ C.V := by
    obtain ⟨z, hz, hzR⟩ := hmeet
    rw [C.U_eq] at hz
    rcases hz with hz | hz
    · have he := hub_unique ⟨hK.1, hK.2.1⟩ hR (c := q) (w := z) hq.1 hq.2 hzR (hCK.1 hz)
      exact he ▸ hz
    · obtain ⟨e, he, hz⟩ := mem_iUnion₂.mp hz
      obtain ⟨_, _, w, hw, hends, _, _⟩ := radial_edge_at_region hZ hK hR (hCK.2 he) ⟨z, hz, hzR⟩
      have heq := hub_unique ⟨hK.1, hK.2.1⟩ hR hq.1 hq.2 hw.2 hw.1
      have hwE : w ∈ closure e ∩ K.V := hends.symm ▸ mem_insert_of_mem _ rfl
      exact heq ▸ GM19.mem_V_of_mem_U_sub hCK (C.closure_subset_U he hwE.1) hwE.2
  obtain ⟨g, hg⟩ := GM11.IsCircuit.E_nonempty hC
  obtain ⟨a, ha, _, _, _, _, _, hendg, _⟩ := spoke_ends ⟨hK.1, hK.2.1⟩ hZ (hCK.2 hg)
  have haK : a ∈ closure g ∩ K.V := hendg.symm ▸ mem_insert _ _
  have haC := GM19.mem_V_of_mem_U_sub hCK (C.closure_subset_U hg haK.1) haK.2
  have hqa : q ≠ a := fun h => region_subset hR hq.1 (D.V_subset_U (h.symm ▸ ha))
  obtain ⟨P₁, P₂, hP₁, hP₂, hP₁C, hP₂C, _, _, _, hdis, hsup⟩ := Drawing.IsCircuit.exists_two_paths hC hqC haC hqa
  obtain ⟨e₁, he₁, _, hl₁, hu₁, _⟩ := GM19.path_first hP₁ hqa
  obtain ⟨e₂, he₂, _, hl₂, hu₂, _⟩ := GM19.path_first hP₂ hqa
  have hq₁ : q ∈ closure e₁ := (show q ∈ closure e₁ ∩ P₁.V from hl₁.2.2.2.symm ▸ mem_insert _ _).1
  have hq₂ : q ∈ closure e₂ := (show q ∈ closure e₂ ∩ P₂.V from hl₂.2.2.2.symm ▸ mem_insert _ _).1
  have he₁K := hCK.2 (hP₁C.2 he₁)
  have he₂K := hCK.2 (hP₂C.2 he₂)
  obtain ⟨u, hu, s, hs, he₁ends, he₁R, he₁U⟩ := radial_edge_at_region hZ hK hR he₁K ⟨q, hq₁, hq.1⟩
  obtain ⟨v, hv, t, ht, he₂ends, he₂R, he₂U⟩ := radial_edge_at_region hZ hK hR he₂K ⟨q, hq₂, hq.1⟩
  have hsq := hub_unique ⟨hK.1, hK.2.1⟩ hR hq.1 hq.2 hs.2 hs.1
  have htq := hub_unique ⟨hK.1, hK.2.1⟩ hR hq.1 hq.2 ht.2 ht.1
  subst s
  subst t
  have huB : u ∈ discBd B := by
    have huCl : u ∈ closure e₁ := (show u ∈ closure e₁ ∩ K.V from he₁ends.symm ▸ mem_insert _ _).1
    have hm := closure_minimal (he₁R.trans (discInt_subset B)) hB.isClosed huCl
    by_contra hb
    exact region_subset hR (show u ∈ R from ⟨hm, hb⟩) (D.V_subset_U hu)
  have hvB : v ∈ discBd B := by
    have hvCl : v ∈ closure e₂ := (show v ∈ closure e₂ ∩ K.V from he₂ends.symm ▸ mem_insert _ _).1
    have hm := closure_minimal (he₂R.trans (discInt_subset B)) hB.isClosed hvCl
    by_contra hb
    exact region_subset hR (show v ∈ R from ⟨hm, hb⟩) (D.V_subset_U hv)
  let Q := closure e₁ ∪ closure e₂
  have hQB : Q ∩ discBd B = {u, v} := by
    change (closure e₁ ∪ closure e₂) ∩ discBd B = {u, v}
    rw [he₁U, he₂U]
    ext z
    constructor
    · rintro ⟨(hz | (he | he)) | (hz | (he | he)), hb⟩
      · exact ((he₁R hz).2 hb).elim
      · exact Or.inl he
      · exact (hq.1.2 (he ▸ hb)).elim
      · exact ((he₂R hz).2 hb).elim
      · exact Or.inr he
      · exact (hq.1.2 (he ▸ hb)).elim
    · rintro (rfl | rfl)
      · exact ⟨Or.inl (Or.inr (Or.inl rfl)), huB⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hvB⟩
  have hne : u ≠ v := by
    intro heq
    subst v
    have he₁₂ : e₁ ≠ e₂ := fun h => disjoint_left.mp hdis he₁ (h.symm ▸ he₂)
    have hO : IsOArc Q := isOArc_spokes he₁K he₂K he₁₂
      (fun h : u = q => region_subset hR (h.symm ▸ hq.1) (D.V_subset_U hu)) he₁ends he₂ends
    obtain ⟨A, ⟨hAB, hA, hbd, _⟩, _⟩ := disc_oArc B Q hB
      (union_subset (closure_minimal (he₁R.trans (discInt_subset B)) hB.isClosed)
        (closure_minimal (he₂R.trans (discInt_subset B)) hB.isClosed)) hO
    refine no_bigon ⟨hK.1, hK.2.1⟩ hZ he₁K he₂K he₁₂ hu hR hq.1 hq.2 he₁ends he₂ends hA ?_ hbd
    intro z hz
    by_cases hbz : z ∈ discBd B
    · have hzA : z ∈ discBd A := by
        rw [← IsClosedDisc.frontier_eq_discBd hZ hA]
        exact ⟨subset_closure hz, fun h =>
          ((IsClosedDisc.frontier_eq_discBd hZ hB).symm ▸ hbz : z ∈ frontier B).2 (interior_mono hAB h)⟩
      exact Or.inr (by simpa using (hQB ▸ ⟨hbd ▸ hzA, hbz⟩ : z ∈ ({u, u} : Set Z)))
    · exact Or.inl ⟨hAB hz, hbz⟩
  have huq : u ≠ q := fun h => region_subset hR (h.symm ▸ hq.1) (D.V_subset_U hu)
  have hvq : v ≠ q := fun h => region_subset hR (h.symm ▸ hq.1) (D.V_subset_U hv)
  have he₁₂ : e₁ ≠ e₂ := fun h => disjoint_left.mp hdis he₁ (h.symm ▸ he₂)
  have hmeet₁₂ : closure e₁ ∩ closure e₂ = {q} := by
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hq₁, hq₂⟩)
    rintro z ⟨hz₁, hz₂⟩
    by_cases hz : z ∈ K.V
    · have h₁ : z ∈ ({u, q} : Set Z) := he₁ends ▸ ⟨hz₁, hz⟩
      have h₂ : z ∈ ({v, q} : Set Z) := he₂ends ▸ ⟨hz₂, hz⟩
      rcases h₁ with h | h
      · exact h₂.elim (fun hv' => (hne (h.symm.trans hv')).elim) id
      · exact h
    · exact (he₁₂ (K.edge_eq_of_mem he₁K he₂K
        ((K.closure_diff_V he₁K).subset ⟨hz₁, hz⟩) ((K.closure_diff_V he₂K).subset ⟨hz₂, hz⟩))).elim
  have hQLine : IsLineWithEnds Q u v := Surface.IsLineWithEnds.union
    (isLine_closure he₁K huq he₁ends) (isLine_closure he₂K hvq he₂ends).symm hmeet₁₂
  have hQsub : Q ⊆ C.U ∩ B := union_subset
    (subset_inter (C.closure_subset_U (hP₁C.2 he₁)) (closure_minimal (he₁R.trans (discInt_subset B)) hB.isClosed))
    (subset_inter (C.closure_subset_U (hP₂C.2 he₂)) (closure_minimal (he₂R.trans (discInt_subset B)) hB.isClosed))
  refine ⟨u, ⟨hu, huB⟩, v, ⟨hv, hvB⟩, hne, q, ⟨hqC, hq.1⟩, Q, hQLine, hQsub, hQB, ?_⟩
  rintro z ⟨hzC, hzB⟩
  by_cases hzbd : z ∈ discBd B
  · have hz : z ∈ (PaintingOrDrawing.drawing D).U ∩ K.U := ⟨hbD hzbd, hCK.U_subset hzC⟩
    rw [hK.2.1.1] at hz
    exact Or.inr hz
  have hzR : z ∈ R := ⟨hzB, hzbd⟩
  rw [C.U_eq] at hzC
  rcases hzC with hvC | hzC
  · have he := hub_unique ⟨hK.1, hK.2.1⟩ hR hq.1 hq.2 hzR (hCK.1 hvC)
    exact Or.inl (Or.inl (he.symm ▸ hq₁))
  · obtain ⟨f, hf, hzf⟩ := mem_iUnion₂.mp hzC
    obtain ⟨_, _, w, hw, hfends, _, _⟩ := radial_edge_at_region hZ hK hR (hCK.2 hf) ⟨z, hzf, hzR⟩
    have he := hub_unique ⟨hK.1, hK.2.1⟩ hR hq.1 hq.2 hw.2 hw.1
    have hqf : q ∈ closure f := (show q ∈ closure f ∩ K.V from hfends.symm ▸ mem_insert_of_mem _ he.symm).1
    rw [← hsup, Drawing.sup_E hP₁C hP₂C] at hf
    rcases hf with hf | hf
    · exact Or.inl (Or.inl (hu₁ f hf hqf ▸ hzf))
    · exact Or.inl (Or.inr (hu₂ f hf hqf ▸ hzf))

/-- The closed trace of the circuit inside a face is contained in the
two spokes and the boundary vertices. -/
theorem exists_two_spoke_trace_in_closed_face [ConnectedSpace Z]
    (hZ : IsClosedSurface Z) {D K C : Drawing Z}
    (hK : (PaintingOrDrawing.drawing D).IsRadialDrawing K)
    (hC : C.IsCircuit) (hCK : C.IsSubdrawing K)
    {B : Set Z} (hB : IsClosedDisc B) (hR : discInt B ∈ D.R)
    (hbD : discBd B ⊆ D.U) (hmeet : (C.U ∩ discInt B).Nonempty) :
    ∃ u ∈ D.V ∩ discBd B, ∃ v ∈ D.V ∩ discBd B, u ≠ v ∧
      ∃ q ∈ C.V ∩ discInt B, ∃ Q : Set Z, IsClosed Q ∧ Q ∩ discBd B = {u, v} ∧
        C.U ∩ B ⊆ Q ∪ D.V := by
  obtain ⟨u, hu, v, hv, hne, q, hq, Q, hQ, _, hQb, hCover⟩ :=
    exists_cap_chord_trace_in_closed_face hZ hK hC hCK hB hR hbD hmeet
  exact ⟨u, hu, v, hv, hne, q, hq, Q, hQ.isCompact.isClosed, hQb, hCover⟩

private theorem exists_face_push_data [ConnectedSpace Z]
    (hZ : IsClosedSurface Z) {D K C : Drawing Z}
    (hK : (PaintingOrDrawing.drawing D).IsRadialDrawing K)
    (hC : C.IsCircuit) (hCK : C.IsSubdrawing K)
    {B : Set Z} (hB : IsClosedDisc B) (hR : discInt B ∈ D.R)
    (hbD : discBd B ⊆ D.U) (hcard : (D.V ∩ discBd B).ncard ≤ 3)
    (hm : (C.U ∩ discInt B).Nonempty) :
    ∃ u ∈ D.V, ∃ v ∈ D.V, ∃ J Q : Set Z,
      IsLineWithEnds J u v ∧ J ⊆ discBd B ∧ D.V ∩ B ⊆ J ∧
        IsClosed Q ∧ C.U ∩ B ⊆ Q ∪ D.V ∧ Q ∩ J ⊆ {u, v} := by
  obtain ⟨u, hu, v, hv, huv, _, _, Q, hQ, hQB, hsub⟩ :=
    exists_two_spoke_trace_in_closed_face hZ hK hC hCK hB hR hbD hm
  obtain ⟨L, M, hL, hM, hcover, _⟩ := hB.isOArc_discBd.lines hu.2 hv.2 huv
  let A := D.V ∩ discBd B
  change A.ncard ≤ 3 at hcard
  have hp : ({u, v} : Set Z) ⊆ A := pair_subset hu hv
  have hfin : A.Finite := D.finite_V.subset inter_subset_left
  have hrest : (A \ {u, v}).Subsingleton := by
    let : Finite ↥(A \ {u, v}) := (hfin.subset sdiff_subset).to_subtype
    rw [← ncard_le_one_iff_subsingleton]
    have hs := ncard_sdiff_add_ncard_of_subset hp hfin
    rw [ncard_pair huv] at hs
    omega
  have hfind : ∃ J, IsLineWithEnds J u v ∧ J ⊆ discBd B ∧ A ⊆ J := by
    by_cases hex : ∃ x ∈ A \ {u, v}, x ∈ L
    · obtain ⟨x, hx, hxl⟩ := hex
      refine ⟨L, hL, hcover ▸ subset_union_left, fun y hy => ?_⟩
      by_cases h : y ∈ ({u, v} : Set Z)
      · exact pair_subset hL.left_mem hL.right_mem h
      · exact (hrest hx ⟨hy, h⟩) ▸ hxl
    · refine ⟨M, hM, hcover ▸ subset_union_right, fun y hy => ?_⟩
      by_cases h : y ∈ ({u, v} : Set Z)
      · exact pair_subset hM.left_mem hM.right_mem h
      · exact (hcover.symm ▸ hy.2 : y ∈ L ∪ M).resolve_left (fun hyl => hex ⟨y, ⟨hy, h⟩, hyl⟩)
  obtain ⟨J, hJ, hJb, hAJ⟩ := hfind
  refine ⟨u, hu.1, v, hv.1, J, Q, hJ, hJb, ?_, hQ, hsub, fun x hx => hQB ▸ ⟨hx.1, hJb hx.2⟩⟩
  exact fun x hx => hAJ ⟨hx.1, by
      by_contra hn
      exact region_subset hR (show x ∈ discInt B from ⟨hx.2, hn⟩) (D.V_subset_U hx.1)⟩

/-- Push a radial circuit off a finite family of cell discs, either
through a face of at most three vertices or away from a retained boundary
arc. The move fixes every disc the circuit already meets only at vertices. -/
theorem exists_push_off_radial_cell_discs [ConnectedSpace Z] {ι : Type}
    (hZ : IsClosedSurface Z) {D K C : Drawing Z}
    (hK : (PaintingOrDrawing.drawing D).IsRadialDrawing K)
    (hC : C.IsCircuit) (hCK : C.IsSubdrawing K)
    (s : Finset ι) (B : ι → Set Z) {P : Set Z} (hP : IsClosed P)
    (hB : ∀ i ∈ s, IsClosedDisc (B i))
    (hinter : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → B i ∩ B j ⊆ D.V)
    (hshape : ∀ i ∈ s,
      (∃ u ∈ D.V, ∃ v ∈ D.V, ∃ L : Set Z, IsLineWithEnds L u v ∧ L ⊆ discBd (B i) ∧
        (P ∪ D.V) ∩ B i ⊆ L ∧ C.U ∩ L ⊆ {u, v}) ∨
      (discInt (B i) ∈ D.R ∧ discBd (B i) ⊆ D.U ∧
        (D.V ∩ discBd (B i)).ncard ≤ 3 ∧ P ∩ B i ⊆ D.V)) :
    ∃ e : Z ≃ₜ Z, EqOn e id (P ∪ D.V) ∧ (∀ i ∈ s, (e '' C.U) ∩ B i ⊆ D.V) ∧
      ∀ i ∈ s, C.U ∩ B i ⊆ D.V → EqOn e id (B i) := by
  classical
  let t := s.filter fun i => ¬ C.U ∩ B i ⊆ D.V
  let P' := P ∪ ⋃ i ∈ ((s \ t : Finset ι) : Set ι), B i
  have hts : ∀ i ∈ t, i ∈ s := fun _ hi => (Finset.mem_filter.mp hi).1
  have hP' : IsClosed P' := hP.union ((s \ t).finite_toSet.isClosed_biUnion
    fun j hj => (hB j (Finset.mem_sdiff.mp hj).1).isClosed)
  have hprotect (i : ι) (hi : i ∈ t) : (P' ∪ D.V) ∩ B i ⊆ (P ∪ D.V) ∩ B i := by
    rintro x ⟨(hx | hx) | hx, hxb⟩
    · exact ⟨Or.inl hx, hxb⟩
    · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
      have hjt := Finset.mem_sdiff.mp hj
      exact ⟨Or.inr (hinter i (hts i hi) j hjt.1 (fun h => hjt.2 (h ▸ hi)) ⟨hxb, hxj⟩), hxb⟩
    · exact ⟨Or.inr hx, hxb⟩
  have hdata (i : ι) (hi : i ∈ t) :
      ∃ u ∈ D.V, ∃ v ∈ D.V, ∃ L Q : Set Z,
        IsLineWithEnds L u v ∧ L ⊆ discBd (B i) ∧ (P' ∪ D.V) ∩ B i ⊆ L ∧
          IsClosed Q ∧ C.U ∩ B i ⊆ Q ∪ D.V ∧ Q ∩ L ⊆ {u, v} := by
    rcases hshape i (hts i hi) with ⟨u, hu, v, hv, L, hL, hb, hsub, hcut⟩ | ⟨hr, hb, hcard, hp⟩
    · exact ⟨u, hu, v, hv, L, C.U, hL, hb, (hprotect i hi).trans hsub, C.isClosed_U,
        inter_subset_left.trans subset_union_left, hcut⟩
    · obtain ⟨x, hx, hxV⟩ := not_subset.mp (Finset.mem_filter.mp hi).2
      have hxi : x ∈ discInt (B i) := by
        refine ⟨hx.2, fun h => hxV ?_⟩
        have hd : x ∈ (PaintingOrDrawing.drawing D).U ∩ K.U := ⟨hb h, hCK.U_subset hx.1⟩
        rwa [hK.2.1.1] at hd
      obtain ⟨u, hu, v, hv, L, Q, hl, hLb, hNL, hQ, hsub, hcut⟩ :=
        exists_face_push_data hZ hK hC hCK (hB i (hts i hi)) hr hb hcard ⟨x, hx.1, hxi⟩
      refine ⟨u, hu, v, hv, L, Q, hl, hLb, (hprotect i hi).trans ?_, hQ, hsub, hcut⟩
      exact fun x hx => hNL ⟨hx.1.elim (fun h => hp ⟨h, hx.2⟩) id, hx.2⟩
  choose! u hu v hv L Q hL hLb hPL hQ hFQ hQL using hdata
  obtain ⟨e, he, hpush⟩ := exists_push_off_cell_discs hZ t B L Q u v C.isClosed_U D.finite_V hP'
    (fun i hi => hB i (hts i hi)) (fun i hi => ⟨hL i hi, hLb i hi⟩)
    (fun i hi => ⟨hu i hi, hv i hi⟩) hPL
    (fun i hi j hj => hinter i (hts i hi) j (hts j hj))
    (fun i hi => ⟨hQ i hi, hFQ i hi, hQL i hi⟩)
  have hfixed (i : ι) (hi : i ∈ s) (ht : i ∉ t) : EqOn e id (B i) :=
    fun x hx => he (Or.inl (Or.inr (mem_iUnion₂.mpr ⟨i, Finset.mem_sdiff.mpr ⟨hi, ht⟩, hx⟩)))
  refine ⟨e, fun x hx => he (hx.elim (fun h => Or.inl (Or.inl h)) Or.inr), ?_, ?_⟩
  · intro i hi
    by_cases hit : i ∈ t
    · exact hpush i hit
    · rintro _ ⟨⟨x, hx, rfl⟩, hxB⟩
      have hx' : x = e x := e.injective (hfixed i hi hit hxB).symm
      have hxv := not_not.mp (fun hn => hit (Finset.mem_filter.mpr ⟨hi, hn⟩))
      exact hx' ▸ hxv ⟨hx, hx'.symm ▸ hxB⟩
  · exact fun i hi h => hfixed i hi (fun hit => (Finset.mem_filter.mp hit).2 h)

end Paper2.ExtDT2014
