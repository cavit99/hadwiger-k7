module

public import GraphMinor.GM17.IndentMain
import GraphMinor.GM11.OArcCircuit
import GraphMinor.Surface.CutLift
import GraphMinor.Surface.EdgeLoop

@[expose] public section

namespace Paper2.ExtDT2014

open GraphMinor GraphMinor.GM17 GraphMinor.Surface Set Topology

variable {S : Type} [TopologicalSpace S] [ConnectedSpace S]

/-- Two distinct boundary nodes on a portrayal region are joined by the
side of a border cell on that region. The connecting side has no other
painting node in its interior. -/
theorem region_borderSide_of_boundary_nodes (hS : IsSurface S) {Γ : GM17.Painting S}
    (hreg : ∀ r ∈ Γ.regions, IsOpenDisc r ∧ IsOArc (closure r \ r))
    (hcell : ∀ c ∈ Γ.C, 2 ≤ (tilde c).ncard)
    (h83 : ∀ F : Set S, IsLine F → Γ.IsNormal F → F ∩ bd S = lineEnds F →
      (F ∩ Γ.N).ncard = 2 →
      ∃ Δ : Set S, IsClosedDisc Δ ∧ F ⊆ discBd Δ ∧ discBd Δ ⊆ F ∪ bd S ∧
        Δ ∩ Γ.N ⊆ F ∧ {c ∈ Γ.C | c ⊆ Δ}.ncard = 1)
    {r : Set S} (hr : r ∈ Γ.regions) {a b : S}
    (ha : a ∈ closure r \ r) (hb : b ∈ closure r \ r)
    (haN : a ∈ Γ.N) (hbN : b ∈ Γ.N) (hab : a ≠ b) (haB : a ∈ bd S) (hbB : b ∈ bd S) :
    ∃ (c L Θ : Set S), Θ ∈ cuffs S ∧ (c ∩ Θ).Nonempty ∧
      Γ.IsSide c L a b ∧ L ⊆ closure r := by
  let : T2Space S := hS.2.1
  let : CompactSpace S := hS.1
  have hO (r : Set S) (hr : r ∈ Γ.regions) := (hreg r hr).1
  have hF (r : Set S) (hr : r ∈ Γ.regions) := (hreg r hr).2
  obtain ⟨C₁, C₂, h₁, h₂, hu, hi⟩ := (hF r hr).lines ha hb hab
  obtain ⟨F, Δ₁, Δ₂, Δ, hline, hFr, hFN, hΔ₁, hΔ₂, _, _, hb₁, hb₂, hΔ,
    hFΔ, hΔbd, hΔN, huniq, hnhds, hsplit⟩ :=
    exists_chord_disc hS hO hF h83 hr h₁ h₂ hu hi haN hbN hab haB hbB
  have hnormal : Γ.IsNormal F := by
    intro x hx
    by_cases he : x ∈ ({a, b} : Set S)
    · exact (hFN.symm ▸ he : x ∈ F ∩ Γ.N).2
    · exact (Γ.region_subset hr (hFr ⟨hx.1, he⟩) hx.2).elim
  have hFb : F ∩ bd S = {a, b} := by
    refine subset_antisymm ?_ (pair_subset ⟨hline.left_mem, haB⟩ ⟨hline.right_mem, hbB⟩)
    intro x hx
    by_contra he
    exact Γ.region_subset hr (hFr ⟨hx.1, he⟩) (Γ.bd_subset hx.2)
  have hside (c : Set S) (hc : c ∈ Γ.C) : c ⊆ Δ ∨ c ⊆ Δᶜ :=
    cell_side hc hnormal hΔ (fun x hx => hnhds x hx)
  obtain ⟨I, J, Θ, hΘ, hI, _, hIJ, _, _, _, hIΔ, _⟩ :=
    arc_disc_data hS hline hFb hΔ hFΔ hΔbd
  have hIbd : I ⊆ bd S := hIΔ ▸ inter_subset_right
  have hIin : I ⊆ Δ := hIΔ ▸ inter_subset_left
  obtain ⟨c, hc, hcΔ, _, hca, hcI⟩ := exists_border_cell hI hIbd hIin haN hside
  obtain ⟨d, hd, hdΔ, _, hdb, _⟩ := exists_border_cell hI.symm hIbd hIin hbN hside
  obtain ⟨c₀, hsingle⟩ := ncard_eq_one.mp huniq
  have heq (d : Set S) (hd : d ∈ Γ.C) (hdΔ : d ⊆ Δ) : d = c := by
    have h1 : d ∈ ({c₀} : Set (Set S)) := hsingle ▸ ⟨hd, hdΔ⟩
    have h2 : c ∈ ({c₀} : Set (Set S)) := hsingle ▸ ⟨hc, hcΔ⟩
    exact (mem_singleton_iff.mp h1).trans (mem_singleton_iff.mp h2).symm
  have hcb := heq d hd hdΔ ▸ hdb
  have hcΘ : (c ∩ Θ).Nonempty := hcI.mono (inter_subset_inter_right c (hIJ ▸ subset_union_left))
  have ht : tilde c = {a, b} := by
    have hbc : (c ∩ bd S).Nonempty := hcI.mono (inter_subset_inter_right c hIbd)
    exact (eq_of_subset_of_ncard_le (pair_subset hca hcb)
      (by rw [ncard_pair hab, (Γ.border_cell c hc hbc).1]) (Γ.finite_tilde_cell hc)).symm
  obtain ⟨L, _, _, hL, hbd, _, _, _, _, _, _⟩ := border_data hS hΘ hc hcΘ ht
  refine ⟨c, L, Θ, hΘ, hcΘ, hL, ?_⟩
  have hselected : ∃ P, IsLineWithEnds P a b ∧ P ⊆ closure r \ r ∧ P ⊆ Δ := by
    rcases hsplit with hΔ1 | hΔ2
    · exact ⟨C₁, h₁, hu ▸ subset_union_left,
        (show C₁ ⊆ discBd Δ₁ from hb₁ ▸ subset_union_left).trans ((discBd_subset _).trans hΔ1)⟩
    · exact ⟨C₂, h₂, hu ▸ subset_union_right,
        (show C₂ ⊆ discBd Δ₂ from hb₂ ▸ subset_union_left).trans ((discBd_subset _).trans hΔ2)⟩
  obtain ⟨P, hP, hPr, hPΔ⟩ := hselected
  have hPL : P ⊆ L := by
    intro x hx
    by_cases he : x ∈ ({a, b} : Set S)
    · exact he.elim (fun h => h ▸ hL.1.2.1.left_mem) (fun h => h ▸ hL.1.2.1.right_mem)
    have hxN : x ∉ Γ.N := fun h => he (hFN ▸ ⟨hΔN ⟨hPΔ hx, h⟩, h⟩)
    have h2 (d : Set S) (hd : d ∈ Γ.C) : ∃ a ∈ tilde d, ∃ b ∈ tilde d, a ≠ b :=
      (one_lt_ncard (Γ.finite_tilde_cell hd)).mp (show 1 < (tilde d).ncard from hcell d hd)
    obtain ⟨Q, ⟨d, u, v, hQ, _⟩, hxQ⟩ :=
      Γ.frontier_region hS (fun r hr => (hO r hr).1) h2 hr (hPr hx).1 (hPr hx).2 hxN
    have hxd : x ∈ d := by
      by_contra h
      exact hxN (Γ.tilde_subset_N hQ.1.1 ⟨hQ.1.subset_closure hxQ, h⟩)
    have hxdB : x ∉ bd S := fun h => disjoint_left.mp hQ.2
      ⟨hxQ, fun hxy => hxN ((hQ.1.2.2.2).symm ▸ hxy : x ∈ Q ∩ Γ.N).2⟩ h
    have hdc : d = c := heq d hQ.1.1 ((hside d hQ.1.1).resolve_right
      (fun h => h hxd (hPΔ hx)))
    have hcd : x ∈ closure c := subset_closure (hdc ▸ hxd)
    have hcdB : x ∈ discBd (closure c) := by
      by_contra h
      obtain ⟨z, hz, hz'⟩ := mem_closure_iff.mp (hPr hx).1 _
        ((Γ.isClosedDisc_closure_cell hc).isOpen_discInt hS.2.2) ⟨hcd, h⟩
      exact disjoint_left.mp (Γ.region_disjoint_closure hr hc) hz' hz.1
    exact (hbd.symm ▸ hcdB : x ∈ (closure c ∩ bd S) ∪ L).resolve_left (fun h => hxdB h.2)
  have he := hL.1.2.1.eq_of_subset (line_preconnected hP) hPL hP.left_mem hP.right_mem
  exact he ▸ (hPr.trans sdiff_subset)

omit [ConnectedSpace S] in
/-- The two ends of a border-cell side are also the ends of its cuff seam. -/
theorem borderSide_data (hS : IsSurface S) {Γ : GM17.Painting S}
    {c L : Set S} {a b : S} (hborder : (c ∩ bd S).Nonempty)
    (hL : Γ.IsSide c L a b) :
    tilde c = {a, b} ∧ IsLineWithEnds (closure c ∩ bd S) a b ∧
      discBd (closure c) = (closure c ∩ bd S) ∪ L := by
  let : T2Space S := hS.2.1
  have hc := hL.1.1
  have hsub : ({a, b} : Set S) ⊆ tilde c := by
    rw [← Γ.closure_cell_inter_N hc]
    exact hL.1.2.2.2.symm ▸ inter_subset_inter_left Γ.N hL.1.subset_closure
  have ht := (eq_of_subset_of_ncard_le hsub
    (by rw [ncard_pair hL.1.2.1.ne', (Γ.border_cell c hc hborder).1])
    (Γ.finite_tilde_cell hc)).symm
  obtain ⟨x, hxc, hxb⟩ := hborder
  let Θ := connectedComponentIn (bd S) x
  obtain ⟨L₀, _, hB, hL₀, hbd, _, _, _, _, _, _⟩ :=
    border_data hS (Θ := Θ) ⟨x, hxb, rfl⟩ hc ⟨x, hxc, mem_connectedComponentIn hxb⟩ ht
  have he : L = L₀ := hL₀.1.2.1.eq_of_subset (line_preconnected hL.1.2.1) (by
    intro y hy
    by_cases hy' : y ∈ ({a, b} : Set S)
    · exact hy'.elim (fun e => e ▸ hL₀.1.2.1.left_mem) (fun e => e ▸ hL₀.1.2.1.right_mem)
    · exact (hbd ▸ hL.1.2.2.1 hy : y ∈ (closure c ∩ bd S) ∪ L₀).resolve_left
        (fun h => disjoint_left.mp hL.2 ⟨hy, hy'⟩ h.2)) hL.1.2.1.left_mem hL.1.2.1.right_mem
  exact ⟨ht, hB, he.symm ▸ hbd⟩

private theorem no_border_cover_of_region (hS : IsSurface S) {Γ : GM17.Painting S}
    (hreg : ∀ r ∈ Γ.regions, IsOpenDisc r) (hsix : 6 ≤ Γ.N.ncard)
    {r A : Set S} (hr : r ∈ Γ.regions) (hA : A ⊆ Γ.N) (hcard : A.ncard ≤ 3)
    (hcover : ∀ x ∈ closure r \ r, ∃ c L a b,
      (c ∩ bd S).Nonempty ∧ Γ.IsSide c L a b ∧ L ⊆ closure r ∧
      x ∈ L ∧ ({a, b} : Set S) ⊆ A) : False := by
  let : T2Space S := hS.2.1
  let : CompactSpace S := hS.1
  let J : Set (Set S) := {c ∈ Γ.C | ∃ L a b,
    (c ∩ bd S).Nonempty ∧ Γ.IsSide c L a b ∧ L ⊆ closure r ∧ ({a, b} : Set S) ⊆ A}
  let W := closure r ∪ ⋃ c ∈ J, closure c
  have hf : J.Finite := Γ.finite_cells.subset (sep_subset _ _)
  have hWclosed : IsClosed W := isClosed_closure.union (hf.isClosed_biUnion fun _ _ => isClosed_closure)
  have hfiniteA := Γ.finite_N.subset hA
  have hcN (c : Set S) (hc : c ∈ J) : closure c ∩ Γ.N ⊆ A := by
    obtain ⟨hc, L, a, b, hborder, hL, _, hpair⟩ := hc
    rw [Γ.closure_cell_inter_N hc, (borderSide_data hS hborder hL).1]
    exact hpair
  have hnb (c : Set S) (hc : c ∈ J) {x : S} (hx : x ∈ closure c) (hxA : x ∉ A) : W ∈ 𝓝 x := by
    have hc' := hc
    obtain ⟨_, L, a, b, hborder, hL, hLr, _⟩ := hc'
    obtain ⟨ht, hB, hbd⟩ := borderSide_data hS hborder hL
    obtain ⟨St, _, r', _, _, _, _, _, _, _, hr', hSt, hcl, hnb⟩ :=
      GM17.Painting.side_strip hS (fun s hs => (hreg s hs).1) hL (A := ∅) isClosed_empty (by simp)
    have he : r' = r := GM17.Painting.SideOf.unique hS (fun s hs => (hreg s hs).1)
      hr' hr ⟨c, a, b, hL, hcl⟩ ⟨c, a, b, hL, hLr⟩
    have hStW : St ⊆ W := by
      intro y hy
      by_cases h : y ∈ L
      · exact Or.inl (hLr h)
      · exact Or.inl (subset_closure (he ▸ hSt ⟨hy, h⟩))
    have hxnot : x ∉ tilde c := fun h =>
      hxA (hcN c hc ⟨hx, Γ.tilde_subset_N hL.1.1 h⟩)
    exact Filter.mem_of_superset (GM17.Painting.border_nhds hS hL.1.1 ht hB hbd hnb hx hxnot)
      (union_subset (fun y hy => Or.inr (mem_iUnion₂.mpr ⟨c, hc, hy⟩)) hStW)
  have hnbW (x : S) (hx : x ∈ W) (hxA : x ∉ A) : W ∈ 𝓝 x := by
    rcases hx with hx | hx
    · by_cases hxr : x ∈ r
      · exact Filter.mem_of_superset ((hreg r hr).1.mem_nhds hxr)
          (subset_closure.trans subset_union_left)
      · obtain ⟨c, L, a, b, hborder, hL, hLr, hxL, hpair⟩ := hcover x ⟨hx, hxr⟩
        exact hnb c ⟨hL.1.1, L, a, b, hborder, hL, hLr, hpair⟩ (hL.1.subset_closure hxL) hxA
    · obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp hx
      exact hnb c hc hxc hxA
  obtain ⟨x, hx⟩ := arcComponentsIn_nonempty hr
  have hWA : (W \ A).Nonempty :=
    ⟨x, Or.inl (subset_closure hx), fun h => Γ.region_subset hr hx (Γ.N_subset (hA h))⟩
  have hN : Γ.N ⊆ A := by
    intro y hy
    by_contra hyA
    rcases cover_off hS.2.2 hWclosed hfiniteA hWA hnbW hyA with hyr | h
    · have hnot : y ∉ r := fun h => Γ.region_subset hr h (Γ.N_subset hy)
      obtain ⟨c, L, a, b, _, hL, _, hLmem, hpair⟩ := hcover y ⟨hyr, hnot⟩
      exact hyA (hpair (hL.1.2.2.2 ▸ ⟨hLmem, hy⟩))
    · obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.mp h
      exact hyA (hcN c hc ⟨hyc, hy⟩)
  have := ncard_le_ncard hN hfiniteA
  omega

omit [ConnectedSpace S] in
private theorem consecutive_sides_inter (hS : IsSurface S) {Γ : GM17.Painting S}
    {c d L M : Set S} {a b z : S} (hL : Γ.IsSide c L a b) (hM : Γ.IsSide d M b z)
    (hab : a ≠ b) (haz : a ≠ z) : L ∩ M = {b} := by
  let : T2Space S := hS.2.1
  have hne : L ≠ M := by
    intro h
    have ha := hM.1.2.2.2 ▸
      (show a ∈ M ∩ Γ.N from ⟨h ▸ hL.1.2.1.left_mem, hL.1.left_mem_N⟩)
    exact ha.elim hab haz
  apply subset_antisymm
  · rintro x ⟨hxL, hxM⟩
    have hxN : x ∈ Γ.N := by
      by_contra h
      exact hne (hL.1.unique hM.1 hxL hxM h).2
    have hx1 : x ∈ ({a, b} : Set S) := hL.1.2.2.2 ▸ ⟨hxL, hxN⟩
    have hx2 : x ∈ ({b, z} : Set S) := hM.1.2.2.2 ▸ ⟨hxM, hxN⟩
    exact hx1.elim (fun h => (hx2.elim (fun e => hab (h.symm.trans e))
      (fun e => haz (h.symm.trans e))).elim) id
  · intro x hx
    have he : x = b := hx
    subst x
    exact ⟨hL.1.2.1.right_mem, hM.1.2.1.left_mem⟩

/-- A region of a true portrayal can meet the surface boundary in at most
two nodes. Three nodes would force its whole frontier to consist of the three
border-cell sides joining them. -/
theorem no_three_boundary_nodes_in_region (hS : IsSurface S) {Γ : GM17.Painting S}
    (hreg : ∀ r ∈ Γ.regions, IsOpenDisc r ∧ IsOArc (closure r \ r))
    (hsix : 6 ≤ Γ.N.ncard) (hcell : ∀ c ∈ Γ.C, 2 ≤ (tilde c).ncard)
    (h83 : ∀ F : Set S, IsLine F → Γ.IsNormal F → F ∩ bd S = lineEnds F →
      (F ∩ Γ.N).ncard = 2 →
      ∃ Δ : Set S, IsClosedDisc Δ ∧ F ⊆ discBd Δ ∧ discBd Δ ⊆ F ∪ bd S ∧
        Δ ∩ Γ.N ⊆ F ∧ {c ∈ Γ.C | c ⊆ Δ}.ncard = 1)
    {r : Set S} (hr : r ∈ Γ.regions) {a b d : S}
    (ha : a ∈ closure r \ r ∧ a ∈ Γ.N ∩ bd S)
    (hb : b ∈ closure r \ r ∧ b ∈ Γ.N ∩ bd S)
    (hd : d ∈ closure r \ r ∧ d ∈ Γ.N ∩ bd S)
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) : False := by
  let : T2Space S := hS.2.1
  obtain ⟨c₁, L₁, Θ₁, hΘ₁, hc₁, hs₁, hL₁⟩ :=
    region_borderSide_of_boundary_nodes hS hreg hcell h83 hr ha.1 hb.1 ha.2.1 hb.2.1 hab ha.2.2 hb.2.2
  obtain ⟨c₂, L₂, Θ₂, hΘ₂, hc₂, hs₂, hL₂⟩ :=
    region_borderSide_of_boundary_nodes hS hreg hcell h83 hr hb.1 hd.1 hb.2.1 hd.2.1 hbd hb.2.2 hd.2.2
  obtain ⟨c₃, L₃, Θ₃, hΘ₃, hc₃, hs₃, hL₃⟩ :=
    region_borderSide_of_boundary_nodes hS hreg hcell h83 hr hd.1 ha.1 hd.2.1 ha.2.1 had.symm hd.2.2 ha.2.2
  have hi₁₂ := consecutive_sides_inter hS hs₁ hs₂ hab had
  have hi₂₃ := consecutive_sides_inter hS hs₂ hs₃ hbd hab.symm
  have hi₃₁ := consecutive_sides_inter hS hs₃ hs₁ had.symm hbd.symm
  have hm : (L₁ ∪ L₂) ∩ L₃ = {a, d} := by
    rw [union_inter_distrib_right, inter_comm L₁ L₃, hi₃₁, hi₂₃, singleton_union]
  have hcircle : IsOArc (L₁ ∪ L₂ ∪ L₃) := oArc_of_lines
    (hs₁.1.2.1.union hs₂.1.2.1 hi₁₂) hs₃.1.2.1.symm hm
  have hs (L : Set S) (hLc : L ⊆ closure r) (hLU : L ⊆ Γ.U) :
      L ⊆ closure r \ r := fun _ hx => ⟨hLc hx, fun hx' => Γ.region_subset hr hx' (hLU hx)⟩
  have hfront := GM11.eq_of_oArc_subset hcircle (hreg r hr).2
    (union_subset (union_subset (hs _ hL₁ hs₁.1.subset_U) (hs _ hL₂ hs₂.1.subset_U))
      (hs _ hL₃ hs₃.1.subset_U))
  apply no_border_cover_of_region hS (fun s hs => (hreg s hs).1) hsix hr
    (A := {a, b, d}) (by rintro _ (rfl | rfl | rfl); exacts [ha.2.1, hb.2.1, hd.2.1])
    (by rw [ncard_insert_of_notMem (by simp [hab, had]) (by simp), ncard_pair hbd])
  intro x hx
  rcases (hfront.symm ▸ hx : x ∈ L₁ ∪ L₂ ∪ L₃) with (hx | hx) | hx
  · refine ⟨c₁, L₁, a, b, hc₁.mono (inter_subset_inter_right _ ?_), hs₁, hL₁, hx,
      pair_subset (Or.inl rfl) (Or.inr (Or.inl rfl))⟩
    obtain ⟨n, _, rfl⟩ := hΘ₁
    exact connectedComponentIn_subset _ _
  · refine ⟨c₂, L₂, b, d, hc₂.mono (inter_subset_inter_right _ ?_), hs₂, hL₂, hx,
      pair_subset (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))⟩
    obtain ⟨n, _, rfl⟩ := hΘ₂
    exact connectedComponentIn_subset _ _
  · refine ⟨c₃, L₃, d, a, hc₃.mono (inter_subset_inter_right _ ?_), hs₃, hL₃, hx,
      pair_subset (Or.inr (Or.inr rfl)) (Or.inl rfl)⟩
    obtain ⟨n, _, rfl⟩ := hΘ₃
    exact connectedComponentIn_subset _ _

/-- The outer sides of two distinct border cells cannot face the same
portrayal region. -/
theorem region_borderCell_unique (hS : IsSurface S) {Γ : GM17.Painting S}
    (hreg : ∀ r ∈ Γ.regions, IsOpenDisc r ∧ IsOArc (closure r \ r))
    (hsix : 6 ≤ Γ.N.ncard) (hcell : ∀ c ∈ Γ.C, 2 ≤ (tilde c).ncard)
    (h83 : ∀ F : Set S, IsLine F → Γ.IsNormal F → F ∩ bd S = lineEnds F →
      (F ∩ Γ.N).ncard = 2 →
      ∃ Δ : Set S, IsClosedDisc Δ ∧ F ⊆ discBd Δ ∧ discBd Δ ⊆ F ∪ bd S ∧
        Δ ∩ Γ.N ⊆ F ∧ {c ∈ Γ.C | c ⊆ Δ}.ncard = 1)
    (h88 : ∀ c d : Set S, c ∈ Γ.C → d ∈ Γ.C → c ≠ d → tilde c ⊆ tilde d →
      (tilde d).ncard = 3)
    {r c d L M : Set S} (hr : r ∈ Γ.regions)
    (hc : (c ∩ bd S).Nonempty) (hd : (d ∩ bd S).Nonempty) {a b u v : S}
    (hL : Γ.IsSide c L a b) (hM : Γ.IsSide d M u v)
    (hLr : L ⊆ closure r) (hMr : M ⊆ closure r) : c = d := by
  let : T2Space S := hS.2.1
  obtain ⟨htL, hBL, _⟩ := borderSide_data hS hc hL
  obtain ⟨htM, hBM, _⟩ := borderSide_data hS hd hM
  have hhab := hL.1.2.1.ne'
  have hdata {q : Set S} {x : S} (hx : x ∈ q) (hq : q ⊆ closure r) (hU : q ⊆ Γ.U)
      (hN : x ∈ Γ.N) (hB : x ∈ bd S) : x ∈ closure r \ r ∧ x ∈ Γ.N ∩ bd S :=
    ⟨⟨hq hx, fun h => Γ.region_subset hr h (hU hx)⟩, hN, hB⟩
  have ha := hdata hL.1.2.1.left_mem hLr hL.1.subset_U hL.1.left_mem_N hBL.left_mem.2
  have hb := hdata hL.1.2.1.right_mem hLr hL.1.subset_U hL.1.right_mem_N hBL.right_mem.2
  have hu := hdata hM.1.2.1.left_mem hMr hM.1.subset_U hM.1.left_mem_N hBM.left_mem.2
  have hv := hdata hM.1.2.1.right_mem hMr hM.1.subset_U hM.1.right_mem_N hBM.right_mem.2
  have hsub : tilde d ⊆ tilde c := by
    rw [htM, htL]
    intro x hx
    by_contra hx'
    have hxdata : x ∈ closure r \ r ∧ x ∈ Γ.N ∩ bd S :=
      hx.elim (fun h => h.symm ▸ hu) (fun h => h.symm ▸ hv)
    exact no_three_boundary_nodes_in_region hS hreg hsix hcell h83 hr ha hb hxdata
      hhab (fun h => hx' (Or.inl h.symm)) (fun h => hx' (Or.inr h.symm))
  by_contra h
  have h3 := h88 d c hM.1.1 hL.1.1 (Ne.symm h) hsub
  have h2 := (Γ.border_cell c hL.1.1 hc).1
  omega

end Paper2.ExtDT2014
