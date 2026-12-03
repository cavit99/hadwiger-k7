module

public import Paper2.HighTangle.FaceTransport
public import Paper2.HighTangle.DiscRouting
import GraphMinor.Surface.SurfaceGraph

@[expose] public section

namespace Paper2.HighTangle

open GraphMinor.HP25 GraphMinor.Surface Set SimpleGraph

variable {V W : Type} {G : SimpleGraph V} {B : SimpleGraph W}

private theorem cycle_point_iff (d : PlaneEmbedding G univ) {C : List V}
    (hc : IsCycleList G C) (v : V) : d.pt v ∈ d.cycleImage C ↔ v ∈ C := by
  constructor
  · intro hv
    obtain ⟨⟨u, w⟩, hpair, h⟩ := mem_iUnion₂.1 hv
    obtain ⟨hu, hw⟩ := List.of_mem_zip hpair
    rcases d.avoid u (mem_univ _) w (mem_univ _) (hc.2.2 (u, w) hpair) v (mem_univ _) h with he | he
    · exact he.symm ▸ hu
    · exact he.symm ▸ (by simpa using hw)
  · intro hv
    have hmem : v ∈ (C.zip (C.rotate 1)).map Prod.fst := by
      rwa [List.map_fst_zip (by simp)]
    obtain ⟨⟨x, w⟩, hpair, rfl⟩ := List.mem_map.1 hmem
    exact mem_iUnion₂.2 ⟨(x, w), hpair,
      (d.isLine x (mem_univ _) w (mem_univ _) (hc.2.2 (x, w) hpair)).left_mem⟩

private theorem line_disjoint_cycle (d : PlaneEmbedding G univ) {C : List V}
    (hc : IsCycleList G C) {u v : V} (e : G.Adj u v) (hu : u ∉ C) (hv : v ∉ C) :
    Disjoint (d.line u v) (d.cycleImage C) := by
  refine Set.disjoint_left.2 ?_
  intro z hz hC
  obtain ⟨⟨x, y⟩, hpair, h⟩ := mem_iUnion₂.1 hC
  obtain ⟨hx, hy'⟩ := List.of_mem_zip hpair
  have hy : y ∈ C := by simpa using hy'
  have hne : s(u, v) ≠ s(x, y) := by
    intro he
    rcases Sym2.eq_iff.1 he with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hu hx
    · exact hu hy
  obtain ⟨w, ⟨hw, hw'⟩, _⟩ := d.inter u (mem_univ _) v (mem_univ _) x (mem_univ _) y (mem_univ _)
    e (hc.2.2 (x, y) hpair) hne ⟨hz, h⟩
  have hwC : w ∈ C := hw'.elim (fun h => h.symm ▸ hx) (fun h => h.symm ▸ hy)
  exact hw.elim (fun h => hu (h ▸ hwC)) (fun h => hv (h ▸ hwC))

/-- A side of a cycle of a connected plane graph is a face if no edge
incident with a boundary vertex enters that side. -/
theorem face_of_cycle_side_without_incident_edge (d : PlaneEmbedding G univ) (hconn : G.Connected)
    {C : List V} (hC : IsCycleList G C) {S U : Set ℂ}
    (hS : IsOpen S) (hSc : IsConnected S) (hU : IsOpen U) (hSU : Disjoint S U)
    (hcover : S ∪ U = (d.cycleImage C)ᶜ)
    (havoid : ∀ u ∈ C, ∀ v, G.Adj u v → Disjoint (d.line u v) S) :
    S ∈ d.faces := by
  let curve := d.cycleImage C
  have hSC : Disjoint S curve := by
    refine Set.disjoint_left.2 ?_
    intro z hz hzC
    exact (show z ∈ curveᶜ from hcover ▸ Or.inl hz) hzC
  have hCpts (v : V) (hv : v ∈ C) : d.pt v ∉ S :=
    fun h => Set.disjoint_left.1 hSC h ((cycle_point_iff d hC v).2 hv)
  have stayLine {u v : V} (e : G.Adj u v) (hu : u ∉ C) (hv : v ∉ C)
      (hpt : d.pt u ∉ S) : Disjoint (d.line u v) S := by
    have hline := d.isLine u (mem_univ _) v (mem_univ _) e
    have hsub : d.line u v ⊆ S ∪ U := by
      rw [hcover]
      intro z hz hc
      exact Set.disjoint_left.1 (line_disjoint_cycle d hC e hu hv) hz hc
    have hpc : IsPreconnected (d.line u v) := by
      obtain ⟨p, hp, hpL, _, _⟩ := hline.exists_arc
      rw [← hpL]
      exact isPreconnected_range hp.1
    rcases IsPreconnected.subset_or_subset hS hU hSU hsub hpc with hs | hu
    · exact (hpt (hs hline.left_mem)).elim
    · exact hSU.symm.mono_left hu
  have noCross {u v : V} (e : G.Adj u v) (hu : d.pt u ∉ S) : d.pt v ∉ S := by
    by_cases hvC : v ∈ C
    · exact hCpts v hvC
    · have hline := d.isLine u (mem_univ _) v (mem_univ _) e
      by_cases huC : u ∈ C
      · exact fun hs => Set.disjoint_left.1 (havoid u huC v e) hline.right_mem hs
      · exact fun hs => Set.disjoint_left.1 (stayLine e huC hvC hu) hline.right_mem hs
  have hCne : C ≠ [] := fun h => by have hlen := hC.1; rw [h] at hlen; simp at hlen
  obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil C hCne
  have noVertex (v : V) : d.pt v ∉ S := by
    obtain ⟨p⟩ := hconn.preconnected r v
    have keep {x y : V} (Q : G.Walk x y) (hx : d.pt x ∉ S) : d.pt y ∉ S := by
      induction Q with
      | nil => exact hx
      | cons e _ ih => exact ih (noCross e hx)
    exact keep p (hCpts r hr)
  have hSU' : S ⊆ d.Uᶜ := by
    rintro z hz (⟨v, _, rfl⟩ | h)
    · exact noVertex v hz
    obtain ⟨u, _, hu⟩ := mem_iUnion₂.1 h
    obtain ⟨v, _, hv⟩ := mem_iUnion₂.1 hu
    obtain ⟨e, he⟩ := mem_iUnion.1 hv
    by_cases huC : u ∈ C
    · exact Set.disjoint_left.1 (havoid u huC v e) he hz
    · by_cases hvC : v ∈ C
      · exact Set.disjoint_left.1 (havoid v hvC u e.symm) ((d.line_comm u v) ▸ he) hz
      · exact Set.disjoint_left.1 (stayLine e huC hvC (noVertex u)) he hz
  obtain ⟨z, hz⟩ := hSc.nonempty
  let f := connectedComponentIn (univ \ d.U) z
  have hf : f ∈ d.faces := ⟨z, ⟨mem_univ _, hSU' hz⟩, rfl⟩
  have hzf : z ∈ f := mem_connectedComponentIn ⟨mem_univ _, hSU' hz⟩
  have hSf : S ⊆ f := d.subset_face hf hSc.isPreconnected hSU' hz hzf
  have hfSide : f ⊆ S ∪ U := by
    rw [hcover]
    intro w hw hwC
    exact (d.isOpen_of_mem_faces hf).2.2 hw (d.cycleImage_subset_U hC (fun _ _ => mem_univ _) hwC)
  rcases IsPreconnected.subset_or_subset hS hU hSU hfSide
    (d.isOpen_of_mem_faces hf).2.1.isPreconnected with hs | hu
  · exact (hs.antisymm hSf) ▸ hf
  · exact (Set.disjoint_left.1 hSU hz (hu hzf)).elim

/-- A cycle all of whose vertices retain their incident edges lifts to a
literal cycle on the anchors, with no contracted points on its trace. -/
theorem PlaneMinor.protects_literal_cycle {d : PlaneEmbedding G univ}
    {M : MinorModel B G} (P : PlaneMinor d M) (anchor : W ↪ V)
    (hanchor : ∀ u, anchor u ∈ M.bag u) {C : List W} (hC : IsCycleList B C)
    (hbag : ∀ u ∈ C, M.bag u = {anchor u})
    (hfull : ∀ u ∈ C, G.neighborSet (anchor u) ⊆ range anchor) :
    IsCycleList G (C.map anchor) ∧ P.pointMap '' d.cycleImage (C.map anchor) = P.drawing.cycleImage C ∧
      (∀ z ∈ d.cycleImage (C.map anchor), z ∉ drawnBagEdges d M) ∧
      ∀ u ∈ C, ∀ v, B.Adj u v →
        G.Adj (anchor u) (anchor v) ∧ P.drawing.line u v = P.pointMap '' d.line (anchor u) (anchor v) := by
  have line (u v : W) (hu : u ∈ C) (e : B.Adj u v) :
      G.Adj (anchor u) (anchor v) ∧ P.drawing.line u v = P.pointMap '' d.line (anchor u) (anchor v) := by
    obtain ⟨x, hx, y, hy, hxy, he⟩ := P.lines u v e
    have hx' : x = anchor u := show x ∈ ({anchor u} : Set V) from hbag u hu ▸ hx
    subst x
    obtain ⟨w, hw⟩ := hfull u hu hxy
    have hwv : w = v := by
      by_contra hn
      exact Set.disjoint_left.1 (M.disjoint hn) (hanchor w) (hw.symm ▸ hy)
    subst w
    subst y
    exact ⟨hxy, he⟩
  let C₀ := C.map anchor
  have zipMap : C₀.zip (C₀.rotate 1) = (C.zip (C.rotate 1)).map (Prod.map anchor anchor) := by
    simp only [C₀, ← List.map_rotate, List.zip_map]
  have hC₀ : IsCycleList G C₀ := by
    refine ⟨by simpa [C₀] using hC.1, (List.nodup_map_iff anchor.injective).2 hC.2.1, ?_⟩
    intro p hp
    rw [zipMap] at hp
    obtain ⟨⟨u, v⟩, hp', he⟩ := List.mem_map.1 hp
    rw [← he]
    exact (line u v (List.of_mem_zip hp').1 (hC.2.2 (u, v) hp')).1
  have hcurve : P.pointMap '' d.cycleImage C₀ = P.drawing.cycleImage C := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨edge, he, h⟩ := mem_iUnion₂.1 hx
      rw [zipMap] at he
      obtain ⟨⟨u, v⟩, hpair, rfl⟩ := List.mem_map.1 he
      refine mem_iUnion₂.2 ⟨(u, v), hpair, ?_⟩
      rw [(line u v (List.of_mem_zip hpair).1 (hC.2.2 (u, v) hpair)).2]
      exact ⟨x, h, rfl⟩
    · intro hz
      obtain ⟨⟨u, v⟩, hp, he⟩ := mem_iUnion₂.1 hz
      change z ∈ P.drawing.line u v at he
      rw [(line u v (List.of_mem_zip hp).1 (hC.2.2 (u, v) hp)).2] at he
      obtain ⟨x, hx, rfl⟩ := he
      refine ⟨x, mem_iUnion₂.2 ⟨(anchor u, anchor v), ?_, hx⟩, rfl⟩
      rw [zipMap]
      exact List.mem_map.2 ⟨(u, v), hp, rfl⟩
  have hprotected (x : ℂ) (hx : x ∈ d.cycleImage C₀) : x ∉ drawnBagEdges d M := by
    rintro ⟨w, a, ha, b, hb, e, h⟩
    have noCycle (z : V) (hz : z ∈ M.bag w) (hzC : z ∈ C₀) : M.bag w = {z} := by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hzC
      have huw : u = w := by
        by_contra hn
        exact Set.disjoint_left.1 (M.disjoint hn) (hanchor u) hz
      exact huw ▸ hbag u hu
    have haC : a ∉ C₀ := by
      intro haC
      exact e.ne ((show b ∈ ({a} : Set V) from noCycle a ha haC ▸ hb).symm)
    have hbC : b ∉ C₀ := by
      intro hbC
      exact e.ne (show a ∈ ({b} : Set V) from noCycle b hb hbC ▸ ha)
    exact Set.disjoint_left.1 (line_disjoint_cycle d hC₀ e haC hbC) h hx
  exact ⟨hC₀, hcurve, hprotected, fun u hu v e => line u v hu e⟩

/-- A facial cycle whose vertices retain their incident edges has a literal
facial lift. Boundedness is preserved in the fixed plane drawings. -/
theorem PlaneMinor.lifts_literal_facial_cycle_bounded {d : PlaneEmbedding G univ} (hconn : G.Connected)
    {M : MinorModel B G} (P : PlaneMinor d M) (anchor : W ↪ V)
    (hanchor : ∀ u, anchor u ∈ M.bag u) {C : List W} (hC : IsCycleList B C)
    (hbag : ∀ u ∈ C, M.bag u = {anchor u})
    (hfull : ∀ u ∈ C, G.neighborSet (anchor u) ⊆ range anchor)
    (hactual : ∀ u v, G.Adj (anchor u) (anchor v) → B.Adj u v)
    {q : Set ℂ} (hq : q ∈ P.drawing.faces) (hf : frontier q = P.drawing.cycleImage C) :
    IsCycleList G (C.map anchor) ∧ ∃ r ∈ d.faces,
      frontier r = d.cycleImage (C.map anchor) ∧ P.pointMap '' r = q ∧
      (Bornology.IsBounded r ↔ Bornology.IsBounded q) := by
  let C₀ := C.map anchor
  obtain ⟨hC₀, hcurve, hprotected, line⟩ := P.protects_literal_cycle anchor hanchor hC hbag hfull
  let J := isJordanParts (d.isOArc_cycleImage hC₀ (fun _ _ => mem_univ _)).some
  let J' := isJordanParts (P.drawing.isOArc_cycleImage hC (fun _ _ => mem_univ _)).some
  have sides := sides_preserved_by_plane_quotient J J' P.continuous P.surjective hcurve
    (fun x hx y he => P.single x (hprotected x hx) y he)
  have makeFace (S U : Set ℂ) (ho : IsOpen S) (hc : IsConnected S) (hoU : IsOpen U)
      (hd : Disjoint S U) (hcov : S ∪ U = (d.cycleImage C₀)ᶜ) (hs : P.pointMap '' S = q) :
      S ∈ d.faces := by
    refine face_of_cycle_side_without_incident_edge d hconn hC₀ ho hc hoU hd hcov ?_
    intro x hx y e
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
    obtain ⟨v, rfl⟩ := hfull u hu e
    have hl := (line u hu v (hactual u v e)).2
    refine Set.disjoint_left.2 ?_
    intro z hz hzS
    have hzQ : P.pointMap z ∈ q := hs ▸ ⟨z, hzS, rfl⟩
    have hzdraw : P.pointMap z ∈ P.drawing.U :=
      P.drawing.line_subset_U (mem_univ _) (mem_univ _) (hactual u v e) (hl.symm ▸ ⟨z, hz, rfl⟩)
    exact (P.drawing.isOpen_of_mem_faces hq).2.2 hzQ hzdraw
  have hsub := P.drawing.cycleImage_subset_U hC (fun _ _ => mem_univ _)
  refine ⟨hC₀, ?_⟩
  by_cases hqB : Bornology.IsBounded q
  · have hs := sides.1.trans (P.drawing.eq_inner_of_frontier J' hq hsub hf hqB).symm
    exact ⟨inner (d.cycleImage C₀), makeFace _ _ J.isOpen_inner J.isConnected_inner J.isOpen_outer
      J.disjoint J.union_eq hs, J.frontier_inner, hs, ⟨fun _ => hqB, fun _ => J.isBounded_inner⟩⟩
  · have hs := sides.2.trans (P.drawing.eq_outer_of_frontier J' hq hsub hf hqB).symm
    exact ⟨outer (d.cycleImage C₀), makeFace _ _ J.isOpen_outer J.isConnected_outer J.isOpen_inner
      J.disjoint.symm (union_comm .. |>.trans J.union_eq) hs, J.frontier_outer, hs,
      ⟨fun h => (J.not_isBounded_outer h).elim, fun h => (hqB h).elim⟩⟩

/-- The original facial lift with its literal frontier and image. -/
theorem PlaneMinor.lifts_literal_facial_cycle {d : PlaneEmbedding G univ} (hconn : G.Connected)
    {M : MinorModel B G} (P : PlaneMinor d M) (anchor : W ↪ V)
    (hanchor : ∀ u, anchor u ∈ M.bag u) {C : List W} (hC : IsCycleList B C)
    (hbag : ∀ u ∈ C, M.bag u = {anchor u})
    (hfull : ∀ u ∈ C, G.neighborSet (anchor u) ⊆ range anchor)
    (hactual : ∀ u v, G.Adj (anchor u) (anchor v) → B.Adj u v)
    {q : Set ℂ} (hq : q ∈ P.drawing.faces) (hf : frontier q = P.drawing.cycleImage C) :
    IsCycleList G (C.map anchor) ∧ ∃ r ∈ d.faces,
      frontier r = d.cycleImage (C.map anchor) ∧ P.pointMap '' r = q := by
  obtain ⟨hC₀, r, hr, hfr, himg, _⟩ := P.lifts_literal_facial_cycle_bounded hconn anchor hanchor hC hbag hfull hactual hq hf
  exact ⟨hC₀, r, hr, hfr, himg⟩

end Paper2.HighTangle
