module

public import Paper2.HighTangle.AnnularBridgeComponent
public import Paper2.HighTangle.RimOrder
import GraphMinor.HP25.SplitTools

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor.HP25 GraphMinor.Surface

variable {V : Type} {G H : SimpleGraph V} {R : Set V}

/-- The strict interior vertices of a cycle in the part of the host
represented by a plane drawing. -/
def strictCycleVertices (d : PlaneEmbedding H R) (L : List V) : Set V :=
  {v | v ∈ R ∧ d.pt v ∈ inner (d.cycleImage L)}

private theorem cycle_list_vertices_connected {v : V} (p : H.Walk v v) (hp : p.IsCycle) :
    (H.induce {w | w ∈ p.support.dropLast}).Connected := by
  have h := congrArg (fun L : List V => (H.induce {w | w ∈ L}).Connected)
    (Walk.support_dropLast hp.not_nil)
  exact Eq.mp h p.dropLast.connected_induce_support

private theorem connected_lifted_cycle
    {S B : Set V} (hG : H ≤ G) (hB : B ⊆ S) (h : (H.induce B).Connected) :
    ((G.induce S).induce (Subtype.val ⁻¹' B)).Connected := by
  let incl : H.induce B →g (G.induce S).induce (Subtype.val ⁻¹' B) :=
    ⟨fun v => ⟨⟨v.val, hB v.2⟩, v.2⟩, fun ha => hG ha⟩
  apply h.map incl
  rintro ⟨⟨v, _⟩, hv⟩
  exact ⟨⟨v, hv⟩, rfl⟩

/-- A nonplanar graph with a genuine plane portion and four separating
annular rings has the prescribed cross outside the inner cycle. The rail
supports are disjoint connected sets with their original inner and outer
ends. Four of the five rings in the manuscript suffice here. -/
theorem annular_cross_of_drawn_rings [Finite V] (yu : Yu2003_2_4)
    (hG : IsKConnected 4 G) (hNonplanar : ¬ IsPlanar G)
    (d : PlaneEmbedding H R) (hsub : H ≤ G)
    {A : Set ℂ} (hA : IsClosedDisc A) (hAin : d.U ⊆ A)
    (D : List V) (hD : IsCycleList H D) (hDR : ∀ v ∈ D, v ∈ R)
    (hbd : discBd A = d.cycleImage D)
    (hEdge : ∀ {u v}, u ∈ strictCycleVertices d D → G.Adj u v → v ∈ R ∧ H.Adj u v)
    {c : V} (C : H.Walk c c) (hC : C.IsCycle) (hCR : ∀ v ∈ C.support.dropLast, v ∈ R)
    (r : Fin 4 → V) (W : ∀ i, H.Walk (r i) (r i)) (hW : ∀ i, (W i).IsCycle)
    (hWR : ∀ i, ∀ v ∈ (W i).support.dropLast, v ∈ R)
    (hDisj : Pairwise fun i j =>
      Disjoint {v | v ∈ (W i).support.dropLast} {v | v ∈ (W j).support.dropLast})
    (fourth : Fin 4)
    (hInner : ∀ i, closedInner (d.cycleImage C.support.dropLast) ⊆
      inner (d.cycleImage (W i).support.dropLast))
    (hNested : ∀ i, inner (d.cycleImage (W i).support.dropLast) ⊆
      inner (d.cycleImage (W fourth).support.dropLast))
    (hOuter : closedInner (d.cycleImage (W fourth).support.dropLast) ⊆ inner (d.cycleImage D))
    (x : Fin 4 ↪ ↥(strictCycleVertices d C.support.dropLast)ᶜ)
    (hx : ∀ i, (x i).val ∈ C.support.dropLast)
    (rails : Fin 4 → Set ↥(strictCycleVertices d C.support.dropLast)ᶜ)
    (hPconn : ∀ i, ((G.induce (strictCycleVertices d C.support.dropLast)ᶜ).induce (rails i)).Connected)
    (hPdis : Pairwise fun i j => Disjoint (rails i) (rails j))
    (hxrail : ∀ i, x i ∈ rails i)
    (hOuterRail : ∀ i, ∃ v ∈ rails i, v.val ∈ D) :
    ∃ (P : (G.induce (strictCycleVertices d C.support.dropLast)ᶜ).Walk (x 0) (x 2))
      (Q : (G.induce (strictCycleVertices d C.support.dropLast)ᶜ).Walk (x 1) (x 3)),
      P.IsPath ∧ Q.IsPath ∧ Disjoint {v | v ∈ P.support} {v | v ∈ Q.support} := by
  classical
  let L := C.support.dropLast
  let K (i : Fin 4) := (W i).support.dropLast
  let S := (strictCycleVertices d L)ᶜ
  let U := strictCycleVertices d D
  let inside (i : Fin 4) : Set S := Subtype.val ⁻¹' strictCycleVertices d (K i)
  let rings (i : Fin 4) : Set S := {v | v.val ∈ K i}
  let rim : Set S := {v | v.val ∈ L}
  have hLc : IsCycleList H L := cycle_list_of_walk C hC
  have hKc (i : Fin 4) : IsCycleList H (K i) := cycle_list_of_walk (W i) (hW i)
  let J₀ := isJordanParts (d.isOArc_cycleImage hLc hCR).some
  let JR (i : Fin 4) := isJordanParts (d.isOArc_cycleImage (hKc i) (hWR i)).some
  let JD := isJordanParts (d.isOArc_cycleImage hD hDR).some
  have hLU : strictCycleVertices d L ⊆ U := fun _ h => ⟨h.1,
    hOuter (Or.inl (hInner fourth (Or.inl h.2)))⟩
  have hKU (i : Fin 4) : strictCycleVertices d (K i) ⊆ U := fun _ h => ⟨h.1,
    hOuter (Or.inl (hNested i h.2))⟩
  have hLS : {v | v ∈ L} ⊆ S := fun _ h hv =>
    J₀.inner_subset_compl hv.2 (d.pt_mem_cycleImage hLc hCR h)
  have hKS (i : Fin 4) : {v | v ∈ K i} ⊆ S := fun _ h hv =>
    (JR i).inner_subset_compl (hInner i (Or.inl hv.2))
      (d.pt_mem_cycleImage (hKc i) (hWR i) h)
  have hUZ : Disjoint U {v | v ∈ D} := Set.disjoint_left.2 fun _ hu hv =>
    JD.inner_subset_compl hu.2 (d.pt_mem_cycleImage hD hDR hv)
  have hScope : boundary G U ⊆ {v | v ∈ D} := by
    rintro v ⟨hv, u, hu, e⟩
    obtain ⟨hvR, e'⟩ := hEdge hu e.symm
    exact plane_edge_leaves_cycle_at_vertex d hD hDR hu.1 hvR e' hu.2 (fun h => hv ⟨hvR, h⟩)
  have hsep : ∀ u ∈ S \ Subtype.val '' rim, ∀ v ∉ S, ¬ G.Adj u v := by
    intro u hu v hv e
    have hvL : v ∈ strictCycleVertices d L := not_not.mp hv
    obtain ⟨huR, e'⟩ := hEdge (hLU hvL) e.symm
    have huL := plane_edge_leaves_cycle_at_vertex d hLc hCR hvL.1 huR e' hvL.2
      (fun h => hu.1 ⟨huR, h⟩)
    exact hu.2 ⟨⟨u, hu.1⟩, huL, rfl⟩
  have hRconn (i : Fin 4) : ((G.induce S).induce (rings i)).Connected :=
    connected_lifted_cycle hsub (hKS i) (cycle_list_vertices_connected (W i) (hW i))
  have hCconn : (G.induce (Subtype.val '' rim)).Connected := by
    have hrim : Subtype.val '' rim = {v | v ∈ L} := by
      ext v
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact hw
      · exact fun h => ⟨⟨v, hLS h⟩, h, rfl⟩
    rw [hrim]
    apply (cycle_list_vertices_connected C hC).map
      (⟨id, fun h => hsub h⟩ : H.induce {v | v ∈ L} →g G.induce {v | v ∈ L})
    exact Function.surjective_id
  have hRdis : Pairwise fun i j => Disjoint (rings i) (rings j) :=
    fun i j hij => Set.disjoint_left.2 fun _ hi hj => Set.disjoint_left.1 (hDisj hij) hi hj
  have hr (i : Fin 4) : rim ⊆ inside i :=
    fun _ hv => ⟨hCR _ hv, hInner i (Or.inr (d.pt_mem_cycleImage hLc hCR hv))⟩
  have hboundary (i : Fin 4) : boundary (G.induce S) (inside i) ⊆ rings i :=
    plane_cycle_boundary_guard d (hKc i) (hWR i) (fun hu hi e => hEdge (hKU i ⟨hu, hi⟩) e)
  have hmeet (i j : Fin 4) : (rings i ∩ rails j).Nonempty := by
    obtain ⟨z, hz, hzD⟩ := hOuterRail j
    obtain ⟨v, hv, hv'⟩ := boundary_meets_connected_set (hPconn j)
      ⟨x j, hxrail j, hr i (hx j)⟩
      ⟨z, hz, fun h => Set.disjoint_left.1 hUZ (hKU i h) hzD⟩
    exact ⟨v, hboundary i hv', hv⟩
  apply annular_cross_of_separating_rings yu hG hNonplanar d hsub hA hAin D hD hDR hbd
      (U := U) (fun _ h => h.1) hUZ hScope (fun hu e => (hEdge hu e).2)
      x rings rails inside rim fourth ?_ hxrail hsep hRconn hPconn hRdis hPdis hmeet hr
      (fun i _ h => ⟨h.1, hNested i h.2⟩) hboundary hCconn ?_ ?_ ?_
  · rintro _ ⟨i, rfl⟩
    exact hx i
  · rintro v (hv | ⟨w, hw, rfl⟩)
    · exact hLU (not_not.mp hv)
    · exact hKU fourth hw
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨hWR fourth _ hv, hOuter (Or.inr (d.pt_mem_cycleImage (hKc fourth) (hWR fourth) hv))⟩
  · exact Set.disjoint_left.2 fun _ hv hw =>
      (JR fourth).inner_subset_compl hv.2 (d.pt_mem_cycleImage (hKc fourth) (hWR fourth) hw)

end Paper2.HighTangle
