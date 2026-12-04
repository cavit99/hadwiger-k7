module

public import Paper2.SectionSeparator

@[expose] public section

namespace Paper2

open Set SimpleGraph

variable {V : Type} {G : SimpleGraph V} {m : ℕ}

/-- A real page of an isolated claw with its dummy path. The two attachment
edges of each spine mark are specified individually. Unmarked real
interior vertices keep their host neighbourhood on the page. -/
structure MarkedClawPage (G : SimpleGraph V) (m : ℕ) where
  graph : SimpleGraph (V ⊕ Fin (m + 1))
  boundary : SectionRailBoundary graph 3
  marks : Fin m ↪ V
  dummy_rail : boundary.rail 0 = range Sum.inr
  dummy_left : boundary.left 0 = Sum.inr 0
  dummy_right : boundary.right 0 = Sum.inr (Fin.last m)
  mark_on_spine : ∀ i, Sum.inl (marks i) ∈ boundary.rail 1
  mark_before : ∀ i, graph.Adj (Sum.inl (marks i)) (Sum.inr i.castSucc)
  mark_after : ∀ i, graph.Adj (Sum.inl (marks i)) (Sum.inr i.succ)
  retain_edges : ∀ ⦃x y : V⦄, Sum.inl x ∈ boundary.vertices →
    Sum.inl y ∈ boundary.vertices → G.Adj x y → graph.Adj (Sum.inl x) (Sum.inl y)
  interior_neighbour : ∀ ⦃x y : V⦄, Sum.inl x ∈ boundary.vertices →
    Sum.inl x ∉ boundary.portals → x ∉ range marks → G.Adj x y → Sum.inl y ∈ boundary.vertices
  outside : ∃ y : V, Sum.inl y ∉ boundary.vertices

namespace MarkedClawPage

variable (P : MarkedClawPage G m)

private theorem too_many_cut_vertices [Finite V] {Z : Set (V ⊕ Fin (m + 1))}
    (hZ : Z.ncard ≤ 3) (i : Fin 3) (hcard : 2 ≤ (Z ∩ P.boundary.rail i).ncard)
    {u v : V ⊕ Fin (m + 1)} (hne : u ≠ v)
    (hu : u ∈ Z) (hv : v ∈ Z) (hu' : u ∉ P.boundary.rail i) (hv' : v ∉ P.boundary.rail i) :
    False := by
  have hd : Disjoint ({u, v} : Set (V ⊕ Fin (m + 1))) (Z ∩ P.boundary.rail i) := by
    apply Set.disjoint_left.2
    rintro x (hx | hx) hx'
    · exact hu' ((Set.mem_singleton_iff.1 hx) ▸ hx'.2)
    · exact hv' ((Set.mem_singleton_iff.1 hx) ▸ hx'.2)
  have hsub : ({u, v} : Set (V ⊕ Fin (m + 1))) ∪ (Z ∩ P.boundary.rail i) ⊆ Z := by
    apply Set.union_subset _ Set.inter_subset_left
    intro x hx
    rcases Set.mem_insert_iff.1 hx with rfl | hx
    · exact hu
    · exact (Set.mem_singleton_iff.1 hx).symm ▸ hv
  have h := Set.ncard_le_ncard hsub
  rw [Set.ncard_union_eq hd, Set.ncard_pair hne] at h
  omega

/-- Removing at most three vertices from an augmented page cannot
separate a component from all six path ends. The cut may contain ends. -/
theorem no_small_cut [Finite V] (hG : IsSevenConnected G)
    {Z : Set (V ⊕ Fin (m + 1))} (hZ : Z ⊆ P.boundary.vertices) (hcard : Z.ncard ≤ 3)
    (K : SectionPocket P.boundary Z) : False := by
  let R := P.boundary
  have which (i j : Fin 3) (h : i ≠ j) (hi : (K.vertices ∩ R.rail i).Nonempty)
      {x : V ⊕ Fin (m + 1)} (hx : x ∈ R.rail j) : x ∉ K.vertices :=
    fun hk => h (K.at_most_one_rail hcard hi ⟨x, hk, hx⟩)
  have dummy_mem (i : Fin (m + 1)) : Sum.inr i ∈ R.rail 0 :=
    P.dummy_rail.symm ▸ mem_range_self i
  have mark_avoided (i : Fin m) : Sum.inl (P.marks i) ∉ K.vertices := by
    intro hmem
    have hk : (K.vertices ∩ R.rail 1).Nonempty := ⟨_, hmem, P.mark_on_spine i⟩
    have zd (j : Fin (m + 1)) (h : P.graph.Adj (Sum.inl (P.marks i)) (Sum.inr j)) :
        Sum.inr j ∈ Z := (K.closed hmem (R.within 0 (dummy_mem j)) h).resolve_left
          (which 1 0 (by decide) hk (dummy_mem j))
    have not_spine (j : Fin (m + 1)) : Sum.inr j ∉ R.rail 1 :=
      fun h => Set.disjoint_left.1 (R.disjoint (show (0 : Fin 3) ≠ 1 by decide)) (dummy_mem j) h
    exact P.too_many_cut_vertices hcard 1 (K.rail_cut_card hk)
      (fun h => Nat.ne_of_lt (Nat.lt_succ_self i.val)
        (congrArg Fin.val (Sum.inr_injective h)))
      (zd i.castSucc (P.mark_before i)) (zd i.succ (P.mark_after i))
      (not_spine _) (not_spine _)
  have dummy_avoided (j : Fin (m + 1)) : Sum.inr j ∉ K.vertices := by
    intro hmem
    have hfirst : j.val ≠ 0 := by
      intro he
      have hJ : Sum.inr j = R.left 0 := P.dummy_left.symm ▸ congrArg Sum.inr (Fin.ext he)
      exact Set.disjoint_left.1 K.avoids_portals hmem (hJ.symm ▸ R.left_mem_portal 0)
    have hlast : j.val ≠ m := by
      intro he
      have hJ : Sum.inr j = R.right 0 := P.dummy_right.symm ▸ congrArg Sum.inr (Fin.ext he)
      exact Set.disjoint_left.1 K.avoids_portals hmem (hJ.symm ▸ R.right_mem_portal 0)
    let i₀ : Fin m := ⟨j.val - 1, by have := j.isLt; omega⟩
    let i₁ : Fin m := ⟨j.val, by have := j.isLt; omega⟩
    have e₀ : i₀.succ = j := Fin.ext (by change j.val - 1 + 1 = j.val; omega)
    have e₁ : i₁.castSucc = j := Fin.ext rfl
    have hne : i₀ ≠ i₁ := by
      intro h
      have he := congrArg Fin.val h
      change j.val - 1 = j.val at he
      omega
    have hk : (K.vertices ∩ R.rail 0).Nonempty := ⟨_, hmem, dummy_mem j⟩
    have zm (i : Fin m) (e : P.graph.Adj (Sum.inr j) (Sum.inl (P.marks i))) :
        Sum.inl (P.marks i) ∈ Z :=
      (K.closed hmem (R.within 1 (P.mark_on_spine i)) e).resolve_left (mark_avoided i)
    have not_dummy (i : Fin m) : Sum.inl (P.marks i) ∉ R.rail 0 :=
      fun h => Set.disjoint_left.1 (R.disjoint (show (1 : Fin 3) ≠ 0 by decide)) (P.mark_on_spine i) h
    exact P.too_many_cut_vertices hcard 0 (K.rail_cut_card hk)
      (fun h => hne (P.marks.injective (Sum.inl_injective h)))
      (zm i₀ (e₀ ▸ (P.mark_after i₀).symm)) (zm i₁ (e₁ ▸ (P.mark_before i₁).symm))
      (not_dummy _) (not_dummy _)
  let real (A : Set (V ⊕ Fin (m + 1))) : Set V := Sum.inl ⁻¹' A
  let B := (real K.vertices ∪ real Z)ᶜ
  have hk : (real K.vertices).Nonempty := by
    obtain ⟨x, hm⟩ := K.nonempty
    cases x with
    | inl x => exact ⟨x, hm⟩
    | inr x => exact (dummy_avoided x hm).elim
  have hb : B.Nonempty := by
    obtain ⟨x, hx⟩ := P.outside
    exact ⟨x, fun h => hx (h.elim (fun e => K.within e) (fun e => hZ e))⟩
  have outside (x : V) (hx : x ∈ real K.vertices) (y : V) (e : G.Adj x y) :
      y ∈ real K.vertices ∪ real Z := by
    have hy := P.interior_neighbour (K.within hx) (Set.disjoint_left.1 K.avoids_portals hx)
      (by rintro ⟨i, rfl⟩; exact mark_avoided i hx) e
    exact K.closed hx hy (P.retain_edges (K.within hx) hy e)
  have h7 := hG.2 (real K.vertices) B hk hb
    (Set.disjoint_left.2 (fun _ hx hy => hy (Or.inl hx)))
    (fun x hx y hy e => hy (outside x hx y e))
  have hsep : (real K.vertices ∪ B)ᶜ ⊆ real Z := by
    intro x hx
    by_contra hn
    exact hx (Or.inr (fun h => h.elim (fun hk => hx (Or.inl hk)) hn))
  have h₁ := (Set.ncard_le_ncard hsep)
  have h₂ : (real Z).ncard ≤ Z.ncard := by
    have hi := Set.ncard_image_of_injective (real Z)
      (show Function.Injective (Sum.inl : V → V ⊕ Fin (m + 1)) from Sum.inl_injective)
    rw [← hi]
    exact Set.ncard_le_ncard (Set.image_preimage_subset _ _)
  omega

theorem component_meets_endpoints [Finite V] (hG : IsSevenConnected G)
    {Z : Set (V ⊕ Fin (m + 1))} (hZ : Z ⊆ P.boundary.vertices) (hcard : Z.ncard ≤ 3)
    (K : (P.graph.induce (P.boundary.vertices \ Z)).ConnectedComponent) :
    ∃ v ∈ K.supp, v.val ∈ P.boundary.portals := by
  by_contra! hn
  apply P.no_small_cut hG hZ hcard (SectionPocket.ofComponent K ?_)
  apply Set.disjoint_left.2
  rintro _ ⟨v, hv, rfl⟩
  exact hn v hv

end MarkedClawPage
end Paper2
