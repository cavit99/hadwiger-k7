module

public import Paper2.Surfaces.Drawings
public import Paper2.Elementary

/-! Finite closed-cell covers and the connected graph patches that they
induce. The approximation applies to vertex discs and edge arcs alike. -/

@[expose] public section

namespace Paper2.Surfaces

open Set SimpleGraph

/-- The incidence information used when approximating a compact connected
subset by the mesh cells it meets. -/
structure ClosedMesh {X I V : Type} [TopologicalSpace X] (G : SimpleGraph V) where
  carrier : I → Set X
  vertices : I → Set V
  closed : ∀ i, IsClosed (carrier i)
  connected : ∀ i, (G.induce (vertices i)).Connected
  common_vertex : ∀ i j, (carrier i ∩ carrier j).Nonempty →
    (vertices i ∩ vertices j).Nonempty

namespace ClosedMesh

variable {X I V : Type} [TopologicalSpace X] {G : SimpleGraph V}
    (M : ClosedMesh (X := X) (I := I) G)

/-- The mesh vertices in the closed cells meeting the test set. -/
def patch (B : Set X) : Set V :=
  {v | ∃ i, (B ∩ M.carrier i).Nonempty ∧ v ∈ M.vertices i}

private theorem cell_chain [Finite I] {B : Set X}
    (hB : IsPreconnected B) (hcover : B ⊆ ⋃ i, M.carrier i) {i j : I}
    (hi : (B ∩ M.carrier i).Nonempty) (hj : (B ∩ M.carrier j).Nonempty) :
    Relation.ReflTransGen (fun a b => (B ∩ (M.carrier a ∩ M.carrier b)).Nonempty) i j := by
  classical
  by_contra hn
  let A : Set I := {k | Relation.ReflTransGen
    (fun a b => (B ∩ (M.carrier a ∩ M.carrier b)).Nonempty) i k}
  let L := ⋃ k ∈ A, M.carrier k
  let R := ⋃ k ∈ Aᶜ, M.carrier k
  have hL : IsClosed L := A.toFinite.isClosed_biUnion fun k _ => M.closed k
  have hR : IsClosed R := Aᶜ.toFinite.isClosed_biUnion fun k _ => M.closed k
  have hu : B ⊆ L ∪ R := by
    intro x hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hcover hx)
    by_cases ha : k ∈ A
    · exact Or.inl (mem_iUnion₂_of_mem ha hk)
    · exact Or.inr (mem_iUnion₂_of_mem ha hk)
  have hiL : (B ∩ L).Nonempty := by
    obtain ⟨x, hx, hxi⟩ := hi
    exact ⟨x, hx, mem_iUnion₂_of_mem Relation.ReflTransGen.refl hxi⟩
  have hjR : (B ∩ R).Nonempty := by
    obtain ⟨x, hx, hxj⟩ := hj
    exact ⟨x, hx, mem_iUnion₂_of_mem hn hxj⟩
  obtain ⟨x, hxB, hxL, hxR⟩ := isPreconnected_closed_iff.mp hB L R hL hR hu hiL hjR
  obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp hxL
  obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.mp hxR
  exact hb (ha.tail ⟨x, hxB, hxa, hxb⟩)

private theorem reach_on_cells {B : Set X} {i j : I}
    (h : Relation.ReflTransGen (fun a b => (B ∩ (M.carrier a ∩ M.carrier b)).Nonempty) i j)
    (hi : (B ∩ M.carrier i).Nonempty) (hj : (B ∩ M.carrier j).Nonempty)
    {u v : V} (hu : u ∈ M.vertices i) (hv : v ∈ M.vertices j) :
    (G.induce (M.patch B)).Reachable ⟨u, i, hi, hu⟩ ⟨v, j, hj, hv⟩ := by
  have step (k : I) (hk : (B ∩ M.carrier k).Nonempty) (a b : M.vertices k) :
      (G.induce (M.patch B)).Reachable ⟨a.val, k, hk, a.property⟩ ⟨b.val, k, hk, b.property⟩ := by
    let f : G.induce (M.vertices k) →g G.induce (M.patch B) :=
      ⟨fun x => ⟨x.val, k, hk, x.property⟩, fun h => h⟩
    exact ((M.connected k).preconnected a b).map f
  induction h generalizing v with
  | refl => exact step i hi ⟨u, hu⟩ ⟨v, hv⟩
  | @tail k l _ hkl ih =>
    obtain ⟨x, hxB, hxk, hxl⟩ := hkl
    obtain ⟨w, hwk, hwl⟩ := M.common_vertex k l ⟨x, hxk, hxl⟩
    exact (ih ⟨x, hxB, hxk⟩ hwk).trans (step l hj ⟨w, hwl⟩ ⟨v, hv⟩)

/-- A connected set covered by the finite mesh has a connected patch. -/
theorem patch_connected [Finite I] {B : Set X} (hB : IsConnected B)
    (hcover : B ⊆ ⋃ i, M.carrier i) : (G.induce (M.patch B)).Connected := by
  have hnonempty : Nonempty (M.patch B) := by
    obtain ⟨x, hx⟩ := hB.nonempty
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hx)
    obtain ⟨v⟩ := (M.connected i).nonempty
    exact ⟨v.val, i, ⟨x, hx, hi⟩, v.property⟩
  refine ⟨?_⟩
  rintro ⟨u, i, hi, hu⟩ ⟨v, j, hj, hv⟩
  exact M.reach_on_cells (M.cell_chain hB.isPreconnected hcover hi hj) hi hj hu hv

/-- Disjoint cell supports give disjoint sets of owned graph vertices
provided every vertex belongs to all the carriers of its incident cells. -/
theorem patch_disjoint {B C : Set X} (pt : V → X)
    (hpt : ∀ i v, v ∈ M.vertices i → pt v ∈ M.carrier i)
    (hclear : ∀ i j, (B ∩ M.carrier i).Nonempty → (C ∩ M.carrier j).Nonempty →
      Disjoint (M.carrier i) (M.carrier j)) :
    Disjoint (M.patch B) (M.patch C) := by
  refine Set.disjoint_left.mpr ?_
  rintro v ⟨i, hi, hvi⟩ ⟨j, hj, hvj⟩
  exact Set.disjoint_left.mp (hclear i j hi hj) (hpt i v hvi) (hpt j v hvj)

end ClosedMesh

end Paper2.Surfaces
