module

public import Paper2.ExtKNTW18.Society
import GraphMinor.GM09.Basic

@[expose] public section

namespace Paper2.ExtKNTW18

open Set Graph GraphMinor.GM06 GraphMinor.GM09

variable {V E : Type} {S A : Society V E} {B : Graph V E} {Z : Set V}

/-- Deleted vertices with a neighbour on the region's side of the
separation, outside the separating boundary. -/
def regionInteriorAttachments (S : Society V E) (A B : Graph V E) (Z : Set V) : Set V :=
  {z ∈ Z | ∃ v ∈ V(A) \ V(B), S.G.Adj v z}

/-- The connectivity of a region towards its boundary and its interface,
with the cost charged only to deleted vertices adjacent to its interior. -/
theorem region_connected_of_few_attachments {q k a : ℕ}
    (hc : S.IsKConnected q) (hZ : Z ⊆ V(S.G)) (hk : k + a ≤ q)
    (hregion : IsGraphSeparation (deleteVertices S.G Z) A.G B)
    (hfront : V(A.G) ∩ (V(B) ∪ S.Ω.bar) ⊆ A.Ω.bar)
    (hattach : (regionInteriorAttachments S A.G B Z).ncard ≤ a) :
    A.IsKConnected k := by
  intro j hj L R hr
  let X := regionInteriorAttachments S A.G B Z
  have hXZ : X ⊆ Z := fun _ hv => hv.1
  let Right := (V(R) ∪ V(B)) ∪ Z
  have hA : A.G ≤ S.G := hregion.1.trans (deleteVertices_le _ _)
  have hB : B ≤ S.G := hregion.2.1.trans (deleteVertices_le _ _)
  have hLR := hr.1.1
  have hLeft : V(L) ∪ X ⊆ V(S.G) :=
    union_subset ((hLR.1.trans hA).vertexSet_mono) (hXZ.trans hZ)
  have hRight : Right ⊆ V(S.G) :=
    union_subset (union_subset ((hLR.2.1.trans hA).vertexSet_mono) hB.vertexSet_mono) hZ
  have hcover : V(L) ∪ Right = V(S.G) := by
    calc
      V(L) ∪ Right = ((V(L) ∪ V(R)) ∪ V(B)) ∪ Z := by simp only [Right, union_assoc]
      _ = V(S.G) := by
        rw [hLR.2.2.1, hregion.2.2.1]
        change (V(S.G) \ Z) ∪ Z = V(S.G)
        rw [sdiff_union_self]
        exact union_eq_left.mpr hZ
  have hfrontR {v : V} (hv : v ∈ V(A.G)) (hb : v ∈ V(B) ∪ S.Ω.bar) : v ∈ V(R) :=
    hr.1.2 (hfront ⟨hv, hb⟩)
  have hbar : S.Ω.bar ⊆ Right := by
    intro v hv
    have hm : v ∈ V(L) ∪ Right := hcover.symm ▸ S.bar_subset hv
    exact hm.elim (fun h => Or.inl (Or.inl (hfrontR (hLR.1.vertexSet_mono h) (Or.inr hv)))) id
  have toLeft {f : E} {u v : V} (hl : S.G.IsLink f u v) (hu : u ∉ Right) :
      u ∈ V(L) ∧ v ∈ V(L) ∪ X := by
    have huL : u ∈ V(L) :=
      (show u ∈ V(L) ∪ Right from hcover.symm ▸ hl.left_mem).resolve_right hu
    have huZ : u ∉ Z := fun h => hu (Or.inr h)
    have huB : u ∉ V(B) := fun h => hu (Or.inl (Or.inr h))
    refine ⟨huL, ?_⟩
    by_cases hvZ : v ∈ Z
    · exact Or.inr ⟨hvZ, u, ⟨hLR.1.vertexSet_mono huL, huB⟩, ⟨f, hl⟩⟩
    · have hlink : (deleteVertices S.G Z).IsLink f u v :=
        (deleteVertices_isLink _ _).mpr ⟨hl, huZ, hvZ⟩
      have hfA : f ∈ E(A.G) :=
        (show f ∈ E(A.G) ∪ E(B) from hregion.2.2.2.1.symm ▸ hlink.edge_mem).resolve_right
          (fun he => huB ((hregion.2.1.isLink_iff he).mpr hlink).left_mem)
      have hlinkA : A.G.IsLink f u v := (hregion.1.isLink_iff hfA).mpr hlink
      have hfL : f ∈ E(L) :=
        (show f ∈ E(L) ∪ E(R) from hLR.2.2.2.1.symm ▸ hfA).resolve_right
          (fun he => hu (Or.inl (Or.inl ((hLR.2.1.isLink_iff he).mpr hlinkA).left_mem)))
      exact Or.inl ((hLR.1.isLink_iff hfL).mpr hlinkA).right_mem
  let L₀ := S.G.induce (V(L) ∪ X)
  let R' := S.G.induce Right
  let L' := L₀.deleteEdges E(R')
  have hL₀ : L₀ ≤ S.G := induce_le hLeft
  have hR' : R' ≤ S.G := induce_le hRight
  have hE : E(L₀) ∪ E(R') = E(S.G) := by
    refine (union_subset hL₀.edgeSet_mono hR'.edgeSet_mono).antisymm ?_
    intro f hf
    obtain ⟨u, v, hl⟩ := S.G.exists_isLink_of_mem_edgeSet hf
    by_cases hu : u ∈ Right
    · by_cases hv : v ∈ Right
      · exact Or.inr ⟨u, v, hl, hu, hv⟩
      · obtain ⟨hv, hu⟩ := toLeft hl.symm hv
        exact Or.inl ⟨u, v, hl, hu, Or.inl hv⟩
    · obtain ⟨hu, hv⟩ := toLeft hl hu
      exact Or.inl ⟨u, v, hl, Or.inl hu, hv⟩
  have hMeet : V(L') ∩ V(R') ⊆ (V(L) ∩ V(R)) ∪ X := by
    rintro v ⟨hvL | hvX, hvR⟩
    · rcases hvR with (hvR | hvB) | hvZ
      · exact Or.inl ⟨hvL, hvR⟩
      · exact Or.inl ⟨hvL, hfrontR (hLR.1.vertexSet_mono hvL) (Or.inl hvB)⟩
      · exact ((hregion.1.vertexSet_mono (hLR.1.vertexSet_mono hvL)).2 hvZ).elim
    · exact Or.inr hvX
  have horder : (V(L') ∩ V(R')).ncard ≤ j + a := by
    have hfinite : ((V(L) ∩ V(R)) ∪ X).Finite := S.finite_V.subset (union_subset
      (inter_subset_left.trans (hLR.1.trans hA).vertexSet_mono) (hXZ.trans hZ))
    exact (ncard_le_ncard hMeet hfinite).trans
      ((ncard_union_le _ _).trans (Nat.add_le_add hr.2.1 hattach))
  have hRproper : V(R') ≠ V(S.G) := by
    have hnot : ¬ V(A.G) ⊆ V(R) :=
      fun hs => hr.2.2 (hLR.2.1.vertexSet_mono.antisymm hs)
    obtain ⟨v, hv, hnv⟩ := not_subset.mp hnot
    intro he
    have hvR : v ∈ V(R') := he.symm ▸ hA.vertexSet_mono hv
    change v ∈ Right at hvR
    rcases hvR with (hvR | hvB) | hvZ
    · exact hnv hvR
    · exact hnv (hfrontR hv (Or.inl hvB))
    · exact (hregion.1.vertexSet_mono hv).2 hvZ
  apply hc (j + a) (by omega) L' R'
  refine ⟨⟨⟨deleteEdges_le.trans hL₀, hR', ?_, ?_, disjoint_sdiff_left⟩, hbar⟩, horder, hRproper⟩
  · change (V(L) ∪ X) ∪ Right = V(S.G)
    rw [union_right_comm, hcover]
    exact union_eq_left.mpr (hXZ.trans hZ)
  · change (E(L₀) \ E(R')) ∪ E(R') = E(S.G)
    rwa [sdiff_union_self]

end Paper2.ExtKNTW18
