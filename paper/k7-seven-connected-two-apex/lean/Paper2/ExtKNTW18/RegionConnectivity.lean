module

public import Paper2.ExtKNTW18.Society
import Paper2.ExtKNTW18.RuralLift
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

/-- An exterior linkage which preserves alternating boundary order lifts
each cross of a region to a cross in the ambient society. -/
theorem cross_lifts_along_disjoint_boundary_paths {U : Society V E} (hG : A.G ≤ U.G)
    (f : V → V) (R : V → Graph V E)
    (hbar : ∀ v ∈ A.Ω.bar, f v ∈ U.Ω.bar)
    (horder : ∀ a b c d, A.Ω.Crosses a b c d → U.Ω.Crosses (f a) (f b) (f c) (f d))
    (hR : ∀ v ∈ A.Ω.bar, IsGraphPathWithEnds U.G (R v) v (f v))
    (hmeet : ∀ v ∈ A.Ω.bar, V(R v) ∩ V(A.G) ⊆ {v})
    (hdis : A.Ω.bar.Pairwise fun i j => Disjoint V(R i) V(R j))
    {P Q : Graph V E} (hcross : A.IsCross P Q) : ∃ C D, U.IsCross C D := by
  obtain ⟨hPQ, a, b, c, d, hP, hQ, hcross⟩ := hcross
  have extend {P : Graph V E} {a b : V} (hP : A.IsOmegaPathWithEnds P a b) :
      ∃ C, U.IsOmegaPathWithEnds C (f a) (f b) ∧ V(C) = (V(R a) ∪ V(P)) ∪ V(R b) := by
    have ha := hP.2.2.1
    have hb := hP.2.2.2
    have meet {v : V} (hv : v ∈ A.Ω.bar) (hvP : v ∈ V(P)) : V(R v) ∩ V(P) = {v} := by
      apply Subset.antisymm (fun _ hw => hmeet v hv ⟨hw.1, hP.1.le.vertexSet_mono hw.2⟩)
      exact singleton_subset_iff.mpr ⟨(hR v hv).left_mem, hvP⟩
    let C₀ := subgraphUnion U.G (R a) P
    have hV₀ : V(C₀) = V(R a) ∪ V(P) := vertexSet_subgraphUnion _ _ _
    have hC₀ : IsGraphPathWithEnds U.G C₀ (f a) b :=
      (hR a ha).symm.subgraphUnion (hP.1.mono hG) (meet ha hP.1.left_mem)
    have hmeet' : V(C₀) ∩ V(R b) = {b} := by
      rw [hV₀, union_inter_distrib_right, (hdis ha hb hP.2.1).inter_eq, empty_union, inter_comm]
      exact meet hb hP.1.right_mem
    let C := subgraphUnion U.G C₀ (R b)
    have hC : IsGraphPathWithEnds U.G C (f a) (f b) := hC₀.subgraphUnion (hR b hb) hmeet'
    refine ⟨C, ⟨hC, ?_, hbar _ ha, hbar _ hb⟩, ?_⟩
    · intro he
      exact Set.disjoint_left.mp (hdis ha hb hP.2.1) (hR a ha).right_mem
        (he.symm ▸ (hR b hb).right_mem)
    · change V(subgraphUnion U.G C₀ (R b)) = _
      rw [vertexSet_subgraphUnion, hV₀]
  obtain ⟨C, hC, hVC⟩ := extend hP
  obtain ⟨D, hD, hVD⟩ := extend hQ
  have hneq {x y : V} (hx : x ∈ V(P)) (hy : y ∈ V(Q)) : x ≠ y :=
    fun he => Set.disjoint_left.mp hPQ hx (he.symm ▸ hy)
  have hleft {x : V} (hx : x ∈ A.Ω.bar) (hxP : x ∈ V(P)) : Disjoint V(R x) V(Q) := by
    apply Set.disjoint_left.mpr
    intro w hwR hwQ
    have he : w = x := hmeet _ hx ⟨hwR, hQ.1.le.vertexSet_mono hwQ⟩
    exact Set.disjoint_left.mp hPQ hxP (he ▸ hwQ)
  have hright {x : V} (hx : x ∈ A.Ω.bar) (hxQ : x ∈ V(Q)) : Disjoint V(P) V(R x) := by
    apply Set.disjoint_left.mpr
    intro w hwP hwR
    have he : w = x := hmeet _ hx ⟨hwR, hP.1.le.vertexSet_mono hwP⟩
    exact Set.disjoint_left.mp hPQ (he ▸ hwP) hxQ
  have mixed {x y : V} (hx : x ∈ A.Ω.bar) (hy : y ∈ A.Ω.bar)
      (hxP : x ∈ V(P)) (hyQ : y ∈ V(Q)) : Disjoint V(R x) V(R y) :=
    hdis hx hy (hneq hxP hyQ)
  have hab := hP.2.2
  have hcd := hQ.2.2
  have hPair : Disjoint V(C) V(D) := by
    rw [hVC, hVD, disjoint_union_left, disjoint_union_left]
    refine ⟨⟨disjoint_union_right.mpr ⟨disjoint_union_right.mpr
      ⟨mixed hab.1 hcd.1 hP.1.left_mem hQ.1.left_mem, hleft hab.1 hP.1.left_mem⟩,
      mixed hab.1 hcd.2 hP.1.left_mem hQ.1.right_mem⟩,
      disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨hright hcd.1 hQ.1.left_mem, hPQ⟩,
        hright hcd.2 hQ.1.right_mem⟩⟩,
      disjoint_union_right.mpr ⟨disjoint_union_right.mpr
        ⟨mixed hab.2 hcd.1 hP.1.right_mem hQ.1.left_mem, hleft hab.2 hP.1.right_mem⟩,
        mixed hab.2 hcd.2 hP.1.right_mem hQ.1.right_mem⟩⟩
  exact ⟨C, D, hPair, f a, f b, f c, f d, hC, hD, horder _ _ _ _ hcross⟩

/-- With at most one attachment to the deleted set, a region has a
rural drawing if its boundary order admits a cross-preserving linkage
into the cross-free ambient society. -/
theorem rural_region_of_one_attachment_and_boundary_linkage {U : Society V E}
    (hc : S.IsKConnected 6) (hZ : Z ⊆ V(S.G)) (hU : U.G = deleteVertices S.G Z)
    (hregion : IsGraphSeparation U.G A.G B)
    (hfront : V(A.G) ∩ (V(B) ∪ S.Ω.bar) ⊆ A.Ω.bar)
    (hattach : (regionInteriorAttachments S A.G B Z).ncard ≤ 1)
    (hnc : ¬ ∃ P Q, U.IsCross P Q)
    (f : V → V) (R : V → Graph V E)
    (hbar : ∀ v ∈ A.Ω.bar, f v ∈ U.Ω.bar)
    (horder : ∀ a b c d, A.Ω.Crosses a b c d → U.Ω.Crosses (f a) (f b) (f c) (f d))
    (hR : ∀ v ∈ A.Ω.bar, IsGraphPathWithEnds U.G (R v) v (f v))
    (hmeet : ∀ v ∈ A.Ω.bar, V(R v) ∩ V(A.G) ⊆ {v})
    (hdis : A.Ω.bar.Pairwise fun i j => Disjoint V(R i) V(R j)) :
    A.IsRuralSociety := by
  have hlocal : A.IsKConnected 5 :=
    region_connected_of_few_attachments hc hZ (by decide) (hU ▸ hregion) hfront hattach
  apply rural_of_no_cross (fun j hj => hlocal j (by omega))
  rintro ⟨P, Q, hPQ⟩
  exact hnc (cross_lifts_along_disjoint_boundary_paths hregion.1 f R hbar horder hR hmeet hdis hPQ)

end Paper2.ExtKNTW18
