module

public import Paper2.ExtKNTW18.Society
public import Paper2.ExtKNTW18.BumpRegions
import Paper2.ExtKNTW18.RuralLift
import GraphMinor.GM09.Basic
import GraphMinor.GM09.Section2c
import GraphMinor.GM09.Section2d
import GraphMinor.GM09.Section8
import GraphMinor.GM09.Section9
import GraphMinor.GM09.Section10e

import GraphMinor.GM09.Section3a

import GraphMinor.GM09.Section3c

import GraphMinor.GM09.Section6

import GraphMinor.GM09.Restriction

import GraphMinor.GM11.Walks
import Mathlib.Combinatorics.Pigeonhole
import GraphMinor.GM14.AnnulusRural

import Paper2.ExtKNTW18.WindmillPlacement

@[expose] public section

namespace Paper2.ExtKNTW18

open Set Graph GraphMinor.Surface GraphMinor.GM06 GraphMinor.GM09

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

/-- With at most two attachments to the deleted set, a region has a
rural drawing if its boundary order admits a cross-preserving linkage
into the cross-free ambient society. -/
theorem rural_region_of_two_attachments_and_boundary_linkage {U : Society V E}
    (hc : S.IsKConnected 6) (hZ : Z ⊆ V(S.G)) (hU : U.G = deleteVertices S.G Z)
    (hregion : IsGraphSeparation U.G A.G B)
    (hfront : V(A.G) ∩ (V(B) ∪ S.Ω.bar) ⊆ A.Ω.bar)
    (hattach : (regionInteriorAttachments S A.G B Z).ncard ≤ 2)
    (hnc : ¬ ∃ P Q, U.IsCross P Q)
    (f : V → V) (R : V → Graph V E)
    (hbar : ∀ v ∈ A.Ω.bar, f v ∈ U.Ω.bar)
    (horder : ∀ a b c d, A.Ω.Crosses a b c d → U.Ω.Crosses (f a) (f b) (f c) (f d))
    (hR : ∀ v ∈ A.Ω.bar, IsGraphPathWithEnds U.G (R v) v (f v))
    (hmeet : ∀ v ∈ A.Ω.bar, V(R v) ∩ V(A.G) ⊆ {v})
    (hdis : A.Ω.bar.Pairwise fun i j => Disjoint V(R i) V(R j)) :
    A.IsRuralSociety := by
  have hlocal : A.IsKConnected 4 :=
    region_connected_of_few_attachments hc hZ (by decide) (hU ▸ hregion) hfront hattach
  apply rural_of_no_cross hlocal
  rintro ⟨P, Q, hPQ⟩
  exact hnc (cross_lifts_along_disjoint_boundary_paths hregion.1 f R hbar horder hR hmeet hdis hPQ)

/-- A cross-preserving exterior linkage also gives rurality in the
one-attachment case. -/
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
    (hdis : A.Ω.bar.Pairwise fun i j => Disjoint V(R i) V(R j)) : A.IsRuralSociety :=
  rural_region_of_two_attachments_and_boundary_linkage hc hZ hU hregion hfront
    (hattach.trans (by decide)) hnc f R hbar horder hR hmeet hdis

/-- An order-minimum separation between (X) and (Y) links every
interface vertex to (Y). Original boundary vertices in the region can
be kept as singleton paths in the same disjoint linkage. -/
theorem exterior_linkage_of_minimum_separation {U : Society V E} {G H : Graph V E}
    {X Y : Set V} (hsep : IsGraphSeparation U.G G H)
    (hX : X ⊆ V(G)) (hY : Y ⊆ V(H)) (hYbar : Y ⊆ U.Ω.bar)
    (hmin : ∀ G' H', IsGraphSeparation U.G G' H' → X ⊆ V(G') → Y ⊆ V(H') →
      (V(G) ∩ V(H)).ncard ≤ (V(G') ∩ V(H')).ncard) :
    ∃ (f : V → V) (R : V → Graph V E),
      (∀ v ∈ V(G) ∩ (V(H) ∪ U.Ω.bar), f v ∈ U.Ω.bar ∧
        IsGraphPathWithEnds U.G (R v) v (f v) ∧ V(R v) ∩ V(G) = {v}) ∧
      (V(G) ∩ (V(H) ∪ U.Ω.bar)).Pairwise (fun i j => Disjoint V(R i) V(R j)) := by
  classical
  let K := V(G) ∩ V(H)
  let k := K.ncard
  let : Finite V(U.G) := U.finite_V.to_subtype
  have hKG : K ⊆ V(U.G) := inter_subset_left.trans hsep.1.vertexSet_mono
  obtain ⟨P, hPdis, hP⟩ : ∃ P : Fin k → Graph V E,
      Pairwise (fun i j => Disjoint V(P i) V(P j)) ∧
      ∀ i, IsFromToPath U.G (P i) X Y := by
    rcases exists_fromToPaths_or_graphSeparation (hX.trans hsep.1.vertexSet_mono)
      (hY.trans hsep.2.1.vertexSet_mono) k with hp | ⟨G', H', hs, _, hg, hh, hlt⟩
    · exact hp
    · exact (not_lt_of_ge (hmin _ _ hs hg hh) hlt).elim
  have suffix (i : Fin k) : ∃ z ∈ K, ∃ y ∈ Y, ∃ Q,
      Q ≤ P i ∧ IsGraphPathWithEnds U.G Q z y ∧ V(Q) ∩ V(G) = {z} := by
    obtain ⟨x, y, hxy⟩ := hP i
    obtain ⟨z, hz, Q, hQP, hQ, hcut, _⟩ :=
      hxy.1.exists_last_hit ⟨x, hxy.1.left_mem, hX hxy.left_mem_X⟩
    have hQU : IsGraphPathWithEnds U.G Q z y := hQ.mono hxy.1.le
    obtain ⟨w, hw, hwK⟩ :=
      exists_mem_inter_of_isGraphPathWithEnds hsep hQU hz.2 (hY hxy.right_mem_Y)
    have he : w = z := mem_singleton_iff.mp (hcut ▸ And.intro hw hwK.1)
    exact ⟨z, he ▸ hwK, y, hxy.right_mem_Y, Q, hQP, hQU, hcut⟩
  choose z hz y hy Q hQP hQ hcut using suffix
  have hzInj : Function.Injective z := by
    intro i j he
    by_contra hn
    exact Set.disjoint_left.mp (hPdis hn) (hQP i |>.vertexSet_mono (hQ i).left_mem)
      (he.symm ▸ (hQP j).vertexSet_mono (hQ j).left_mem)
  have hrange : range z = K := by
    apply eq_of_subset_of_ncard_le (range_subset_iff.mpr hz) _ (U.finite_V.subset hKG)
    rw [ncard_range_of_injective hzInj, Nat.card_fin]
  let idx (v : V) (hv : v ∈ K) := (show v ∈ range z from hrange.symm ▸ hv).choose
  have hidx (v : V) (hv : v ∈ K) : z (idx v hv) = v :=
    (show v ∈ range z from hrange.symm ▸ hv).choose_spec
  let D := V(G) ∩ (V(H) ∪ U.Ω.bar)
  let R (v : V) := if hv : v ∈ D ∧ v ∈ U.Ω.bar then
      walkSubgraph (GraphWalk.nil (U.bar_subset hv.2))
    else if hv : v ∈ K then Q (idx v hv) else G
  let f (v : V) := if v ∈ U.Ω.bar then v
    else if hv : v ∈ K then y (idx v hv) else v
  have hsingle {v : V} (hv : v ∈ D) (hvb : v ∈ U.Ω.bar) : V(R v) = {v} := by
    simp [R, hv, hvb, vertexSet_walkSubgraph, GraphWalk.support]
  have hlong {v : V} (hvb : v ∉ U.Ω.bar) (hv : v ∈ K) : R v = Q (idx v hv) := by
    simp [R, hvb, hv]
  have hinfo {v : V} (hv : v ∈ D) :
      f v ∈ U.Ω.bar ∧ IsGraphPathWithEnds U.G (R v) v (f v) ∧ V(R v) ∩ V(G) = {v} := by
    by_cases hvb : v ∈ U.Ω.bar
    · have hf : f v = v := ite_eq_left hvb
      refine ⟨hf.symm ▸ hvb, ?_, ?_⟩
      · rw [hf]
        simpa only [R, dite_eq_left (And.intro hv hvb)] using
          (isGraphPathWithEnds_walkSubgraph (W := GraphWalk.nil (U.bar_subset hvb))
            (List.nodup_singleton v))
      · rw [hsingle hv hvb]
        exact inter_eq_left.mpr (singleton_subset_iff.mpr hv.1)
    · have hvK : v ∈ K := ⟨hv.1, hv.2.resolve_right hvb⟩
      have hf : f v = y (idx v hvK) := by simp [f, hvb, hvK]
      rw [hf, hlong hvb hvK]
      refine ⟨hYbar (hy _), ?_, (hcut _).trans (congrArg singleton (hidx v hvK))⟩
      let i := idx v hvK
      exact (congrArg (fun p => IsGraphPathWithEnds U.G (Q i) p (y i)) (hidx v hvK)).mp (hQ i)
  refine ⟨f, R, fun _ hv => hinfo hv, ?_⟩
  intro v hv w hw hne
  have singleton_disj {v w : V} (hv : v ∈ D) (hw : w ∈ D) (hvb : v ∈ U.Ω.bar)
      (hne : v ≠ w) : Disjoint V(R v) V(R w) := by
    rw [hsingle hv hvb, disjoint_singleton_left]
    intro hin
    exact hne (mem_singleton_iff.mp ((hinfo hw).2.2 ▸ And.intro hin hv.1))
  by_cases hvb : v ∈ U.Ω.bar
  · exact singleton_disj hv hw hvb hne
  by_cases hwb : w ∈ U.Ω.bar
  · exact (singleton_disj hw hv hwb hne.symm).symm
  have hvK : v ∈ K := ⟨hv.1, hv.2.resolve_right hvb⟩
  have hwK : w ∈ K := ⟨hw.1, hw.2.resolve_right hwb⟩
  rw [hlong hvb hvK, hlong hwb hwK]
  apply (hPdis (show idx v hvK ≠ idx w hwK from ?_)).mono
    (hQP _).vertexSet_mono (hQP _).vertexSet_mono
  intro he
  exact hne ((hidx v hvK).symm.trans ((congrArg z he).trans (hidx w hwK)))

/-- A finite set linked injectively to a cyclic boundary inherits its clockwise order. -/
theorem exists_boundary_pullback (Ω : CyclicPerm V) {D : Set V} (hf : D.Finite)
    (f : V → V) (hfinj : InjOn f D) (hmap : MapsTo f D Ω.bar) :
    ∃ Ω' : CyclicPerm V, Ω'.bar = D ∧
      ∀ L, (∀ x ∈ L, x ∈ D) → (Ω'.IsClockwiseSeq L ↔ Ω.IsClockwiseSeq (L.map f)) := by
  classical
  let Y := f '' D
  have hY : Y ⊆ Ω.bar := image_subset_iff.mpr hmap
  let Ψ := Ω.restrict Y hY
  have hΨ : Ψ.bar = Y := Ω.restrict_bar hY
  have hbij : BijOn f D Ψ.bar := hΨ.symm ▸ ⟨mapsTo_image _ _, hfinj, surjOn_image _ _⟩
  let e := hbij.equiv
  let next (x : V) := if hx : x ∈ D then
    (e.symm ⟨Ψ (f x), Ψ.bijOn.mapsTo (hbij.mapsTo hx)⟩).val else x
  have hnext {x : V} (hx : x ∈ D) : next x ∈ D := by
    rw [show next x = _ from dite_eq_left hx]
    exact Subtype.property _
  have hcomm {x : V} (hx : x ∈ D) : f (next x) = Ψ (f x) := by
    rw [show next x = _ from dite_eq_left hx]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨Ψ (f x), Ψ.bijOn.mapsTo (hbij.mapsTo hx)⟩)
  have hiter (n : ℕ) {x : V} (hx : x ∈ D) :
      (next^[n]) x ∈ D ∧ f ((next^[n]) x) = (Ψ.toFun^[n]) (f x) := by
    induction n with
    | zero => exact ⟨hx, rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hcomm ih.1, ih.2]
      exact ⟨hnext ih.1, rfl⟩
  have hnextbij : BijOn next D D := by
    refine ⟨fun _ hx => hnext hx, ?_, ?_⟩
    · intro x hx y hy hxy
      apply hfinj hx hy
      apply Ψ.bijOn.injOn (hbij.mapsTo hx) (hbij.mapsTo hy)
      rw [← hcomm hx, ← hcomm hy, hxy]
    · intro y hy
      obtain ⟨q, hq, he⟩ := Ψ.bijOn.surjOn (hbij.mapsTo hy)
      obtain ⟨x, hx, hxq⟩ := hbij.surjOn hq
      exact ⟨x, hx, hfinj (hnext hx) hy ((hcomm hx).trans (hxq ▸ he))⟩
  let Ω' : CyclicPerm V :=
    ⟨D, next, hf, hnextbij, fun x hx y hy => by
      obtain ⟨n, hn⟩ := Ψ.single_orbit _ (hbij.mapsTo hx) _ (hbij.mapsTo hy)
      exact ⟨n, hfinj (hiter n hx).1 hy ((hiter n hx).2.trans hn)⟩⟩
  refine ⟨Ω', rfl, fun L hLbar => ?_⟩
  have hmapL (x : V) (hx : x ∈ L.map f) : x ∈ Ψ.bar := by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    exact hbij.mapsTo (hLbar _ hv)
  refine Iff.trans ?_ ((Ω.isRestriction_restrict hY).isClockwiseSeq_iff.trans (and_iff_right hmapL))
  constructor
  · intro hL
    refine ⟨List.pairwise_map.mpr
      (hL.1.imp_of_mem fun hx hy hne he => hne (hfinj (hLbar _ hx) (hLbar _ hy) he)), hmapL, ?_⟩
    intro i hi
    simp only [List.length_map] at hi
    have hxi := hLbar _ (List.getElem_mem hi)
    obtain ⟨n, hn, hval, hmem, hav⟩ := hL.2.2 i hi
    simp only [List.length_map, List.getElem_map]
    refine ⟨n, hn, (hiter n hxi).2.symm.trans (congrArg f hval), List.mem_map_of_mem hmem, ?_⟩
    intro j hj hjn hhit
    obtain ⟨v, hv, he⟩ := List.mem_map.mp hhit
    have he' : v = (next^[j]) L[i] :=
      hfinj (hLbar _ hv) (hiter j hxi).1 (he.trans (hiter j hxi).2.symm)
    exact hav j hj hjn (he' ▸ hv)
  · intro hL
    refine ⟨(List.pairwise_map.mp hL.1).imp (fun hne he => hne (congrArg f he)), hLbar, ?_⟩
    intro i hi
    have hi' : i < (L.map f).length := by simpa using hi
    have hxi := hLbar _ (List.getElem_mem hi)
    obtain ⟨n, hn, hval, hmem, hav⟩ := hL.2.2 i hi'
    simp only [List.length_map, List.getElem_map] at hval hmem
    refine ⟨n, hn, ?_, List.getElem_mem _, fun j hj hjn hhit => ?_⟩
    · exact hfinj (hiter n hxi).1 (hLbar _ (List.getElem_mem _)) ((hiter n hxi).2.trans hval)
    · apply hav j hj hjn
      rw [List.getElem_map, ← (hiter j hxi).2]
      exact List.mem_map_of_mem hhit

/-- A region behind a minimum-order separation of a cross-free society
has a rural drawing when at most two deleted vertices attach to its
strict interior. The drawing includes the full interface on its boundary. -/
theorem rural_region_of_minimum_separation_and_two_attachments {U : Society V E}
    {G H : Graph V E} {X Y : Set V} (hc : S.IsKConnected 6)
    (hZ : Z ⊆ V(S.G)) (hU : U.G = deleteVertices S.G Z)
    (hΩ : S.Ω.bar \ Z = U.Ω.bar) (hsep : IsGraphSeparation U.G G H)
    (hX : X ⊆ V(G)) (hY : Y ⊆ V(H)) (hYbar : Y ⊆ U.Ω.bar)
    (hmin : ∀ G' H', IsGraphSeparation U.G G' H' → X ⊆ V(G') → Y ⊆ V(H') →
      (V(G) ∩ V(H)).ncard ≤ (V(G') ∩ V(H')).ncard)
    (hattach : (regionInteriorAttachments S G H Z).ncard ≤ 2)
    (hnc : ¬ ∃ P Q, U.IsCross P Q) :
    ∃ A : Society V E, A.G = G ∧ A.Ω.bar = V(G) ∩ (V(H) ∪ U.Ω.bar) ∧ A.IsRuralSociety := by
  let D := V(G) ∩ (V(H) ∪ U.Ω.bar)
  obtain ⟨f, R, hR, hdis⟩ := exterior_linkage_of_minimum_separation hsep hX hY hYbar hmin
  have hinj : InjOn f D := by
    intro x hx y hy he
    by_contra hn
    exact Set.disjoint_left.mp (hdis hx hy hn) (hR _ hx).2.1.right_mem
      (he.symm ▸ (hR _ hy).2.1.right_mem)
  obtain ⟨Ω', hΩ', hord⟩ := exists_boundary_pullback U.Ω
    (U.finite_V.subset (inter_subset_left.trans hsep.1.vertexSet_mono)) f hinj (fun v hv => (hR v hv).1)
  let A : Society V E := ⟨G, Ω', U.finite_V.subset hsep.1.vertexSet_mono,
    U.finite_E.subset hsep.1.edgeSet_mono, hΩ'.symm ▸ inter_subset_left⟩
  have hlocalBar : A.Ω.bar = D := hΩ'
  have hloc {v : V} (hv : v ∈ A.Ω.bar) : v ∈ D := hlocalBar ▸ hv
  have hfront : V(A.G) ∩ (V(H) ∪ S.Ω.bar) ⊆ A.Ω.bar := by
    rw [hlocalBar]
    rintro v ⟨hv, hvH | hvbar⟩
    · exact ⟨hv, Or.inl hvH⟩
    · have hvZ : v ∉ Z := (hU ▸ hsep.1.vertexSet_mono hv : v ∈ V(deleteVertices S.G Z)).2
      exact ⟨hv, Or.inr (hΩ ▸ And.intro hvbar hvZ)⟩
  refine ⟨A, rfl, hlocalBar, rural_region_of_two_attachments_and_boundary_linkage hc hZ hU
    hsep hfront hattach hnc f R (fun v hv => (hR _ (hloc hv)).1) ?_
    (fun v hv => (hR _ (hloc hv)).2.1)
    (fun v hv => (hR _ (hloc hv)).2.2.subset) (hlocalBar.symm ▸ hdis)⟩
  intro a b c d h
  exact h.elim (fun h => Or.inl ((hord _ (fun v hv => hloc (h.2.1 v hv))).mp h))
    (fun h => Or.inr ((hord _ (fun v hv => hloc (h.2.1 v hv))).mp h))

/-- With one attachment the minimum region is rural by the same linkage. -/
theorem rural_region_of_minimum_separation_and_one_attachment {U : Society V E}
    {G H : Graph V E} {X Y : Set V} (hc : S.IsKConnected 6)
    (hZ : Z ⊆ V(S.G)) (hU : U.G = deleteVertices S.G Z)
    (hΩ : S.Ω.bar \ Z = U.Ω.bar) (hsep : IsGraphSeparation U.G G H)
    (hX : X ⊆ V(G)) (hY : Y ⊆ V(H)) (hYbar : Y ⊆ U.Ω.bar)
    (hmin : ∀ G' H', IsGraphSeparation U.G G' H' → X ⊆ V(G') → Y ⊆ V(H') →
      (V(G) ∩ V(H)).ncard ≤ (V(G') ∩ V(H')).ncard)
    (hattach : (regionInteriorAttachments S G H Z).ncard ≤ 1)
    (hnc : ¬ ∃ P Q, U.IsCross P Q) :
    ∃ A : Society V E, A.G = G ∧ A.Ω.bar = V(G) ∩ (V(H) ∪ U.Ω.bar) ∧ A.IsRuralSociety :=
  rural_region_of_minimum_separation_and_two_attachments hc hZ hU hΩ hsep hX hY hYbar
    hmin (hattach.trans (by decide)) hnc

/-- Every strict-interior vertex of a minimum region reaches a root
without using the interface. Otherwise its root-free component could
be moved to the other side at the same separation order. -/
theorem interior_reaches_roots_of_minimal_region {G H : Graph V E} {X Y : Set V}
    (hsep : IsGraphSeparation S.G G H) (hX : X ⊆ V(G)) (hY : Y ⊆ V(H))
    (hminimal : ∀ G' H', IsGraphSeparation S.G G' H' → X ⊆ V(G') → Y ⊆ V(H') →
      (V(G') ∩ V(H')).ncard = (V(G) ∩ V(H)).ncard → G' ≤ G → G' = G)
    {v : V} (hv : v ∈ V(G) \ V(H)) :
    ∃ x ∈ X, Nonempty (GraphWalk (G.induce (V(G) \ V(H))) v x) := by
  classical
  let I := V(G) \ V(H)
  let P := G.induce I
  let C : Set V := { w ∈ I | ¬ ∃ x ∈ X, Nonempty (GraphWalk P w x) }
  have hCG : C ⊆ V(G) := fun _ hw => hw.1.1
  have hCH : Disjoint C V(H) := Set.disjoint_left.mpr fun _ hw hh => hw.1.2 hh
  have hCX : Disjoint C X := by
    apply Set.disjoint_left.mpr
    intro w hw hx
    exact hw.2 ⟨w, hx, ⟨GraphWalk.nil hw.1⟩⟩
  by_contra hn
  have hvC : v ∈ C := ⟨hv, hn⟩
  let G' := deleteVertices G C
  let H₀ := S.G.induce (V(H) ∪ C)
  let H' := H₀.deleteEdges E(G')
  have hG' : G' ≤ G := deleteVertices_le _ _
  have hH₀ : H₀ ≤ S.G := induce_le (union_subset hsep.2.1.vertexSet_mono (hCG.trans hsep.1.vertexSet_mono))
  have hreaches {e : E} {u w : V} (he : G.IsLink e u w)
      (hu : u ∈ C) (hw : w ∉ V(H)) : w ∈ C := by
    have hwI : w ∈ I := ⟨he.right_mem, hw⟩
    refine ⟨hwI, ?_⟩
    rintro ⟨x, hx, ⟨W⟩⟩
    have hl : P.IsLink e u w := ⟨he, hu.1, hwI⟩
    exact hu.2 ⟨x, hx, ⟨GraphWalk.cons hl W⟩⟩
  have hside {e : E} {u w : V} (he : G.IsLink e u w) (hu : u ∈ C) : w ∈ V(H) ∪ C := by
    by_cases hw : w ∈ V(H)
    · exact Or.inl hw
    · exact Or.inr (hreaches he hu hw)
  have hE : E(G') ∪ E(H₀) = E(S.G) := by
    refine (union_subset (hG'.trans hsep.1).edgeSet_mono hH₀.edgeSet_mono).antisymm ?_
    intro e he
    obtain ⟨u, w, hlink⟩ := S.G.exists_isLink_of_mem_edgeSet he
    rcases (show e ∈ E(G) ∪ E(H) from hsep.2.2.2.1.symm ▸ he) with hge | hhe
    · have hg := (hsep.1.isLink_iff hge).mpr hlink
      by_cases hu : u ∈ C
      · exact Or.inr ⟨u, w, hlink, Or.inr hu, hside hg hu⟩
      by_cases hw : w ∈ C
      · exact Or.inr ⟨u, w, hlink, hside hg.symm hw, Or.inr hw⟩
      exact Or.inl ((deleteVertices_isLink _ _).mpr ⟨hg, hu, hw⟩).edge_mem
    · have hh := (hsep.2.1.isLink_iff hhe).mpr hlink
      exact Or.inr ⟨u, w, hlink, Or.inl hh.left_mem, Or.inl hh.right_mem⟩
  have hvUnion : V(G') ∪ V(H') = V(S.G) := by
    change (V(G) \ C) ∪ (V(H) ∪ C) = _
    rw [union_left_comm, sdiff_union_self, union_eq_left.mpr hCG, union_comm, hsep.2.2.1]
  have hnew : IsGraphSeparation S.G G' H' :=
    ⟨hG'.trans hsep.1, deleteEdges_le.trans hH₀, hvUnion, by
      change E(G') ∪ (E(H₀) \ E(G')) = _
      rwa [union_sdiff_self], disjoint_sdiff_right⟩
  have hsame : V(G') ∩ V(H') = V(G) ∩ V(H) := by
    change (V(G) \ C) ∩ (V(H) ∪ C) = _
    ext w
    constructor
    · rintro ⟨⟨hw, hwn⟩, hw' | hw'⟩
      · exact ⟨hw, hw'⟩
      · exact (hwn hw').elim
    · rintro ⟨hw, hw'⟩
      exact ⟨⟨hw, fun h => Set.disjoint_left.mp hCH h hw'⟩, Or.inl hw'⟩
  have hX' : X ⊆ V(G') := fun w hw => ⟨hX hw, fun he => Set.disjoint_left.mp hCX he hw⟩
  have hY' : Y ⊆ V(H') := hY.trans subset_union_left
  have heq := hminimal _ _ hnew hX' hY' (congrArg Set.ncard hsame) hG'
  exact (show v ∉ V(G') from fun hv' => hv'.2 hvC) (heq.symm ▸ hv.1)

/-- In a minimum-order separation with an inclusion-minimal left side,
the interface together with any strict interior vertex links to the left roots. -/
theorem interior_linkage_of_minimal_region {G H : Graph V E} {X Y : Set V}
    (hsep : IsGraphSeparation S.G G H) (hX : X ⊆ V(G)) (hY : Y ⊆ V(H))
    (hmin : ∀ G' H', IsGraphSeparation S.G G' H' → X ⊆ V(G') → Y ⊆ V(H') →
      (V(G) ∩ V(H)).ncard ≤ (V(G') ∩ V(H')).ncard)
    (hleft : ∀ G' H', IsGraphSeparation S.G G' H' → X ⊆ V(G') → Y ⊆ V(H') →
      (V(G') ∩ V(H')).ncard = (V(G) ∩ V(H)).ncard → G' ≤ G → G' = G)
    {v : V} (hv : v ∈ V(G) \ V(H)) :
    ∃ P : Fin ((V(G) ∩ V(H)).ncard + 1) → Graph V E,
      Pairwise (fun i j => Disjoint V(P i) V(P j)) ∧
      ∀ i, IsFromToPath G (P i) X (insert v (V(G) ∩ V(H))) := by
  classical
  let K := V(G) ∩ V(H)
  let J := insert v K
  have hJ : J ⊆ V(G) := insert_subset hv.1 inter_subset_left
  let : Finite V(G) := (S.finite_V.subset hsep.1.vertexSet_mono).to_subtype
  rcases exists_fromToPaths_or_graphSeparation hX hJ (K.ncard + 1) with hP | hcut
  · exact hP
  obtain ⟨A, B, hab, _, ha, hb, horder⟩ := hcut
  have hA := hab.1.trans hsep.1
  have hB := hab.2.1.trans hsep.1
  let R := subgraphUnion S.G B H
  have hs : IsGraphSeparation S.G A R := by
    refine ⟨hA, subgraphUnion_le hB hsep.2.1, ?_, ?_, ?_⟩
    · rw [vertexSet_subgraphUnion, ← union_assoc, hab.2.2.1, hsep.2.2.1]
    · rw [edgeSet_subgraphUnion hB hsep.2.1, ← union_assoc, hab.2.2.2.1, hsep.2.2.2.1]
    · rw [edgeSet_subgraphUnion hB hsep.2.1, disjoint_union_right]
      exact ⟨hab.2.2.2.2, hsep.2.2.2.2.mono_left hab.1.edgeSet_mono⟩
  have hRY : Y ⊆ V(R) := hY.trans (le_subgraphUnion_right hB hsep.2.1).vertexSet_mono
  have hmeet : V(A) ∩ V(R) = V(A) ∩ V(B) := by
    rw [vertexSet_subgraphUnion, inter_union_distrib_left]
    exact union_eq_left.mpr fun w hw => ⟨hw.1, hb (Or.inr ⟨hab.1.vertexSet_mono hw.1, hw.2⟩)⟩
  have hlo := hmin A R hs ha hRY
  rw [hmeet] at hlo
  change K.ncard ≤ (V(A) ∩ V(B)).ncard at hlo
  have hsame : (V(A) ∩ V(B)).ncard = K.ncard := by omega
  have heq := hleft A R hs ha hRY ((congrArg Set.ncard hmeet).trans hsame) hab.1
  have hsub : J ⊆ V(A) ∩ V(B) := fun w hw => ⟨heq.symm ▸ hJ hw, hb hw⟩
  have hcard := ncard_le_ncard hsub (S.finite_V.subset (inter_subset_left.trans hA.vertexSet_mono))
  have hvK : v ∉ K := fun hw => hv.2 hw.2
  rw [show J.ncard = K.ncard + 1 from ncard_insert_of_notMem hvK
    (S.finite_V.subset (inter_subset_left.trans hsep.1.vertexSet_mono)), hsame] at hcard
  omega

/-- Minimum-order regions based on disjoint boundary blocks can be
chosen so that they meet only along their separating boundaries. -/
theorem exists_minimum_regions_of_covered_boundary_sides {r k : ℕ}
    (X Y : Fin r → Set V) (hX : ∀ i, X i ⊆ S.Ω.bar) (hY : ∀ i, Y i ⊆ S.Ω.bar)
    (hXY : ∀ i j, i ≠ j → X i ⊆ Y j)
    (hsep : ∀ i, ∃ G H, IsGraphSeparation S.G G H ∧ X i ⊆ V(G) ∧
      Y i ⊆ V(H) ∧ (V(G) ∩ V(H)).ncard ≤ k) :
    ∃ G H : Fin r → Graph V E,
      (∀ i, IsGraphSeparation S.G (G i) (H i) ∧ X i ⊆ V(G i) ∧
        Y i ⊆ V(H i) ∧ (V(G i) ∩ V(H i)).ncard ≤ k ∧
        (∀ G' H', IsGraphSeparation S.G G' H' → X i ⊆ V(G') →
          Y i ⊆ V(H') → (V(G i) ∩ V(H i)).ncard ≤ (V(G') ∩ V(H')).ncard) ∧
        (∀ v ∈ V(G i) \ V(H i), ∃ x ∈ X i,
          Nonempty (GraphWalk ((G i).induce (V(G i) \ V(H i))) v x)) ∧
        (∀ G' H', IsGraphSeparation S.G G' H' → X i ⊆ V(G') →
          Y i ⊆ V(H') → (V(G') ∩ V(H')).ncard = (V(G i) ∩ V(H i)).ncard →
          G' ≤ G i → G' = G i)) ∧
      Pairwise (fun i j => V(G i) ∩ V(G j) ⊆ V(H i) ∩ V(H j)) := by
  classical
  let : Finite V(S.G) := S.finite_V.to_subtype
  have hmax (i : Fin r) (m : ℕ) (P : Fin m → Graph V E)
      (hPdis : Pairwise fun i j => Disjoint V(P i) V(P j))
      (hP : ∀ j, IsFromToPath S.G (P j) (X i) (Y i)) : m ≤ k := by
    obtain ⟨G, H, hs, hG, hH, hk⟩ := hsep i
    choose a b hab using hP
    exact (ncard_inter_ge_of_disjoint_paths hs hG hH hPdis
      (fun j => ⟨(hab j).1, (hab j).left_mem_X, (hab j).right_mem_Y⟩)).trans hk
  have least (i : Fin r) :=
    S.exists_minimal_menger_separation ((hX i).trans S.bar_subset)
      ((hY i).trans S.bar_subset) (hmax i)
  choose j G H hj hs hG hH hcard hmin hminimal using least
  refine ⟨G, H, fun i => ⟨hs i, hG i, hH i, (hcard i).le.trans (hj i), ?_, ?_, ?_⟩, ?_⟩
  · intro G' H' hs' hg hh
    exact (hcard i).le.trans (hmin i _ _ hs' hg hh)
  · intro v hv
    exact interior_reaches_roots_of_minimal_region (hs i) (hG i) (hH i)
      (fun G' H' h1 h2 h3 he => hminimal i G' H' h1 h2 h3 (he.trans (hcard i))) hv
  · intro G' H' h₁ h₂ h₃ he
    exact hminimal i G' H' h₁ h₂ h₃ (he.trans (hcard i))
  · have intersect {a b : Fin r} (hne : a ≠ b) : V(G a) ∩ V(G b) ⊆ V(H b) := by
      let G₁ := subgraphInter S.G (G a) (H b)
      let H₁ := subgraphUnion S.G (H a) (G b)
      let G₂ := subgraphInter S.G (H a) (G b)
      let H₂ := subgraphUnion S.G (G a) (H b)
      have h1 : IsGraphSeparation S.G G₁ H₁ :=
        Society.isGraphSeparation_inter_union (hs a) (IsGraphSeparation.symm (hs b))
      have h2 : IsGraphSeparation S.G G₂ H₂ :=
        IsGraphSeparation.symm (Society.isGraphSeparation_union_inter (hs a) (IsGraphSeparation.symm (hs b)))
      have hG₁ : X a ⊆ V(G₁) := subset_inter (hG a) ((hXY a b hne).trans (hH b))
      have hH₁ : Y a ⊆ V(H₁) := (hH a).trans subset_union_left
      have hG₂ : X b ⊆ V(G₂) := subset_inter ((hXY b a hne.symm).trans (hH a)) (hG b)
      have hH₂ : Y b ⊆ V(H₂) := (hH b).trans subset_union_right
      have hlo := hmin a _ _ h1 hG₁ hH₁
      have hlo' := hmin b _ _ h2 hG₂ hH₂
      have hsum := Society.ncard_separator_inter_union_add_le S.finite_V (hs a) (IsGraphSeparation.symm (hs b))
      change (V(G₁) ∩ V(H₁)).ncard + (V(H₂) ∩ V(G₂)).ncard ≤
        (V(G a) ∩ V(H a)).ncard + (V(H b) ∩ V(G b)).ncard at hsum
      rw [inter_comm V(H₂), inter_comm V(H b), hcard a, hcard b] at hsum
      have heq : (V(G₁) ∩ V(H₁)).ncard = j a := by omega
      have hgEq : G₁ = G a := hminimal a _ _ h1 hG₁ hH₁ heq
        (subgraphInter_le_left (hs a).1 (hs b).2.1)
      intro v hv
      have hv' : v ∈ V(G₁) := hgEq.symm ▸ hv.1
      exact hv'.2
    intro a b hne v hv
    exact ⟨intersect hne.symm ⟨hv.2, hv.1⟩, intersect hne hv⟩


theorem exists_minimum_regions_of_disjoint_boundary_blocks {r k : ℕ}
    (X : Fin r → Set V) (hX : ∀ i, X i ⊆ S.Ω.bar)
    (hdis : Pairwise (fun i j => Disjoint (X i) (X j)))
    (hsep : ∀ i, ∃ G H, IsGraphSeparation S.G G H ∧ X i ⊆ V(G) ∧
      S.Ω.bar \ X i ⊆ V(H) ∧ (V(G) ∩ V(H)).ncard ≤ k) :
    ∃ G H : Fin r → Graph V E,
      (∀ i, IsGraphSeparation S.G (G i) (H i) ∧ X i ⊆ V(G i) ∧
        S.Ω.bar \ X i ⊆ V(H i) ∧ (V(G i) ∩ V(H i)).ncard ≤ k ∧
        (∀ G' H', IsGraphSeparation S.G G' H' → X i ⊆ V(G') →
          S.Ω.bar \ X i ⊆ V(H') → (V(G i) ∩ V(H i)).ncard ≤ (V(G') ∩ V(H')).ncard) ∧
        (∀ v ∈ V(G i) \ V(H i), ∃ x ∈ X i,
          Nonempty (GraphWalk ((G i).induce (V(G i) \ V(H i))) v x)) ∧
        (∀ G' H', IsGraphSeparation S.G G' H' → X i ⊆ V(G') →
          S.Ω.bar \ X i ⊆ V(H') → (V(G') ∩ V(H')).ncard = (V(G i) ∩ V(H i)).ncard →
          G' ≤ G i → G' = G i)) ∧
      Pairwise (fun i j => V(G i) ∩ V(G j) ⊆ V(H i) ∩ V(H j)) := by
  exact exists_minimum_regions_of_covered_boundary_sides X (fun i => S.Ω.bar \ X i)
    hX (fun _ => sdiff_subset) (fun i j hij x hx =>
      ⟨hX i hx, fun hy => Set.disjoint_left.mp (hdis hij) hx hy⟩) hsep

/-- Minimum regions for ordered root sets. The strict interiors are disjoint,
contain a bump, and every strict-interior vertex can reach an outer root
without using the interface. -/
structure OrderedMinimumBumpRegions (S : Society V E) (k r : ℕ) where
  roots : Fin r → Set V
  left : Fin r → Graph V E
  right : Fin r → Graph V E
  roots_boundary : ∀ i, roots i ⊆ S.Ω.bar
  clockwise : ∀ f : Fin r → V, (∀ i, f i ∈ roots i) → S.Ω.IsClockwiseSeq (List.ofFn f)
  separation : ∀ i, IsGraphSeparation S.G (left i) (right i)
  roots_left : ∀ i, roots i ⊆ V(left i)
  complement_right : ∀ i, S.Ω.bar \ roots i ⊆ V(right i)
  order_le : ∀ i, (V(left i) ∩ V(right i)).ncard ≤ k
  minimum : ∀ i G H, IsGraphSeparation S.G G H → roots i ⊆ V(G) →
    S.Ω.bar \ roots i ⊆ V(H) → (V(left i) ∩ V(right i)).ncard ≤ (V(G) ∩ V(H)).ncard
  reaches_root : ∀ i v, v ∈ V(left i) \ V(right i) → ∃ x ∈ roots i,
    Nonempty (GraphWalk ((left i).induce (V(left i) \ V(right i))) v x)
  minimal_left : ∀ i G H, IsGraphSeparation S.G G H → roots i ⊆ V(G) →
    S.Ω.bar \ roots i ⊆ V(H) → (V(G) ∩ V(H)).ncard = (V(left i) ∩ V(right i)).ncard →
    G ≤ left i → G = left i
  disjoint_interiors : Pairwise fun i j => Disjoint (V(left i) \ V(right i)) (V(left j) \ V(right j))
  interior_bump : ∀ i, ∃ P a b, IsBump S P a b ∧ P ≤ left i ∧ Disjoint V(P) V(right i)
  roots_fence : ∀ i, S.Ω.IsFence (roots i) (S.Ω.bar \ roots i)

section

variable {U : Society V E}

/-- An attachment in the strict interior reaches an outer root without
meeting a simultaneous linkage from the interface to the outer roots. -/
theorem OrderedMinimumBumpRegions.spoke_and_interface_linkage {k r : ℕ}
    (R : OrderedMinimumBumpRegions U k r) (i : Fin r)
    {Z : Set V} (hUG : U.G = deleteVertices S.G Z) (hΩ : S.Ω.IsRestriction Zᶜ U.Ω)
    {z : V} (hz : z ∈ regionInteriorAttachments S (R.left i) (R.right i) Z) :
    ∃ (a : V) (L : Graph V E) (P : V → Graph V E),
      a ∈ R.roots i ∧ IsGraphPathWithEnds S.G L z a ∧ V(L) ∩ S.Ω.bar ⊆ {z, a} ∧
      V(L) \ {z} ⊆ V(R.left i) \ V(R.right i) ∧
      (∀ w ∈ V(R.left i) ∩ V(R.right i), (∃ b ∈ R.roots i,
        IsFromToPathWithEnds (R.left i) (P w) (R.roots i) (V(R.left i) ∩ V(R.right i)) b w) ∧
        Disjoint V(L) V(P w)) ∧
      (V(R.left i) ∩ V(R.right i)).Pairwise fun w v => Disjoint V(P w) V(P v) := by
  classical
  obtain ⟨hzZ, v, hv, e, he⟩ := hz
  let A := R.left i
  let B := R.right i
  let K := V(A) ∩ V(B)
  let J := insert v K
  have hvK : v ∉ K := fun h => hv.2 h.2
  have hA : A ≤ S.G := (R.separation i).1.trans (hUG ▸ deleteVertices_le _ _)
  have hAZ : V(A) ⊆ V(S.G) \ Z := (R.separation i).1.vertexSet_mono.trans (by rw [hUG]; rfl)
  obtain ⟨P, hd, hp⟩ := interior_linkage_of_minimal_region
    (R.separation i) (R.roots_left i) (R.complement_right i) (R.minimum i) (R.minimal_left i) hv
  choose a b hab using hp
  have ha (j : Fin (K.ncard + 1)) := (hab j).left_mem_X
  have hb (j : Fin (K.ncard + 1)) : b j ∈ J := (hab j).right_mem_Y
  have hbinj : Function.Injective b := by
    intro p q h
    by_contra hne
    exact Set.disjoint_left.mp (hd hne) (hab p).1.right_mem (h ▸ (hab q).1.right_mem)
  have hKfinite : K.Finite := S.finite_V.subset (inter_subset_left.trans hA.vertexSet_mono)
  have hrange : Set.range b = J := by
    apply eq_of_subset_of_ncard_le (range_subset_iff.mpr hb) _ (hKfinite.insert _)
    rw [ncard_range_of_injective hbinj, Nat.card_fin, show J.ncard = K.ncard + 1 from
      ncard_insert_of_notMem hvK hKfinite]
  let idx (w : V) (hw : w ∈ J) := (show w ∈ Set.range b from hrange.symm ▸ hw).choose
  have hidx (w : V) (hw : w ∈ J) : b (idx w hw) = w :=
    (show w ∈ Set.range b from hrange.symm ▸ hw).choose_spec
  let j := idx v (mem_insert v K)
  have hj : b j = v := hidx v (mem_insert v K)
  have hpath : IsGraphPathWithEnds A (P j) (a j) v := hj ▸ (hab j).1
  have hmeet : V(P j) ∩ J = {v} := hj ▸ (hab j).2.2
  have hstrict : V(P j) ⊆ V(A) \ V(B) := by
    intro w hw
    refine ⟨hpath.le.vertexSet_mono hw, fun hwB => ?_⟩
    have hwJ : w ∈ J := Or.inr ⟨hpath.le.vertexSet_mono hw, hwB⟩
    have hwv := mem_singleton_iff.mp (hmeet ▸ (show w ∈ V(P j) ∩ J from ⟨hw, hwJ⟩))
    exact hv.2 (hwv ▸ hwB)
  let D := walkSubgraph (GraphWalk.cons he.symm (GraphWalk.nil he.left_mem))
  have hD : IsGraphPathWithEnds S.G D z v := by
    apply isGraphPathWithEnds_walkSubgraph
    change [z, v].Nodup
    simpa [GraphWalk.support, ne_comm] using (show v ≠ z from fun h => (hAZ hv.1).2 (h ▸ hzZ))
  have hDV : V(D) = {z, v} := by
    ext w
    simp [D, vertexSet_walkSubgraph, GraphWalk.support]
  have hDP : V(D) ∩ V(P j) = {v} := by
    rw [hDV]
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨Or.inr rfl, hpath.right_mem⟩)
    rintro w ⟨rfl | rfl, hw⟩
    · exact ((hAZ (hstrict hw).1).2 hzZ).elim
    · rfl
  let L := subgraphUnion S.G D (P j)
  have hL : IsGraphPathWithEnds S.G L z (a j) := hD.subgraphUnion (hpath.mono hA).symm hDP
  have hLV : V(L) = insert z V(P j) := by
    rw [vertexSet_subgraphUnion, hDV, insert_union, singleton_union, insert_eq_of_mem hpath.right_mem]
  let Q (w : V) := if hw : w ∈ K then P (idx w (Or.inr hw)) else A
  have hQ (w : V) (hw : w ∈ K) : Q w = P (idx w (Or.inr hw)) := dite_eq_left hw
  have hjne {w : V} (hw : w ∈ K) : j ≠ idx w (Or.inr hw) := by
    intro h
    exact hvK ((hj.symm.trans ((congrArg b h).trans (hidx w (Or.inr hw)))).symm ▸ hw)
  refine ⟨a j, L, Q, ha j, hL, ?_, ?_, ?_, ?_⟩
  · rw [hLV]
    rintro w ⟨rfl | hw, hwbar⟩
    · exact Or.inl rfl
    · have hwU : w ∈ U.Ω.bar := hΩ.1.symm ▸ ⟨hwbar, (hAZ (hstrict hw).1).2⟩
      have hwX : w ∈ R.roots i := by
        by_contra hx
        exact (hstrict hw).2 (R.complement_right i ⟨hwU, hx⟩)
      exact Or.inr ((hab j).eq_left_of_mem_X hw hwX)
  · rw [hLV]
    exact fun _ h => hstrict (h.1.resolve_left h.2)
  · intro w hw
    rw [hQ w hw]
    let l := idx w (Or.inr hw)
    have hwl : b l = w := hidx w (Or.inr hw)
    have hlw := (congrArg (fun q => IsGraphPathWithEnds A (P l) (a l) q) hwl).mp (hab l).1
    have hset : V(P l) ∩ J = {w} := (hab l).2.2.trans (congrArg singleton hwl)
    refine ⟨⟨a l, ha l, hlw, (hab l).2.1, ?_⟩, ?_⟩
    · refine Subset.antisymm (fun t ht => hset ▸ ?_)
        (singleton_subset_iff.mpr ⟨hlw.right_mem, hw⟩)
      exact ⟨ht.1, Or.inr ht.2⟩
    · rw [hLV]
      refine Set.disjoint_left.mpr fun t ht htl => ?_
      rcases ht with rfl | ht
      · exact (hAZ ((hab l).1.le.vertexSet_mono htl)).2 hzZ
      · exact Set.disjoint_left.mp (hd (hjne hw)) ht htl
  · intro w hw t ht hwt
    rw [hQ w hw, hQ t ht]
    exact hd (fun h => hwt ((hidx w (Or.inr hw)).symm.trans
      ((congrArg b h).trans (hidx t (Or.inr ht)))))

/-- Restrict a family of minimum regions to an ordered subfamily. -/
noncomputable def OrderedMinimumBumpRegions.select {k n r : ℕ}
    (R : OrderedMinimumBumpRegions U k r) (e : Fin n ↪o Fin r) : OrderedMinimumBumpRegions U k n where
  roots := R.roots ∘ e
  left := R.left ∘ e
  right := R.right ∘ e
  roots_boundary i := R.roots_boundary (e i)
  clockwise f hf := by
    classical
    have hroot (i : Fin r) : (R.roots i).Nonempty := by
      obtain ⟨P, a, b, hb, hPA, hPB⟩ := R.interior_bump i
      refine ⟨a, ?_⟩
      by_contra h
      exact Set.disjoint_left.mp hPB hb.1.1.left_mem (R.complement_right i ⟨hb.1.2.2.1, h⟩)
    choose g hg using hroot
    let w := Function.extend e f g
    have hw (i : Fin n) : w (e i) = f i := e.injective.extend_apply f g i
    have hwsub (j : Fin r) : w j ∈ R.roots j := by
      by_cases hj : ∃ i, e i = j
      · obtain ⟨i, rfl⟩ := hj
        rw [hw]
        exact hf i
      · rw [show w j = g j from Function.extend_apply' f g j hj]
        exact hg j
    have hcw := clockwise_sublist_of_strictMono (R.clockwise w hwsub) e.strictMono
    rwa [show w ∘ e = f from funext hw] at hcw
  separation i := R.separation (e i)
  roots_left i := R.roots_left (e i)
  complement_right i := R.complement_right (e i)
  order_le i := R.order_le (e i)
  minimum i := R.minimum (e i)
  reaches_root i := R.reaches_root (e i)
  minimal_left i := R.minimal_left (e i)
  disjoint_interiors _ _ h := R.disjoint_interiors (e.injective.ne h)
  interior_bump i := R.interior_bump (e i)
  roots_fence i := R.roots_fence (e i)

end

/-- In the cross-free society, a bump in the strict interior of an
interval region cannot alternate with two retained boundary vertices.
The minimum separation links retained roots of the region to the
complementary interval. -/
theorem OrderedMinimumBumpRegions.not_crosses_right_roots_of_interior_bump
    {k r : ℕ} (R : OrderedMinimumBumpRegions S k r) (i : Fin r)
    (hnc : ¬ ∃ P Q, S.IsCross P Q) {P : Graph V E} {a b c d : V}
    (hP : IsBump S P a b) (hdis : Disjoint V(P) V(R.right i))
    (hc : c ∈ S.Ω.bar ∩ V(R.right i)) (hd : d ∈ S.Ω.bar ∩ V(R.right i)) :
    ¬ S.Ω.Crosses a b c d := by
  classical
  let Y := S.Ω.bar \ R.roots i
  let Ω := S.Ω.restrict Y sdiff_subset
  let U : Society V E := ⟨S.G, Ω, S.finite_V, S.finite_E,
    (S.Ω.restrict_bar sdiff_subset).symm ▸ sdiff_subset.trans S.bar_subset⟩
  have hU : U.Ω.bar = Y := S.Ω.restrict_bar sdiff_subset
  obtain ⟨f, L, hL, _⟩ := exterior_linkage_of_minimum_separation (U := U) (R.separation i)
    (R.roots_left i) (R.complement_right i) hU.symm.subset (R.minimum i)
  have hPA : V(P) ⊆ V(R.left i) := fun v hv =>
    ((R.separation i).2.2.1.symm ▸ hP.1.1.le.vertexSet_mono hv :
      v ∈ V(R.left i) ∪ V(R.right i)).resolve_right (Set.disjoint_left.mp hdis hv)
  have ha : a ∈ R.roots i := by
    by_contra ha
    exact Set.disjoint_left.mp hdis hP.1.1.left_mem (R.complement_right i ⟨hP.1.2.2.1, ha⟩)
  have hb : b ∈ R.roots i := by
    by_contra hb
    exact Set.disjoint_left.mp hdis hP.1.1.right_mem (R.complement_right i ⟨hP.1.2.2.2, hb⟩)
  have reach {v : V} (hv : v ∈ S.Ω.bar ∩ V(R.right i)) :
      ∃ w ∈ Y, ∃ Q, IsGraphPathWithEnds S.G Q v w ∧ Disjoint V(P) V(Q) := by
    by_cases hvY : v ∈ Y
    · refine ⟨v, hvY, walkSubgraph (GraphWalk.nil (S.bar_subset hv.1)),
        isGraphPathWithEnds_walkSubgraph (List.nodup_singleton _), ?_⟩
      simpa [vertexSet_walkSubgraph, GraphWalk.support] using hdis.mono_right
        (singleton_subset_iff.mpr hv.2)
    have hvX : v ∈ R.roots i := by by_contra hn; exact hvY ⟨hv.1, hn⟩
    have hi : v ∈ V(R.left i) ∩ (V(R.right i) ∪ U.Ω.bar) :=
      ⟨R.roots_left i hvX, Or.inl hv.2⟩
    refine ⟨_, hU ▸ (hL v hi).1, _, (hL v hi).2.1, Set.disjoint_left.mpr fun u hu hQ => ?_⟩
    have he : u = v := mem_singleton_iff.mp ((hL v hi).2.2 ▸ ⟨hQ, hPA hu⟩)
    exact Set.disjoint_left.mp hdis hu (he.symm ▸ hv.2)
  have stays {u v w : V} (hu : u ∈ R.roots i) (hv : v ∈ R.roots i) (huv : u ≠ v)
      (ho : w ∈ S.Ω.interval u v) (hw : w ∈ S.Ω.bar ∩ V(R.right i))
      (hdir : ∀ {p q}, S.Ω.Crosses u v p q → S.Ω.Crosses a b p q) :
      ∃ z ∈ Y, z ∈ S.Ω.interval u v := by
    obtain ⟨z, hz, Q, hQ, hPQ⟩ := reach hw
    refine ⟨z, hz, ?_⟩
    have hzu : z ≠ u := fun h => hz.2 (h.symm ▸ hu)
    have hzv : z ≠ v := fun h => hz.2 (h.symm ▸ hv)
    rcases S.Ω.mem_interval_or_interval_swap (R.roots_boundary i hu) (R.roots_boundary i hv)
        hz.1 huv hzu hzv with h | h
    · exact h
    · exact (hnc ⟨P, Q, hPQ, a, b, w, z, hP.1,
        ⟨hQ, fun he => Set.disjoint_left.mp (S.Ω.disjoint_interval_swap u v) ho (he.symm ▸ h),
          hw.1, hz.1⟩, hdir (S.Ω.crosses_iff_interval.mpr (Or.inl ⟨ho, h⟩))⟩).elim
  intro hcross
  have flip {w z : V} (h : S.Ω.Crosses b a w z) : S.Ω.Crosses a b w z := by
    rcases S.Ω.crosses_iff_interval.mp h with h | h
    · exact S.Ω.crosses_iff_interval.mpr (Or.inr ⟨h.2, h.1⟩)
    · exact S.Ω.crosses_iff_interval.mpr (Or.inl ⟨h.2, h.1⟩)
  have impossible {w z : V} (hw : w ∈ S.Ω.bar ∩ V(R.right i))
      (hz : z ∈ S.Ω.bar ∩ V(R.right i)) (h₁ : w ∈ S.Ω.interval a b)
      (h₂ : z ∈ S.Ω.interval b a) : False := by
    obtain ⟨p, hp, hp'⟩ := stays ha hb hP.1.2.1 h₁ hw (fun h => h)
    obtain ⟨q, hq, hq'⟩ := stays hb ha hP.1.2.1.symm h₂ hz flip
    have hpq : p ≠ q :=
      fun h => Set.disjoint_left.mp (S.Ω.disjoint_interval_swap a b) hp' (h.symm ▸ hq')
    exact (R.roots_fence i).2.2.2.2 a ha b hb hP.1.2.1 p hp q hq hpq
      (S.Ω.crosses_iff_interval.mpr (Or.inl ⟨hp', hq'⟩))
  exact (S.Ω.crosses_iff_interval.mp hcross).elim (fun h => impossible hc hd h.1 h.2)
    (fun h => impossible hd hc h.1 h.2)

private theorem bumps_retained_at_cut {G H : Graph V E} {X : Set V} {k p m : ℕ}
    (hsep : IsGraphSeparation S.G G H) (hX : X ⊆ V(G)) (hk : (V(G) ∩ V(H)).ncard ≤ k)
    (hm : k + m ≤ p) (P : Fin p → Graph V E) (hdis : Pairwise fun i j => Disjoint V(P i) V(P j))
    (hP : ∀ i, ∃ a ∈ X, ∃ b, IsBump S (P i) a b) :
    ∃ e : Fin m ↪o Fin p, ∀ i, ∃ a b, IsBump S (P (e i)) a b ∧
      P (e i) ≤ G ∧ Disjoint V(P (e i)) V(H) := by
  classical
  let C := V(G) ∩ V(H)
  let good := Finset.univ.filter fun i : Fin p => Disjoint V(P i) C
  let bad := Finset.univ \ good
  have hbad (i : bad) : ∃ x, x ∈ V(P i.val) ∧ x ∈ C :=
    Set.not_disjoint_iff.mp (by
      intro h
      exact (Finset.mem_sdiff.mp i.property).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  choose f hf hfC using hbad
  have hinj : Function.Injective f := by
    intro i j he
    by_contra hn
    exact Set.disjoint_left.mp (hdis (fun h => hn (Subtype.ext h))) (hf i) (he.symm ▸ hf j)
  have hbc := ncard_le_ncard (range_subset_iff.mpr hfC)
      (S.finite_V.subset (inter_subset_left.trans hsep.1.vertexSet_mono))
  rw [ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_coe] at hbc
  have hg : m ≤ good.card := by
    have hle := hbc.trans hk
    rw [show bad.card = p - good.card from by
      simp [bad, Finset.card_sdiff_of_subset (Finset.subset_univ good)]] at hle
    omega
  let e := good.orderEmbOfCardLe hg
  refine ⟨e, ?_⟩
  intro j
  let i := e j
  have hi := (Finset.mem_filter.mp (good.orderEmbOfCardLe_mem hg j)).2
  obtain ⟨a, ha, b, hb⟩ := hP i
  have hdisH : Disjoint V(P i) V(H) := by
    apply Set.disjoint_left.mpr
    intro v hv hvH
    obtain ⟨L, R, hL, _, hpath, _, _, _⟩ := hb.1.1.exists_split_at hv
    obtain ⟨w, hwL, hwsep⟩ := exists_mem_inter_of_isGraphPathWithEnds hsep
      (hpath.mono hb.1.1.le) (hX ha) hvH
    exact Set.disjoint_left.mp hi (hL.vertexSet_mono hwL) hwsep
  exact ⟨a, b, hb, IsGraphSeparation.le_left_of_disjoint hsep hb.1.1.le hdisH, hdisH⟩

private theorem bump_retained_at_minimum_cut {G H : Graph V E} {X : Set V} {k : ℕ}
    (hsep : IsGraphSeparation S.G G H) (hX : X ⊆ V(G)) (hk : (V(G) ∩ V(H)).ncard ≤ k)
    (P : Fin (k + 1) → Graph V E) (hdis : Pairwise fun i j => Disjoint V(P i) V(P j))
    (hP : ∀ i, ∃ a ∈ X, ∃ b, IsBump S (P i) a b) :
    ∃ Q a b, IsBump S Q a b ∧ Q ≤ G ∧ Disjoint V(Q) V(H) := by
  obtain ⟨e, he⟩ := bumps_retained_at_cut hsep hX hk (m := 1) le_rfl P hdis hP
  obtain ⟨a, b, hP, hle, hdis⟩ := he 0
  exact ⟨P (e 0), a, b, hP, hle, hdis⟩

/-- A packing with one more bump per region than the adhesion bound
survives taking minimum separations for the same boundary blocks. -/
theorem ordered_minimum_bump_regions_of_packing {k r : ℕ}
    (h : HasDisjointBumpRegionsPacking S k r (k + 1)) :
    ∃ W ⊆ V(S.G), W.ncard ≤ k ∧ ∃ T : Society V E,
      T.G = deleteVertices S.G W ∧ S.Ω.IsRestriction Wᶜ T.Ω ∧
      Nonempty (OrderedMinimumBumpRegions T k r) := by
  obtain ⟨W, hW, hcard, A, B, C, hAB, hC, hdis, horder⟩ := h
  let T : Society V E := ⟨deleteVertices S.G W, S.Ω.restrict (S.Ω.bar \ W) sdiff_subset,
    S.finite_V.subset sdiff_subset, S.finite_E.subset (deleteVertices_le _ _).edgeSet_mono,
    by rw [S.Ω.restrict_bar]; exact fun v hv => ⟨S.bar_subset hv.1, hv.2⟩⟩
  have hbar : T.Ω.bar = S.Ω.bar \ W := S.Ω.restrict_bar sdiff_subset
  have hΩ : S.Ω.IsRestriction Wᶜ T.Ω :=
    ⟨hbar, (S.Ω.isRestriction_restrict (sdiff_subset : S.Ω.bar \ W ⊆ S.Ω.bar)).2⟩
  let X (i : Fin r) := C i \ W
  have hX (i : Fin r) : X i ⊆ T.Ω.bar :=
    fun v hv => hbar.symm ▸ ⟨(hC i).1.1 hv.1, hv.2⟩
  have hY (i : Fin r) : T.Ω.bar \ X i ⊆ (S.Ω.bar \ C i) \ W := by
    rintro v ⟨hv, hn⟩
    have hv' : v ∈ S.Ω.bar \ W := hbar ▸ hv
    exact ⟨⟨hv'.1, fun h => hn ⟨h, hv'.2⟩⟩, hv'.2⟩
  have hXd : Pairwise fun i j => Disjoint (X i) (X j) := fun _ _ hij =>
    (hdis hij).mono (hC _).2.1 (hC _).2.1
  have hsep (i : Fin r) : ∃ G H, IsGraphSeparation T.G G H ∧ X i ⊆ V(G) ∧
      T.Ω.bar \ X i ⊆ V(H) ∧ (V(G) ∩ V(H)).ncard ≤ k := by
    exact ⟨A i, B i, (hAB i).1, (hC i).2.1, (hY i).trans (hC i).2.2, (hAB i).2.1⟩
  obtain ⟨G, H, hGH, hmeet⟩ := exists_minimum_regions_of_disjoint_boundary_blocks X hX hXd hsep
  refine ⟨W, hW, hcard, T, rfl, hΩ, ⟨⟨X, G, H, hX, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩⟩
  · intro f hf
    apply (hΩ.isClockwiseSeq_iff).mpr
    refine ⟨?_, horder f (fun i => ⟨(hC i).1.1 (hf i).1, (hC i).2.1 (hf i)⟩)⟩
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact hX i (hf i)
  · exact fun i => (hGH i).1
  · exact fun i => (hGH i).2.1
  · exact fun i => (hGH i).2.2.1
  · exact fun i => (hGH i).2.2.2.1
  · exact fun i => (hGH i).2.2.2.2.1
  · exact fun i => (hGH i).2.2.2.2.2.1
  · exact fun i => (hGH i).2.2.2.2.2.2
  · intro i j hne
    exact Set.disjoint_left.mpr fun x hx hy => hx.2 (hmeet hne ⟨hx.1, hy.1⟩).1
  · intro i
    obtain ⟨P, hPd, hP⟩ := (hAB i).2.2
    apply bump_retained_at_minimum_cut (hGH i).1 (hGH i).2.1 (hGH i).2.2.2.1 P hPd
    intro j
    obtain ⟨a, b, hb, hle, hdis⟩ := hP j
    have hPT : P j ≤ T.G := hle.trans (hAB i).1.1
    have ha : a ∈ T.Ω.bar := hbar.symm ▸
      And.intro hb.1.2.2.1 (hPT.vertexSet_mono hb.1.1.left_mem).2
    have hbb : b ∈ T.Ω.bar := hbar.symm ▸
      And.intro hb.1.2.2.2 (hPT.vertexSet_mono hb.1.1.right_mem).2
    have haX : a ∈ X i := by
      by_contra hn
      exact Set.disjoint_left.mp hdis hb.1.1.left_mem ((hC i).2.2 (hY i ⟨ha, hn⟩))
    exact ⟨a, haX, b,
      ⟨⟨hb.1.1.of_le hPT, hb.1.2.1, ha, hbb⟩, fun v hv => hb.2 ⟨hv.1, (hbar ▸ hv.2).1⟩⟩⟩
  · intro i
    refine ⟨hX i, sdiff_subset, disjoint_sdiff_right, union_sdiff_cancel (hX i), ?_⟩
    intro a ha b hb hab c hc e he hce hcross
    exact (hC i).1.2.2.2.2 a ha.1 b hb.1 hab c (hY i hc).1 e (hY i he).1 hce
      ((hΩ.crosses_iff.mp hcross).2.2.2.2)

variable {T : Society V E}

/-- An inward path to a shared boundary vertex separates the two complementary
arcs in the old right graph after removing that vertex. Retaining one side
moves all remaining components into the left graph. -/
theorem shift_outside_boundary_gate {A B P : Graph V E} {a w v : V}
    (hsep : IsGraphSeparation T.G A B)
    (hnc : ¬ ∃ P Q, T.IsCross P Q)
    (ha : a ∈ T.Ω.bar) (hw : w ∈ V(A) ∩ V(B)) (hwbar : w ∈ T.Ω.bar)
    (haw : a ≠ w) (hP : IsGraphPathWithEnds T.G P a w) (hPB : V(P) ∩ V(B) = {w})
    (hv : v ∈ V(A) ∩ V(B)) (hva : v ∈ T.Ω.interval a w) :
    ∃ A' B', IsGraphSeparation T.G A' B' ∧ A ≤ A' ∧ B' ≤ B ∧ w ∈ V(B') ∧
      (∀ x ∈ V(B) ∩ T.Ω.interval w a, x ∈ V(B')) ∧
      Disjoint V(B') (T.Ω.interval a w) ∧
      V(A') ∩ V(B') = V(A) ∩ V(B') ∧
      (V(A') ∩ V(B')).ncard < (V(A) ∩ V(B)).ncard ∧
      (∀ {H : Graph V E}, H ≤ deleteVertices B {w} → IsGraphConnected H →
        (V(H) ∩ (T.Ω.interval w a ∪ V(B'))).Nonempty → H ≤ B') := by
  classical
  let C : Set V := {x ∈ V(B) \ {w} | ∃ y ∈ T.Ω.interval w a,
    Nonempty (GraphWalk (deleteVertices B {w}) x y)}
  let K := insert w C
  let B' := B.induce K
  let F := (B.induce (V(B) \ C)).deleteEdges E(B')
  let A' := subgraphUnion T.G A F
  have hCK : C ⊆ V(B) := fun _ hx => hx.1.1
  have hK : K ⊆ V(B) := insert_subset hw.2 hCK
  have hF : F ≤ B := deleteEdges_le.trans (induce_le sdiff_subset)
  have hB' : B' ≤ B := induce_le hK
  have hFB := hF.trans hsep.2.1
  have hBB := hB'.trans hsep.2.1
  have hFv : V(F) = V(B) \ C := rfl
  have hBv : V(B') = K := rfl
  have hcv {x : V} (hx : x ∈ C) : x ≠ w := hx.1.2
  have step {x y : V} {e : E} (h : B.IsLink e x y) (hx : x ∈ C) : y ∈ K := by
    by_cases hy : y = w
    · exact Or.inl hy
    · obtain ⟨b, hb, ⟨W⟩⟩ := hx.2
      have he : (deleteVertices B {w}).IsLink e y x :=
        (deleteVertices_isLink _ _).mpr ⟨h.symm, hy, hcv hx⟩
      exact Or.inr ⟨⟨h.right_mem, hy⟩, b, hb, ⟨.cons he W⟩⟩
  have hE : E(F) ∪ E(B') = E(B) := by
    refine (union_subset hF.edgeSet_mono hB'.edgeSet_mono).antisymm ?_
    intro e he
    obtain ⟨x, y, hl⟩ := B.exists_isLink_of_mem_edgeSet he
    by_cases hx : x ∈ C
    · exact Or.inr ⟨x, y, hl, Or.inr hx, step hl hx⟩
    by_cases hy : y ∈ C
    · exact Or.inr ⟨x, y, hl, step hl.symm hy, Or.inr hy⟩
    by_cases he' : e ∈ E(B')
    · exact Or.inr he'
    exact Or.inl ⟨⟨x, y, hl, ⟨hl.left_mem, hx⟩, ⟨hl.right_mem, hy⟩⟩, he'⟩
  have hsep' : IsGraphSeparation T.G A' B' := by
    refine ⟨subgraphUnion_le hsep.1 hFB, hBB, ?_, ?_, ?_⟩
    · rw [vertexSet_subgraphUnion, union_assoc, hFv, hBv]
      have hsplit : (V(B) \ C) ∪ K = V(B) := by
        apply (union_subset sdiff_subset hK).antisymm
        intro x hx
        by_cases hh : x ∈ C
        · exact Or.inr (Or.inr hh)
        · exact Or.inl ⟨hx, hh⟩
      rw [hsplit, hsep.2.2.1]
    · rw [edgeSet_subgraphUnion hsep.1 hFB, union_assoc, hE, hsep.2.2.2.1]
    · rw [edgeSet_subgraphUnion hsep.1 hFB, disjoint_union_left]
      exact ⟨hsep.2.2.2.2.mono_right hB'.edgeSet_mono, disjoint_sdiff_left⟩
  have hab : V(A') ∩ V(B') = V(A) ∩ V(B') := by
    rw [vertexSet_subgraphUnion, union_inter_distrib_right]
    refine union_eq_left.mpr ?_
    rintro x ⟨hxF, hxB⟩
    have he : x = w := ((show x ∈ K from hBv ▸ hxB).resolve_right
      (show x ∉ C from (hFv ▸ hxF).2))
    exact ⟨he.symm ▸ hw.1, hxB⟩
  have hno : Disjoint V(B') (T.Ω.interval a w) := by
    refine Set.disjoint_left.mpr ?_
    intro x hx hxi
    rcases (show x ∈ K from hBv ▸ hx) with he | hxC
    · exact hxi.1.2 (Or.inr he)
    obtain ⟨y, hyi, ⟨W⟩⟩ := hxC.2
    obtain ⟨Q, hQ, _, _⟩ := exists_isGraphPathWithEnds_of_walk W
    have hQB : Q ≤ B := hQ.le.trans (deleteVertices_le _ _)
    have hPQ : Disjoint V(P) V(Q) := Set.disjoint_left.mpr fun u hu huQ => by
      have he : u = w := mem_singleton_iff.mp (hPB ▸ ⟨hu, hQB.vertexSet_mono huQ⟩)
      exact (hQ.le.vertexSet_mono huQ).2 (mem_singleton_iff.mpr he)
    have hxy : x ≠ y := fun he => Set.disjoint_left.mp (T.Ω.disjoint_interval_swap a w) hxi (he.symm ▸ hyi)
    exact hnc ⟨P, Q, hPQ, a, w, x, y, ⟨hP, haw, ha, hwbar⟩,
      ⟨hQ.mono ((deleteVertices_le _ _).trans hsep.2.1), hxy, hxi.1.1, hyi.1.1⟩,
      T.Ω.crosses_iff_interval.mpr (Or.inl ⟨hxi, hyi⟩)⟩
  refine ⟨A', B', hsep', le_subgraphUnion_left hsep.1 hFB, hB', hBv.symm ▸ Or.inl rfl,
    ?_, hno, hab, ?_, ?_⟩
  · rintro x ⟨hx, hxi⟩
    have hne : x ≠ w := fun he => hxi.1.2 (Or.inl he)
    have hxBW : x ∈ V(deleteVertices B {w}) := ⟨hx, hne⟩
    exact hBv.symm ▸ Or.inr ⟨hxBW, x, hxi, ⟨.nil hxBW⟩⟩
  · rw [hab]
    exact ncard_lt_ncard ⟨inter_subset_inter_right _ hB'.vertexSet_mono,
      fun h => Set.disjoint_left.mp hno (h hv).2 hva⟩
      (T.finite_V.subset (inter_subset_left.trans hsep.1.vertexSet_mono))
  · intro H hH hconn hroot
    obtain ⟨b, hb, hbi⟩ := hroot
    have hVC : V(H) ⊆ C := by
      intro x hx
      obtain ⟨W⟩ := hconn.2 x hx b hb
      obtain ⟨W', _, _⟩ := exists_walk_up_of_le hH W
      rcases hbi with hbi | hbi
      · exact ⟨hH.vertexSet_mono hx, b, hbi, ⟨W'⟩⟩
      · rcases (show b ∈ K from hBv ▸ hbi) with he | hbc
        · exact ((hH.vertexSet_mono hb).2 he).elim
        · obtain ⟨c, hci, ⟨W''⟩⟩ := hbc.2
          exact ⟨hH.vertexSet_mono hx, c, hci, ⟨W'.append W''⟩⟩
    have hHB := hH.trans (deleteVertices_le _ _)
    exact ⟨fun x hx => hBv.symm ▸ Or.inr (hVC hx), fun e x y hl =>
      ⟨hl.mono hHB, Or.inr (hVC hl.left_mem), Or.inr (hVC hl.right_mem)⟩⟩


/-- The outside-gate shift preserves a minimum-order certificate. The disjoint
old longitudes of the retained interface either keep their old ends or, at the
new shared boundary vertex, stop at that vertex. -/
theorem shift_minimum_separation_at_outside_boundary_gate
    {A B : Graph V E} {X Y : Set V} {w v : V}
    {a b : V → V} {P Q : V → Graph V E}
    (hsep : IsGraphSeparation T.G A B) (hnc : ¬ ∃ P Q, T.IsCross P Q)
    (hX : X ⊆ V(A)) (hXbar : X ⊆ T.Ω.bar) (hY : Y ⊆ V(B)) (hYbar : Y ⊆ T.Ω.bar)
    (hw : w ∈ V(A) ∩ V(B)) (hwY : w ∈ Y) (hwX : w ∉ X)
    (hv : v ∈ V(A) ∩ V(B)) (hva : v ∈ T.Ω.interval (a w) w)
    (hP : ∀ x ∈ V(A) ∩ V(B), a x ∈ X ∧ IsGraphPathWithEnds A (P x) (a x) x ∧ V(P x) ∩ V(B) = {x})
    (hQ : ∀ x ∈ V(A) ∩ V(B), b x ∈ Y ∧ IsGraphPathWithEnds B (Q x) x (b x))
    (hdis : (V(A) ∩ V(B)).Pairwise fun x y => Disjoint (V(P x) ∪ V(Q x)) (V(P y) ∪ V(Q y))) :
    let X' := X ∪ insert w (Y ∩ T.Ω.interval (a w) w)
    let Y' := insert w (Y ∩ T.Ω.interval w (a w))
    ∃ A' B', IsGraphSeparation T.G A' B' ∧ A ≤ A' ∧ B' ≤ B ∧
      X' ⊆ V(A') ∧ Y' ⊆ V(B') ∧ V(A') ∩ V(B') = V(A) ∩ V(B') ∧
      (V(A') ∩ V(B')).ncard < (V(A) ∩ V(B)).ncard ∧
      (∀ H K, IsGraphSeparation T.G H K → X' ⊆ V(H) → Y' ⊆ V(K) →
        (V(A') ∩ V(B')).ncard ≤ (V(H) ∩ V(K)).ncard) ∧
      (∀ {H : Graph V E}, H ≤ deleteVertices B {w} → IsGraphConnected H →
        (V(H) ∩ (T.Ω.interval w (a w) ∪ V(B'))).Nonempty → H ≤ B') ∧
      Disjoint V(B') (T.Ω.interval (a w) w) := by
  classical
  dsimp only
  let X' := X ∪ insert w (Y ∩ T.Ω.interval (a w) w)
  let Y' := insert w (Y ∩ T.Ω.interval w (a w))
  have haw : a w ≠ w := fun h => hwX (h ▸ (hP w hw).1)
  obtain ⟨A', B', hsep', hAA', hB'B, hwB', hright, hno, hcut, hlt, hkeep⟩ :=
    shift_outside_boundary_gate hsep hnc (hXbar (hP w hw).1) hw (hYbar hwY)
      haw ((hP w hw).2.1.mono hsep.1) (hP w hw).2.2 hv hva
  have hX' : X' ⊆ V(A') := by
    rintro x (hx | hx)
    · exact hAA'.vertexSet_mono (hX hx)
    · rcases hx with he | hx
      · exact he.symm ▸ hAA'.vertexSet_mono hw.1
      · have hu : x ∈ V(A') ∪ V(B') := hsep'.2.2.1.symm ▸ hsep.2.1.vertexSet_mono (hY hx.1)
        exact hu.resolve_right fun hh => Set.disjoint_left.mp hno hh hx.2
  have hY' : Y' ⊆ V(B') := by
    rintro x (he | hx)
    · exact he.symm ▸ hwB'
    · exact hright x ⟨hY hx.1, hx.2⟩
  have haB : a w ∉ V(B) := fun haB =>
    haw (mem_singleton_iff.mp ((hP w hw).2.2 ▸ ⟨(hP w hw).2.1.left_mem, haB⟩))
  let I := V(A') ∩ V(B')
  have hsub : I ⊆ V(A) ∩ V(B) := by
    change V(A') ∩ V(B') ⊆ _
    rw [hcut]
    exact inter_subset_inter_right _ hB'B.vertexSet_mono
  let cert (x : V) := if x = w then P x else subgraphUnion T.G (P x) (Q x)
  have supp (x : V) : V(cert x) ⊆ V(P x) ∪ V(Q x) := by
    dsimp [cert]
    split_ifs
    · exact subset_union_left
    · rw [vertexSet_subgraphUnion]
  have ends (x : V) (hx : x ∈ I) : ∃ e ∈ Y', IsGraphPathWithEnds T.G (cert x) (a x) e := by
    have hxK := hsub hx
    obtain ⟨hax, hp, hmeet⟩ := hP x hxK
    obtain ⟨hbx, hq⟩ := hQ x hxK
    by_cases he : x = w
    · subst x
      exact ⟨w, Or.inl rfl, by simpa only [cert, ite_eq_left rfl] using hp.mono hsep.1⟩
    have hwQ : w ∉ V(Q x) := fun hh =>
      Set.disjoint_left.mp (hdis hw hxK (Ne.symm he)) (Or.inl (hP w hw).2.1.right_mem) (Or.inr hh)
    have hQ' : Q x ≤ B' := hkeep (le_deleteVertices hq.le (disjoint_singleton_right.mpr hwQ))
      hq.isGraphConnected ⟨x, hq.left_mem, Or.inr hx.2⟩
    have hbI : b x ∈ T.Ω.interval w (a w) := by
      rcases T.Ω.mem_interval_or_interval_swap (hYbar hwY) (hXbar (hP w hw).1) (hYbar hbx)
        haw.symm (fun h => hwQ (h ▸ hq.right_mem)) (fun h => haB (h ▸ hY hbx)) with hb | hb
      · exact hb
      · exact (Set.disjoint_left.mp hno (hQ'.vertexSet_mono hq.right_mem) hb).elim
    have hi : V(P x) ∩ V(Q x) = {x} := by
      refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hp.right_mem, hq.left_mem⟩)
      rintro y ⟨hy₁, hy₂⟩
      exact hmeet ▸ (show y ∈ V(P x) ∩ V(B) from ⟨hy₁, hq.le.vertexSet_mono hy₂⟩)
    refine ⟨b x, Or.inr ⟨hbx, hbI⟩, ?_⟩
    simpa only [cert, ite_eq_right he] using (hp.mono hsep.1).subgraphUnion (hq.mono hsep.2.1) hi
  refine ⟨A', B', hsep', hAA', hB'B, hX', hY', hcut, hlt, ?_, hkeep, hno⟩
  intro H K hHK hH hK
  have hit (x : I) : ∃ p ∈ V(H) ∩ V(K), p ∈ V(cert x) := by
    obtain ⟨e, he, hp⟩ := ends x x.property
    obtain ⟨p, hp₁, hp₂⟩ := exists_mem_inter_of_isGraphPathWithEnds hHK hp
      (hH (Or.inl (hP x (hsub x.property)).1)) (hK he)
    exact ⟨p, hp₂, hp₁⟩
  choose f hf hf' using hit
  have hinj : Function.Injective f := by
    intro x y he
    by_contra! hn
    have hne : x.val ≠ y.val := fun e => hn (Subtype.ext e)
    exact Set.disjoint_left.mp (hdis (hsub x.property) (hsub y.property) hne)
      (supp _ (hf' x)) (supp _ (he.symm ▸ hf' y))
  rw [← Nat.card_coe_set_eq, ← ncard_range_of_injective hinj]
  exact ncard_le_ncard (range_subset_iff.mpr hf)
    (T.finite_V.subset (inter_subset_left.trans hHK.1.vertexSet_mono))


private theorem path_le_of_single_contact {A B P : Graph V E} {u v w : V}
    (hsep : IsGraphSeparation T.G A B) (hw : w ∈ V(A))
    (hP : IsGraphPathWithEnds T.G P u v) (hc : V(P) ∩ V(B) ⊆ {w}) : P ≤ A := by
  have hd := disjoint_edgeSet_of_inter_singleton hP hsep.2.1 hc
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases (hsep.2.2.1.symm ▸ hP.le.vertexSet_mono hx : x ∈ V(A) ∪ V(B)) with h | h
    · exact h
    · exact (mem_singleton_iff.mp (hc ⟨hx, h⟩)).symm ▸ hw
  · intro e x y he
    have hu : e ∈ E(A) ∪ E(B) := hsep.2.2.2.1.symm ▸ hP.le.edgeSet_mono he.edge_mem
    have hA : e ∈ E(A) := hu.resolve_right (Set.disjoint_left.mp hd he.edge_mem)
    exact (hsep.1.isLink_iff hA).mpr (he.mono hP.le)

/-- Each interface vertex of an order-minimum separation has an inward and
an outward longitude half. The halves are supported on their own sides and
their union is disjoint from every other longitude. -/
theorem minimum_separation_longitude_halves {A B : Graph V E} {X Y : Set V}
    (hsep : IsGraphSeparation T.G A B) (hX : X ⊆ V(A)) (hXbar : X ⊆ T.Ω.bar)
    (hY : Y ⊆ V(B)) (hYbar : Y ⊆ T.Ω.bar)
    (hmin : ∀ H K, IsGraphSeparation T.G H K → X ⊆ V(H) → Y ⊆ V(K) →
      (V(A) ∩ V(B)).ncard ≤ (V(H) ∩ V(K)).ncard) :
    ∃ (a b : V → V) (P Q : V → Graph V E),
      (∀ x ∈ V(A) ∩ V(B), a x ∈ X ∧ IsGraphPathWithEnds A (P x) (a x) x ∧ V(P x) ∩ V(B) = {x}) ∧
      (∀ x ∈ V(A) ∩ V(B), b x ∈ Y ∧ IsGraphPathWithEnds B (Q x) x (b x) ∧ V(Q x) ∩ V(A) = {x}) ∧
      (V(A) ∩ V(B)).Pairwise fun x y => Disjoint (V(P x) ∪ V(Q x)) (V(P y) ∪ V(Q y)) := by
  let Tₓ : Society V E := ⟨T.G, T.Ω.restrict X hXbar, T.finite_V, T.finite_E,
    (T.Ω.restrict_bar hXbar).symm ▸ hXbar.trans T.bar_subset⟩
  let Tᵧ : Society V E := ⟨T.G, T.Ω.restrict Y hYbar, T.finite_V, T.finite_E,
    (T.Ω.restrict_bar hYbar).symm ▸ hYbar.trans T.bar_subset⟩
  have hTx : Tₓ.Ω.bar = X := T.Ω.restrict_bar hXbar
  have hTy : Tᵧ.Ω.bar = Y := T.Ω.restrict_bar hYbar
  have hmin' (H K : Graph V E) (hHK : IsGraphSeparation T.G H K)
      (hH : Y ⊆ V(H)) (hK : X ⊆ V(K)) :
      (V(B) ∩ V(A)).ncard ≤ (V(H) ∩ V(K)).ncard := by
    rw [inter_comm V(B), inter_comm V(H)]
    exact hmin _ _ (IsGraphSeparation.symm hHK) hK hH
  obtain ⟨a, P, hP, hPd⟩ := exterior_linkage_of_minimum_separation (U := Tₓ)
    (IsGraphSeparation.symm hsep) hY hX hTx.symm.subset hmin'
  obtain ⟨b, Q, hQ, hQd⟩ := exterior_linkage_of_minimum_separation (U := Tᵧ)
    hsep hX hY hTy.symm.subset hmin
  have h₁ (x : V) (hx : x ∈ V(A) ∩ V(B)) :
      a x ∈ X ∧ IsGraphPathWithEnds A (P x) (a x) x ∧ V(P x) ∩ V(B) = {x} := by
    obtain ⟨hbar, hp, hm⟩ := hP x ⟨hx.2, Or.inl hx.1⟩
    exact ⟨hTx ▸ hbar, hp.symm.of_le (path_le_of_single_contact hsep hx.1 hp hm.subset), hm⟩
  have h₂ (x : V) (hx : x ∈ V(A) ∩ V(B)) :
      b x ∈ Y ∧ IsGraphPathWithEnds B (Q x) x (b x) ∧ V(Q x) ∩ V(A) = {x} := by
    obtain ⟨hbar, hp, hm⟩ := hQ x ⟨hx.1, Or.inl hx.2⟩
    exact ⟨hTy ▸ hbar, hp.of_le (path_le_of_single_contact (IsGraphSeparation.symm hsep) hx.2 hp hm.subset), hm⟩
  have cross {x y : V} (hx : x ∈ V(A) ∩ V(B)) (hy : y ∈ V(A) ∩ V(B)) (hxy : x ≠ y) :
      Disjoint V(P x) V(Q y) := by
    refine Set.disjoint_left.mpr fun z hzP hzQ => ?_
    have he₁ : z = x := mem_singleton_iff.mp
      ((h₁ x hx).2.2 ▸ ⟨hzP, (h₂ y hy).2.1.le.vertexSet_mono hzQ⟩)
    have he₂ : z = y := mem_singleton_iff.mp
      ((h₂ y hy).2.2 ▸ ⟨hzQ, (h₁ x hx).2.1.le.vertexSet_mono hzP⟩)
    exact hxy (he₁.symm.trans he₂)
  refine ⟨a, b, P, Q, h₁, h₂, ?_⟩
  intro x hx y hy hxy
  rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
  exact ⟨⟨hPd ⟨hx.2, Or.inl hx.1⟩ ⟨hy.2, Or.inl hy.1⟩ hxy, cross hx hy hxy⟩,
    ⟨(cross hy hx (Ne.symm hxy)).symm, hQd ⟨hx.1, Or.inl hx.2⟩ ⟨hy.1, Or.inl hy.2⟩ hxy⟩⟩


/-- A proper cyclic fence side with two distinct vertices is a closed interval. -/
theorem exists_closed_interval_of_fence {X : Set V}
    (hF : T.Ω.IsFence X (T.Ω.bar \ X)) {s : V} (hs : s ∈ T.Ω.bar \ X)
    {x y : V} (hx : x ∈ X) (hy : y ∈ X) (hxy : x ≠ y) :
    ∃ u v, u ∈ X ∧ v ∈ X ∧ u ≠ v ∧ X = closedSocietyInterval T.Ω u v := by
  classical
  obtain ⟨n, t, ht, hrange, hto⟩ := clockwise_enum_from hs.1
  let J := Finset.univ.filter fun i : Fin (n + 1) => t i ∈ X
  have hJmem (i : Fin (n + 1)) : i ∈ J ↔ t i ∈ X := by simp [J]
  obtain ⟨i, hi⟩ := (hrange.symm ▸ hF.1 hx : x ∈ range t)
  obtain ⟨j, hj⟩ := (hrange.symm ▸ hF.1 hy : y ∈ range t)
  have hJ : J.Nonempty := ⟨i, (hJmem i).mpr (hi.symm ▸ hx)⟩
  let lo := J.min' hJ
  let hi' := J.max' hJ
  have hlo := J.min'_mem hJ
  have hhi := J.max'_mem hJ
  have hlohi : lo < hi' := by
    have hle : lo ≤ hi' := J.min'_le _ hhi
    refine lt_of_le_of_ne hle (fun he => hxy ?_)
    have eqLo (u : Fin (n + 1)) (hu : u ∈ J) : u = lo :=
      le_antisymm (he.symm ▸ J.le_max' _ hu) (J.min'_le _ hu)
    exact hi.symm.trans ((congrArg t ((eqLo i ((hJmem i).mpr (hi.symm ▸ hx))).trans
      (eqLo j ((hJmem j).mpr (hj.symm ▸ hy))).symm)).trans hj)
  have holo : (0 : Fin (n + 1)) < lo :=
    lt_of_le_of_ne (Fin.zero_le _) (fun he => hs.2 (hto ▸ he.symm ▸ (hJmem lo).mp hlo))
  have hsI : s ∈ T.Ω.interval (t hi') (t lo) :=
    hto ▸ T.Ω.mem_interval_rotate_right ((mem_interval_iff_indices ht (holo.trans hlohi)).mpr ⟨holo, hlohi⟩)
  refine ⟨t lo, t hi', (hJmem _).mp hlo, (hJmem _).mp hhi,
    (List.nodup_ofFn.mp ht.1).ne hlohi.ne, ?_⟩
  ext z
  constructor
  · intro hz
    obtain ⟨q, rfl⟩ := (hrange.symm ▸ hF.1 hz : z ∈ range t)
    have hq := (hJmem q).mpr hz
    rcases (J.min'_le _ hq).lt_or_eq with h₁ | h₁
    · rcases (J.le_max' _ hq).lt_or_eq with h₂ | h₂
      · exact Or.inr ((mem_interval_iff_indices ht hlohi).mpr ⟨h₁, h₂⟩)
      · exact Or.inl (Or.inr (congrArg t h₂))
    · exact Or.inl (Or.inl (congrArg t h₁.symm))
  · rintro ((rfl | rfl) | hz)
    · exact (hJmem _).mp hlo
    · exact (hJmem _).mp hhi
    · by_contra! hnX
      have hne : z ≠ s := fun he => Set.disjoint_left.mp (T.Ω.disjoint_interval_swap _ _) hz (he.symm ▸ hsI)
      exact hF.2.2.2.2 _ ((hJmem _).mp hlo) _ ((hJmem _).mp hhi)
        ((List.nodup_ofFn.mp ht.1).ne hlohi.ne) _ ⟨hz.1.1, hnX⟩ _ hs hne
        (T.Ω.crosses_iff_interval.mpr (Or.inl ⟨hz, hsI⟩))

/-- Minimum-order caps based on complementary closed intervals. Both ends
of an interval are kept on the separator, and the strict interior preserves
a specified number of disjoint bumps. -/
structure CorneredMinimumBumpRegions (T : Society V E) (k r m : ℕ) where
  start : Fin r → V
  finish : Fin r → V
  roots : Fin r → Set V
  left : Fin r → Graph V E
  right : Fin r → Graph V E
  start_root : ∀ i, start i ∈ roots i
  finish_root : ∀ i, finish i ∈ roots i
  distinct_corners : ∀ i, start i ≠ finish i
  interval_eq : ∀ i, roots i = closedSocietyInterval T.Ω (start i) (finish i)
  roots_boundary : ∀ i, roots i ⊆ T.Ω.bar
  clockwise : ∀ f : Fin r → V, (∀ i, f i ∈ roots i) → T.Ω.IsClockwiseSeq (List.ofFn f)
  separation : ∀ i, IsGraphSeparation T.G (left i) (right i)
  roots_left : ∀ i, roots i ⊆ V(left i)
  roots_right : ∀ i, (T.Ω.bar \ roots i) ∪ {start i, finish i} ⊆ V(right i)
  order_le : ∀ i, (V(left i) ∩ V(right i)).ncard ≤ k
  minimum : ∀ i G H, IsGraphSeparation T.G G H → roots i ⊆ V(G) →
    (T.Ω.bar \ roots i) ∪ {start i, finish i} ⊆ V(H) →
    (V(left i) ∩ V(right i)).ncard ≤ (V(G) ∩ V(H)).ncard
  reaches_root : ∀ i v, v ∈ V(left i) \ V(right i) → ∃ x ∈ roots i,
    Nonempty (GraphWalk ((left i).induce (V(left i) \ V(right i))) v x)
  minimal_left : ∀ i G H, IsGraphSeparation T.G G H → roots i ⊆ V(G) →
    (T.Ω.bar \ roots i) ∪ {start i, finish i} ⊆ V(H) →
    (V(G) ∩ V(H)).ncard = (V(left i) ∩ V(right i)).ncard →
    G ≤ left i → G = left i
  uncrossed : Pairwise fun i j => V(left i) ∩ V(left j) ⊆ V(right i) ∩ V(right j)
  disjoint_interiors : Pairwise fun i j => Disjoint (V(left i) \ V(right i)) (V(left j) \ V(right j))
  interior_bumps : ∀ i, ∃ P : Fin m → Graph V E,
    Pairwise (fun j k => Disjoint V(P j) V(P k)) ∧
    ∀ j, ∃ a b, IsBump T (P j) a b ∧ P j ≤ left i ∧ Disjoint V(P j) V(right i)

/-- Forcing the two ends of each closed interval onto a minimum separator
costs at most two vertices of its order. Disjoint bump supports avoid that
separator except for at most as many bumps as its order. -/
theorem cornered_minimum_bump_regions_of_packing {k r m p : ℕ}
    (hr : 2 ≤ r) (hm : k + 2 + m ≤ p)
    (h : HasDisjointBumpRegionsPacking S k r p) :
    ∃ W ⊆ V(S.G), W.ncard ≤ k ∧ ∃ T : Society V E,
      T.G = deleteVertices S.G W ∧ S.Ω.IsRestriction Wᶜ T.Ω ∧
      Nonempty (CorneredMinimumBumpRegions T (k + 2) r m) := by
  classical
  obtain ⟨W, hW, hWcard, A, B, C, hAB, hC, hdis, horder⟩ := h
  let T : Society V E := ⟨deleteVertices S.G W, S.Ω.restrict (S.Ω.bar \ W) sdiff_subset,
    S.finite_V.subset sdiff_subset, S.finite_E.subset (deleteVertices_le _ _).edgeSet_mono,
    by rw [S.Ω.restrict_bar]; exact fun v hv => ⟨S.bar_subset hv.1, hv.2⟩⟩
  have hbar : T.Ω.bar = S.Ω.bar \ W := S.Ω.restrict_bar sdiff_subset
  have hΩ : S.Ω.IsRestriction Wᶜ T.Ω :=
    ⟨hbar, (S.Ω.isRestriction_restrict (sdiff_subset : S.Ω.bar \ W ⊆ S.Ω.bar)).2⟩
  let X (i : Fin r) := C i \ W
  have hXA (i : Fin r) : X i ⊆ V(A i) := (hC i).2.1
  have hX (i : Fin r) : X i ⊆ T.Ω.bar :=
    fun v hv => hbar.symm ▸ ⟨(hC i).1.1 hv.1, hv.2⟩
  have hY (i : Fin r) : T.Ω.bar \ X i ⊆ (S.Ω.bar \ C i) \ W := by
    rintro v ⟨hv, hn⟩
    have hv' : v ∈ S.Ω.bar \ W := hbar ▸ hv
    exact ⟨⟨hv'.1, fun h => hn ⟨h, hv'.2⟩⟩, hv'.2⟩
  have hXd : Pairwise fun i j => Disjoint (X i) (X j) := fun _ _ hij =>
    (hdis hij).mono (hXA _) (hXA _)
  have hXF (i : Fin r) : T.Ω.IsFence (X i) (T.Ω.bar \ X i) := by
    refine ⟨hX i, sdiff_subset, disjoint_sdiff_right, union_sdiff_cancel (hX i), ?_⟩
    intro a ha b hb hab c hc e he hce hcross
    exact (hC i).1.2.2.2.2 a ha.1 b hb.1 hab c (hY i hc).1 e (hY i he).1 hce
      ((hΩ.crosses_iff.mp hcross).2.2.2.2)
  have bumps (i : Fin r) : ∃ P : Fin p → Graph V E, Pairwise (fun i j => Disjoint V(P i) V(P j)) ∧
      ∀ j, ∃ a ∈ X i, ∃ b ∈ X i, IsBump T (P j) a b := by
    obtain ⟨hsep, _, P, hP, hp⟩ := hAB i
    refine ⟨P, hP, ?_⟩
    intro j
    obtain ⟨a, b, hb, hle, havo⟩ := hp j
    have hPT : P j ≤ T.G := hle.trans hsep.1
    have hfa : a ∈ T.Ω.bar := hbar.symm ▸
      And.intro hb.1.2.2.1 (hPT.vertexSet_mono hb.1.1.left_mem).2
    have hfb : b ∈ T.Ω.bar := hbar.symm ▸
      And.intro hb.1.2.2.2 (hPT.vertexSet_mono hb.1.1.right_mem).2
    have inX {v : V} (hv : v ∈ T.Ω.bar) (hvp : v ∈ V(P j)) : v ∈ X i :=
      by_contra fun hn => Set.disjoint_left.mp havo hvp ((hC i).2.2 (hY i ⟨hv, hn⟩))
    exact ⟨a, inX hfa hb.1.1.left_mem, b, inX hfb hb.1.1.right_mem,
      ⟨⟨hb.1.1.of_le hPT, hb.1.2.1, hfa, hfb⟩, fun v hv => hb.2 ⟨hv.1, hΩ.bar_subset hv.2⟩⟩⟩
  choose P hPd hP using bumps
  have pos : 0 < p := by omega
  have corner (i : Fin r) :
      ∃ u v, u ∈ X i ∧ v ∈ X i ∧ u ≠ v ∧ X i = closedSocietyInterval T.Ω u v := by
    let j : Fin r := if i.val = 0 then ⟨1, hr⟩ else ⟨0, by omega⟩
    have hji : j ≠ i := by
      intro he
      have hv := congrArg Fin.val he
      unfold j at hv
      split_ifs at hv with h <;> simp_all
    obtain ⟨s, hs, _, _, _⟩ := hP j ⟨0, pos⟩
    obtain ⟨x, hx, y, hy, hb⟩ := hP i ⟨0, pos⟩
    exact exists_closed_interval_of_fence (hXF i)
      ⟨hX j hs, fun hsi => Set.disjoint_left.mp (hXd hji) hs hsi⟩ hx hy hb.1.2.1
  choose u v hu hv huv hInt using corner
  let K (i : Fin r) : Set V := {u i, v i}
  let Y (i : Fin r) := (T.Ω.bar \ X i) ∪ K i
  have hK (i : Fin r) : K i ⊆ V(T.G) := by
    rintro a (rfl | rfl)
    · exact T.bar_subset (hX i (hu i))
    · exact T.bar_subset (hX i (hv i))
  have hYbar (i : Fin r) : Y i ⊆ T.Ω.bar := by
    rintro a (ha | ha)
    · exact ha.1
    · rcases ha with rfl | rfl
      · exact hX i (hu i)
      · exact hX i (hv i)
  have hYcross (i j : Fin r) (hne : i ≠ j) : X i ⊆ Y j :=
    fun a ha => Or.inl ⟨hX i ha, fun haj => Set.disjoint_left.mp (hXd hne) ha haj⟩
  have hsep (i : Fin r) : ∃ G H, IsGraphSeparation T.G G H ∧ X i ⊆ V(G) ∧
      Y i ⊆ V(H) ∧ (V(G) ∩ V(H)).ncard ≤ k + 2 := by
    let J : Graph V E := Graph.noEdge (K i) E
    let B' := subgraphUnion T.G (B i) J
    have hJ : J ≤ T.G := noEdge_le_iff.mpr (hK i)
    have hs := (hAB i).1
    have hvJ : V(J) = K i := rfl
    have hsep' : IsGraphSeparation T.G (A i) B' := by
      refine ⟨hs.1, subgraphUnion_le hs.2.1 hJ, ?_, ?_, ?_⟩
      · rw [vertexSet_subgraphUnion, ← union_assoc, hs.2.2.1, hvJ, union_eq_left.mpr (hK i)]
      · rw [edgeSet_subgraphUnion hs.2.1 hJ]
        change E(A i) ∪ (E(B i) ∪ ∅) = E(T.G)
        rw [union_empty]
        exact hs.2.2.2.1
      · rw [edgeSet_subgraphUnion hs.2.1 hJ]
        change Disjoint E(A i) (E(B i) ∪ ∅)
        rw [union_empty]
        exact hs.2.2.2.2
    refine ⟨A i, B', hsep', hXA i, ?_, ?_⟩
    · rw [vertexSet_subgraphUnion, hvJ]
      exact union_subset_union ((hY i).trans (hC i).2.2) Subset.rfl
    · rw [vertexSet_subgraphUnion, hvJ, inter_union_distrib_left]
      exact ((ncard_union_le _ _).trans (Nat.add_le_add (hAB i).2.1
        ((ncard_le_ncard inter_subset_right).trans (le_of_eq (ncard_pair (huv i))))))
  obtain ⟨G, H, hGH, hmeet⟩ :=
    exists_minimum_regions_of_covered_boundary_sides X Y hX hYbar hYcross hsep
  refine ⟨W, hW, hWcard, T, rfl, hΩ, ⟨⟨u, v, X, G, H, hu, hv, huv, hInt, hX, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩⟩
  · intro f hf
    apply hΩ.isClockwiseSeq_iff.mpr
    exact ⟨fun x hx => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      exact hX i (hf i),
      horder f (fun i => ⟨hΩ.bar_subset (hX i (hf i)), hXA i (hf i)⟩)⟩
  · exact fun i => (hGH i).1
  · exact fun i => (hGH i).2.1
  · exact fun i => (hGH i).2.2.1
  · exact fun i => (hGH i).2.2.2.1
  · exact fun i => (hGH i).2.2.2.2.1
  · exact fun i => (hGH i).2.2.2.2.2.1
  · exact fun i => (hGH i).2.2.2.2.2.2
  · exact hmeet
  · intro i j hij
    exact Set.disjoint_left.mpr fun x hx hy => hx.2 (hmeet hij ⟨hx.1, hy.1⟩).1
  · intro i
    obtain ⟨e, he⟩ := bumps_retained_at_cut (hGH i).1 (hGH i).2.1 (hGH i).2.2.2.1 hm
      (P i) (hPd i) (fun j => by obtain ⟨a, ha, b, _, hp⟩ := hP i j; exact ⟨a, ha, b, hp⟩)
    exact ⟨P i ∘ e, fun _ _ h => hPd i (e.injective.ne h), he⟩

/-- Removing vertices of a minimum interface preserves the minimum order
after subtracting those vertices from both boundary sides. Each surviving
longitude avoids all the removed vertices. -/
theorem minimum_separation_after_deleting_shared_vertices
    {A B : Graph V E} {X Y Z : Set V}
    (hsep : IsGraphSeparation T.G A B) (hX : X ⊆ V(A)) (hXbar : X ⊆ T.Ω.bar)
    (hY : Y ⊆ V(B)) (hYbar : Y ⊆ T.Ω.bar) (hZ : Z ⊆ V(A) ∩ V(B))
    (hmin : ∀ G H, IsGraphSeparation T.G G H → X ⊆ V(G) → Y ⊆ V(H) →
      (V(A) ∩ V(B)).ncard ≤ (V(G) ∩ V(H)).ncard)
    {G H : Graph V E} (hGH : IsGraphSeparation (deleteVertices T.G Z) G H)
    (hG : X \ Z ⊆ V(G)) (hH : Y \ Z ⊆ V(H)) :
    ((V(A) ∩ V(B)) \ Z).ncard ≤ (V(G) ∩ V(H)).ncard := by
  classical
  obtain ⟨a, b, P, Q, hP, hQ, hd⟩ :=
    minimum_separation_longitude_halves hsep hX hXbar hY hYbar hmin
  let I := (V(A) ∩ V(B)) \ Z
  have hit (i : I) : ∃ z ∈ V(G) ∩ V(H), z ∈ V(P i.val) ∪ V(Q i.val) := by
    obtain ⟨ha, hp, hcut⟩ := hP i.val i.property.1
    obtain ⟨hb, hq, _⟩ := hQ i.val i.property.1
    have hi : V(P i.val) ∩ V(Q i.val) = {i.val} := by
      refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hp.right_mem, hq.left_mem⟩)
      intro x hx
      exact hcut ▸ (show x ∈ V(P i.val) ∩ V(B) from ⟨hx.1, hq.le.vertexSet_mono hx.2⟩)
    let R := subgraphUnion T.G (P i.val) (Q i.val)
    have hR := (hp.mono hsep.1).subgraphUnion (hq.mono hsep.2.1) hi
    have hRV : V(R) = V(P i.val) ∪ V(Q i.val) := vertexSet_subgraphUnion _ _ _
    have havoid : Disjoint V(R) Z := by
      refine Set.disjoint_left.mpr ?_
      intro z hz hzZ
      exact Set.disjoint_left.mp (hd i.property.1 (hZ hzZ) (fun he => i.property.2 (he.symm ▸ hzZ)))
        (hRV ▸ hz) (Or.inl (hP z (hZ hzZ)).2.1.right_mem)
    have hR' := hR.of_le (le_deleteVertices hR.le havoid)
    have ham : a i.val ∈ V(R) := hR.left_mem
    have hbm : b i.val ∈ V(R) := hR.right_mem
    obtain ⟨z, hz, hsepZ⟩ := exists_mem_inter_of_isGraphPathWithEnds hGH hR'
      (hG ⟨ha, fun h => Set.disjoint_left.mp havoid ham h⟩)
      (hH ⟨hb, fun h => Set.disjoint_left.mp havoid hbm h⟩)
    exact ⟨z, hsepZ, hRV ▸ hz⟩
  choose f hf hmem using hit
  have hfi : Function.Injective f := by
    intro x y he
    by_contra hn
    exact Set.disjoint_left.mp (hd x.property.1 y.property.1 (fun e => hn (Subtype.ext e)))
      (hmem x) (he.symm ▸ hmem y)
  rw [← Nat.card_coe_set_eq, ← ncard_range_of_injective hfi]
  exact ncard_le_ncard (range_subset_iff.mpr hf)
    (T.finite_V.subset
      (inter_subset_left.trans (hGH.1.trans (deleteVertices_le _ _)).vertexSet_mono))

private theorem select_with_shared_intersections {k r m : ℕ} (F : Fin r → Finset V)
    [DecidableEq V] (hsize : ∀ i, (F i).card ≤ k)
    (hm : intersectionSelectionBound k ((m - 1) * 2 ^ k + 1) ≤ r) :
    ∃ e : Fin m ↪o Fin r, ∃ C : Finset V, C.card ≤ k ∧
      (∀ i, C ⊆ F (e i)) ∧ ∀ i j, i ≠ j → F (e i) ∩ F (e j) = C := by
  classical
  obtain ⟨J, _, hJ, W, hW, hcap⟩ :=
    select_with_bounded_intersections Finset.univ F (fun i _ => hsize i) (by simpa using hm)
  let profile (i : Fin r) := F i ∩ W
  have hmem (i : Fin r) (_ : i ∈ J) : profile i ∈ W.powerset :=
    Finset.mem_powerset.mpr Finset.inter_subset_right
  have hcard : W.powerset.card * (m - 1) < J.card := by
    rw [Finset.card_powerset, hJ]
    have h := Nat.mul_le_mul_right (m - 1) (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hW)
    rw [Nat.mul_comm (2 ^ k) (m - 1)] at h
    omega
  obtain ⟨C, hCW, hC⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmem hcard
  let F' := J.filter fun i => profile i = C
  have hm' : m ≤ F'.card := by
    change m - 1 < F'.card at hC
    omega
  let e := F'.orderEmbOfCardLe hm'
  have he (i : Fin m) := Finset.mem_filter.mp (F'.orderEmbOfCardLe_mem hm' i)
  refine ⟨e, C, (Finset.card_le_card (Finset.mem_powerset.mp hCW)).trans hW,
    ?_, ?_⟩
  · intro i
    rw [← (he i).2]
    exact Finset.inter_subset_left
  · intro i j hij
    apply Finset.Subset.antisymm
    · intro x hx
      have hxW := hcap _ (he i).1 _ (he j).1 (e.injective.ne hij) hx
      exact (he i).2 ▸ (show x ∈ profile (e i) from Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, hxW⟩)
    · intro x hx
      have h₁ : x ∈ profile (e i) := (he i).2.symm ▸ hx
      have h₂ : x ∈ profile (e j) := (he j).2.symm ▸ hx
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h₁).1, (Finset.mem_inter.mp h₂).1⟩

/-- For an uncrossed family of minimum-order regions, one bounded set of
vertices suffices to remove every overlap in a large subfamily, preserving
minimality against the restricted boundary sets. -/
theorem select_uncrossed_regions_for_shared_deletion
    {k r m : ℕ} (A B : Fin r → Graph V E) (X Y : Fin r → Set V)
    (hsep : ∀ i, IsGraphSeparation T.G (A i) (B i))
    (hX : ∀ i, X i ⊆ V(A i)) (hX' : ∀ i, X i ⊆ T.Ω.bar)
    (hY : ∀ i, Y i ⊆ V(B i)) (hY' : ∀ i, Y i ⊆ T.Ω.bar)
    (horder : ∀ i, (V(A i) ∩ V(B i)).ncard ≤ k)
    (hmin : ∀ i G H, IsGraphSeparation T.G G H → X i ⊆ V(G) → Y i ⊆ V(H) →
      (V(A i) ∩ V(B i)).ncard ≤ (V(G) ∩ V(H)).ncard)
    (huncross : Pairwise fun i j => V(A i) ∩ V(A j) ⊆ V(B i) ∩ V(B j))
    (hpos : 0 < m)
    (hlarge : intersectionSelectionBound k ((m - 1) * 2 ^ k + 1) ≤ r) :
    ∃ (e : Fin m ↪o Fin r) (Z : Set V), Z ⊆ V(T.G) ∧ Z.ncard ≤ k ∧
      (∀ i, Z ⊆ V(A (e i)) ∩ V(B (e i))) ∧
      (Pairwise fun i j => Disjoint (V(A (e i)) \ Z) (V(A (e j)) \ Z)) ∧
      (∀ i G H, IsGraphSeparation (deleteVertices T.G Z) G H →
        X (e i) \ Z ⊆ V(G) → Y (e i) \ Z ⊆ V(H) →
        ((V(A (e i)) ∩ V(B (e i))) \ Z).ncard ≤ (V(G) ∩ V(H)).ncard) := by
  classical
  let C (i : Fin r) := V(A i) ∩ V(B i)
  have hfin (i : Fin r) : (C i).Finite :=
    T.finite_V.subset (inter_subset_left.trans (hsep i).1.vertexSet_mono)
  let F (i : Fin r) := (hfin i).toFinset
  have hc (i : Fin r) : (F i).card ≤ k := by
    rw [← ncard_coe_finset, show (↑(F i) : Set V) = C i from (hfin i).coe_toFinset]
    exact horder i
  obtain ⟨e, K, hK, hi, hd⟩ := select_with_shared_intersections F hc hlarge
  let Z := (↑K : Set V)
  have hsub (i : Fin m) : Z ⊆ C (e i) := fun a ha => (hfin _).mem_toFinset.mp (hi i ha)
  have hz : Z ⊆ V(T.G) := fun x hx =>
    (hsep (e ⟨0, hpos⟩)).1.vertexSet_mono (hsub ⟨0, hpos⟩ hx).1
  refine ⟨e, Z, hz, by exact (ncard_coe_finset K).trans_le hK, hsub, ?_, ?_⟩
  · intro i j hij
    refine Set.disjoint_left.mpr ?_
    rintro x ⟨hx, hn⟩ ⟨hy, _⟩
    obtain ⟨hx', hy'⟩ := huncross (e.injective.ne hij) ⟨hx, hy⟩
    apply hn
    have hxi : x ∈ F (e i) := (hfin _).mem_toFinset.mpr ⟨hx, hx'⟩
    have hxj : x ∈ F (e j) := (hfin _).mem_toFinset.mpr ⟨hy, hy'⟩
    change x ∈ K
    exact hd i j hij ▸ (show x ∈ F (e i) ∩ F (e j) from Finset.mem_inter.mpr ⟨hxi, hxj⟩)
  · intro i G H hG hleft hright
    exact minimum_separation_after_deleting_shared_vertices (hsep (e i)) (hX (e i))
      (hX' (e i)) (hY (e i)) (hY' (e i)) (hsub i) (hmin (e i)) hG hleft hright

/-- A large cornered family has a subfamily whose overlaps form one bounded
subset of every separating interface. Removing that set makes the left
graphs disjoint and preserves the old minimum-order certificates. -/
theorem CorneredMinimumBumpRegions.select_for_shared_deletion
    {k r m q : ℕ} (R : CorneredMinimumBumpRegions T k r q)
    (hpos : 0 < m)
    (hlarge : intersectionSelectionBound k ((m - 1) * 2 ^ k + 1) ≤ r) :
    ∃ (e : Fin m ↪o Fin r) (Z : Set V), Z ⊆ V(T.G) ∧ Z.ncard ≤ k ∧
      (∀ i, Z ⊆ V(R.left (e i)) ∩ V(R.right (e i))) ∧
      (Pairwise fun i j => Disjoint (V(R.left (e i)) \ Z) (V(R.left (e j)) \ Z)) ∧
      (∀ i G H, IsGraphSeparation (deleteVertices T.G Z) G H →
        R.roots (e i) \ Z ⊆ V(G) →
        (((T.Ω.bar \ R.roots (e i)) ∪ {R.start (e i), R.finish (e i)}) \ Z) ⊆ V(H) →
        ((V(R.left (e i)) ∩ V(R.right (e i))) \ Z).ncard ≤ (V(G) ∩ V(H)).ncard) := by
  apply select_uncrossed_regions_for_shared_deletion R.left R.right R.roots
    (fun i => (T.Ω.bar \ R.roots i) ∪ {R.start i, R.finish i}) R.separation R.roots_left
    R.roots_boundary R.roots_right ?_ R.order_le R.minimum R.uncrossed hpos hlarge
  intro i x hx
  rcases hx with hx | hx
  · exact hx.1
  · rcases hx with rfl | rfl
    · exact R.roots_boundary i (R.start_root i)
    · exact R.roots_boundary i (R.finish_root i)

private theorem disjoint_closed_reverse {Ω : CyclicPerm V} {u v : V} :
    Disjoint (Ω.interval u v) (closedSocietyInterval Ω v u) := by
  refine Set.disjoint_left.mpr ?_
  rintro x hx ((hv | hu) | h)
  · exact Ω.not_mem_interval_right u v (hv ▸ hx)
  · exact Ω.not_mem_interval_left u v (hu ▸ hx)
  · exact Set.disjoint_left.mp (Ω.disjoint_interval_swap u v) hx h

private theorem closed_interval_move_end {Ω : CyclicPerm V} {u v a w : V}
    (ha : a ∈ Ω.interval u v) (hw : w ∈ Ω.interval v u) :
    closedSocietyInterval Ω u v ∪ insert w (closedSocietyInterval Ω v u ∩ Ω.interval a w) =
      closedSocietyInterval Ω u w ∧
    insert w (closedSocietyInterval Ω v u ∩ Ω.interval w a) = closedSocietyInterval Ω w u := by
  have hvuw := Ω.mem_interval_rotate_right hw
  have havw := Ω.mem_interval_right_of_mem_interval_left hvuw ha
  have huw_a := Ω.mem_interval_left_of_mem_interval_right (Ω.mem_interval_rotate_left hw) ha
  have haw := Ω.interval_subset_interval_left hvuw ha
  have hL : closedSocietyInterval Ω v u ∩ Ω.interval a w = {v} ∪ Ω.interval v w := by
    rw [Ω.interval_eq_union_of_mem havw]
    ext x
    constructor
    · rintro ⟨hx, (h | h) | h⟩
      · exact (Set.disjoint_left.mp disjoint_closed_reverse (Ω.interval_subset_interval_right ha h) hx).elim
      · exact Or.inl h
      · exact Or.inr h
    · rintro (rfl | h)
      · exact ⟨Or.inl (Or.inl rfl), Or.inl (Or.inr rfl)⟩
      · exact ⟨Or.inr (Ω.interval_subset_interval_left hw h), Or.inr h⟩
  have hR : closedSocietyInterval Ω v u ∩ Ω.interval w a = {u} ∪ Ω.interval w u := by
    rw [Ω.interval_eq_union_of_mem huw_a]
    ext x
    constructor
    · rintro ⟨hx, (h | h) | h⟩
      · exact Or.inr h
      · exact Or.inl h
      · exact (Set.disjoint_left.mp disjoint_closed_reverse (Ω.interval_subset_interval_left ha h) hx).elim
    · rintro (rfl | h)
      · exact ⟨Or.inl (Or.inr rfl), Or.inl (Or.inr rfl)⟩
      · exact ⟨Or.inr (Ω.interval_subset_interval_right hw h), Or.inl (Or.inl h)⟩
  constructor
  · rw [hL, closedSocietyInterval, closedSocietyInterval, Ω.interval_eq_union_of_mem hvuw]
    ext x
    simp only [mem_union, mem_insert_iff, mem_singleton_iff]
    tauto
  · rw [hR, closedSocietyInterval]
    ext x
    simp only [mem_union, mem_insert_iff, mem_singleton_iff]
    tauto

theorem closed_interval_subset_bar {Ω : CyclicPerm V} {u v : V}
    (hu : u ∈ Ω.bar) (hv : v ∈ Ω.bar) : closedSocietyInterval Ω u v ⊆ Ω.bar := by
  rintro x ((rfl | rfl) | h)
  · exact hu
  · exact hv
  · exact h.1.1

/-- An outsider gate can replace the right end of a closed-interval base.
The left graph expands, the right graph shrinks, and the new separator is
strictly smaller while still attaining the minimum order for its base. -/
theorem extend_minimum_closed_interval_to_boundary_gate
    {A B : Graph V E} {u v w : V}
    (hsep : IsGraphSeparation T.G A B) (hnc : ¬ ∃ P Q, T.IsCross P Q)
    (hu : u ∈ T.Ω.bar) (hv : v ∈ T.Ω.bar)
    (hL : closedSocietyInterval T.Ω u v ⊆ V(A))
    (hR : closedSocietyInterval T.Ω v u ⊆ V(B))
    (hw : w ∈ V(A) ∩ V(B)) (hwI : w ∈ T.Ω.interval v u)
    (hmin : ∀ G H, IsGraphSeparation T.G G H → closedSocietyInterval T.Ω u v ⊆ V(G) →
      closedSocietyInterval T.Ω v u ⊆ V(H) → (V(A) ∩ V(B)).ncard ≤ (V(G) ∩ V(H)).ncard) :
    ∃ A' B', IsGraphSeparation T.G A' B' ∧ A ≤ A' ∧ B' ≤ B ∧
      closedSocietyInterval T.Ω u w ⊆ V(A') ∧ closedSocietyInterval T.Ω w u ⊆ V(B') ∧
      V(A') ∩ V(B') = V(A) ∩ V(B') ∧ (V(A') ∩ V(B')).ncard < (V(A) ∩ V(B)).ncard ∧
      (∀ G H, IsGraphSeparation T.G G H → closedSocietyInterval T.Ω u w ⊆ V(G) →
        closedSocietyInterval T.Ω w u ⊆ V(H) → (V(A') ∩ V(B')).ncard ≤ (V(G) ∩ V(H)).ncard) ∧
      (∀ {H : Graph V E}, H ≤ deleteVertices B {w} → IsGraphConnected H →
        (V(H) ∩ (closedSocietyInterval T.Ω w u ∪ V(B'))).Nonempty → H ≤ B') ∧
      Disjoint V(B') (insert v (T.Ω.interval v w)) := by
  obtain ⟨a, b, P, Q, hP, hQ, hdis⟩ :=
    minimum_separation_longitude_halves hsep hL (closed_interval_subset_bar hu hv)
      hR (closed_interval_subset_bar hv hu) hmin
  have hwX : w ∉ closedSocietyInterval T.Ω u v :=
    Set.disjoint_left.mp disjoint_closed_reverse hwI
  have haw : a w ≠ w := fun he => hwX (he ▸ (hP w hw).1)
  have hha : a w ∉ V(B) := fun h =>
    haw (mem_singleton_iff.mp ((hP w hw).2.2 ▸ ⟨(hP w hw).2.1.left_mem, h⟩))
  have ha : a w ∈ T.Ω.interval u v := by
    rcases (hP w hw).1 with (h | h) | h
    · exact (hha (h.symm ▸ hR (Or.inl (Or.inr rfl)))).elim
    · exact (hha (h.symm ▸ hR (Or.inl (Or.inl rfl)))).elim
    · exact h
  have hvI : v ∈ T.Ω.interval (a w) w :=
    T.Ω.mem_interval_right_of_mem_interval_left (T.Ω.mem_interval_rotate_right hwI) ha
  refine ?_
  have hXpYp := closed_interval_move_end ha hwI
  -- Use the clean inward longitude to ensure that the dropped corner
  -- belongs to the opposite component of the old right graph.
  obtain ⟨A', B', hs', hAA', hB'B, hX', hY', hI', hlt', hm', hkeep', havoid⟩ :=
    shift_minimum_separation_at_outside_boundary_gate hsep hnc
      hL (closed_interval_subset_bar hu hv) hR (closed_interval_subset_bar hv hu)
      hw (Or.inr hwI) hwX
      ⟨hL (Or.inl (Or.inr rfl)), hR (Or.inl (Or.inl rfl))⟩
      hvI hP (fun x hx => ⟨(hQ x hx).1, (hQ x hx).2.1⟩) hdis
  rw [hXpYp.1] at hX'
  rw [hXpYp.2] at hY'
  rw [hXpYp.1, hXpYp.2] at hm'
  refine ⟨A', B', hs', hAA', hB'B, hX', hY', hI', hlt', hm', ?_, ?_⟩
  swap
  · refine havoid.mono_right ?_
    rintro x (rfl | hx)
    · exact hvI
    · exact T.Ω.interval_subset_interval_right hvI hx
  intro H hH hconn hmeet
  obtain ⟨x, hxH, hx⟩ := hmeet
  refine hkeep' hH hconn ⟨x, hxH, ?_⟩
  rcases hx with hx | hx
  · rcases (hXpYp.2.symm ▸ hx : x ∈ insert w
      (closedSocietyInterval T.Ω v u ∩ T.Ω.interval w (a w))) with he | hx
    · exact ((hH.vertexSet_mono hxH).2 (mem_singleton_iff.mpr he)).elim
    · exact Or.inl hx.2
  · exact Or.inr hx

/-- The same change of base can replace the left end of the interval. -/
theorem extend_minimum_closed_interval_from_boundary_gate
    {A B : Graph V E} {u v w : V}
    (hsep : IsGraphSeparation T.G A B) (hnc : ¬ ∃ P Q, T.IsCross P Q)
    (hu : u ∈ T.Ω.bar) (hv : v ∈ T.Ω.bar)
    (hL : closedSocietyInterval T.Ω u v ⊆ V(A))
    (hR : closedSocietyInterval T.Ω v u ⊆ V(B))
    (hw : w ∈ V(A) ∩ V(B)) (hwI : w ∈ T.Ω.interval v u)
    (hmin : ∀ G H, IsGraphSeparation T.G G H → closedSocietyInterval T.Ω u v ⊆ V(G) →
      closedSocietyInterval T.Ω v u ⊆ V(H) → (V(A) ∩ V(B)).ncard ≤ (V(G) ∩ V(H)).ncard) :
    ∃ A' B', IsGraphSeparation T.G A' B' ∧ A ≤ A' ∧ B' ≤ B ∧
      closedSocietyInterval T.Ω w v ⊆ V(A') ∧ closedSocietyInterval T.Ω v w ⊆ V(B') ∧
      V(A') ∩ V(B') = V(A) ∩ V(B') ∧ (V(A') ∩ V(B')).ncard < (V(A) ∩ V(B)).ncard ∧
      (∀ G H, IsGraphSeparation T.G G H → closedSocietyInterval T.Ω w v ⊆ V(G) →
        closedSocietyInterval T.Ω v w ⊆ V(H) → (V(A') ∩ V(B')).ncard ≤ (V(G) ∩ V(H)).ncard) ∧
      (∀ {H : Graph V E}, H ≤ deleteVertices B {w} → IsGraphConnected H →
        (V(H) ∩ (closedSocietyInterval T.Ω v w ∪ V(B'))).Nonempty → H ≤ B') ∧
      Disjoint V(B') (insert u (T.Ω.interval w u)) := by
  let U : Society V E := ⟨T.G, T.Ω.reverse, T.finite_V, T.finite_E, T.bar_subset⟩
  have hu' : u ∈ U.Ω.bar := hu
  have hv' : v ∈ U.Ω.bar := hv
  have rev (a b : V) : closedSocietyInterval U.Ω a b = closedSocietyInterval T.Ω b a := by
    change closedSocietyInterval T.Ω⁻¹ a b = closedSocietyInterval T.Ω b a
    rw [closedSocietyInterval, closedSocietyInterval, GraphMinor.GM14.interval_reverse, pair_comm a b]
  have hno : ¬ ∃ P Q, U.IsCross P Q := by
    rintro ⟨P, Q, hd, a, b, c, d, hp, hq, ho⟩
    exact hnc ⟨P, Q, hd, a, b, c, d, hp, hq, (GraphMinor.GM14.crosses_reverse_iff T.Ω).mp ho⟩
  have hwI' : w ∈ U.Ω.interval u v := by
    change w ∈ T.Ω⁻¹.interval u v
    rwa [GraphMinor.GM14.interval_reverse]
  have hmin' (G H : Graph V E) (hGH : IsGraphSeparation U.G G H)
      (hGl : closedSocietyInterval U.Ω v u ⊆ V(G))
      (hHr : closedSocietyInterval U.Ω u v ⊆ V(H)) :
      (V(A) ∩ V(B)).ncard ≤ (V(G) ∩ V(H)).ncard :=
    hmin _ _ hGH (rev v u ▸ hGl) (rev u v ▸ hHr)
  have h := extend_minimum_closed_interval_to_boundary_gate (T := U) hsep hno hv' hu'
    ((rev v u).symm ▸ hL) ((rev u v).symm ▸ hR) hw hwI' hmin'
  have hI : U.Ω.interval u w = T.Ω.interval w u :=
    GraphMinor.GM14.interval_reverse _ _ _
  rw [rev v w, rev w v, hI] at h
  exact h

theorem closed_intervals_cover_bar {Ω : CyclicPerm V} {u v : V}
    (hu : u ∈ Ω.bar) (hv : v ∈ Ω.bar) (hne : u ≠ v) :
    closedSocietyInterval Ω u v ∪ closedSocietyInterval Ω v u = Ω.bar := by
  refine (union_subset (closed_interval_subset_bar hu hv) (closed_interval_subset_bar hv hu)).antisymm ?_
  intro x hx
  by_cases hxu : x = u
  · exact Or.inl (Or.inl (Or.inl hxu))
  by_cases hxv : x = v
  · exact Or.inl (Or.inl (Or.inr hxv))
  rcases Ω.mem_interval_or_interval_swap hu hv hx hne hxu hxv with ha | hb
  · exact Or.inl (Or.inr ha)
  · exact Or.inr (Or.inr hb)

private theorem closed_interval_eq_index_image {Ω : CyclicPerm V}
    {n : ℕ} {t : Fin n → V} (ht : Ω.IsClockwiseSeq (List.ofFn t)) (hbar : range t = Ω.bar)
    {u v : Fin n} (huv : u < v) :
    closedSocietyInterval Ω (t u) (t v) = t '' Icc u v := by
  ext x
  constructor
  · rintro ((rfl | rfl) | hx)
    · exact ⟨u, ⟨le_rfl, huv.le⟩, rfl⟩
    · exact ⟨v, ⟨huv.le, le_rfl⟩, rfl⟩
    · obtain ⟨i, rfl⟩ := (hbar.symm ▸ hx.1.1 : x ∈ range t)
      obtain ⟨hu, hv⟩ := (mem_interval_iff_indices ht huv).mp hx
      exact ⟨i, ⟨hu.le, hv.le⟩, rfl⟩
  · rintro ⟨i, ⟨hi, hj⟩, rfl⟩
    rcases hi.lt_or_eq with hi | rfl
    · rcases hj.lt_or_eq with hj | rfl
      · exact Or.inr ((mem_interval_iff_indices ht huv).mpr ⟨hi, hj⟩)
      · exact Or.inl (Or.inr rfl)
    · exact Or.inl (Or.inl rfl)

/-- Inside a prescribed linear span, a minimum separation between complementary
closed intervals can remove every boundary gate other than its two ends.
Each inward shift retains at least half the protected bumps, and the cap
avoids prescribed connected subgraphs anchored outside the span. -/
theorem exists_minimum_closed_interval_with_two_boundary_gates_preserving_bumps
    {n : ℕ} {t : Fin n → V} (ht : T.Ω.IsClockwiseSeq (List.ofFn t))
    (hbar : range t = T.Ω.bar) (hnc : ¬ ∃ P Q, T.IsCross P Q)
    {l r u v : Fin n} (hlu : l ≤ u) (huv : u < v) (hvr : v ≤ r)
    {A B : Graph V E} {m q : ℕ} (P : Fin m → Graph V E) (a b : Fin m → V)
    (hP : ∀ i, IsBump T (P i) (a i) (b i))
    (hPA : ∀ i, P i ≤ A) (hd : ∀ i, Disjoint V(P i) V(B))
    (hm : (q - 1) * 2 ^ (V(A) ∩ V(B)).ncard + 1 ≤ m)
    (hspan : ∀ i, t i ∈ V(A) → i ∈ Icc l r)
    {ι : Type} (F : ι → Graph V E)
    (hF : ∀ i, F i ≤ T.G ∧ IsGraphConnected (F i) ∧ ∃ j ∉ Icc l r, t j ∈ V(F i))
    (hAF : ∀ i, Disjoint V(A) V(F i))
    (hsep : IsGraphSeparation T.G A B)
    (hL : closedSocietyInterval T.Ω (t u) (t v) ⊆ V(A))
    (hR : closedSocietyInterval T.Ω (t v) (t u) ⊆ V(B))
    (hmin : ∀ G H, IsGraphSeparation T.G G H →
      closedSocietyInterval T.Ω (t u) (t v) ⊆ V(G) →
      closedSocietyInterval T.Ω (t v) (t u) ⊆ V(H) →
      (V(A) ∩ V(B)).ncard ≤ (V(G) ∩ V(H)).ncard) :
    ∃ (u' v' : Fin n) (A' B' : Graph V E), l ≤ u' ∧ u' < v' ∧ v' ≤ r ∧
      IsGraphSeparation T.G A' B' ∧
      closedSocietyInterval T.Ω (t u') (t v') ⊆ V(A') ∧
      closedSocietyInterval T.Ω (t v') (t u') ⊆ V(B') ∧
      (V(A') ∩ V(B')).ncard ≤ (V(A) ∩ V(B)).ncard ∧
      (V(A') ∩ V(B')) ∩ T.Ω.bar = {t u', t v'} ∧
      (∃ K : Finset (Fin m), (q - 1) * 2 ^ (V(A') ∩ V(B')).ncard + 1 ≤ K.card ∧
        ∀ i ∈ K, P i ≤ A' ∧ Disjoint V(P i) V(B')) ∧
      (∀ i, t i ∈ V(A') → i ∈ Icc l r) ∧
      (∀ i, Disjoint V(A') V(F i)) ∧
      (∀ G H, IsGraphSeparation T.G G H →
        closedSocietyInterval T.Ω (t u') (t v') ⊆ V(G) →
        closedSocietyInterval T.Ω (t v') (t u') ⊆ V(H) →
        (V(A') ∩ V(B')).ncard ≤ (V(G) ∩ V(H)).ncard) := by
  classical
  have him : ∀ i, t i ∈ T.Ω.bar := fun i => hbar ▸ mem_range_self i
  have hinj := List.nodup_ofFn.mp ht.1
  let need (k : ℕ) := (q - 1) * 2 ^ k + 1
  have hneed {k j : ℕ} (h : k ≤ j) : need k ≤ need j :=
    Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) h)) _
  have hsplit {k : ℕ} (hk : 0 < k) : 2 * need (k - 1) = need k + 1 := by
    have hp : 2 ^ k = 2 ^ (k - 1) * 2 := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega]
      rw [pow_succ]
    simp only [need, hp, ← Nat.mul_assoc]
    omega
  choose f hf using fun i => show b i ∈ range t from hbar.symm ▸ (hP i).1.2.2.2
  let cand (k : ℕ) :=
    ∃ (u' v' : Fin n) (A' B' : Graph V E), l ≤ u' ∧ u' < v' ∧ v' ≤ r ∧
      IsGraphSeparation T.G A' B' ∧
      closedSocietyInterval T.Ω (t u') (t v') ⊆ V(A') ∧
      closedSocietyInterval T.Ω (t v') (t u') ⊆ V(B') ∧
      (V(A') ∩ V(B')).ncard = k ∧
      (∃ K : Finset (Fin m), need k ≤ K.card ∧
        ∀ i ∈ K, P i ≤ A' ∧ Disjoint V(P i) V(B')) ∧
      (∀ i, t i ∈ V(A') → i ∈ Icc l r) ∧
      (∀ i, Disjoint V(A') V(F i)) ∧
      (∀ G H, IsGraphSeparation T.G G H →
        closedSocietyInterval T.Ω (t u') (t v') ⊆ V(G) →
        closedSocietyInterval T.Ω (t v') (t u') ⊆ V(H) →
        (V(A') ∩ V(B')).ncard ≤ (V(G) ∩ V(H)).ncard)
  have hc : cand (V(A) ∩ V(B)).ncard :=
    ⟨u, v, A, B, hlu, huv, hvr, hsep, hL, hR, rfl,
      ⟨Finset.univ, by simpa only [need, Finset.card_univ, Fintype.card_fin] using hm,
        fun i _ => ⟨hPA i, hd i⟩⟩, hspan, hAF, hmin⟩
  let hne : ∃ k, cand k := ⟨_, hc⟩
  obtain ⟨u', v', A', B', hlu', huv', hvr', hs', hL', hR', hCard, ⟨K, hK, hKP⟩, hspan', hAF', hmin'⟩ :=
    Nat.find_spec hne
  have no_smaller (i j : Fin n) (hli : l ≤ i) (hij : i < j) (hjr : j ≤ r)
      (G H : Graph V E) (hGH : IsGraphSeparation T.G G H)
      (hG : closedSocietyInterval T.Ω (t i) (t j) ⊆ V(G))
      (hH : closedSocietyInterval T.Ω (t j) (t i) ⊆ V(H))
      (hsmall : (V(G) ∩ V(H)).ncard < (V(A') ∩ V(B')).ncard)
      (J : Finset (Fin m)) (hJ : need (V(G) ∩ V(H)).ncard ≤ J.card)
      (hJP : ∀ j ∈ J, P j ≤ G ∧ Disjoint V(P j) V(H))
      (hGspan : ∀ j, t j ∈ V(G) → j ∈ Icc l r)
      (hGF : ∀ i, Disjoint V(G) V(F i))
      (hnewmin : ∀ A'' B'', IsGraphSeparation T.G A'' B'' →
        closedSocietyInterval T.Ω (t i) (t j) ⊆ V(A'') →
        closedSocietyInterval T.Ω (t j) (t i) ⊆ V(B'') →
        (V(G) ∩ V(H)).ncard ≤ (V(A'') ∩ V(B'')).ncard) : False := by
    have hnew : cand (V(G) ∩ V(H)).ncard :=
      ⟨i, j, G, H, hli, hij, hjr, hGH, hG, hH, rfl, ⟨J, hJ, hJP⟩, hGspan, hGF, hnewmin⟩
    exact (not_lt_of_ge (Nat.find_min' hne hnew)) (hCard ▸ hsmall)
  have expands (i j : Fin n) (hli : l ≤ i) (hij : i < j) (hjr : j ≤ r)
      (G H : Graph V E) (hGH : IsGraphSeparation T.G G H) (hAG : A' ≤ G) (hHB : H ≤ B')
      (hG : closedSocietyInterval T.Ω (t i) (t j) ⊆ V(G))
      (hH : closedSocietyInterval T.Ω (t j) (t i) ⊆ V(H))
      {w : V} (hw : w ∈ V(A'))
      (hkeep : ∀ {J : Graph V E}, J ≤ deleteVertices B' {w} → IsGraphConnected J →
        (V(J) ∩ (closedSocietyInterval T.Ω (t j) (t i) ∪ V(H))).Nonempty → J ≤ H)
      (hcut : V(G) ∩ V(H) = V(A') ∩ V(H))
      (hsmall : (V(G) ∩ V(H)).ncard < (V(A') ∩ V(B')).ncard)
      (hnewmin : ∀ A'' B'', IsGraphSeparation T.G A'' B'' →
        closedSocietyInterval T.Ω (t i) (t j) ⊆ V(A'') →
        closedSocietyInterval T.Ω (t j) (t i) ⊆ V(B'') →
        (V(G) ∩ V(H)).ncard ≤ (V(A'') ∩ V(B'')).ncard) : False := by
    have hcover := closed_intervals_cover_bar (him i) (him j) (hinj.ne hij.ne)
    have hwithin (k : Fin n) (hk : t k ∈ closedSocietyInterval T.Ω (t i) (t j)) :
        k ∈ Icc l r := by
      rw [closed_interval_eq_index_image ht hbar hij] at hk
      obtain ⟨p, hp, he⟩ := hk
      exact (hinj he) ▸ ⟨hli.trans hp.1, hp.2.trans hjr⟩
    refine no_smaller i j hli hij hjr G H hGH hG hH hsmall
      K ((hneed hsmall.le).trans (hCard.symm ▸ hK))
      (fun p hp => ⟨(hKP p hp).1.trans hAG, (hKP p hp).2.mono_right hHB.vertexSet_mono⟩) ?_ ?_ hnewmin
    · intro k hk
      rcases (hcover.symm ▸ him k : t k ∈ closedSocietyInterval T.Ω (t i) (t j) ∪
          closedSocietyInterval T.Ω (t j) (t i)) with hm | hm
      · exact hwithin k hm
      · exact hspan' k (show t k ∈ V(A') from
          (show t k ∈ V(A') ∩ V(H) from hcut ▸ ⟨hk, hH hm⟩).1)
    · intro k
      obtain ⟨hle, hconn, z, hz, hzF⟩ := hF k
      have hFR : F k ≤ B' := by
        rw [(Compatible.of_le_le hle hs'.2.1).le_iff]
        constructor
        · intro x hx
          exact (show x ∈ V(A') ∪ V(B') from hs'.2.2.1.symm ▸ hle.vertexSet_mono hx).resolve_left
            fun h => Set.disjoint_left.mp (hAF' k) h hx
        · intro e he
          obtain ⟨x, y, heF⟩ := (F k).exists_isLink_of_mem_edgeSet he
          exact (show e ∈ E(A') ∪ E(B') from hs'.2.2.2.1.symm ▸ hle.edgeSet_mono he).resolve_left
            fun h => Set.disjoint_left.mp (hAF' k)
              ((hs'.1.isLink_iff').mpr ⟨heF.mono hle, h⟩).left_mem heF.left_mem
      have hFdel : F k ≤ deleteVertices B' {w} := le_deleteVertices hFR
        (disjoint_singleton_right.mpr fun h => Set.disjoint_left.mp (hAF' k) hw h)
      have hzR : t z ∈ closedSocietyInterval T.Ω (t j) (t i) :=
        (hcover.symm ▸ him z).resolve_left fun h => hz (hwithin z h)
      have hFH := hkeep hFdel hconn ⟨t z, hzF, Or.inl hzR⟩
      exact Set.disjoint_left.mpr fun x hx hxF => Set.disjoint_left.mp (hAF' k)
        (show x ∈ V(A') ∩ V(H) from hcut ▸ ⟨hx, hFH.vertexSet_mono hxF⟩).1 hxF
  have shrinks (i j : Fin n) (hli : l ≤ i) (hij : i < j) (hjr : j ≤ r)
      (G H : Graph V E) (hGH : IsGraphSeparation T.G G H) (hGA : G ≤ A')
      (hG : closedSocietyInterval T.Ω (t i) (t j) ⊆ V(G))
      (hH : closedSocietyInterval T.Ω (t j) (t i) ⊆ V(H))
      (hcut : V(H) ∩ V(G) = V(B') ∩ V(G))
      (hsmall : (V(H) ∩ V(G)).ncard < (V(B') ∩ V(A')).ncard)
      (J : Finset (Fin m)) (hsub : J ⊆ K)
      (hJ : need ((V(A') ∩ V(B')).ncard - 1) ≤ J.card)
      (hPG : ∀ p ∈ J, P p ≤ G)
      (hnewmin : ∀ A'' B'', IsGraphSeparation T.G B'' A'' →
        closedSocietyInterval T.Ω (t i) (t j) ⊆ V(A'') →
        closedSocietyInterval T.Ω (t j) (t i) ⊆ V(B'') →
        (V(H) ∩ V(G)).ncard ≤ (V(B'') ∩ V(A'')).ncard) : False := by
    have hlt : (V(G) ∩ V(H)).ncard < (V(A') ∩ V(B')).ncard := by
      rwa [inter_comm V(H), inter_comm V(B')] at hsmall
    refine no_smaller i j hli hij hjr G H hGH hG hH hlt
      J ((hneed (by omega)).trans hJ) (fun p hp => ⟨hPG p hp, ?_⟩) (fun k hk => hspan' k (hGA.vertexSet_mono hk))
      (fun i => (hAF' i).mono_left hGA.vertexSet_mono) (fun P₁ P₂ h hg hh => by
        simpa only [inter_comm V(H) V(G), inter_comm V(P₂) V(P₁)] using
          hnewmin P₁ P₂ (IsGraphSeparation.symm h) hg hh)
    exact Set.disjoint_left.mpr fun x hx hh => Set.disjoint_left.mp (hKP p (hsub hp)).2 hx
      (show x ∈ V(B') ∩ V(G) from hcut ▸ ⟨hh, (hPG p hp).vertexSet_mono hx⟩).1
  refine ⟨u', v', A', B', hlu', huv', hvr', hs', hL', hR',
    hCard.symm ▸ Nat.find_min' hne hc, ?_, ⟨K, hCard.symm ▸ hK, hKP⟩, hspan', hAF', hmin'⟩
  refine subset_antisymm ?_ ?_
  · rintro w ⟨hw, hwbar⟩
    obtain ⟨j, rfl⟩ := (hbar.symm ▸ hwbar : w ∈ range t)
    have hjspan := hspan' j hw.1
    rcases lt_trichotomy j u' with hju | hju | huj
    · have hjI : t j ∈ T.Ω.interval (t v') (t u') :=
        T.Ω.mem_interval_rotate_right ((mem_interval_iff_indices ht (hju.trans huv')).mpr ⟨hju, huv'⟩)
      obtain ⟨G, H, hGH, hAG, hHB, hG, hH, hcut, hsmall, hmin, hkeep, _⟩ :=
        extend_minimum_closed_interval_from_boundary_gate hs' hnc (him u') (him v') hL' hR' hw hjI hmin'
      exact (expands j v' hjspan.1 (hju.trans huv') hvr' G H hGH hAG hHB hG hH hw.1 hkeep hcut hsmall hmin).elim
    · exact Or.inl (congrArg t hju)
    · rcases lt_trichotomy j v' with hjv | hjv | hvj
      · have hjI : t j ∈ T.Ω.interval (t u') (t v') :=
          (mem_interval_iff_indices ht huv').mpr ⟨huj, hjv⟩
        have hloc (p : Fin m) (hp : p ∈ K) : f p ∈ Icc u' v' ∧ f p ≠ j := by
          have hbR : b p ∉ V(B') := fun hb => Set.disjoint_left.mp (hKP p hp).2 (hP p).1.1.right_mem hb
          have hcover := closed_intervals_cover_bar (him u') (him v') (hinj.ne huv'.ne)
          have hbX : b p ∈ closedSocietyInterval T.Ω (t u') (t v') :=
            (hcover.symm ▸ (hP p).1.2.2.2).resolve_right (fun h => hbR (hR' h))
          rw [closed_interval_eq_index_image ht hbar huv'] at hbX
          obtain ⟨k, hk, he⟩ := hbX
          exact ⟨(hinj (he.trans (hf p).symm)) ▸ hk, fun h => hbR ((hf p).symm ▸ h ▸ hw.2)⟩
        have hPdel (p : Fin m) (hp : p ∈ K) : P p ≤ deleteVertices A' {t j} :=
          le_deleteVertices (hKP p hp).1 (disjoint_singleton_right.mpr
            (fun h => Set.disjoint_left.mp (hKP p hp).2 h hw.2))
        let K₁ := K.filter fun p => f p < j
        let K₂ := K \ K₁
        have hsub₁ : K₁ ⊆ K := Finset.filter_subset _ _
        have hsub₂ : K₂ ⊆ K := Finset.sdiff_subset
        have hsum : K₂.card + K₁.card = K.card := Finset.card_sdiff_add_card_eq_card hsub₁
        have hpos : 0 < (V(A') ∩ V(B')).ncard := Set.ncard_pos
          (T.finite_V.subset (inter_subset_left.trans hs'.1.vertexSet_mono)) |>.mpr ⟨t j, hw⟩
        have hlarge : need ((V(A') ∩ V(B')).ncard - 1) ≤ K₁.card ∨
            need ((V(A') ∩ V(B')).ncard - 1) ≤ K₂.card := by
          have hN := hsplit hpos
          have hOld : need (V(A') ∩ V(B')).ncard ≤ K.card := hCard.symm ▸ hK
          omega
        rcases hlarge with h₁ | h₂
        · obtain ⟨H, G, hHG, _, hGA, hH, hG, hcut, hsmall, hmin, hkeep, _⟩ :=
            extend_minimum_closed_interval_from_boundary_gate (IsGraphSeparation.symm hs') hnc (him v') (him u') hR' hL'
              ⟨hw.2, hw.1⟩ hjI
              (fun G H hs hG hH => by simpa only [inter_comm V(B'), inter_comm V(G)] using hmin' H G (IsGraphSeparation.symm hs) hH hG)
          refine (shrinks u' j hlu' huj (hjv.le.trans hvr') G H (IsGraphSeparation.symm hHG)
            hGA hG hH hcut hsmall K₁ hsub₁ h₁ ?_ (fun _ _ hs hG hH => hmin _ _ hs hH hG)).elim
          intro p hp
          have hbG : b p ∈ closedSocietyInterval T.Ω (t u') (t j) := by
            rw [closed_interval_eq_index_image ht hbar huj]
            exact ⟨f p, ⟨(hloc p (hsub₁ hp)).1.1, (Finset.mem_filter.mp hp).2.le⟩, hf p⟩
          exact hkeep (hPdel p (hsub₁ hp)) (hP p).1.1.isGraphConnected
            ⟨b p, (hP p).1.1.right_mem, Or.inl hbG⟩
        · obtain ⟨H, G, hHG, _, hGA, hH, hG, hcut, hsmall, hmin, hkeep, _⟩ :=
            extend_minimum_closed_interval_to_boundary_gate (IsGraphSeparation.symm hs') hnc (him v') (him u') hR' hL'
              ⟨hw.2, hw.1⟩ hjI
              (fun G H hs hG hH => by simpa only [inter_comm V(B'), inter_comm V(G)] using hmin' H G (IsGraphSeparation.symm hs) hH hG)
          refine (shrinks j v' (hlu'.trans huj.le) hjv hvr' G H (IsGraphSeparation.symm hHG)
            hGA hG hH hcut hsmall K₂ hsub₂ h₂ ?_ (fun _ _ hs hG hH => hmin _ _ hs hH hG)).elim
          intro p hp
          have hfp : j ≤ f p := le_of_not_gt (fun h => (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨hsub₂ hp, h⟩))
          have hbG : b p ∈ closedSocietyInterval T.Ω (t j) (t v') := by
            rw [closed_interval_eq_index_image ht hbar hjv]
            exact ⟨f p, ⟨hfp, (hloc p (hsub₂ hp)).1.2⟩, hf p⟩
          exact hkeep (hPdel p (hsub₂ hp)) (hP p).1.1.isGraphConnected
            ⟨b p, (hP p).1.1.right_mem, Or.inl hbG⟩
      · exact Or.inr (congrArg t hjv)
      · have hjI : t j ∈ T.Ω.interval (t v') (t u') :=
          T.Ω.mem_interval_rotate_left ((mem_interval_iff_indices ht (huv'.trans hvj)).mpr ⟨huv', hvj⟩)
        obtain ⟨G, H, hGH, hAG, hHB, hG, hH, hcut, hsmall, hmin, hkeep, _⟩ :=
          extend_minimum_closed_interval_to_boundary_gate hs' hnc (him u') (him v') hL' hR' hw hjI hmin'
        exact (expands u' j hlu' (huv'.trans hvj) hjspan.2 G H hGH hAG hHB hG hH hw.1 hkeep hcut hsmall hmin).elim
  · rintro x (rfl | rfl)
    · exact ⟨⟨hL' (Or.inl (Or.inl rfl)), hR' (Or.inl (Or.inr rfl))⟩, him _⟩
    · exact ⟨⟨hL' (Or.inl (Or.inr rfl)), hR' (Or.inl (Or.inl rfl))⟩, him _⟩

/-- Inside a prescribed linear span, a minimum separation between complementary
closed intervals can remove every boundary gate other than its two ends.
The strict interior still contains the protected bump, and the cap
avoids prescribed connected subgraphs anchored outside the span. -/
theorem exists_minimum_closed_interval_with_two_boundary_gates_avoiding
    {n : ℕ} {t : Fin n → V} (ht : T.Ω.IsClockwiseSeq (List.ofFn t))
    (hbar : range t = T.Ω.bar) (hnc : ¬ ∃ P Q, T.IsCross P Q)
    {l r u v : Fin n} (hlu : l ≤ u) (huv : u < v) (hvr : v ≤ r)
    {A B P : Graph V E} {a b : V} (hP : IsBump T P a b) (hPA : P ≤ A) (hd : Disjoint V(P) V(B))
    (hspan : ∀ i, t i ∈ V(A) → i ∈ Icc l r)
    {ι : Type} (F : ι → Graph V E)
    (hF : ∀ i, F i ≤ T.G ∧ IsGraphConnected (F i) ∧ ∃ j ∉ Icc l r, t j ∈ V(F i))
    (hAF : ∀ i, Disjoint V(A) V(F i))
    (hsep : IsGraphSeparation T.G A B)
    (hL : closedSocietyInterval T.Ω (t u) (t v) ⊆ V(A))
    (hR : closedSocietyInterval T.Ω (t v) (t u) ⊆ V(B))
    (hmin : ∀ G H, IsGraphSeparation T.G G H →
      closedSocietyInterval T.Ω (t u) (t v) ⊆ V(G) →
      closedSocietyInterval T.Ω (t v) (t u) ⊆ V(H) →
      (V(A) ∩ V(B)).ncard ≤ (V(G) ∩ V(H)).ncard) :
    ∃ (u' v' : Fin n) (A' B' : Graph V E), l ≤ u' ∧ u' < v' ∧ v' ≤ r ∧
      IsGraphSeparation T.G A' B' ∧
      closedSocietyInterval T.Ω (t u') (t v') ⊆ V(A') ∧
      closedSocietyInterval T.Ω (t v') (t u') ⊆ V(B') ∧
      (V(A') ∩ V(B')).ncard ≤ (V(A) ∩ V(B)).ncard ∧
      (V(A') ∩ V(B')) ∩ T.Ω.bar = {t u', t v'} ∧
      P ≤ A' ∧ Disjoint V(P) V(B') ∧ (∀ i, t i ∈ V(A') → i ∈ Icc l r) ∧
      (∀ i, Disjoint V(A') V(F i)) ∧
      (∀ G H, IsGraphSeparation T.G G H →
        closedSocietyInterval T.Ω (t u') (t v') ⊆ V(G) →
        closedSocietyInterval T.Ω (t v') (t u') ⊆ V(H) →
        (V(A') ∩ V(B')).ncard ≤ (V(G) ∩ V(H)).ncard) := by
  obtain ⟨u', v', A', B', hlu', huv', hvr', hsep', hL', hR', hCard, hgate,
    ⟨K, hK, hKP⟩, hspan', hAF', hmin'⟩ :=
    exists_minimum_closed_interval_with_two_boundary_gates_preserving_bumps ht hbar hnc hlu huv hvr
      (m := 1) (q := 1) (fun _ => P) (fun _ => a) (fun _ => b) (fun _ => hP)
      (fun _ => hPA) (fun _ => hd) (by simp) hspan F hF hAF hsep hL hR hmin
  obtain ⟨k, hk⟩ := Finset.card_pos.mp (show 0 < K.card by simpa using hK)
  exact ⟨u', v', A', B', hlu', huv', hvr', hsep', hL', hR', hCard, hgate,
    (hKP k hk).1, (hKP k hk).2, hspan', hAF', hmin'⟩

/-- Inside a prescribed linear span, a minimum separation between complementary
closed intervals can remove every boundary gate other than its two ends.
The strict interior of the resulting cap still contains the protected bump. -/
theorem exists_minimum_closed_interval_with_two_boundary_gates
    {n : ℕ} {t : Fin n → V} (ht : T.Ω.IsClockwiseSeq (List.ofFn t))
    (hbar : range t = T.Ω.bar) (hnc : ¬ ∃ P Q, T.IsCross P Q)
    {l r u v : Fin n} (hlu : l ≤ u) (huv : u < v) (hvr : v ≤ r)
    {A B P : Graph V E} {a b : V} (hP : IsBump T P a b) (hPA : P ≤ A) (hd : Disjoint V(P) V(B))
    (hspan : ∀ i, t i ∈ V(A) → i ∈ Icc l r)
    (hsep : IsGraphSeparation T.G A B)
    (hL : closedSocietyInterval T.Ω (t u) (t v) ⊆ V(A))
    (hR : closedSocietyInterval T.Ω (t v) (t u) ⊆ V(B))
    (hmin : ∀ G H, IsGraphSeparation T.G G H →
      closedSocietyInterval T.Ω (t u) (t v) ⊆ V(G) →
      closedSocietyInterval T.Ω (t v) (t u) ⊆ V(H) →
      (V(A) ∩ V(B)).ncard ≤ (V(G) ∩ V(H)).ncard) :
    ∃ (u' v' : Fin n) (A' B' : Graph V E), l ≤ u' ∧ u' < v' ∧ v' ≤ r ∧
      IsGraphSeparation T.G A' B' ∧
      closedSocietyInterval T.Ω (t u') (t v') ⊆ V(A') ∧
      closedSocietyInterval T.Ω (t v') (t u') ⊆ V(B') ∧
      (V(A') ∩ V(B')).ncard ≤ (V(A) ∩ V(B)).ncard ∧
      (V(A') ∩ V(B')) ∩ T.Ω.bar = {t u', t v'} ∧
      P ≤ A' ∧ Disjoint V(P) V(B') ∧ (∀ i, t i ∈ V(A') → i ∈ Icc l r) ∧
      (∀ G H, IsGraphSeparation T.G G H →
        closedSocietyInterval T.Ω (t u') (t v') ⊆ V(G) →
        closedSocietyInterval T.Ω (t v') (t u') ⊆ V(H) →
        (V(A') ∩ V(B')).ncard ≤ (V(G) ∩ V(H)).ncard) := by
  obtain ⟨u', v', A', B', hlu', huv', hvr', hs', hL', hR', hCard, hgate,
    hPA', hd', hspan', _, hmin'⟩ :=
    exists_minimum_closed_interval_with_two_boundary_gates_avoiding ht hbar hnc hlu huv hvr
      hP hPA hd hspan (ι := Empty) (fun i => i.elim) (fun i => i.elim) (fun i => i.elim)
      hsep hL hR hmin
  exact ⟨u', v', A', B', hlu', huv', hvr', hs', hL', hR', hCard, hgate, hPA', hd', hspan', hmin'⟩

/-- If the left boundary trace already equals its closed base, the extra
boundary gates can be removed by shrinking the left side while retaining
any one strict bump. The right graph only expands. -/
theorem exists_shrinking_minimum_closed_interval_with_two_boundary_gates
    {n : ℕ} {t : Fin n → V} {l u : Fin n} {A B P : Graph V E} {a b : V}
    (ht : T.Ω.IsClockwiseSeq (List.ofFn t)) (hbar : range t = T.Ω.bar)
    (hnc : ¬ ∃ P Q, T.IsCross P Q) (hlu : l < u)
    (hsep : IsGraphSeparation T.G A B)
    (hL : V(A) ∩ T.Ω.bar = closedSocietyInterval T.Ω (t l) (t u))
    (hR : closedSocietyInterval T.Ω (t u) (t l) ⊆ V(B))
    (hmin : ∀ G H, IsGraphSeparation T.G G H → closedSocietyInterval T.Ω (t l) (t u) ⊆ V(G) →
      closedSocietyInterval T.Ω (t u) (t l) ⊆ V(H) → (V(A) ∩ V(B)).ncard ≤ (V(G) ∩ V(H)).ncard)
    (hP : IsBump T P a b) (hPA : P ≤ A) (hPB : Disjoint V(P) V(B)) :
    ∃ (l' u' : Fin n) (A' B' : Graph V E), l ≤ l' ∧ l' < u' ∧ u' ≤ u ∧
      IsGraphSeparation T.G A' B' ∧ A' ≤ A ∧ B ≤ B' ∧
      V(A') ∩ T.Ω.bar = closedSocietyInterval T.Ω (t l') (t u') ∧
      closedSocietyInterval T.Ω (t u') (t l') ⊆ V(B') ∧
      (V(A') ∩ V(B')) ∩ T.Ω.bar = {t l', t u'} ∧ P ≤ A' ∧ Disjoint V(P) V(B') ∧
      (∀ G H, IsGraphSeparation T.G G H → closedSocietyInterval T.Ω (t l') (t u') ⊆ V(G) →
        closedSocietyInterval T.Ω (t u') (t l') ⊆ V(H) →
        (V(A') ∩ V(B')).ncard ≤ (V(G) ∩ V(H)).ncard) := by
  classical
  have him (i : Fin n) : t i ∈ T.Ω.bar := hbar ▸ mem_range_self i
  have hinj := List.nodup_ofFn.mp ht.1
  let cand (k : ℕ) :=
    ∃ (x y : Fin n) (G H : Graph V E), l ≤ x ∧ x < y ∧ y ≤ u ∧
      IsGraphSeparation T.G G H ∧ G ≤ A ∧ B ≤ H ∧
      V(G) ∩ T.Ω.bar = closedSocietyInterval T.Ω (t x) (t y) ∧
      closedSocietyInterval T.Ω (t y) (t x) ⊆ V(H) ∧
      (V(G) ∩ V(H)).ncard = k ∧ P ≤ G ∧ Disjoint V(P) V(H) ∧
      (∀ G' H', IsGraphSeparation T.G G' H' → closedSocietyInterval T.Ω (t x) (t y) ⊆ V(G') →
        closedSocietyInterval T.Ω (t y) (t x) ⊆ V(H') →
        (V(G) ∩ V(H)).ncard ≤ (V(G') ∩ V(H')).ncard)
  have hne : ∃ k, cand k := ⟨_, l, u, A, B, le_rfl, hlu, le_rfl, hsep, le_rfl, le_rfl,
    hL, hR, rfl, hPA, hPB, hmin⟩
  obtain ⟨x, y, G, H, hl, hxy, hu, hGH, hGA, hBH, hGΩ, hHR, hcard, hPG, hPH, hmin'⟩ :=
    Nat.find_spec hne
  have hGL := hGΩ.symm.subset.trans inter_subset_left
  have no_smaller (s t' : Fin n) (hs : l ≤ s) (hst : s < t') (ht' : t' ≤ u)
      (D C : Graph V E) (hDC : IsGraphSeparation T.G C D) (hHD : H ≤ D) (hCG : C ≤ G)
      (hD : closedSocietyInterval T.Ω (t t') (t s) ⊆ V(D))
      (hC : closedSocietyInterval T.Ω (t s) (t t') ⊆ V(C))
      (htrace : V(C) ∩ T.Ω.bar ⊆ closedSocietyInterval T.Ω (t s) (t t'))
      (hcut : V(D) ∩ V(C) = V(H) ∩ V(C))
      (hlt : (V(D) ∩ V(C)).ncard < (V(H) ∩ V(G)).ncard) (hPC : P ≤ C)
      (hminD : ∀ D' C', IsGraphSeparation T.G D' C' →
        closedSocietyInterval T.Ω (t t') (t s) ⊆ V(D') →
        closedSocietyInterval T.Ω (t s) (t t') ⊆ V(C') →
        (V(D) ∩ V(C)).ncard ≤ (V(D') ∩ V(C')).ncard) : False := by
    have hnew : cand (V(C) ∩ V(D)).ncard := by
      refine ⟨s, t', C, D, hs, hst, ht', hDC, hCG.trans hGA, hBH.trans hHD,
        htrace.antisymm (subset_inter hC (closed_interval_subset_bar (him s) (him t'))),
        hD, rfl, hPC, ?_, ?_⟩
      · refine Set.disjoint_left.mpr fun v hv hvD => Set.disjoint_left.mp hPH hv ?_
        exact (show v ∈ V(H) ∩ V(C) from hcut ▸ ⟨hvD, hPC.vertexSet_mono hv⟩).1
      · intro C' D' hCD hC' hD'
        simpa only [inter_comm V(D), inter_comm V(D')] using
          hminD D' C' (IsGraphSeparation.symm hCD) hD' hC'
    have hlt' : (V(C) ∩ V(D)).ncard < (V(G) ∩ V(H)).ncard := by
      simpa only [inter_comm V(D), inter_comm V(H)] using hlt
    exact (not_lt_of_ge (Nat.find_min' hne hnew)) (hcard ▸ hlt')
  refine ⟨x, y, G, H, hl, hxy, hu, hGH, hGA, hBH, hGΩ, hHR, ?_, hPG, hPH, hmin'⟩
  refine subset_antisymm ?_ ?_
  · rintro w ⟨hw, hwΩ⟩
    have hwL : w ∈ closedSocietyInterval T.Ω (t x) (t y) := hGΩ ▸ ⟨hw.1, hwΩ⟩
    rcases hwL with h | hwI
    · exact h
    obtain ⟨j, rfl⟩ := (hbar.symm ▸ hwΩ : w ∈ range t)
    obtain ⟨hxj, hjy⟩ := (mem_interval_iff_indices ht hxy).mp hwI
    have hPGd : P ≤ deleteVertices G {t j} :=
      le_deleteVertices hPG (disjoint_singleton_right.mpr (fun hp => Set.disjoint_left.mp hPH hp hw.2))
    have hbL : b ∈ closedSocietyInterval T.Ω (t x) (t y) :=
      hGΩ ▸ ⟨hPG.vertexSet_mono hP.1.1.right_mem, hP.1.2.2.2⟩
    rw [closed_interval_eq_index_image ht hbar hxy] at hbL
    obtain ⟨k, hk, heb⟩ := hbL
    have hkj : k ≠ j := fun h => Set.disjoint_left.mp hPH hP.1.1.right_mem
      (heb.symm ▸ h ▸ hw.2)
    have hminrev (A B : Graph V E) (hAB : IsGraphSeparation T.G A B)
        (hA : closedSocietyInterval T.Ω (t y) (t x) ⊆ V(A))
        (hB : closedSocietyInterval T.Ω (t x) (t y) ⊆ V(B)) :
        (V(H) ∩ V(G)).ncard ≤ (V(A) ∩ V(B)).ncard := by
      simpa only [inter_comm V(H), inter_comm V(A)] using
        hmin' B A (IsGraphSeparation.symm hAB) hB hA
    have rank {C : Graph V E} (hCG : C ≤ G) {w : V} (hw : w ∈ V(C) ∩ T.Ω.bar) :
        ∃ i ∈ Icc x y, t i = w := by
      change w ∈ t '' Icc x y
      rw [← closed_interval_eq_index_image ht hbar hxy]
      exact hGΩ ▸ ⟨hCG.vertexSet_mono hw.1, hw.2⟩
    rcases lt_or_gt_of_ne hkj with hkj | hjk
    · obtain ⟨D, C, hDC, hHD, hCG, hD, hC, hcut, hlt, hminD, hkeep, havoid⟩ :=
        extend_minimum_closed_interval_from_boundary_gate (IsGraphSeparation.symm hGH) hnc
          (him y) (him x) hHR hGL ⟨hw.2, hw.1⟩ hwI hminrev
      have htrace : V(C) ∩ T.Ω.bar ⊆ closedSocietyInterval T.Ω (t x) (t j) := by
        rw [closed_interval_eq_index_image ht hbar hxj]
        intro v hv
        obtain ⟨i, hi, rfl⟩ := rank hCG hv
        refine ⟨i, ⟨hi.1, le_of_not_gt fun h => Set.disjoint_left.mp havoid hv.1 ?_⟩, rfl⟩
        rcases hi.2.lt_or_eq with hiy | rfl
        · exact Or.inr ((mem_interval_iff_indices ht hjy).mpr ⟨h, hiy⟩)
        · exact Or.inl rfl
      have hbC : b ∈ closedSocietyInterval T.Ω (t x) (t j) := by
        rw [closed_interval_eq_index_image ht hbar hxj]
        exact ⟨k, ⟨hk.1, hkj.le⟩, heb⟩
      exact (no_smaller x j hl hxj (hjy.le.trans hu) D C (IsGraphSeparation.symm hDC)
        hHD hCG hD hC htrace hcut hlt
        (hkeep hPGd hP.1.1.isGraphConnected ⟨b, hP.1.1.right_mem, Or.inl hbC⟩) hminD).elim
    · obtain ⟨D, C, hDC, hHD, hCG, hD, hC, hcut, hlt, hminD, hkeep, havoid⟩ :=
        extend_minimum_closed_interval_to_boundary_gate (IsGraphSeparation.symm hGH) hnc
          (him y) (him x) hHR hGL ⟨hw.2, hw.1⟩ hwI hminrev
      have htrace : V(C) ∩ T.Ω.bar ⊆ closedSocietyInterval T.Ω (t j) (t y) := by
        rw [closed_interval_eq_index_image ht hbar hjy]
        intro v hv
        obtain ⟨i, hi, rfl⟩ := rank hCG hv
        refine ⟨i, ⟨le_of_not_gt fun h => Set.disjoint_left.mp havoid hv.1 ?_, hi.2⟩, rfl⟩
        rcases hi.1.lt_or_eq with hxi | rfl
        · exact Or.inr ((mem_interval_iff_indices ht hxj).mpr ⟨hxi, h⟩)
        · exact Or.inl rfl
      have hbC : b ∈ closedSocietyInterval T.Ω (t j) (t y) := by
        rw [closed_interval_eq_index_image ht hbar hjy]
        exact ⟨k, ⟨hjk.le, hk.2⟩, heb⟩
      exact (no_smaller j y (hl.trans hxj.le) hjy hu D C (IsGraphSeparation.symm hDC)
        hHD hCG hD hC htrace hcut hlt
        (hkeep hPGd hP.1.1.isGraphConnected ⟨b, hP.1.1.right_mem, Or.inl hbC⟩) hminD).elim
  · rintro w (rfl | rfl)
    · exact ⟨⟨hGL (Or.inl (Or.inl rfl)), hHR (Or.inl (Or.inr rfl))⟩, him _⟩
    · exact ⟨⟨hGL (Or.inl (Or.inr rfl)), hHR (Or.inl (Or.inl rfl))⟩, him _⟩

/-- Minimum separations with fixed boundary traces can be uncrossed while
keeping a protected subgraph strictly inside each left side. -/
theorem exists_uncrossed_minimum_regions_preserving_subgraphs {r : ℕ}
    (A B P : Fin r → Graph V E) (X Y : Fin r → Set V)
    (hsep : ∀ i, IsGraphSeparation T.G (A i) (B i))
    (hX : ∀ i, V(A i) ∩ T.Ω.bar = X i) (hY : ∀ i, V(B i) ∩ T.Ω.bar = Y i)
    (hXY : ∀ i j, i ≠ j → X i ⊆ Y j)
    (hmin : ∀ i G H, IsGraphSeparation T.G G H → X i ⊆ V(G) → Y i ⊆ V(H) →
      (V(A i) ∩ V(B i)).ncard ≤ (V(G) ∩ V(H)).ncard)
    (hP : ∀ i, P i ≤ A i ∧ Disjoint V(P i) V(B i))
    (havoid : ∀ i j, i ≠ j → Disjoint V(A i) V(P j)) :
    ∃ G H : Fin r → Graph V E,
      (∀ i, IsGraphSeparation T.G (G i) (H i) ∧
        V(G i) ∩ T.Ω.bar = X i ∧ V(H i) ∩ T.Ω.bar = Y i ∧
        (V(G i) ∩ V(H i)).ncard = (V(A i) ∩ V(B i)).ncard ∧
        P i ≤ G i ∧ Disjoint V(P i) V(H i) ∧
        ∀ j, i ≠ j → Disjoint V(G i) V(P j)) ∧
      Pairwise (fun i j => V(G i) ∩ V(G j) ⊆ V(H i) ∩ V(H j)) := by
  classical
  let Good (i : Fin r) (G H : Graph V E) :=
    IsGraphSeparation T.G G H ∧ V(G) ∩ T.Ω.bar = X i ∧ V(H) ∩ T.Ω.bar = Y i ∧
      (V(G) ∩ V(H)).ncard = (V(A i) ∩ V(B i)).ncard ∧ P i ≤ G ∧ Disjoint V(P i) V(H) ∧
      ∀ j, i ≠ j → Disjoint V(G) V(P j)
  let cand (i : Fin r) (n : ℕ) := ∃ G H, Good i G H ∧ V(G).ncard = n
  have hpos (i : Fin r) : ∃ n, cand i n :=
    ⟨_, A i, B i, ⟨hsep i, hX i, hY i, rfl, (hP i).1, (hP i).2, havoid i⟩, rfl⟩
  choose G H hgood hcard using fun i => Nat.find_spec (hpos i)
  refine ⟨G, H, hgood, ?_⟩
  have hkeep {i j : Fin r} (hij : i ≠ j) :
      V(G i) ∩ V(G j) ⊆ V(H j) := by
    rcases hgood i with ⟨hi, hiX, hiY, hiC, hiP, hiPH, hiF⟩
    rcases hgood j with ⟨hj, hjX, hjY, hjC, _, _, hjF⟩
    let U := subgraphInter T.G (G i) (H j)
    let W := subgraphUnion T.G (H i) (G j)
    let U' := subgraphInter T.G (H i) (G j)
    let W' := subgraphUnion T.G (G i) (H j)
    have hu : IsGraphSeparation T.G U W :=
      Society.isGraphSeparation_inter_union hi (IsGraphSeparation.symm hj)
    have hu' : IsGraphSeparation T.G U' W' :=
      IsGraphSeparation.symm (Society.isGraphSeparation_union_inter hi (IsGraphSeparation.symm hj))
    have hUB {i j : Fin r} {G H : Graph V E} (hij : i ≠ j)
        (hG : V(G) ∩ T.Ω.bar = X i) (hH : V(H) ∩ T.Ω.bar = Y j) :
        (V(G) ∩ V(H)) ∩ T.Ω.bar = X i := by
      ext v
      change (v ∈ V(G) ∧ v ∈ V(H)) ∧ v ∈ T.Ω.bar ↔ v ∈ X i
      constructor
      · rintro ⟨⟨hGv, _⟩, hv⟩
        exact hG ▸ ⟨hGv, hv⟩
      · intro h
        exact ⟨⟨(show v ∈ V(G) ∩ T.Ω.bar from hG.symm ▸ h).1,
          (show v ∈ V(H) ∩ T.Ω.bar from hH.symm ▸ hXY i j hij h).1⟩,
          (show v ∈ V(G) ∩ T.Ω.bar from hG.symm ▸ h).2⟩
    have hWB {i j : Fin r} {G H : Graph V E} (hij : i ≠ j)
        (hG : V(G) ∩ T.Ω.bar = X j) (hH : V(H) ∩ T.Ω.bar = Y i) :
        (V(H) ∪ V(G)) ∩ T.Ω.bar = Y i := by
      rw [union_inter_distrib_right, hH, hG, union_eq_left.mpr (hXY j i hij.symm)]
    have huX : V(U) ∩ T.Ω.bar = X i := hUB hij hiX hjY
    have huY : V(W) ∩ T.Ω.bar = Y i := hWB hij hjX hiY
    have huX' : V(U') ∩ T.Ω.bar = X j := by
      change (V(H i) ∩ V(G j)) ∩ T.Ω.bar = X j
      rw [inter_comm V(H i)]
      exact hUB hij.symm hjX hiY
    have huY' : V(W') ∩ T.Ω.bar = Y j := by
      change (V(G i) ∪ V(H j)) ∩ T.Ω.bar = Y j
      rw [union_comm V(G i)]
      exact hWB hij.symm hiX hjY
    have hlo := hmin i U W hu (huX.symm.subset.trans inter_subset_left)
      (huY.symm.subset.trans inter_subset_left)
    have hlo' := hmin j U' W' hu' (huX'.symm.subset.trans inter_subset_left)
      (huY'.symm.subset.trans inter_subset_left)
    have hsum := Society.ncard_separator_inter_union_add_le T.finite_V hi (IsGraphSeparation.symm hj)
    change (V(U) ∩ V(W)).ncard + (V(W') ∩ V(U')).ncard ≤
      (V(G i) ∩ V(H i)).ncard + (V(H j) ∩ V(G j)).ncard at hsum
    rw [inter_comm V(W'), inter_comm V(H j), hiC, hjC] at hsum
    have heq : (V(U) ∩ V(W)).ncard = (V(A i) ∩ V(B i)).ncard := by omega
    have hPj : P i ≤ H j := by
      have hP0 := hiP.trans hi.1
      rw [(Compatible.of_le_le hP0 hj.2.1).le_iff]
      refine ⟨?_, ?_⟩
      · intro x hx
        exact (show x ∈ V(G j) ∪ V(H j) from hj.2.2.1.symm ▸ hP0.vertexSet_mono hx).resolve_left
          fun h => Set.disjoint_left.mp (hjF i hij.symm) h hx
      · intro e he
        obtain ⟨x, y, heP⟩ := (P i).exists_isLink_of_mem_edgeSet he
        exact (show e ∈ E(G j) ∪ E(H j) from hj.2.2.2.1.symm ▸ hP0.edgeSet_mono he).resolve_left
          fun h => Set.disjoint_left.mp (hjF i hij.symm)
            ((hj.1.isLink_iff').mpr ⟨heP.mono hP0, h⟩).left_mem heP.left_mem
    have huP : P i ≤ U := le_subgraphInter hi.1 hj.2.1 hiP hPj
    have huPH : Disjoint V(P i) V(W) := disjoint_union_right.mpr ⟨hiPH, (hjF i hij.symm).symm⟩
    have huF (k : Fin r) (hik : i ≠ k) : Disjoint V(U) V(P k) :=
      (hiF k hik).mono_left inter_subset_left
    have hgoodU : Good i U W := ⟨hu, huX, huY, heq, huP, huPH, huF⟩
    intro x hx
    by_contra hnx
    have hsmall : V(U).ncard < V(G i).ncard :=
      ncard_lt_ncard (ssubset_of_subset_of_ne (show V(U) ⊆ V(G i) from inter_subset_left)
        (fun he => by
          have hU : x ∈ V(U) := he.symm ▸ hx.1
          exact hnx (show x ∈ V(G i) ∩ V(H j) from hU).2))
        (T.finite_V.subset hi.1.vertexSet_mono)
    exact (not_lt_of_ge (Nat.find_min' (hpos i) ⟨U, W, hgoodU, rfl⟩)) (hcard i ▸ hsmall)
  intro i j hij x hx
  exact ⟨hkeep hij.symm ⟨hx.2, hx.1⟩, hkeep hij hx⟩

/-- Pairwise disjoint bumps contained in the strict side of a cap. -/
def HasStrictBumpPacking (T : Society V E) (A B : Graph V E) (p : ℕ) : Prop :=
  ∃ (P : Fin p → Graph V E) (a b : Fin p → V),
    Pairwise (fun i j => Disjoint V(P i) V(P j)) ∧
    ∀ i, IsBump T (P i) (a i) (b i) ∧ P i ≤ A ∧ Disjoint V(P i) V(B)

/-- A cut retaining the left boundary marks loses at most its order in
strict bumps. -/
theorem HasStrictBumpPacking.retained_at_cut {T : Society V E}
    {A B G H : Graph V E} {p m : ℕ} (h : HasStrictBumpPacking T A B p)
    (hsep : IsGraphSeparation T.G G H) (hmark : V(A) ∩ T.Ω.bar ⊆ V(G))
    (hm : (V(G) ∩ V(H)).ncard + m ≤ p) :
    HasStrictBumpPacking T G H m := by
  obtain ⟨P, a, b, hd, hP⟩ := h
  obtain ⟨e, he⟩ := bumps_retained_at_cut hsep hmark le_rfl hm P hd fun i =>
    ⟨a i, ⟨(hP i).2.1.vertexSet_mono (hP i).1.1.1.left_mem, (hP i).1.1.2.2.1⟩,
      b i, (hP i).1⟩
  choose x y hQ using he
  exact ⟨P ∘ e, x, y, fun i j hij => hd (e.injective.ne hij), hQ⟩

private theorem HasStrictBumpPacking.one {T : Society V E} {A B P : Graph V E} {a b : V}
    (hP : IsBump T P a b ∧ P ≤ A ∧ Disjoint V(P) V(B)) : HasStrictBumpPacking T A B 1 :=
  ⟨fun _ => P, fun _ => a, fun _ => b, fun i j hij => (hij (Subsingleton.elim i j)).elim, fun _ => hP⟩

/-- A disjoint family of minimum closed-interval caps with separated boundary
envelopes admits an uncrossed family with only its two corners as boundary gates.
A prescribed reserve of disjoint bumps remains strictly inside each cap. -/
theorem normalize_disjoint_closed_interval_caps_preserving_bumps {n r k m p : ℕ}
    {t : Fin n → V} (ht : T.Ω.IsClockwiseSeq (List.ofFn t)) (hbar : range t = T.Ω.bar)
    (hnc : ¬ ∃ P Q, T.IsCross P Q)
    (l u v h : Fin r → Fin n)
    (hends : ∀ i, l i ≤ u i ∧ u i < v i ∧ v i ≤ h i)
    (hdisI : Pairwise fun i j => Disjoint (Icc (l i) (h i)) (Icc (l j) (h j)))
    (A B : Fin r → Graph V E) (P : Fin r → Fin m → Graph V E) (a b : Fin r → Fin m → V)
    (hdisA : Pairwise fun i j => Disjoint V(A i) V(A j))
    (hp : ∀ i j, IsBump T (P i j) (a i j) (b i j) ∧ P i j ≤ A i ∧ Disjoint V(P i j) V(B i))
    (hreserve : (p - 1) * 2 ^ k + 1 ≤ m)
    (hspan : ∀ i j, t j ∈ V(A i) → j ∈ Icc (l i) (h i))
    (hsep : ∀ i, IsGraphSeparation T.G (A i) (B i))
    (hL : ∀ i, closedSocietyInterval T.Ω (t (u i)) (t (v i)) ⊆ V(A i))
    (hR : ∀ i, closedSocietyInterval T.Ω (t (v i)) (t (u i)) ⊆ V(B i))
    (horder : ∀ i, (V(A i) ∩ V(B i)).ncard ≤ k)
    (hmin : ∀ i G H, IsGraphSeparation T.G G H →
      closedSocietyInterval T.Ω (t (u i)) (t (v i)) ⊆ V(G) →
      closedSocietyInterval T.Ω (t (v i)) (t (u i)) ⊆ V(H) →
      (V(A i) ∩ V(B i)).ncard ≤ (V(G) ∩ V(H)).ncard) :
    ∃ (x y : Fin r → Fin n) (G H : Fin r → Graph V E) (e : Fin r → Fin p ↪o Fin m),
      (∀ i, l i ≤ x i ∧ x i < y i ∧ y i ≤ h i ∧
        IsGraphSeparation T.G (G i) (H i) ∧
        V(G i) ∩ T.Ω.bar = closedSocietyInterval T.Ω (t (x i)) (t (y i)) ∧
        V(H i) ∩ T.Ω.bar = closedSocietyInterval T.Ω (t (y i)) (t (x i)) ∧
        (V(G i) ∩ V(H i)).ncard ≤ k ∧
        (∀ j, P i (e i j) ≤ G i ∧ Disjoint V(P i (e i j)) V(H i)) ∧
        (∀ G' H', IsGraphSeparation T.G G' H' →
          closedSocietyInterval T.Ω (t (x i)) (t (y i)) ⊆ V(G') →
          closedSocietyInterval T.Ω (t (y i)) (t (x i)) ⊆ V(H') →
          (V(G i) ∩ V(H i)).ncard ≤ (V(G') ∩ V(H')).ncard)) ∧
      Pairwise (fun i j => V(G i) ∩ V(G j) ⊆ V(H i) ∩ V(H j)) := by
  classical
  have him (j : Fin n) : t j ∈ T.Ω.bar := hbar ▸ mem_range_self j
  have hinj := List.nodup_ofFn.mp ht.1
  have normalize (i : Fin r) := by
    let ι := {j : Fin r // j ≠ i} × Fin m
    let F (j : ι) := P j.1 j.2
    have hF (j : ι) : F j ≤ T.G ∧ IsGraphConnected (F j) ∧
        ∃ k' ∉ Icc (l i) (h i), t k' ∈ V(F j) := by
      obtain ⟨s, hs⟩ := (hbar.symm ▸ (hp j.1 j.2).1.1.2.2.2 : b j.1 j.2 ∈ range t)
      have hPs : t s ∈ V(F j) := hs.symm ▸ (hp j.1 j.2).1.1.1.right_mem
      have hIs := hspan j.1 s ((hp j.1 j.2).2.1.vertexSet_mono hPs)
      exact ⟨(hp j.1 j.2).1.1.1.le, (hp j.1 j.2).1.1.1.isGraphConnected,
        s, fun hh => Set.disjoint_left.mp (hdisI j.1.property) hIs hh, hPs⟩
    have hAF (j : ι) : Disjoint V(A i) V(F j) :=
      (hdisA j.1.property.symm).mono_right (hp j.1 j.2).2.1.vertexSet_mono
    have hcount := Nat.add_le_add_right
      (Nat.mul_le_mul_left (p - 1) (Nat.pow_le_pow_right (by decide : 0 < 2) (horder i))) 1
    exact exists_minimum_closed_interval_with_two_boundary_gates_preserving_bumps ht hbar hnc
      (hends i).1 (hends i).2.1 (hends i).2.2 (P i) (a i) (b i)
      (fun j => (hp i j).1) (fun j => (hp i j).2.1) (fun j => (hp i j).2.2)
      (hcount.trans hreserve) (hspan i) F hF hAF (hsep i) (hL i) (hR i) (hmin i)
  choose x y A' B' hn using normalize
  let X (i : Fin r) := closedSocietyInterval T.Ω (t (x i)) (t (y i))
  let Y (i : Fin r) := closedSocietyInterval T.Ω (t (y i)) (t (x i))
  have hX (i : Fin r) : V(A' i) ∩ T.Ω.bar = X i := by
    obtain ⟨_, hxy, _, _, hA', hB', _, hgate, _⟩ := hn i
    refine subset_antisymm ?_ (subset_inter hA' (closed_interval_subset_bar (him _) (him _)))
    rintro w ⟨hw, hwT⟩
    rcases (closed_intervals_cover_bar (him _) (him _) (hinj.ne hxy.ne)).symm ▸ hwT with h | h
    · exact h
    · exact Or.inl (hgate ▸ ⟨⟨hw, hB' h⟩, hwT⟩)
  have hY (i : Fin r) : V(B' i) ∩ T.Ω.bar = Y i := by
    obtain ⟨_, hxy, _, _, hA', hB', _, hgate, _⟩ := hn i
    refine subset_antisymm ?_ (subset_inter hB' (closed_interval_subset_bar (him _) (him _)))
    rintro w ⟨hw, hwT⟩
    rcases (closed_intervals_cover_bar (him _) (him _) (hinj.ne hxy.ne)).symm ▸ hwT with h | h
    · have hc : w ∈ ({t (x i), t (y i)} : Set V) := hgate ▸ ⟨⟨hA' h, hw⟩, hwT⟩
      exact Or.inl (pair_comm _ _ ▸ hc)
    · exact h
  have hXd : Pairwise fun i j => Disjoint (X i) (X j) := by
    intro i j hij
    rcases hn i with ⟨hli, hxyi, hri, _⟩
    rcases hn j with ⟨hlj, hxyj, hrj, _⟩
    change Disjoint (closedSocietyInterval T.Ω (t (x i)) (t (y i)))
      (closedSocietyInterval T.Ω (t (x j)) (t (y j)))
    rw [closed_interval_eq_index_image ht hbar hxyi, closed_interval_eq_index_image ht hbar hxyj]
    refine Set.disjoint_left.mpr ?_
    rintro w ⟨e, he, rfl⟩ ⟨f, hf, hef⟩
    rcases (hinj hef : f = e) with rfl
    exact Set.disjoint_left.mp (hdisI hij) ⟨hli.trans he.1, he.2.trans hri⟩ ⟨hlj.trans hf.1, hf.2.trans hrj⟩
  have hXY (i j : Fin r) (hij : i ≠ j) : X i ⊆ Y j := by
    intro w hw
    have hxj := (hn j).2.1
    have hwT := closed_interval_subset_bar (him (x i)) (him (y i)) hw
    rcases (closed_intervals_cover_bar (him _) (him _) (hinj.ne hxj.ne)).symm ▸ hwT with h | h
    · exact (Set.disjoint_left.mp (hXd hij) hw h).elim
    · exact h
  have retained (i : Fin r) : ∃ e : Fin p ↪o Fin m,
      ∀ j, P i (e j) ≤ A' i ∧ Disjoint V(P i (e j)) V(B' i) := by
    obtain ⟨K, hK, hP⟩ := (hn i).2.2.2.2.2.2.2.2.1
    have hpow : 1 ≤ 2 ^ (V(A' i) ∩ V(B' i)).ncard := Nat.one_le_pow _ _ (by decide)
    have hpK : p ≤ K.card := by
      have hl := Nat.mul_le_mul_left (p - 1) hpow
      rw [Nat.mul_one] at hl
      omega
    exact ⟨K.orderEmbOfCardLe hpK, fun j => hP _ (K.orderEmbOfCardLe_mem hpK j)⟩
  choose e he using retained
  let M (i : Fin r) := subgraphSUnion T.G (range fun j => P i (e i j))
  have hle (i : Fin r) : ∀ R ∈ range (fun j => P i (e i j)), R ≤ T.G := by
    rintro R ⟨j, rfl⟩
    exact (hp i (e i j)).1.1.1.le
  have hP (i : Fin r) (j : Fin p) : P i (e i j) ≤ M i :=
    le_subgraphSUnion (hle i) (mem_range_self j)
  have hM (i : Fin r) : M i ≤ A' i ∧ Disjoint V(M i) V(B' i) := by
    refine ⟨?_, Set.disjoint_left.mpr ?_⟩
    · change subgraphSUnion T.G (range fun j => P i (e i j)) ≤ A' i
      rw [(Compatible.of_le_le (subgraphSUnion_le (hle i)) (hn i).2.2.2.1.1).le_iff,
        vertexSet_subgraphSUnion, edgeSet_subgraphSUnion (hle i)]
      refine ⟨iUnion₂_subset ?_, iUnion₂_subset ?_⟩
      · rintro _ ⟨j, rfl⟩
        exact (he i j).1.vertexSet_mono
      · rintro _ ⟨j, rfl⟩
        exact (he i j).1.edgeSet_mono
    · intro v hv hvB
      change v ∈ V(subgraphSUnion T.G (range fun j => P i (e i j))) at hv
      rw [vertexSet_subgraphSUnion] at hv
      obtain ⟨R, ⟨j, rfl⟩, hvP⟩ := mem_iUnion₂.mp hv
      exact Set.disjoint_left.mp (he i j).2 hvP hvB
  have havoid (i j : Fin r) (hij : i ≠ j) : Disjoint V(A' i) V(M j) := by
    apply Set.disjoint_left.mpr
    intro v hvA hvM
    change v ∈ V(subgraphSUnion T.G (range fun k => P j (e j k))) at hvM
    rw [vertexSet_subgraphSUnion] at hvM
    obtain ⟨R, ⟨k, rfl⟩, hvP⟩ := mem_iUnion₂.mp hvM
    exact Set.disjoint_left.mp
      ((hn i).2.2.2.2.2.2.2.2.2.2.1 (⟨j, hij.symm⟩, e j k)) hvA hvP
  have hmin' (i : Fin r) := (hn i).2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨G, H, hGH, hunt⟩ := exists_uncrossed_minimum_regions_preserving_subgraphs
    A' B' M X Y (fun i => (hn i).2.2.2.1) hX hY hXY hmin' hM havoid
  refine ⟨x, y, G, H, e, ?_, hunt⟩
  intro i
  obtain ⟨hli, hxy, huy, _, _, _, hcard, _, _, _, _, _⟩ := hn i
  obtain ⟨hs, hg, hh, heq, hgM, hhd, _⟩ := hGH i
  exact ⟨hli, hxy, huy, hs, hg, hh, heq.le.trans (hcard.trans (horder i)),
    (fun j => ⟨(hP i j).trans hgM, hhd.mono_left (hP i j).vertexSet_mono⟩),
    fun G' H' hsep hG hH => heq.le.trans (hmin' i G' H' hsep hG hH)⟩

/-- A disjoint family of minimum closed-interval caps with separated boundary
envelopes admits an uncrossed family with only its two corners as boundary gates.
Each chosen bump remains strictly inside its cap. -/
theorem normalize_disjoint_closed_interval_caps {n r k : ℕ}
    {t : Fin n → V} (ht : T.Ω.IsClockwiseSeq (List.ofFn t)) (hbar : range t = T.Ω.bar)
    (hnc : ¬ ∃ P Q, T.IsCross P Q)
    (l u v h : Fin r → Fin n)
    (hends : ∀ i, l i ≤ u i ∧ u i < v i ∧ v i ≤ h i)
    (hdisI : Pairwise fun i j => Disjoint (Icc (l i) (h i)) (Icc (l j) (h j)))
    (A B P : Fin r → Graph V E) (a b : Fin r → V)
    (hdisA : Pairwise fun i j => Disjoint V(A i) V(A j))
    (hp : ∀ i, IsBump T (P i) (a i) (b i) ∧ P i ≤ A i ∧ Disjoint V(P i) V(B i))
    (hspan : ∀ i j, t j ∈ V(A i) → j ∈ Icc (l i) (h i))
    (hsep : ∀ i, IsGraphSeparation T.G (A i) (B i))
    (hL : ∀ i, closedSocietyInterval T.Ω (t (u i)) (t (v i)) ⊆ V(A i))
    (hR : ∀ i, closedSocietyInterval T.Ω (t (v i)) (t (u i)) ⊆ V(B i))
    (horder : ∀ i, (V(A i) ∩ V(B i)).ncard ≤ k)
    (hmin : ∀ i G H, IsGraphSeparation T.G G H →
      closedSocietyInterval T.Ω (t (u i)) (t (v i)) ⊆ V(G) →
      closedSocietyInterval T.Ω (t (v i)) (t (u i)) ⊆ V(H) →
      (V(A i) ∩ V(B i)).ncard ≤ (V(G) ∩ V(H)).ncard) :
    ∃ (x y : Fin r → Fin n) (G H : Fin r → Graph V E),
      (∀ i, l i ≤ x i ∧ x i < y i ∧ y i ≤ h i ∧
        IsGraphSeparation T.G (G i) (H i) ∧
        V(G i) ∩ T.Ω.bar = closedSocietyInterval T.Ω (t (x i)) (t (y i)) ∧
        V(H i) ∩ T.Ω.bar = closedSocietyInterval T.Ω (t (y i)) (t (x i)) ∧
        (V(G i) ∩ V(H i)).ncard ≤ k ∧ P i ≤ G i ∧ Disjoint V(P i) V(H i) ∧
        (∀ G' H', IsGraphSeparation T.G G' H' →
          closedSocietyInterval T.Ω (t (x i)) (t (y i)) ⊆ V(G') →
          closedSocietyInterval T.Ω (t (y i)) (t (x i)) ⊆ V(H') →
          (V(G i) ∩ V(H i)).ncard ≤ (V(G') ∩ V(H')).ncard)) ∧
      Pairwise (fun i j => V(G i) ∩ V(G j) ⊆ V(H i) ∩ V(H j)) := by
  obtain ⟨x, y, G, H, e, hGH, huncross⟩ :=
    normalize_disjoint_closed_interval_caps_preserving_bumps ht hbar hnc l u v h hends hdisI A B
      (m := 1) (p := 1) (fun i _ => P i) (fun i _ => a i) (fun i _ => b i)
      hdisA (fun i _ => hp i) (by simp) hspan hsep hL hR horder hmin
  refine ⟨x, y, G, H, ?_, huncross⟩
  intro i
  obtain ⟨hl, hxy, hu, hs, hL, hR, hle, hb, hmin⟩ := hGH i
  exact ⟨hl, hxy, hu, hs, hL, hR, hle, (hb 0).1, (hb 0).2, hmin⟩

/-- Disjoint, linearly indexed intervals can be transferred to the original
boundary after discarding at most one interval for each deleted mark. -/
theorem select_intervals_retained_from_restriction {Ω Ω' : CyclicPerm V} {Z : Set V}
    {n r m : ℕ} {t : Fin n → V}
    (hΩ : Ω.IsRestriction Zᶜ Ω') (hZ : Z.Finite)
    (ht : Ω'.IsClockwiseSeq (List.ofFn t)) (hbar : range t = Ω'.bar)
    (l u : Fin r → Fin n) (hlu : ∀ i, l i < u i)
    (hordered : ∀ i j, i < j → u i < l j) (hm : Z.ncard + m ≤ r) :
    ∃ e : Fin m ↪o Fin r, ∀ i, Ω.interval (t (l (e i))) (t (u (e i))) ⊆ Zᶜ := by
  classical
  let X (i : Fin r) := Ω.interval (t (l i)) (t (u i))
  have hmem (j : Fin n) : t j ∈ Ω'.bar := hbar ▸ mem_range_self j
  have hinj := List.nodup_ofFn.mp ht.1
  have hd : Pairwise fun i j => Disjoint (X i) (X j) := by
    have ordered {i j : Fin r} (hij : i < j) : Disjoint (X i) (X j) := by
      apply Ω.disjoint_interval_of_not_mem (hΩ.bar_subset (hmem (l i)))
        (hΩ.bar_subset (hmem (l j))) (hinj.ne (((hlu i).trans (hordered i j hij)).ne))
      · intro hx
        have h : t (l i) ∈ Ω'.interval (t (l j)) (t (u j)) :=
          (hΩ.interval_eq (hmem _) (hmem _)).symm ▸ ⟨hx, hmem _⟩
        exact (not_lt_of_ge ((hlu i).le.trans (hordered i j hij).le))
          (((mem_interval_iff_indices ht (hlu j)).mp h).1)
      · intro hx
        have h : t (l j) ∈ Ω'.interval (t (l i)) (t (u i)) :=
          (hΩ.interval_eq (hmem _) (hmem _)).symm ▸ ⟨hx, hmem _⟩
        exact (not_lt_of_ge (hordered i j hij).le) (((mem_interval_iff_indices ht (hlu i)).mp h).2)
    intro i j hij
    exact (lt_or_gt_of_ne hij).elim ordered (fun h => (ordered h).symm)
  let good := Finset.univ.filter fun i => X i ⊆ Zᶜ
  let bad := Finset.univ \ good
  have hbad (i : bad) : ∃ x ∈ X i.val, x ∈ Z := by
    have h : ¬ X i.val ⊆ Zᶜ :=
      fun hx => (Finset.mem_sdiff.mp i.property).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
    by_contra hn
    apply h
    intro x hx hz
    exact hn ⟨x, hx, hz⟩
  choose f hf hfZ using hbad
  have hf' : Function.Injective f := by
    intro i j hij
    by_contra h
    exact Set.disjoint_left.mp (hd (fun e => h (Subtype.ext e))) (hf i) (hij.symm ▸ hf j)
  have hcard := ncard_le_ncard (range_subset_iff.mpr hfZ) hZ
  rw [ncard_range_of_injective hf', Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_sdiff_of_subset (Finset.subset_univ good), Finset.card_univ, Fintype.card_fin] at hcard
  have hm' : m ≤ good.card := by omega
  let e := good.orderEmbOfCardLe hm'
  exact ⟨e, fun i => (Finset.mem_filter.mp (good.orderEmbOfCardLe_mem hm' i)).2⟩

private theorem delete_vertices_union {G : Graph V E} {W Z : Set V} :
    deleteVertices (deleteVertices G W) Z = deleteVertices G (W ∪ Z) := by
  apply le_antisymm
  · apply le_deleteVertices ((deleteVertices_le _ _).trans (deleteVertices_le _ _))
    change Disjoint ((V(G) \ W) \ Z) (W ∪ Z)
    exact disjoint_union_right.mpr
      ⟨disjoint_sdiff_left.mono_left sdiff_subset, disjoint_sdiff_left⟩
  · have h :
        deleteVertices G (W ∪ Z) ≤ deleteVertices G W :=
      le_deleteVertices (deleteVertices_le _ _) (disjoint_sdiff_left.mono_right subset_union_left)
    exact le_deleteVertices h (disjoint_sdiff_left.mono_right subset_union_right)

private theorem restrict_delete_society (T : Society V E) (W : Set V) :
    ∃ U : Society V E, U.G = deleteVertices T.G W ∧ T.Ω.IsRestriction Wᶜ U.Ω := by
  let X := T.Ω.bar \ W
  let Ω := T.Ω.restrict X sdiff_subset
  have hΩ : T.Ω.IsRestriction Wᶜ Ω :=
    ⟨T.Ω.restrict_bar sdiff_subset, (T.Ω.isRestriction_restrict sdiff_subset).2⟩
  refine ⟨⟨deleteVertices T.G W, Ω, T.finite_V.subset sdiff_subset,
    T.finite_E.subset (deleteVertices_le _ _).edgeSet_mono, ?_⟩, rfl, hΩ⟩
  rintro x hx
  exact ⟨T.bar_subset (hΩ.1 ▸ hx).1, (hΩ.1 ▸ hx).2⟩

private theorem composed_restriction {Ω Ω' Ω'' : CyclicPerm V} {W Z : Set V}
    (h : Ω.IsRestriction Wᶜ Ω') (h' : Ω'.IsRestriction Zᶜ Ω'') :
    Ω.IsRestriction (W ∪ Z)ᶜ Ω'' := by
  constructor
  · rw [h'.1, h.1, compl_union, inter_assoc]
  · intro x hx
    exact ((h.firstHitIn_iff h'.bar_subset (h'.bar_subset hx)).mp (h'.2 x hx))

private theorem crossfree_after_boundary_restriction {T U : Society V E} {Z : Set V}
    (hc : ¬ ∃ P Q, T.IsCross P Q)
    (hG : U.G = deleteVertices T.G Z) (hΩ : T.Ω.IsRestriction Zᶜ U.Ω) :
    ¬ ∃ P Q, U.IsCross P Q := by
  rintro ⟨P, Q, hdis, a, b, c, d, hp, hq, hcross⟩
  have hle : U.G ≤ T.G := hG ▸ deleteVertices_le _ _
  exact hc ⟨P, Q, hdis, a, b, c, d,
    ⟨hp.1.mono hle, hp.2.1, hΩ.bar_subset hp.2.2.1, hΩ.bar_subset hp.2.2.2⟩,
    ⟨hq.1.mono hle, hq.2.1, hΩ.bar_subset hq.2.2.1, hΩ.bar_subset hq.2.2.2⟩,
    (hΩ.crosses_iff.mp hcross).2.2.2.2⟩

private theorem bump_after_boundary_restriction {T U : Society V E} {P : Graph V E}
    {a b : V} {Z : Set V} (hP : IsBump T P a b) (havoid : Disjoint V(P) Z)
    (hG : U.G = deleteVertices T.G Z) (hΩ : T.Ω.IsRestriction Zᶜ U.Ω) :
    IsBump U P a b := by
  refine ⟨⟨hP.1.1.of_le (hG.symm ▸ le_deleteVertices hP.1.1.le havoid), hP.1.2.1, ?_, ?_⟩, ?_⟩
  · exact hΩ.1.symm ▸ ⟨hP.1.2.2.1, fun h => Set.disjoint_left.mp havoid hP.1.1.left_mem h⟩
  · exact hΩ.1.symm ▸ ⟨hP.1.2.2.2, fun h => Set.disjoint_left.mp havoid hP.1.1.right_mem h⟩
  · exact (inter_subset_inter_right _ hΩ.bar_subset).trans hP.2

private theorem cornered_roots_disjoint {k r m : ℕ} (R : CorneredMinimumBumpRegions T k r m) :
    Pairwise fun i j => Disjoint (R.roots i) (R.roots j) := by
  classical
  intro i j hij
  refine Set.disjoint_left.mpr ?_
  intro x hi hj
  let f q := if q = i ∨ q = j then x else R.start q
  have hf (q : Fin r) : f q ∈ R.roots q := by
    by_cases h : q = i ∨ q = j
    · rcases h with rfl | rfl
      · simpa [f] using hi
      · simpa [f] using hj
    · simpa [f, h] using R.start_root q
  exact hij ((List.nodup_ofFn.mp (R.clockwise f hf).1) (by simp [f]))

private theorem exists_disjoint_subfamily_avoiding {r m : ℕ} (A : Fin r → Set V)
    (hd : Pairwise fun i j => Disjoint (A i) (A j)) {W : Set V} (hW : W.Finite)
    (hm : W.ncard + m ≤ r) :
    ∃ e : Fin m ↪o Fin r, ∀ i, Disjoint (A (e i)) W := by
  classical
  let good := Finset.univ.filter fun i => Disjoint (A i) W
  let bad := Finset.univ \ good
  have hbad (i : bad) : ∃ x ∈ A i.val, x ∈ W :=
    Set.not_disjoint_iff.mp
      (fun hx => (Finset.mem_sdiff.mp i.property).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩))
  choose f hf hfW using hbad
  have hi : Function.Injective f := by
    intro i j h
    by_contra hne
    exact Set.disjoint_left.mp (hd (fun h => hne (Subtype.ext h))) (hf i) (h.symm ▸ hf j)
  have hcard := ncard_le_ncard (range_subset_iff.mpr hfW) hW
  rw [ncard_range_of_injective hi, Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_sdiff_of_subset (Finset.subset_univ good), Finset.card_univ, Fintype.card_fin] at hcard
  have hm' : m ≤ good.card := by omega
  exact ⟨good.orderEmbOfCardLe hm', fun i => (Finset.mem_filter.mp (good.orderEmbOfCardLe_mem hm' i)).2⟩

private theorem complementary_closed_interval {Ω : CyclicPerm V} {a b : V}
    (ha : a ∈ Ω.bar) (hb : b ∈ Ω.bar) (hn : a ≠ b) :
    closedSocietyInterval Ω b a = (Ω.bar \ closedSocietyInterval Ω a b) ∪ {a, b} := by
  have hbar := closed_interval_subset_bar (Ω := Ω) hb ha
  have hd := Ω.disjoint_interval_swap a b
  have hcov := closed_intervals_cover_bar ha hb hn
  ext x
  constructor
  · intro hx
    rcases hx with hc | hi
    · exact Or.inr (pair_comm _ _ ▸ hc)
    · refine Or.inl ⟨hbar (Or.inr hi), ?_⟩
      rintro (h | h)
      · exact hi.1.2 (pair_comm _ _ ▸ h)
      · exact Set.disjoint_left.mp hd h hi
  · rintro (h | h)
    · exact (hcov.symm ▸ h.1).resolve_left h.2
    · exact Or.inl (pair_comm _ _ ▸ h)

/-- Disjoint caps with true minimum orders between complementary closed
boundary intervals and a strict interior bump in every cap. -/
structure DisjointClosedIntervalCaps (T : Society V E) (k r : ℕ) where
  a : Fin r → V
  b : Fin r → V
  a_mem : ∀ i, a i ∈ T.Ω.bar
  b_mem : ∀ i, b i ∈ T.Ω.bar
  distinct : ∀ i, a i ≠ b i
  left : Fin r → Graph V E
  right : Fin r → Graph V E
  bump : Fin r → Graph V E
  bump_start : Fin r → V
  bump_finish : Fin r → V
  separation : ∀ i, IsGraphSeparation T.G (left i) (right i)
  left_boundary : ∀ i, closedSocietyInterval T.Ω (a i) (b i) ⊆ V(left i)
  right_boundary : ∀ i, closedSocietyInterval T.Ω (b i) (a i) ⊆ V(right i)
  order_le : ∀ i, (V(left i) ∩ V(right i)).ncard ≤ k
  minimum : ∀ i A B, IsGraphSeparation T.G A B → closedSocietyInterval T.Ω (a i) (b i) ⊆ V(A) →
    closedSocietyInterval T.Ω (b i) (a i) ⊆ V(B) →
    (V(left i) ∩ V(right i)).ncard ≤ (V(A) ∩ V(B)).ncard
  disjoint_caps : Pairwise fun i j => Disjoint V(left i) V(left j)
  strict_bump : ∀ i, IsBump T (bump i) (bump_start i) (bump_finish i) ∧
    bump i ≤ left i ∧ Disjoint V(bump i) V(right i)
  reaches_root : ∀ i x, x ∈ V(left i) → ∃ y ∈ closedSocietyInterval T.Ω (a i) (b i),
    ∃ P, IsGraphPathWithEnds (left i) P x y

private theorem HasStrictBumpPacking.after_shared_deletion
    {T U : Society V E} {A B : Graph V E} {Z : Set V} {p : ℕ}
    (h : HasStrictBumpPacking T A B p) (hU : U.G = deleteVertices T.G Z)
    (hΩ : T.Ω.IsRestriction Zᶜ U.Ω) (hZ : Z ⊆ V(B)) :
    HasStrictBumpPacking U (deleteVertices A Z) (deleteVertices B Z) p := by
  obtain ⟨P, a, b, hdis, hP⟩ := h
  refine ⟨P, a, b, hdis, fun i => ?_⟩
  obtain ⟨hp, ha, hb⟩ := hP i
  have hPZ := hb.mono_right hZ
  exact ⟨bump_after_boundary_restriction hp hPZ hU hΩ, le_deleteVertices ha hPZ,
    hb.mono_right sdiff_subset⟩

/-- Select disjoint caps from the cornered family by deleting a bounded
common part of their interfaces. Caps whose root interval contains a deleted
mark can be discarded at the cost of one cap per deleted vertex.
Every packed bump survives the deletion. -/
theorem CorneredMinimumBumpRegions.disjoint_closed_caps_with_bumps_after_shared_deletion
    {k r q p m : ℕ} (R : CorneredMinimumBumpRegions T k r q) (hq : 0 < q) (hp : 0 < p)
    (hm : k + m ≤ p)
    (hr : intersectionSelectionBound k ((p - 1) * 2 ^ k + 1) ≤ r) :
    ∃ Z ⊆ V(T.G), Z.ncard ≤ k ∧ ∃ U : Society V E,
      U.G = deleteVertices T.G Z ∧ T.Ω.IsRestriction Zᶜ U.Ω ∧
      ∃ C : DisjointClosedIntervalCaps U k m, ∀ i, HasStrictBumpPacking U (C.left i) (C.right i) q := by
  classical
  obtain ⟨e, Z, hZT, hZc, hsub, hd, hmin⟩ := R.select_for_shared_deletion hp hr
  obtain ⟨f, hf⟩ := exists_disjoint_subfamily_avoiding (R.roots ∘ e)
    (fun i j hij => cornered_roots_disjoint R (e.injective.ne hij))
    (T.finite_V.subset hZT) ((Nat.add_le_add_right hZc m).trans hm)
  let g := f.trans e
  obtain ⟨U, hUG, hUΩ⟩ := restrict_delete_society T Z
  let A (i : Fin m) := deleteVertices (R.left (g i)) Z
  let B (i : Fin m) := deleteVertices (R.right (g i)) Z
  have roots (i : Fin m) : Disjoint (R.roots (g i)) Z := hf i
  have hmU (i : Fin m) : R.start (g i) ∈ U.Ω.bar ∧ R.finish (g i) ∈ U.Ω.bar :=
    ⟨hUΩ.1.symm ▸ ⟨R.roots_boundary _ (R.start_root _),
      fun h => Set.disjoint_left.mp (roots i) (R.start_root _) h⟩,
      hUΩ.1.symm ▸ ⟨R.roots_boundary _ (R.finish_root _),
      fun h => Set.disjoint_left.mp (roots i) (R.finish_root _) h⟩⟩
  let L (i : Fin m) := closedSocietyInterval U.Ω (R.start (g i)) (R.finish (g i))
  let M (i : Fin m) := closedSocietyInterval U.Ω (R.finish (g i)) (R.start (g i))
  have hL (i : Fin m) : L i = R.roots (g i) := by
    change closedSocietyInterval _ _ _ = _
    have h : T.Ω.interval (R.start (g i)) (R.finish (g i)) ⊆ U.Ω.bar := by
      intro x hx
      have hxR : x ∈ R.roots (g i) := (R.interval_eq _).symm ▸ Or.inr hx
      exact hUΩ.1.symm ▸ ⟨hx.1.1, fun hZ => Set.disjoint_left.mp (roots i) hxR hZ⟩
    rw [R.interval_eq (g i), closedSocietyInterval, closedSocietyInterval,
      hUΩ.interval_eq (hmU i).1 (hmU i).2, inter_eq_left.mpr h]

  have hM (i : Fin m) : M i = ((T.Ω.bar \ R.roots (g i)) ∪ {R.start (g i), R.finish (g i)}) \ Z := by
    change closedSocietyInterval _ _ _ = _
    rw [complementary_closed_interval (hmU i).1 (hmU i).2 (R.distinct_corners _)]
    change (U.Ω.bar \ L i) ∪ _ = _
    rw [hUΩ.1, hL i]
    ext x
    simp only [mem_union, mem_sdiff, mem_inter_iff, mem_compl_iff]
    constructor
    · rintro (⟨⟨hT, hZ⟩, hn⟩ | hx)
      · exact ⟨Or.inl ⟨hT, hn⟩, hZ⟩
      · exact ⟨Or.inr hx, fun h => Set.disjoint_left.mp (roots i)
          (hx.elim (fun e => e.symm ▸ R.start_root _) (fun e => e.symm ▸ R.finish_root _)) h⟩
    · rintro ⟨⟨hT, hn⟩ | hx, hZ⟩
      · exact Or.inl ⟨⟨hT, hZ⟩, hn⟩
      · exact Or.inr hx
  have hsep (i : Fin m) : IsGraphSeparation U.G (A i) (B i) :=
    hUG.symm ▸ delete_separation (R.separation (g i)) Z
  have hLA (i : Fin m) : L i ⊆ V(A i) := by
    rw [hL]
    exact subset_sdiff.mpr ⟨R.roots_left _, roots i⟩
  have hMB (i : Fin m) : M i ⊆ V(B i) :=
    (hM i).subset.trans (sdiff_subset_sdiff_left (R.roots_right _))
  have hcut (i : Fin m) : V(A i) ∩ V(B i) = (V(R.left (g i)) ∩ V(R.right (g i))) \ Z := by
    change (V(R.left (g i)) \ Z) ∩ (V(R.right (g i)) \ Z) = _
    ext x
    simp only [mem_inter_iff, mem_sdiff]
    tauto
  have hminU (i : Fin m) (G H : Graph V E) (hs : IsGraphSeparation U.G G H)
      (hG : L i ⊆ V(G)) (hH : M i ⊆ V(H)) : (V(A i) ∩ V(B i)).ncard ≤ (V(G) ∩ V(H)).ncard := by
    rw [hcut]
    exact hmin (f i) G H (hUG ▸ hs)
      ((sdiff_subset.trans (hL i).symm.subset).trans hG) ((hM i).symm.subset.trans hH)
  have hpack (i : Fin m) : HasStrictBumpPacking U (A i) (B i) q := by
    obtain ⟨P, hd, hP⟩ := R.interior_bumps (g i)
    choose a b hQ using hP
    exact HasStrictBumpPacking.after_shared_deletion ⟨P, a, b, hd, hQ⟩ hUG hUΩ
      ((hsub (f i)).trans inter_subset_right)
  choose P a b hdP hP using hpack
  let i₀ : Fin q := ⟨0, hq⟩
  refine ⟨Z, hZT, hZc, U, hUG, hUΩ, ⟨R.start ∘ g, R.finish ∘ g, fun i => (hmU i).1,
    fun i => (hmU i).2, fun i => R.distinct_corners _, A, B, (fun i => P i i₀),
    (fun i => a i i₀), (fun i => b i i₀), hsep, hLA, hMB,
    ?_, hminU, fun i j hij => hd (f.injective.ne hij), (fun i => hP i i₀), ?_⟩,
    fun i => ⟨P i, a i, b i, hdP i, hP i⟩⟩
  · intro i
    rw [hcut]
    exact (ncard_le_ncard sdiff_subset
      (T.finite_V.subset (inter_subset_left.trans (R.separation _).1.vertexSet_mono))).trans
      (R.order_le _)
  · intro i x hx
    by_cases hB : x ∈ V(B i)
    · obtain ⟨a, _, P, _, hPa, _, _⟩ := minimum_separation_longitude_halves (hsep i) (hLA i)
        (closed_interval_subset_bar (hmU i).1 (hmU i).2) (hMB i)
        (closed_interval_subset_bar (hmU i).2 (hmU i).1) (hminU i)
      exact ⟨a x, (hPa x ⟨hx, hB⟩).1, P x, (hPa x ⟨hx, hB⟩).2.1.symm⟩
    · have hx0 : x ∈ V(R.left (g i)) := hx.1
      have hx1 : x ∉ V(R.right (g i)) := fun h => hB ⟨h, hx.2⟩
      obtain ⟨y, hy, ⟨W⟩⟩ := R.reaches_root (g i) x ⟨hx0, hx1⟩
      obtain ⟨P, hp, _, _⟩ := exists_isGraphPathWithEnds_of_walk W
      have hW : (R.left (g i)).induce (V(R.left (g i)) \ V(R.right (g i))) ≤ A i := by
        apply le_deleteVertices (induce_le sdiff_subset)
        exact disjoint_sdiff_left.mono_right ((hsub (f i)).trans inter_subset_right)
      exact ⟨y, (show y ∈ L i from (hL i).symm ▸ hy), P, hp.mono hW⟩

/-- Select disjoint caps from the cornered family by deleting a bounded
common part of their interfaces. Caps whose root interval contains a deleted
mark can be discarded at the cost of one cap per deleted vertex. -/
theorem CorneredMinimumBumpRegions.disjoint_closed_caps_after_shared_deletion
    {k r q p m : ℕ} (R : CorneredMinimumBumpRegions T k r q) (hq : 0 < q) (hp : 0 < p)
    (hm : k + m ≤ p)
    (hr : intersectionSelectionBound k ((p - 1) * 2 ^ k + 1) ≤ r) :
    ∃ Z ⊆ V(T.G), Z.ncard ≤ k ∧ ∃ U : Society V E,
      U.G = deleteVertices T.G Z ∧ T.Ω.IsRestriction Zᶜ U.Ω ∧
      Nonempty (DisjointClosedIntervalCaps U k m) := by
  obtain ⟨Z, hZ, hZc, U, hUG, hUΩ, C, _⟩ :=
    R.disjoint_closed_caps_with_bumps_after_shared_deletion hq hp hm hr
  exact ⟨Z, hZ, hZc, U, hUG, hUΩ, ⟨C⟩⟩

/-- The boundary of a restriction inherits a subsequence of the original
clockwise enumeration. -/
theorem exists_boundary_subenumeration {T S : Society V E} {n : ℕ} {t : Fin n → V}
    (ht : S.Ω.IsClockwiseSeq (List.ofFn t)) (hbar : range t = S.Ω.bar)
    {Z : Set V} (hΩ : S.Ω.IsRestriction Zᶜ T.Ω) :
    ∃ (f : List V) (e : Fin f.length ↪o Fin n),
      T.Ω.IsClockwiseSeq (List.ofFn f.get) ∧ range f.get = T.Ω.bar ∧
      ∀ i, t (e i) = f.get i := by
  classical
  let filter := fun v : V => decide (v ∈ T.Ω.bar)
  let F := (List.ofFn t).filter filter
  have hmem (v : V) : v ∈ F ↔ v ∈ T.Ω.bar := by
    simp only [F, filter, List.mem_filter, decide_eq_true_eq]
    refine and_iff_right_of_imp ?_
    intro hv
    exact List.mem_ofFn.mpr (show v ∈ range t from hbar.symm ▸ hΩ.bar_subset hv)
  obtain ⟨g, hg⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp
    (List.filter_sublist (p := filter) (l := List.ofFn t))
  let e : Fin F.length ↪o Fin n := g.trans (Fin.castOrderIso (List.length_ofFn (f := t))).toOrderEmbedding
  refine ⟨F, e, ?_, ?_, ?_⟩
  · rw [List.ofFn_get]
    exact hΩ.isClockwiseSeq_iff.mpr ⟨fun v hv => (hmem v).mp hv, ht.sublist List.filter_sublist⟩
  · ext v
    exact List.mem_iff_get.symm.trans (hmem v)
  · intro i
    calc
      t (e i) = (List.ofFn t).get (g i) := by rw [List.get_ofFn]; exact congrArg t (Fin.ext rfl)
      _ = F.get i := (hg i).symm

private theorem nonwrapping_closed_interval_caps {n r m k : ℕ}
    (R : DisjointClosedIntervalCaps T k r)
    {t : Fin n → V} (ht : T.Ω.IsClockwiseSeq (List.ofFn t)) (hb : range t = T.Ω.bar)
    (hm : m + 1 ≤ r) :
    ∃ (e : Fin m ↪o Fin r) (x y : Fin m → Fin n), ∀ i,
      x i < y i ∧ t (x i) = R.a (e i) ∧ t (y i) = R.b (e i) := by
  classical
  have hA (i : Fin r) : ∃ x, t x = R.a i := (show R.a i ∈ range t from hb.symm ▸ R.a_mem i)
  have hB (i : Fin r) : ∃ y, t y = R.b i := (show R.b i ∈ range t from hb.symm ▸ R.b_mem i)
  choose x hx using hA
  choose y hy using hB
  let good := Finset.univ.filter fun i => x i < y i
  let bad := Finset.univ \ good
  have hb0 (i : bad) : y i.val < x i.val := by
    refine lt_of_le_of_ne ?_ ?_
    · exact le_of_not_gt fun h => (Finset.mem_sdiff.mp i.property).2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · intro h
      exact R.distinct i.val ((hx _).symm.trans ((congrArg t h.symm).trans (hy _)))
  have hbad : bad.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    by_contra hn
    let o : Fin n := ⟨0, Nat.zero_lt_of_lt (x i).isLt⟩
    have hl (p : bad) : t o ∈ closedSocietyInterval T.Ω (R.a p.val) (R.b p.val) := by
      rw [← hx, ← hy]
      rcases (show o ≤ y p.val from Nat.zero_le _).lt_or_eq with h | h
      · exact Or.inr (T.Ω.mem_interval_rotate_right
          ((mem_interval_iff_indices ht (h.trans (hb0 p))).mpr ⟨h, hb0 p⟩))
      · exact Or.inl (Or.inr (congrArg t h))
    exact Set.disjoint_left.mp (R.disjoint_caps hn)
      (R.left_boundary i (hl ⟨i, hi⟩)) (R.left_boundary j (hl ⟨j, hj⟩))
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ good), Finset.card_univ, Fintype.card_fin] at hbad
  have hm' : m ≤ good.card := by omega
  let e := good.orderEmbOfCardLe hm'
  exact ⟨e, x ∘ e, y ∘ e, fun i => ⟨(Finset.mem_filter.mp (good.orderEmbOfCardLe_mem hm' i)).2,
    hx (e i), hy (e i)⟩⟩

set_option maxHeartbeats 600000 in
/-- The depth bound separates the full bag spans of enough disjoint caps.
After this selection, boundary gates can be removed inside their respective
spans while retaining a prescribed bump packing in every cap. -/
theorem DisjointClosedIntervalCaps.normalize_at_linear_decomposition_with_bumps
    {S T : Society V E} {Z : Set V} {n r p m d k b₀ b₁ : ℕ}
    {t : Fin n → V} {X : Fin n → Graph V E} (R : DisjointClosedIntervalCaps T k r)
    (hTG : T.G = deleteVertices S.G Z) (hΩ : S.Ω.IsRestriction Zᶜ T.Ω)
    (hnc : ¬ ∃ P Q, T.IsCross P Q)
    (ht : S.IsLinearDecomposition t X)
    (hd : ∀ i j : Fin n, i < j → (V(X i) ∩ V(X j)).ncard ≤ d)
    (hp : p + 1 ≤ r) (hm : (m - 1) * (2 * d + 1) < p)
    (hpack : ∀ i, HasStrictBumpPacking T (R.left i) (R.right i) b₀)
    (hreserve : (b₁ - 1) * 2 ^ k + 1 ≤ b₀) :
    ∃ (F : List V) (s : Fin F.length ↪o Fin n)
      (l u : Fin m → Fin F.length) (A B : Fin m → Graph V E),
      T.Ω.IsClockwiseSeq (List.ofFn F.get) ∧ range F.get = T.Ω.bar ∧
      (∀ i, t (s i) = F.get i) ∧
      (∀ i, l i < u i) ∧ (∀ i j, i < j → u i < l j) ∧
      (∀ i, IsGraphSeparation T.G (A i) (B i) ∧
        V(A i) ∩ T.Ω.bar = closedSocietyInterval T.Ω (F.get (l i)) (F.get (u i)) ∧
        V(B i) ∩ T.Ω.bar = closedSocietyInterval T.Ω (F.get (u i)) (F.get (l i)) ∧
        (V(A i) ∩ V(B i)).ncard ≤ k ∧
        HasStrictBumpPacking T (A i) (B i) b₁ ∧
        (∀ G H, IsGraphSeparation T.G G H →
          closedSocietyInterval T.Ω (F.get (l i)) (F.get (u i)) ⊆ V(G) →
          closedSocietyInterval T.Ω (F.get (u i)) (F.get (l i)) ⊆ V(H) →
          (V(A i) ∩ V(B i)).ncard ≤ (V(G) ∩ V(H)).ncard)) ∧
      Pairwise (fun i j => V(A i) ∩ V(A j) ⊆ V(B i) ∩ V(B j)) := by
  classical
  obtain ⟨F, s, hF, hb, hs⟩ := exists_boundary_subenumeration ht.clockwise_t ht.range_t hΩ
  obtain ⟨e, l, u, he⟩ := nonwrapping_closed_interval_caps R hF hb hp
  have hTS : T.G ≤ S.G := hTG ▸ deleteVertices_le _ _
  let C (i : Fin p) := V(R.left (e i))
  have hC (i : Fin p) : C i ⊆ V(S.G) := ((R.separation (e i)).1.trans hTS).vertexSet_mono
  have hroot (i : Fin p) : F.get '' Icc (l i) (u i) =
      closedSocietyInterval T.Ω (R.a (e i)) (R.b (e i)) := by
    rw [← (he i).2.1, ← (he i).2.2, closed_interval_eq_index_image hF hb (he i).1]
  have hrd : Pairwise fun i j => Disjoint (Icc (s (l i)) (s (u i))) (Icc (s (l j)) (s (u j))) := by
    have ordered {i j : Fin p} (hij : i ≠ j) (hl : l i ≤ l j) : u i < l j := by
      by_contra hn
      have hi : l j ∈ Icc (l i) (u i) := ⟨hl, le_of_not_gt hn⟩
      have hj : l j ∈ Icc (l j) (u j) := ⟨le_rfl, (he j).1.le⟩
      exact Set.disjoint_left.mp (R.disjoint_caps (e.injective.ne hij))
        (R.left_boundary _ ((hroot i) ▸ mem_image_of_mem F.get hi))
        (R.left_boundary _ ((hroot j) ▸ mem_image_of_mem F.get hj))
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    rcases le_total (l i) (l j) with h | h
    · exact (not_lt_of_ge (hj.1.trans hi.2)) (s.strictMono (ordered hij h))
    · exact (not_lt_of_ge (hi.1.trans hj.2)) (s.strictMono (ordered hij.symm h))
  have hpath (i : Fin p) (v : V) (hv : v ∈ C i) : ∃ j ∈ Icc (s (l i)) (s (u i)),
      ∃ P, IsGraphPathWithEnds S.G P v (t j) ∧ V(P) ⊆ C i := by
    obtain ⟨w, hw, P, hP⟩ := R.reaches_root (e i) v hv
    obtain ⟨j, hj, rfl⟩ := (hroot i).symm ▸ hw
    exact ⟨s j, ⟨s.monotone hj.1, s.monotone hj.2⟩, P, (hs j).symm ▸
      hP.mono ((R.separation _).1.trans hTS), hP.le.vertexSet_mono⟩
  have hne (i : Fin p) : (C i).Nonempty :=
    ⟨R.a (e i), R.left_boundary _ (Or.inl (Or.inl rfl))⟩
  have hdisC : Pairwise fun i j => Disjoint (C i) (C j) := fun i j h =>
    R.disjoint_caps (e.injective.ne h)
  obtain ⟨f, hf, hfo⟩ := select_separated_rooted_supports ht hd C hC hne
    hdisC (s ∘ l) (s ∘ u) hrd hpath hm
  have spans (i : Fin m) := exists_support_span ht (hC (f i)) (hne (f i))
  choose lo hi hlh hlo hhi hspan using spans
  have hspanordered (i j : Fin m) (hij : i < j) : hi i < lo j :=
    hfo i j hij _ _ (hhi i) (hlo j)
  have hcorner (i : Fin m) (j : Fin F.length) (hj : F.get j ∈ C (f i)) :
      lo i ≤ s j ∧ s j ≤ hi i :=
    hspan i (s j) ⟨F.get j, hj, hs j ▸ ht.mem_vertexSet (s j)⟩
  have hlcorner (i : Fin m) : F.get (l (f i)) ∈ C (f i) :=
    (he _).2.1.symm ▸ R.left_boundary (e (f i)) (Or.inl (Or.inl rfl))
  have hucorner (i : Fin m) : F.get (u (f i)) ∈ C (f i) :=
    (he _).2.2.symm ▸ R.left_boundary (e (f i)) (Or.inl (Or.inr rfl))
  let I (i : Fin m) := Finset.univ.filter fun j => lo i ≤ s j ∧ s j ≤ hi i
  have hIm (i : Fin m) (j : Fin F.length) : j ∈ I i ↔ lo i ≤ s j ∧ s j ≤ hi i := by simp [I]
  have hI (i : Fin m) : (I i).Nonempty := ⟨_, (hIm i _).mpr (hcorner i _ (hlcorner i))⟩
  let x (i : Fin m) := (I i).min' (hI i)
  let y (i : Fin m) := (I i).max' (hI i)
  have hor (i j : Fin m) (hij : i < j) : y i < x j := by
    apply s.lt_iff_lt.mp
    exact ((hIm i _).mp ((I i).max'_mem _)).2.trans_lt <|
      (hspanordered i j hij).trans_le ((hIm j _).mp ((I j).min'_mem _)).1
  have hIsep : Pairwise fun i j => Disjoint (Icc (x i) (y i)) (Icc (x j) (y j)) := by
    have one {i j : Fin m} (hij : i < j) : Disjoint (Icc (x i) (y i)) (Icc (x j) (y j)) :=
      Set.disjoint_left.mpr fun v hv hw => (not_lt_of_ge (hw.1.trans hv.2)) (hor i j hij)
    intro i j hij
    exact (lt_or_gt_of_ne hij).elim one (fun h => (one h).symm)
  let g := e ∘ f
  have hends (i : Fin m) : x i ≤ l (f i) ∧ l (f i) < u (f i) ∧ u (f i) ≤ y i :=
    ⟨(I i).min'_le _ ((hIm i _).mpr (hcorner i _ (hlcorner i))), (he _).1,
      (I i).le_max' _ ((hIm i _).mpr (hcorner i _ (hucorner i)))⟩
  have hspan' (i : Fin m) (j : Fin F.length) (hj : F.get j ∈ V(R.left (g i))) :
      j ∈ Icc (x i) (y i) :=
    ⟨(I i).min'_le _ ((hIm i _).mpr (hcorner i _ hj)),
      (I i).le_max' _ ((hIm i _).mpr (hcorner i _ hj))⟩
  have hA (i : Fin m) : closedSocietyInterval T.Ω (F.get (l (f i))) (F.get (u (f i))) ⊆
      V(R.left (g i)) := by rw [(he _).2.1, (he _).2.2]; exact R.left_boundary _
  have hB (i : Fin m) : closedSocietyInterval T.Ω (F.get (u (f i))) (F.get (l (f i))) ⊆
      V(R.right (g i)) := by rw [(he _).2.1, (he _).2.2]; exact R.right_boundary _
  have hmin (i : Fin m) (A B : Graph V E) (hsep : IsGraphSeparation T.G A B)
      (hL : closedSocietyInterval T.Ω (F.get (l (f i))) (F.get (u (f i))) ⊆ V(A))
      (hR : closedSocietyInterval T.Ω (F.get (u (f i))) (F.get (l (f i))) ⊆ V(B)) :
      (V(R.left (g i)) ∩ V(R.right (g i))).ncard ≤ (V(A) ∩ V(B)).ncard := by
    rw [(he _).2.1, (he _).2.2] at hL hR
    exact R.minimum _ _ _ hsep hL hR
  choose P a b hpd hpdata using hpack
  obtain ⟨L, U, A, B, d', hAB, hab⟩ := normalize_disjoint_closed_interval_caps_preserving_bumps
    hF hb hnc x (l ∘ f) (u ∘ f) y hends hIsep (R.left ∘ g) (R.right ∘ g)
    (P ∘ g) (a ∘ g) (b ∘ g) (fun i j hij => R.disjoint_caps (e.injective.ne (hf.ne hij)))
    (fun i => hpdata (g i)) hreserve hspan' (fun i => R.separation (g i)) hA hB
    (fun i => R.order_le (g i)) hmin
  refine ⟨F, s, L, U, A, B, hF, hb, hs, (fun i => (hAB i).2.1), ?_, ?_, hab⟩
  · intro i j hij
    exact (hAB i).2.2.1.trans_lt ((hor i j hij).trans_le (hAB j).1)
  · intro i
    obtain ⟨_, _, _, hsep, hAA, hBB, hle, hP, hm⟩ := hAB i
    refine ⟨hsep, hAA, hBB, hle,
      ⟨P (g i) ∘ d' i, a (g i) ∘ d' i, b (g i) ∘ d' i,
        (fun j k hjk => hpd (g i) ((d' i).injective.ne hjk)), ?_⟩, hm⟩
    exact fun j => ⟨(hpdata (g i) (d' i j)).1, (hP j).1, (hP j).2⟩

set_option maxHeartbeats 600000 in
/-- The depth bound separates the full bag spans of enough disjoint caps.
After this selection, boundary gates can be removed inside their respective
spans while retaining one strict bump in every cap. -/
theorem DisjointClosedIntervalCaps.normalize_at_linear_decomposition
    {S T : Society V E} {Z : Set V} {n r p m d k : ℕ}
    {t : Fin n → V} {X : Fin n → Graph V E} (R : DisjointClosedIntervalCaps T k r)
    (hTG : T.G = deleteVertices S.G Z) (hΩ : S.Ω.IsRestriction Zᶜ T.Ω)
    (hnc : ¬ ∃ P Q, T.IsCross P Q)
    (ht : S.IsLinearDecomposition t X)
    (hd : ∀ i j : Fin n, i < j → (V(X i) ∩ V(X j)).ncard ≤ d)
    (hp : p + 1 ≤ r) (hm : (m - 1) * (2 * d + 1) < p) :
    ∃ (F : List V) (s : Fin F.length ↪o Fin n)
      (l u : Fin m → Fin F.length) (A B P : Fin m → Graph V E) (a b : Fin m → V),
      T.Ω.IsClockwiseSeq (List.ofFn F.get) ∧ range F.get = T.Ω.bar ∧
      (∀ i, t (s i) = F.get i) ∧
      (∀ i, l i < u i) ∧ (∀ i j, i < j → u i < l j) ∧
      (∀ i, IsGraphSeparation T.G (A i) (B i) ∧
        V(A i) ∩ T.Ω.bar = closedSocietyInterval T.Ω (F.get (l i)) (F.get (u i)) ∧
        V(B i) ∩ T.Ω.bar = closedSocietyInterval T.Ω (F.get (u i)) (F.get (l i)) ∧
        (V(A i) ∩ V(B i)).ncard ≤ k ∧
        IsBump T (P i) (a i) (b i) ∧ P i ≤ A i ∧ Disjoint V(P i) V(B i) ∧
        (∀ G H, IsGraphSeparation T.G G H →
          closedSocietyInterval T.Ω (F.get (l i)) (F.get (u i)) ⊆ V(G) →
          closedSocietyInterval T.Ω (F.get (u i)) (F.get (l i)) ⊆ V(H) →
          (V(A i) ∩ V(B i)).ncard ≤ (V(G) ∩ V(H)).ncard)) ∧
      Pairwise (fun i j => V(A i) ∩ V(A j) ⊆ V(B i) ∩ V(B j)) := by
  obtain ⟨F, s, l, u, A, B, hF, hb, hs, hlu, hord, hAB, huncross⟩ :=
    R.normalize_at_linear_decomposition_with_bumps hTG hΩ hnc ht hd hp hm
      (b₀ := 1) (b₁ := 1) (fun i => HasStrictBumpPacking.one (R.strict_bump i)) (by simp)
  have hpack (i : Fin m) := (hAB i).2.2.2.2.1
  choose P a b _ hp' using hpack
  refine ⟨F, s, l, u, A, B, (fun i => P i 0), (fun i => a i 0), (fun i => b i 0),
    hF, hb, hs, hlu, hord, fun i => ?_, huncross⟩
  obtain ⟨hsep, hL, hR, hle, _, hmin⟩ := hAB i
  exact ⟨hsep, hL, hR, hle, (hp' i 0).1, (hp' i 0).2.1, (hp' i 0).2.2, hmin⟩

/-- Disjoint normalized caps in a cross-free deletion of the host society.
Each cap has two shared boundary corners, an original boundary interval
retained in full, and a minimum separation with a strictly interior bump. -/
structure NormalizedClosedIntervalCaps (S U : Society V E) (Z : Set V)
    {n : ℕ} (t : Fin n → V) (k r : ℕ) where
  lower : Fin r → Fin n
  upper : Fin r → Fin n
  corners_ordered : ∀ i, lower i < upper i
  corners_distinct : ∀ i, t (lower i) ≠ t (upper i)
  caps_ordered : ∀ i j, i < j → upper i < lower j
  lower_mem : ∀ i, t (lower i) ∈ U.Ω.bar
  upper_mem : ∀ i, t (upper i) ∈ U.Ω.bar
  complete_interval : ∀ i, S.Ω.interval (t (lower i)) (t (upper i)) ⊆ Zᶜ
  left : Fin r → Graph V E
  right : Fin r → Graph V E
  bump : Fin r → Graph V E
  bump_start : Fin r → V
  bump_finish : Fin r → V
  separation : ∀ i, IsGraphSeparation U.G (left i) (right i)
  left_trace : ∀ i, V(left i) ∩ U.Ω.bar = closedSocietyInterval U.Ω (t (lower i)) (t (upper i))
  right_trace : ∀ i, V(right i) ∩ U.Ω.bar = closedSocietyInterval U.Ω (t (upper i)) (t (lower i))
  order_le : ∀ i, (V(left i) ∩ V(right i)).ncard ≤ k
  minimum : ∀ i A B, IsGraphSeparation U.G A B → closedSocietyInterval U.Ω (t (lower i)) (t (upper i)) ⊆ V(A) →
    closedSocietyInterval U.Ω (t (upper i)) (t (lower i)) ⊆ V(B) →
    (V(left i) ∩ V(right i)).ncard ≤ (V(A) ∩ V(B)).ncard
  disjoint_caps : Pairwise fun i j => Disjoint V(left i) V(left j)
  strict_bump : ∀ i, IsBump U (bump i) (bump_start i) (bump_finish i) ∧
    bump i ≤ left i ∧ Disjoint V(bump i) V(right i)

theorem NormalizedClosedIntervalCaps.boundary_gates {T S : Society V E} {Z : Set V}
    {n k r : ℕ} {t : Fin n → V} (R : NormalizedClosedIntervalCaps S T Z t k r) (i : Fin r) :
    (V(R.left i) ∩ V(R.right i)) ∩ T.Ω.bar = {t (R.lower i), t (R.upper i)} := by
  let a := t (R.lower i)
  let b := t (R.upper i)
  have hset : (V(R.left i) ∩ V(R.right i)) ∩ T.Ω.bar =
      (V(R.left i) ∩ T.Ω.bar) ∩ (V(R.right i) ∩ T.Ω.bar) := by
    ext v
    simp only [mem_inter_iff]
    tauto
  rw [hset, R.left_trace i, R.right_trace i, complementary_closed_interval (R.lower_mem i)]
  · rw [inter_union_distrib_left]
    ext v
    change ((v ∈ closedSocietyInterval T.Ω a b ∧ v ∈ T.Ω.bar ∧
      v ∉ closedSocietyInterval T.Ω a b) ∨ (v ∈ closedSocietyInterval T.Ω a b ∧ v ∈ ({a, b} : Set V))) ↔ _
    exact ⟨fun h => h.elim (fun h => (h.2.2 h.1).elim) And.right,
      fun h => Or.inr ⟨Or.inl h, h⟩⟩
  · exact R.upper_mem i
  · exact R.corners_distinct i

set_option maxHeartbeats 750000 in
/-- The last shared-seam deletion makes the normalized caps disjoint. Since
their boundary traces are disjoint, it removes no boundary marks of the
current society. The selected intervals avoid all original deleted marks. -/
theorem DisjointClosedIntervalCaps.disjoint_normalized_closed_caps_with_bumps
    {S T : Society V E} {Z : Set V} {n r p q h m d k b₀ b₁ : ℕ}
    {t : Fin n → V} {X : Fin n → Graph V E} (R : DisjointClosedIntervalCaps T k r)
    (hZ : Z ⊆ V(S.G)) (hTG : T.G = deleteVertices S.G Z)
    (hΩ : S.Ω.IsRestriction Zᶜ T.Ω) (hnc : ¬ ∃ P Q, T.IsCross P Q)
    (ht : S.IsLinearDecomposition t X)
    (hd : ∀ i j : Fin n, i < j → (V(X i) ∩ V(X j)).ncard ≤ d)
    (hp : p + 1 ≤ r) (hq : (q - 1) * (2 * d + 1) < p)
    (hh : intersectionSelectionBound k ((h - 1) * 2 ^ k + 1) ≤ q)
    (hh₂ : 2 ≤ h) (hm : Z.ncard + m ≤ h)
    (hpack : ∀ i, HasStrictBumpPacking T (R.left i) (R.right i) b₀)
    (hb₁ : 0 < b₁) (hreserve : (b₁ - 1) * 2 ^ k + 1 ≤ b₀) :
    ∃ W ⊆ V(S.G), W.ncard ≤ Z.ncard + k ∧ ∃ U : Society V E,
      U.G = deleteVertices S.G W ∧ S.Ω.IsRestriction Wᶜ U.Ω ∧ (¬ ∃ P Q, U.IsCross P Q) ∧
      ∃ C : NormalizedClosedIntervalCaps S U W t k m,
        ∀ i, HasStrictBumpPacking U (C.left i) (C.right i) b₁ := by
  classical
  obtain ⟨F, s, l, u, A, B, hF, hbar, hs, hlu, horder, hAB, huncross⟩ :=
    R.normalize_at_linear_decomposition_with_bumps hTG hΩ hnc ht hd hp hq hpack hreserve
  let L (i : Fin q) := closedSocietyInterval T.Ω (F.get (l i)) (F.get (u i))
  let M (i : Fin q) := closedSocietyInterval T.Ω (F.get (u i)) (F.get (l i))
  obtain ⟨e, W, hWT, hWn, hWsub, hdis, hmin⟩ :=
    select_uncrossed_regions_for_shared_deletion A B L M (fun i => (hAB i).1)
      (fun i => (hAB i).2.1.symm.subset.trans inter_subset_left)
      (fun i => (hAB i).2.1.symm.subset.trans inter_subset_right)
      (fun i => (hAB i).2.2.1.symm.subset.trans inter_subset_left)
      (fun i => (hAB i).2.2.1.symm.subset.trans inter_subset_right)
      (fun i => (hAB i).2.2.2.1) (fun i => (hAB i).2.2.2.2.2) huncross (by omega) hh
  have hdW : Disjoint W T.Ω.bar := by
    refine Set.disjoint_left.mpr ?_
    intro x hxW hxT
    let i : Fin h := ⟨0, by omega⟩
    let j : Fin h := ⟨1, by omega⟩
    have hij : i < j := Nat.zero_lt_one
    have hx (p : Fin h) : x ∈ L (e p) := by
      change x ∈ closedSocietyInterval T.Ω (F.get (l (e p))) (F.get (u (e p)))
      exact (hAB (e p)).2.1 ▸ ⟨(hWsub p hxW).1, hxT⟩
    have hx' (p : Fin h) : x ∈ F.get '' Icc (l (e p)) (u (e p)) := by
      rw [← closed_interval_eq_index_image hF hbar (hlu _)]
      exact hx p
    obtain ⟨v, hv, he⟩ := hx' i
    obtain ⟨w, hw, he'⟩ := hx' j
    have heq : v = w := (List.nodup_ofFn.mp hF.1) (he.trans he'.symm)
    exact (not_lt_of_ge (hw.1.trans (heq ▸ hv.2))) (horder _ _ (e.strictMono hij))
  have hdS : Disjoint W S.Ω.bar := by
    refine Set.disjoint_left.mpr ?_
    intro x hxW hxS
    have hxZ : x ∉ Z := (show x ∈ V(deleteVertices S.G Z) from hTG ▸ hWT hxW).2
    exact Set.disjoint_left.mp hdW hxW (hΩ.1.symm ▸ ⟨hxS, hxZ⟩)
  obtain ⟨f, hf⟩ := select_intervals_retained_from_restriction (r := h) hΩ (S.finite_V.subset hZ)
    hF hbar (l ∘ e) (u ∘ e) (fun i => hlu (e i)) (fun _ _ hij => horder _ _ (e.strictMono hij)) hm
  let g : Fin m ↪o Fin q := f.trans e
  let idxL (i : Fin m) := s (l (g i))
  let idxU (i : Fin m) := s (u (g i))
  let A' (i : Fin m) := deleteVertices (A (g i)) W
  let B' (i : Fin m) := deleteVertices (B (g i)) W
  obtain ⟨U, hU, hUΩ⟩ := restrict_delete_society T W
  have hG : U.G = deleteVertices S.G (Z ∪ W) := by rw [hU, hTG, delete_vertices_union]
  have hUbar : U.Ω.bar = T.Ω.bar := by
    rw [hUΩ.1, inter_eq_left]
    exact Set.disjoint_left.mp hdW.symm
  have hUl (i : Fin m) : t (idxL i) ∈ U.Ω.bar := by
    change t (s (l (g i))) ∈ U.Ω.bar
    rw [hs, hUbar]
    exact hbar ▸ mem_range_self _
  have hUu (i : Fin m) : t (idxU i) ∈ U.Ω.bar := by
    change t (s (u (g i))) ∈ U.Ω.bar
    rw [hs, hUbar]
    exact hbar ▸ mem_range_self _
  have hInterval (x y : V) (hx : x ∈ U.Ω.bar) (hy : y ∈ U.Ω.bar) :
      closedSocietyInterval U.Ω x y = closedSocietyInterval T.Ω x y := by
    rw [closedSocietyInterval, closedSocietyInterval, hUΩ.interval_eq hx hy, hUbar,
      inter_eq_left.mpr (fun _ h => h.1.1)]
  have hClosedL (i : Fin m) : closedSocietyInterval U.Ω (t (idxL i)) (t (idxU i)) = L (g i) := by
    rw [hInterval _ _ (hUl i) (hUu i)]
    change closedSocietyInterval T.Ω (t (s _)) (t (s _)) = _
    rw [hs, hs]
  have hClosedR (i : Fin m) : closedSocietyInterval U.Ω (t (idxU i)) (t (idxL i)) = M (g i) := by
    rw [hInterval _ _ (hUu i) (hUl i)]
    change closedSocietyInterval T.Ω (t (s _)) (t (s _)) = _
    rw [hs, hs]
  have htrace {C : Graph V E} : V(deleteVertices C W) ∩ U.Ω.bar = V(C) ∩ T.Ω.bar := by
    rw [hUbar]
    exact subset_antisymm (inter_subset_inter_left _ sdiff_subset)
      (fun x hx => ⟨⟨hx.1, fun h => Set.disjoint_left.mp hdW h hx.2⟩, hx.2⟩)
  have hsep (i : Fin m) : IsGraphSeparation U.G (A' i) (B' i) :=
    hU.symm ▸ delete_separation (hAB (g i)).1 W
  have hcut (i : Fin m) : V(A' i) ∩ V(B' i) = (V(A (g i)) ∩ V(B (g i))) \ W := by
    change (V(A (g i)) \ W) ∩ (V(B (g i)) \ W) = _
    ext x
    simp only [mem_inter_iff, mem_sdiff]
    tauto
  have hWsubS : W ⊆ V(S.G) := hWT.trans (hTG ▸ deleteVertices_le _ _).vertexSet_mono
  have hpackU (i : Fin m) : HasStrictBumpPacking U (A' i) (B' i) b₁ :=
    ((hAB (g i)).2.2.2.2.1).after_shared_deletion hU hUΩ ((hWsub (f i)).trans inter_subset_right)
  choose P a b hpd hP using hpackU
  let i₀ : Fin b₁ := ⟨0, hb₁⟩
  refine ⟨Z ∪ W, union_subset hZ hWsubS, (ncard_union_le _ _).trans (Nat.add_le_add_left hWn _),
    U, hG, composed_restriction hΩ hUΩ, crossfree_after_boundary_restriction hnc hU hUΩ,
    ⟨idxL, idxU, fun i => s.strictMono (hlu (g i)),
      (fun i => ht.injective_t.ne (s.injective.ne (hlu (g i)).ne)),
      fun i j hij => s.strictMono (horder _ _ (g.strictMono hij)), hUl, hUu, ?_,
      A', B', (fun i => P i i₀), (fun i => a i i₀), (fun i => b i i₀), hsep, ?_, ?_, ?_, ?_,
      fun i j hij => hdis (f.injective.ne hij), (fun i => hP i i₀)⟩,
      fun i => ⟨P i, a i, b i, hpd i, hP i⟩⟩
  · intro i x hx
    rw [compl_union]
    refine ⟨?_, fun h => Set.disjoint_left.mp hdS h hx.1.1⟩
    change x ∈ S.Ω.interval (t (s _)) (t (s _)) at hx
    rw [hs, hs] at hx
    exact hf i hx
  · intro i
    rw [hClosedL]
    exact htrace.trans (hAB (g i)).2.1
  · intro i
    rw [hClosedR]
    exact htrace.trans (hAB (g i)).2.2.1
  · intro i
    rw [hcut]
    exact (ncard_le_ncard sdiff_subset
      (T.finite_V.subset (inter_subset_left.trans (hAB _).1.1.vertexSet_mono))).trans
      (hAB (g i)).2.2.2.1
  · intro i G H hsep hG hH
    rw [hcut]
    exact hmin (f i) G H (hU ▸ hsep)
      ((sdiff_subset.trans (hClosedL i).symm.subset).trans hG)
      ((sdiff_subset.trans (hClosedR i).symm.subset).trans hH)

set_option maxHeartbeats 750000 in
/-- The last shared-seam deletion makes the normalized caps disjoint. Since
their boundary traces are disjoint, it removes no boundary marks of the
current society. The selected intervals avoid all original deleted marks. -/
theorem DisjointClosedIntervalCaps.disjoint_normalized_closed_caps
    {S T : Society V E} {Z : Set V} {n r p q h m d k : ℕ}
    {t : Fin n → V} {X : Fin n → Graph V E} (R : DisjointClosedIntervalCaps T k r)
    (hZ : Z ⊆ V(S.G)) (hTG : T.G = deleteVertices S.G Z)
    (hΩ : S.Ω.IsRestriction Zᶜ T.Ω) (hnc : ¬ ∃ P Q, T.IsCross P Q)
    (ht : S.IsLinearDecomposition t X)
    (hd : ∀ i j : Fin n, i < j → (V(X i) ∩ V(X j)).ncard ≤ d)
    (hp : p + 1 ≤ r) (hq : (q - 1) * (2 * d + 1) < p)
    (hh : intersectionSelectionBound k ((h - 1) * 2 ^ k + 1) ≤ q)
    (hh₂ : 2 ≤ h) (hm : Z.ncard + m ≤ h) :
    ∃ W ⊆ V(S.G), W.ncard ≤ Z.ncard + k ∧ ∃ U : Society V E,
      U.G = deleteVertices S.G W ∧ S.Ω.IsRestriction Wᶜ U.Ω ∧ (¬ ∃ P Q, U.IsCross P Q) ∧
      Nonempty (NormalizedClosedIntervalCaps S U W t k m) := by
  obtain ⟨W, hW, hWn, U, hU, hUΩ, hUnc, C, _⟩ :=
    R.disjoint_normalized_closed_caps_with_bumps hZ hTG hΩ hnc ht hd hp hq hh hh₂ hm
      (b₀ := 1) (b₁ := 1) (fun i => HasStrictBumpPacking.one (R.strict_bump i)) (by decide) (by simp)
  exact ⟨W, hW, hWn, U, hU, hUΩ, hUnc, ⟨C⟩⟩

/-- From a cross-free cornered family in a bounded-depth host, select disjoint
minimum caps with two shared boundary corners and a prescribed bump packing.
Both seam deletions have size at most the original separation order. -/
theorem CorneredMinimumBumpRegions.disjoint_normalized_caps_with_bumps
    {S T : Society V E} {Z : Set V} {n r p q r₁ r₂ r₃ r₄ m d k b : ℕ}
    {t : Fin n → V} {X : Fin n → Graph V E} (R : CorneredMinimumBumpRegions T k r q)
    (hZ : Z ⊆ V(S.G)) (hTG : T.G = deleteVertices S.G Z)
    (hΩ : S.Ω.IsRestriction Zᶜ T.Ω) (hnc : ¬ ∃ P Q, T.IsCross P Q)
    (ht : S.IsLinearDecomposition t X)
    (hd : ∀ i j : Fin n, i < j → (V(X i) ∩ V(X j)).ncard ≤ d)
    (hq : 0 < q) (hp : 0 < p) (hr₁ : k + r₁ ≤ p)
    (hr : intersectionSelectionBound k ((p - 1) * 2 ^ k + 1) ≤ r)
    (hr₂ : r₂ + 1 ≤ r₁) (hr₃ : (r₃ - 1) * (2 * d + 1) < r₂)
    (hr₄ : intersectionSelectionBound k ((r₄ - 1) * 2 ^ k + 1) ≤ r₃)
    (hr₄₂ : 2 ≤ r₄) (hm : Z.ncard + k + m ≤ r₄)
    (hb : 0 < b) (hreserve : (b - 1) * 2 ^ k + 1 ≤ q) :
    ∃ W ⊆ V(S.G), W.ncard ≤ Z.ncard + k + k ∧ ∃ U : Society V E,
      U.G = deleteVertices S.G W ∧ S.Ω.IsRestriction Wᶜ U.Ω ∧ (¬ ∃ P Q, U.IsCross P Q) ∧
      ∃ C : NormalizedClosedIntervalCaps S U W t k m,
        ∀ i, HasStrictBumpPacking U (C.left i) (C.right i) b := by
  obtain ⟨Z₁, hZ₁T, hZ₁n, T₁, hT₁, hT₁Ω, R₁, hpack⟩ :=
    R.disjoint_closed_caps_with_bumps_after_shared_deletion hq hp hr₁ hr
  have hle : T.G ≤ S.G := hTG ▸ deleteVertices_le _ _
  have hZD : Z ∪ Z₁ ⊆ V(S.G) := union_subset hZ (hZ₁T.trans hle.vertexSet_mono)
  have hZDn : (Z ∪ Z₁).ncard ≤ Z.ncard + k :=
    (ncard_union_le _ _).trans (Nat.add_le_add_left hZ₁n _)
  have hT₁G : T₁.G = deleteVertices S.G (Z ∪ Z₁) := by rw [hT₁, hTG, delete_vertices_union]
  obtain ⟨W, hW, hWn, U, hU, hUΩ, hUnc, C, hc⟩ :=
    R₁.disjoint_normalized_closed_caps_with_bumps hZD hT₁G (composed_restriction hΩ hT₁Ω)
      (crossfree_after_boundary_restriction hnc hT₁ hT₁Ω) ht hd hr₂ hr₃ hr₄ hr₄₂
      ((Nat.add_le_add_right hZDn m).trans hm) hpack hb hreserve
  exact ⟨W, hW, hWn.trans (Nat.add_le_add_right hZDn k), U, hU, hUΩ, hUnc, C, hc⟩

/-- From a cross-free cornered family in a bounded-depth host, select disjoint
minimum caps with two shared boundary corners, each carrying a strict bump.
Both seam deletions have size at most the original separation order. -/
theorem CorneredMinimumBumpRegions.disjoint_normalized_caps
    {S T : Society V E} {Z : Set V} {n r p q r₁ r₂ r₃ r₄ m d k : ℕ}
    {t : Fin n → V} {X : Fin n → Graph V E} (R : CorneredMinimumBumpRegions T k r q)
    (hZ : Z ⊆ V(S.G)) (hTG : T.G = deleteVertices S.G Z)
    (hΩ : S.Ω.IsRestriction Zᶜ T.Ω) (hnc : ¬ ∃ P Q, T.IsCross P Q)
    (ht : S.IsLinearDecomposition t X)
    (hd : ∀ i j : Fin n, i < j → (V(X i) ∩ V(X j)).ncard ≤ d)
    (hq : 0 < q) (hp : 0 < p) (hr₁ : k + r₁ ≤ p)
    (hr : intersectionSelectionBound k ((p - 1) * 2 ^ k + 1) ≤ r)
    (hr₂ : r₂ + 1 ≤ r₁) (hr₃ : (r₃ - 1) * (2 * d + 1) < r₂)
    (hr₄ : intersectionSelectionBound k ((r₄ - 1) * 2 ^ k + 1) ≤ r₃)
    (hr₄₂ : 2 ≤ r₄) (hm : Z.ncard + k + m ≤ r₄) :
    ∃ W ⊆ V(S.G), W.ncard ≤ Z.ncard + k + k ∧ ∃ U : Society V E,
      U.G = deleteVertices S.G W ∧ S.Ω.IsRestriction Wᶜ U.Ω ∧ (¬ ∃ P Q, U.IsCross P Q) ∧
      Nonempty (NormalizedClosedIntervalCaps S U W t k m) := by
  obtain ⟨W, hW, hWn, U, hU, hUΩ, hUnc, C, _⟩ :=
    R.disjoint_normalized_caps_with_bumps hZ hTG hΩ hnc ht hd hq hp hr₁ hr hr₂ hr₃ hr₄ hr₄₂ hm
      (b := 1) (by decide) (by simpa using Nat.succ_le_of_lt hq)
  exact ⟨W, hW, hWn, U, hU, hUΩ, hUnc, ⟨C⟩⟩

end Paper2.ExtKNTW18
