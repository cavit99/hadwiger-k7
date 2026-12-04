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
  classical
  let : Finite V(S.G) := S.finite_V.to_subtype
  let Y (i : Fin r) := S.Ω.bar \ X i
  have hmax (i : Fin r) (m : ℕ) (P : Fin m → Graph V E)
      (hPdis : Pairwise fun i j => Disjoint V(P i) V(P j))
      (hP : ∀ j, IsFromToPath S.G (P j) (X i) (Y i)) : m ≤ k := by
    obtain ⟨G, H, hs, hG, hH, hk⟩ := hsep i
    choose a b hab using hP
    exact (ncard_inter_ge_of_disjoint_paths hs hG hH hPdis
      (fun j => ⟨(hab j).1, (hab j).left_mem_X, (hab j).right_mem_Y⟩)).trans hk
  have least (i : Fin r) :=
    S.exists_minimal_menger_separation ((hX i).trans S.bar_subset)
      (sdiff_subset.trans S.bar_subset : Y i ⊆ V(S.G)) (hmax i)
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
      have hXY {a b : Fin r} (hne : a ≠ b) : X a ⊆ Y b :=
        fun v hv => ⟨hX a hv, fun hw => Set.disjoint_left.mp (hdis hne) hv hw⟩
      have hG₁ : X a ⊆ V(G₁) := subset_inter (hG a) ((hXY hne).trans (hH b))
      have hH₁ : Y a ⊆ V(H₁) := (hH a).trans subset_union_left
      have hG₂ : X b ⊆ V(G₂) := subset_inter ((hXY hne.symm).trans (hH a)) (hG b)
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

private theorem bump_retained_at_minimum_cut {G H : Graph V E} {X : Set V} {k : ℕ}
    (hsep : IsGraphSeparation S.G G H) (hX : X ⊆ V(G)) (hk : (V(G) ∩ V(H)).ncard ≤ k)
    (P : Fin (k + 1) → Graph V E) (hdis : Pairwise fun i j => Disjoint V(P i) V(P j))
    (hP : ∀ i, ∃ a ∈ X, ∃ b, IsBump S (P i) a b) :
    ∃ Q a b, IsBump S Q a b ∧ Q ≤ G ∧ Disjoint V(Q) V(H) := by
  classical
  have hex : ∃ i, Disjoint V(P i) (V(G) ∩ V(H)) := by
    by_contra! hn
    have pick (i : Fin (k + 1)) : ∃ x, x ∈ V(P i) ∧ x ∈ V(G) ∩ V(H) :=
      Set.not_disjoint_iff.mp (hn i)
    choose f hf hcut using pick
    have hfi : Function.Injective f := by
      intro i j he
      by_contra hne
      exact Set.disjoint_left.mp (hdis hne) (hf i) (he.symm ▸ hf j)
    have hcard := ncard_le_ncard (range_subset_iff.mpr hcut)
      (S.finite_V.subset (inter_subset_left.trans hsep.1.vertexSet_mono))
    rw [ncard_range_of_injective hfi, Nat.card_fin] at hcard
    omega
  obtain ⟨i, hi⟩ := hex
  obtain ⟨a, ha, b, hb⟩ := hP i
  have hdisH : Disjoint V(P i) V(H) := by
    apply Set.disjoint_left.mpr
    intro v hv hvH
    obtain ⟨L, R, hL, _, hpath, _, _, _⟩ := hb.1.1.exists_split_at hv
    obtain ⟨w, hwL, hwsep⟩ := exists_mem_inter_of_isGraphPathWithEnds hsep
      (hpath.mono hb.1.1.le) (hX ha) hvH
    exact Set.disjoint_left.mp hi (hL.vertexSet_mono hwL) hwsep
  exact ⟨P i, a, b, hb, IsGraphSeparation.le_left_of_disjoint hsep hb.1.1.le hdisH, hdisH⟩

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

end Paper2.ExtKNTW18
