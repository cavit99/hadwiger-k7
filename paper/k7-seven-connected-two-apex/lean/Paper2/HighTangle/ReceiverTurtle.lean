module

public import Paper2.HighTangle.Society
import GraphMinor.GM09.PlanarNests
import GraphMinor.GM11.Walks

@[expose] public section

namespace Paper2.HighTangle

open Set Graph GraphMinor GraphMinor.GM09

variable {V E : Type}

/-- Intersecting turtle body paths can use the same allowed boundary
start. Keep the first path, and keep only the segment of the other
end's path up to its first contact with the first path. The resulting
body consists of a path with one arm attached at a single vertex. -/
theorem receiver_prune_intersecting_turtle_body_arm {G P Q : Graph V E} {a b c d : V}
    (hP : IsGraphPathWithEnds G P a b) (hQ : IsGraphPathWithEnds G Q c d)
    (meet : (P.vertexSet ∩ Q.vertexSet).Nonempty)
    (F : Set V) (hb : b ∈ F) (hc : c ∈ F) (hbc : b ≠ c) (hbd : b ≠ d)
    (avoidP : Disjoint (P.vertexSet \ {a, b}) F)
    (avoidQ : Disjoint (Q.vertexSet \ {c, d}) F) :
    ∃ (s : V) (R T : Graph V E),
      R ≤ Q ∧ IsGraphPathWithEnds G R s d ∧ P.vertexSet ∩ R.vertexSet = {s} ∧
      T ≤ subgraphUnion G P R ∧ IsGraphPathWithEnds G T a d ∧
      Disjoint (T.vertexSet \ {a, d}) F ∧ s ≠ b ∧ Disjoint (R.vertexSet \ {s, d}) F := by
  classical
  obtain ⟨hQG, W, hW, hV, _⟩ := hQ.symm
  obtain ⟨x, hxP, hxQ⟩ := meet
  have hxW : x ∈ W.support := by rwa [hV] at hxQ
  obtain ⟨s, hsP, A, B, hWAB, hfirst⟩ :=
    PlanarNests.exists_first_hit_split W ⟨x, hxW, hxP⟩
  have hAB : (A.append B).IsSimple := hWAB ▸ hW
  let R := walkSubgraph A.reverse
  have rQ : R ≤ Q := walkSubgraph_le _
  have hR : IsGraphPathWithEnds G R s d :=
    (isGraphPathWithEnds_walkSubgraph (isSimple_of_append hAB).1.reverse).mono hQG
  have inA {z : V} (hz : z ∈ R.vertexSet) : z ∈ A.support := by
    change z ∈ (walkSubgraph A.reverse).vertexSet at hz
    rwa [vertexSet_walkSubgraph, mem_ofPred_eq, Surface.GraphWalk.support_reverse, List.mem_reverse] at hz
  have interPR : P.vertexSet ∩ R.vertexSet = {s} := by
    ext z
    constructor
    · rintro ⟨hzP, hzR⟩
      exact mem_singleton_iff.2 (hfirst z (inA hzR) hzP)
    · rintro rfl
      exact ⟨hsP, hR.left_mem⟩
  have hbQ : b ∉ Q.vertexSet := by
    intro hbQ
    exact disjoint_left.1 avoidQ ⟨hbQ, fun h => h.elim hbc hbd⟩ hb
  have hsne : s ≠ b := fun e => hbQ (e ▸ rQ.vertexSet_mono hR.left_mem)
  obtain ⟨P₁, P₂, p₁P, _, hp₁, hp₂, _, hin, _⟩ := hP.exists_split_at hsP
  have hpb : b ∉ P₁.vertexSet := by
    intro h
    exact hsne (mem_singleton_iff.1 (hin ▸ ⟨h, hp₂.right_mem⟩)).symm
  have hit : P₁.vertexSet ∩ R.vertexSet = {s} :=
    subset_antisymm ((inter_subset_inter_left _ p₁P.vertexSet_mono).trans interPR.subset)
      (singleton_subset_iff.2 ⟨hp₁.right_mem, hR.left_mem⟩)
  let T := subgraphUnion G P₁ R
  have hT : IsGraphPathWithEnds G T a d := (hp₁.mono hP.le).subgraphUnion hR hit
  have PRG := subgraphUnion_le hP.le hR.le
  have hTR : T ≤ subgraphUnion G P R := by
    apply (subgraphUnion_le_iff (hp₁.mono hP.le).le hR.le PRG).2
    exact ⟨p₁P.trans (le_subgraphUnion_left hP.le hR.le), le_subgraphUnion_right hP.le hR.le⟩
  have firstStart {z : V} (hz : z ∈ R.vertexSet) (h : z = c) : z = s := by
    subst z
    have hleft : c ∈ A.support := inA hz
    have hright : c ∈ B.support := B.end_mem_support
    rw [B.support_eq_cons, List.mem_cons] at hright
    rcases hright with eq | htail
    · exact eq
    · have hnodup : (A.support ++ B.support.tail).Nodup := by
        change (A.append B).support.Nodup at hAB
        rwa [Surface.GraphWalk.support_append] at hAB
      exact ((List.nodup_append.1 hnodup).2.2 c hleft c (by rwa [B.support_eq_cons]) rfl).elim
  have retainedAway : Disjoint (R.vertexSet \ {s, d}) F := by
    refine disjoint_left.2 fun z ⟨hz, hn⟩ hf => ?_
    exact disjoint_left.1 avoidQ ⟨rQ.vertexSet_mono hz,
      fun h => hn (h.elim (fun eq => Or.inl (firstStart hz eq)) Or.inr)⟩ hf
  refine ⟨s, R, T, rQ, hR, interPR, hTR, hT, disjoint_left.2 ?_, hsne, retainedAway⟩
  rintro z ⟨hz, hn⟩ hF
  have hza : z ≠ a := fun e => hn (Or.inl e)
  have hzd : z ≠ d := fun e => hn (Or.inr e)
  change z ∈ P₁.vertexSet ∪ R.vertexSet at hz
  rcases hz with hz | hz
  · have hzb : z ≠ b := fun e => hpb (e ▸ hz)
    exact disjoint_left.1 avoidP ⟨p₁P.vertexSet_mono hz, fun h => h.elim hza hzb⟩ hF
  · have hzc : z ≠ c := by
      intro e
      have eq : c = s := e.symm.trans (firstStart hz e)
      have hcP : c ∈ P.vertexSet := eq.symm ▸ hsP
      exact disjoint_left.1 avoidP ⟨hcP, fun hh => hh.elim (fun h => hza (e.trans h)) hbc.symm⟩ hc
    exact disjoint_left.1 avoidQ ⟨rQ.vertexSet_mono hz, fun h => h.elim hzc hzd⟩ hF

/-- Intersecting turtle body paths can be pruned to a path and a single
attached arm while retaining a path to the second body end. -/
theorem receiver_prune_intersecting_turtle_body {G P Q : Graph V E} {a b c d : V}
    (hP : IsGraphPathWithEnds G P a b) (hQ : IsGraphPathWithEnds G Q c d)
    (meet : (P.vertexSet ∩ Q.vertexSet).Nonempty)
    (F : Set V) (hb : b ∈ F) (hc : c ∈ F) (hbc : b ≠ c) (hbd : b ≠ d)
    (avoidP : Disjoint (P.vertexSet \ {a, b}) F)
    (avoidQ : Disjoint (Q.vertexSet \ {c, d}) F) :
    ∃ (s : V) (R T : Graph V E),
      R ≤ Q ∧ IsGraphPathWithEnds G R s d ∧ P.vertexSet ∩ R.vertexSet = {s} ∧
      T ≤ subgraphUnion G P R ∧ IsGraphPathWithEnds G T a d ∧
      Disjoint (T.vertexSet \ {a, d}) F := by
  obtain ⟨s, R, T, sub, path, shared, cover, reaches, avoid, _, _⟩ :=
    receiver_prune_intersecting_turtle_body_arm hP hQ meet F hb hc hbc hbd avoidP avoidQ
  exact ⟨s, R, T, sub, path, shared, cover, reaches, avoid⟩

end Paper2.HighTangle
