module

public import Paper2.ExtNT2016.AllocatedSocieties

/-! Reduced society crosses as pairs of paths outside the ladder. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set Graph SimpleGraph GraphMinor GraphMinor.GM09 OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V}

def simpleWalk {u v : V} : Surface.GraphWalk (Graph.ofSimpleGraph G) u v → G.Walk u v
  | .nil _ => .nil
  | .cons h rest => .cons (G.mem_edgeSet.mp (h.1 ▸ h.2)) (simpleWalk rest)

theorem simpleWalk_support {u v : V} (W : Surface.GraphWalk (Graph.ofSimpleGraph G) u v) :
    (simpleWalk W).support = W.support := by
  induction W with
  | nil => rfl
  | cons _ _ ih =>
    change _ :: _ = _ :: _
    rw [ih]

private theorem simpleWalk_edges {u v : V} (W : Surface.GraphWalk (Graph.ofSimpleGraph G) u v) :
    (simpleWalk W).edges = W.edges := by
  induction W with
  | nil => rfl
  | cons h rest ih =>
    change _ :: (simpleWalk rest).edges = _ :: rest.edges
    exact congrArg₂ List.cons h.1.symm ih

private theorem edge_mem_of_length_one {u v : V} (w : G.Walk u v) (h : w.length = 1) :
    s(u, v) ∈ w.edges := by
  cases w with
  | nil => simp at h
  | cons _ w =>
    cases w with
    | nil => simp
    | cons _ _ => simp at h

namespace FaceAllocation

variable [Finite V] {S : LadderSubdivision G} (A : FaceAllocation S) (F : LadderFace)

private theorem offLadderPath_of_reduced {P : Graph V (Sym2 V)} {u v : V}
    (hP : IsGraphPathWithEnds (A.patchSociety F).G P u v) (hne : u ≠ v)
    (hboundary : V(P) ∩ {x | x ∈ F.boundaryList S} = {u, v}) :
    ∃ p : OffLadderPath S u v,
      {x | x ∈ p.walk.support} = V(P) ∧ {x | x ∈ p.walk.support} ⊆ A.patchVerts F := by
  obtain ⟨hle, W, hs, hverts, hedges⟩ := hP
  obtain ⟨W', hsupport, hedgeList⟩ := GM09.exists_walk_up_of_le (hle.trans (A.patchSociety_le F)) W
  let w := simpleWalk W'
  have hw : w.support = W.support := (simpleWalk_support W').trans hsupport
  have end_mem {x : V} (hx : x = u ∨ x = v) : x ∈ S.carrier.verts := by
    have hm : x ∈ ({u, v} : Set V) := by simpa only [mem_insert_iff, mem_singleton_iff] using hx
    rw [← hboundary] at hm
    exact F.boundary_subset S ((F.mem_boundaryList S x).mp hm.2)
  have hset : {x | x ∈ w.support} = V(P) := by rw [hverts, hw]
  refine ⟨⟨w, ?_, end_mem (Or.inl rfl), end_mem (Or.inr rfl), fun hn => hne hn.eq, ?_, ?_⟩,
    hset, hset.symm ▸ hle.vertexSet_mono⟩
  · rw [SimpleGraph.Walk.isPath_def, hw]
    exact hs
  · intro x hx hxu hxv hS
    have hVP : x ∈ V(P) := by rw [hverts]; exact hw ▸ hx
    have hpatch : x ∈ A.patchVerts F := hle.vertexSet_mono hVP
    have hF : x ∈ F.boundary S := A.patch_carrier_inter F ▸ ⟨hpatch, hS⟩
    have hm := show x ∈ V(P) ∩ {x | x ∈ F.boundaryList S} from
      ⟨hVP, (F.mem_boundaryList S x).mpr hF⟩
    rw [hboundary] at hm
    exact (mem_insert_iff.mp hm).elim hxu (fun h => hxv (mem_singleton_iff.mp h))
  · intro hlen
    have hmem := edge_mem_of_length_one w hlen
    change s(u, v) ∈ (simpleWalk W').edges at hmem
    rw [simpleWalk_edges, hedgeList] at hmem
    have hE : s(u, v) ∈ E(P) := hedges.symm ▸ hmem
    have hpatch : s(u, v) ∈ E((A.patchSociety F).G) := hle.edgeSet_mono hE
    rw [A.patchSociety_edges] at hpatch
    exact ((A.patch F).mem_edgeSet.mp hpatch).2.1

/-- A cross of an allocated society has two disjoint paths off the ladder
whose four feet alternate in the actual boundary list. -/
theorem exists_ordered_offLadder_cross_in_patch {Q₁ Q₂ : Graph V (Sym2 V)}
    (h : (A.patchSociety F).IsCross Q₁ Q₂) :
    ∃ a b c d : Fin (F.boundaryList S).length,
      a < b ∧ b < c ∧ c < d ∧
        ∃ (P : OffLadderPath S ((F.boundaryList S).get a) ((F.boundaryList S).get c))
          (Q : OffLadderPath S ((F.boundaryList S).get b) ((F.boundaryList S).get d)),
          Disjoint {x | x ∈ P.walk.support} {x | x ∈ Q.walk.support} ∧
          {x | x ∈ P.walk.support} ⊆ A.patchVerts F ∧
          {x | x ∈ Q.walk.support} ⊆ A.patchVerts F := by
  obtain ⟨P, Q, a, c, b, d, ha, hc, hb, hd, hab, hbc, hcd, hj, hP, hQ, hiP, hiQ⟩ :=
    GM09.exists_ordered_reduced_cross_of_ofNodupList (F.boundaryList_nodup S)
      (boundaryList_ne_nil F) rfl (A.patchSociety_order F) h
  have hget := (List.nodup_iff_injective_get.mp (F.boundaryList_nodup S))
  obtain ⟨p, hp, hpF⟩ := A.offLadderPath_of_reduced F hP
    (hget.ne (Fin.ne_of_lt (hab.trans hbc))) hiP
  obtain ⟨q, hq, hqF⟩ := A.offLadderPath_of_reduced F hQ
    (hget.ne (Fin.ne_of_lt (hbc.trans hcd))) hiQ
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩, hab, hbc, hcd, p, q,
    hp.symm ▸ hq.symm ▸ hj, hpF, hqF⟩

theorem exists_ordered_offLadder_cross {Q₁ Q₂ : Graph V (Sym2 V)}
    (h : (A.patchSociety F).IsCross Q₁ Q₂) :
    ∃ a b c d : Fin (F.boundaryList S).length,
      a < b ∧ b < c ∧ c < d ∧
        ∃ (P : OffLadderPath S ((F.boundaryList S).get a) ((F.boundaryList S).get c))
          (Q : OffLadderPath S ((F.boundaryList S).get b) ((F.boundaryList S).get d)),
          Disjoint {x | x ∈ P.walk.support} {x | x ∈ Q.walk.support} := by
  obtain ⟨a, b, c, d, hab, hbc, hcd, p, q, hd, _, _⟩ := A.exists_ordered_offLadder_cross_in_patch F h
  exact ⟨a, b, c, d, hab, hbc, hcd, p, q, hd⟩

end FaceAllocation

end Paper2.ExtNT2016
