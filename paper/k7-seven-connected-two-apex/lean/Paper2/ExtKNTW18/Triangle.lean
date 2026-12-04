module

public import Paper2.ExtKNTW18.Society
import GraphMinor.GM09.Section2d
import GraphMinor.GM09.Section2e
import GraphMinor.GM09.Section4a
import GraphMinor.GM09.Section9
import GraphMinor.GM11.Forest
import GraphMinor.GM11.Walks

@[expose] public section

namespace Paper2.ExtKNTW18

open Set Graph GraphMinor GraphMinor.GM06 GraphMinor.GM09 GraphMinor.Surface

variable {V E : Type} {S U : Society V E} {T : Graph V E}

private theorem ncard_of_list_nodup {α : Type} {L : List α} (h : L.Nodup) :
    {x | x ∈ L}.ncard = L.length := by
  classical
  have hset : {x | x ∈ L} = (↑L.toFinset : Set α) := by ext x; simp
  rw [hset, Set.ncard_coe_finset, List.card_toFinset, List.dedup_eq_self.mpr h]

private theorem ncard_triangle_vertices (hT : IsTriangle S.G T) : V(T).ncard = 3 := by
  obtain ⟨⟨_, u, W, hW, hpos, hV, hE⟩, hcard⟩ := hT
  have htail : {x | x ∈ W.support} = {x | x ∈ W.support.tail} := by
    cases W with
    | nil => simp [GraphWalk.length, GraphWalk.edges] at hpos
    | cons hl P =>
      ext x
      change x ∈ u :: P.support ↔ x ∈ P.support
      refine ⟨?_, List.mem_cons_of_mem _⟩
      intro hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact P.end_mem_support
      · exact hx
  rw [hV, htail, ncard_of_list_nodup hW.1, List.length_tail, GM11.length_support]
  rw [hE, ncard_of_list_nodup hW.2] at hcard
  exact (Nat.add_sub_cancel _ _).trans hcard

/-- A separation after deleting a triangle lifts by adding at most two
vertices to its side opposite the boundary. -/
theorem connected_after_deleting_triangle (hc : S.IsKConnected 6) (hT : IsTriangle S.G T)
    (hG : U.G = S.G.deleteEdges E(T)) (hΩ : U.Ω = S.Ω) : U.IsKConnected 4 := by
  classical
  intro k hk A B hsep
  have h := hsep.1.1
  have hU : U.G ≤ S.G := hG ▸ deleteEdges_le
  have hVS : V(U.G) = V(S.G) := by rw [hG]; rfl
  have hA := h.1.trans hU
  have hB := h.2.1.trans hU
  have hfT := S.finite_V.subset hT.1.1.vertexSet_mono
  let W := if (V(T) ∩ V(A)).Nonempty then V(T) \ V(A) else ∅
  have hWT : W ⊆ V(T) := by
    dsimp only [W]
    split
    · exact sdiff_subset
    · exact empty_subset _
  have hWcard : W.ncard ≤ 2 := by
    dsimp only [W]
    split
    · rename_i hne
      have hpos := (ncard_pos (hfT.subset inter_subset_left)).mpr hne
      have hsum := ncard_inter_add_ncard_sdiff_eq_ncard V(T) V(A) hfT
      have hsize := ncard_triangle_vertices hT
      omega
    · simp
  let L₀ := S.G.induce (V(A) ∪ W)
  let R := S.G.induce V(B)
  let L := L₀.deleteEdges E(R)
  have hL₀ : L₀ ≤ S.G := induce_le (union_subset hA.vertexSet_mono
    (hWT.trans hT.1.1.vertexSet_mono))
  have hR : R ≤ S.G := induce_le hB.vertexSet_mono
  have hL : L ≤ S.G := deleteEdges_le.trans hL₀
  have hV : V(A) ∪ V(B) = V(S.G) := h.2.2.1.trans hVS
  have hE : E(L₀) ∪ E(R) = E(S.G) := by
    refine (union_subset hL₀.edgeSet_mono hR.edgeSet_mono).antisymm ?_
    intro e he
    obtain ⟨a, b, hl⟩ := S.G.exists_isLink_of_mem_edgeSet he
    by_cases heT : e ∈ E(T)
    · have hlt := (hT.1.1.isLink_iff heT).mpr hl
      by_cases hmeet : (V(T) ∩ V(A)).Nonempty
      · have hsub : V(T) ⊆ V(A) ∪ W := by
          dsimp only [W]
          rw [ite_eq_left hmeet, union_sdiff_self]
          exact subset_union_right
        exact Or.inl ⟨a, b, hl, hsub hlt.left_mem, hsub hlt.right_mem⟩
      · have hsub : V(T) ⊆ V(B) := by
          intro v hv
          have hvS := hT.1.1.vertexSet_mono hv
          exact (hV.symm ▸ hvS : v ∈ V(A) ∪ V(B)).resolve_left
            (fun hvA => hmeet ⟨v, hv, hvA⟩)
        exact Or.inr ⟨a, b, hl, hsub hlt.left_mem, hsub hlt.right_mem⟩
    · have hE' : e ∈ E(U.G) := hG.symm ▸ (show e ∈ E(S.G.deleteEdges E(T)) from ⟨he, heT⟩)
      rcases (h.2.2.2.1.symm ▸ hE' : e ∈ E(A) ∪ E(B)) with heA | heB
      · have ha := (hA.isLink_iff heA).mpr hl
        exact Or.inl ⟨a, b, hl, Or.inl ha.left_mem, Or.inl ha.right_mem⟩
      · have hb := (hB.isLink_iff heB).mpr hl
        exact Or.inr ⟨a, b, hl, hb.left_mem, hb.right_mem⟩
  apply hc (k + 2) (by omega) L R
  refine ⟨⟨⟨hL, hR, ?_, ?_, disjoint_sdiff_left⟩, hΩ ▸ hsep.1.2⟩, ?_, ?_⟩
  · change (V(A) ∪ W) ∪ V(B) = V(S.G)
    rw [union_right_comm, hV]
    exact union_eq_left.mpr (hWT.trans hT.1.1.vertexSet_mono)
  · change (E(L₀) \ E(R)) ∪ E(R) = E(S.G)
    rwa [sdiff_union_self]
  · change ((V(A) ∪ W) ∩ V(B)).ncard ≤ k + 2
    rw [union_inter_distrib_right]
    refine (ncard_union_le _ _).trans ?_
    have hi : (W ∩ V(B)).ncard ≤ W.ncard := ncard_le_ncard inter_subset_left (hfT.subset hWT)
    have horder := hsep.2.1
    omega
  · exact fun he => hsep.2.2 (he.trans hVS.symm)

/-- The triangle outcome follows once the triangle edges meet every cross. -/
theorem rural_after_deleting_triangle_of_no_cross (hc : S.IsKConnected 6) (hT : IsTriangle S.G T)
    (hG : U.G = S.G.deleteEdges E(T)) (hΩ : U.Ω = S.Ω)
    (hcross : ¬ ∃ P Q : Graph V E, U.IsCross P Q) :
    U.IsRuralSociety := by
  have hconn := connected_after_deleting_triangle hc hT hG hΩ
  apply U.theorem_2_4_proof (fun k hk => hconn k (by omega)) hcross
  rintro ⟨P, Q, R, htripod⟩
  obtain ⟨A, B, hsep, _⟩ := (theorem_2_3_proof U htripod).resolve_left hcross
  exact hconn 3 (by decide) A B hsep.1

/-- Triangle deletion is rural exactly when the triangle edges meet
every cross in the original society. -/
theorem rural_after_deleting_triangle_iff_hits_crosses (hc : S.IsKConnected 6)
    (hT : IsTriangle S.G T) (hG : U.G = S.G.deleteEdges E(T)) (hΩ : U.Ω = S.Ω) :
    U.IsRuralSociety ↔ ∀ P Q, S.IsCross P Q → ((E(P) ∪ E(Q)) ∩ E(T)).Nonempty := by
  have survive {P Q : Graph V E} :
      U.IsCross P Q ↔ S.IsCross P Q ∧ Disjoint (E(P) ∪ E(Q)) E(T) := by
    constructor
    · rintro ⟨hdis, a, b, c, d, hP, hQ, hcross⟩
      have lift {R : Graph V E} {x y : V} (hR : U.IsOmegaPathWithEnds R x y) :
          S.IsOmegaPathWithEnds R x y :=
        ⟨hR.1.mono (hG ▸ deleteEdges_le), hR.2.1, hΩ ▸ hR.2.2.1, hΩ ▸ hR.2.2.2⟩
      have avoid {R : Graph V E} (hR : R ≤ U.G) : Disjoint E(R) E(T) :=
        Set.disjoint_left.mpr fun e he heT =>
          (show e ∈ E(S.G.deleteEdges E(T)) from hG ▸ hR.edgeSet_mono he).2 heT
      exact ⟨⟨hdis, a, b, c, d, lift hP, lift hQ, hΩ ▸ hcross⟩,
        disjoint_union_left.mpr ⟨avoid hP.1.le, avoid hQ.1.le⟩⟩
    · rintro ⟨⟨hdis, a, b, c, d, hP, hQ, hcross⟩, havoid⟩
      have keep {R : Graph V E} {x y : V} (hR : S.IsOmegaPathWithEnds R x y)
          (hR' : Disjoint E(R) E(T)) : U.IsOmegaPathWithEnds R x y := by
        refine ⟨⟨?_, hR.1.2⟩, hR.2.1, hΩ.symm ▸ hR.2.2.1, hΩ.symm ▸ hR.2.2.2⟩
        rw [hG]
        exact ⟨hR.1.le.vertexSet_mono, fun e _ _ he =>
          ⟨he.mono hR.1.le, Set.disjoint_left.mp hR' he.edge_mem⟩⟩
      exact ⟨hdis, a, b, c, d, keep hP (havoid.mono_left subset_union_left),
        keep hQ (havoid.mono_left subset_union_right), hΩ.symm ▸ hcross⟩
  constructor
  · rintro ⟨I, hI, _, hr⟩ P Q hcross
    by_contra he
    exact not_omegaPathsCross_of_isRural hr (survive.mpr
      ⟨hcross, disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp he)⟩)
  · intro h
    apply rural_after_deleting_triangle_of_no_cross hc hT hG hΩ
    rintro ⟨P, Q, hcross⟩
    obtain ⟨hPQ, havoid⟩ := survive.mp hcross
    obtain ⟨e, he, heT⟩ := h P Q hPQ
    exact Set.disjoint_left.mp havoid he heT

end Paper2.ExtKNTW18
