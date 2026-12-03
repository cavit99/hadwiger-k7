module

public import Paper2.ExtMader.StraightLine
import Paper2.Join

@[expose] public section

namespace Paper2

open Set SimpleGraph ExtMader

/-- The poles are `0` and `11`, and the two pentagonal rings are `1,…,5` and `6,…,10`. -/
def icosahedronEdges : List (Fin 12 × Fin 12) :=
  [(0,1), (0,2), (0,3), (0,4), (0,5), (1,2), (1,5), (1,6), (1,7), (2,3),
   (2,7), (2,8), (3,4), (3,8), (3,9), (4,5), (4,9), (4,10), (5,6), (5,10),
   (6,7), (6,10), (6,11), (7,8), (7,11), (8,9), (8,11), (9,10), (9,11), (10,11)]

/-- The graph of the icosahedron. -/
def icosahedron : SimpleGraph (Fin 12) where
  Adj a b := (a, b) ∈ icosahedronEdges ∨ (b, a) ∈ icosahedronEdges
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide⟩

instance : DecidableRel icosahedron.Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

/-- Integer coordinates of a straight-line drawing with outer triangle `0,1,2`. -/
def icosahedronPoint : Fin 12 → ℤ × ℤ :=
  ![(0,0), (1000,0), (0,1000), (152,424), (240,243), (424,153),
    (515,243), (424,423), (242,514), (272,365), (363,272), (364,365)]

private def orientedEdges := icosahedronEdges ++ icosahedronEdges.map Prod.swap

private theorem mem_orientedEdges {a b : Fin 12} (h : icosahedron.Adj a b) :
    (a, b) ∈ orientedEdges := by
  rcases h with h | h
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨(b, a), h, rfl⟩)

set_option maxRecDepth 10000 in
theorem icosahedron_planar : IsPlanar icosahedron := by
  apply planar_of_coordinates icosahedronPoint
  · unfold Function.Injective
    decide
  · let check (e : Fin 12 × Fin 12) (c : Fin 12) :=
      c ≠ e.1 → c ≠ e.2 → side (icosahedronPoint e.1) (icosahedronPoint e.2)
        (icosahedronPoint c) ≠ 0
    have cert : orientedEdges.all (fun e => (List.finRange 12).all fun c => decide (check e c)) =
        true := by decide +kernel
    intro a b c hab hca hcb
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp cert _
      (mem_orientedEdges hab)) c (List.mem_finRange c)) hca hcb
  · let check (e f : Fin 12 × Fin 12) :=
      e.1 ≠ f.1 → e.1 ≠ f.2 → e.2 ≠ f.1 → e.2 ≠ f.2 →
      strictSide (icosahedronPoint e.1) (icosahedronPoint e.2) (icosahedronPoint f.1)
        (icosahedronPoint f.2) ∨
      strictSide (icosahedronPoint f.1) (icosahedronPoint f.2) (icosahedronPoint e.1)
        (icosahedronPoint e.2)
    have cert : orientedEdges.all (fun e => orientedEdges.all fun f => decide (check e f)) =
        true := by decide +kernel
    intro a b c d hab hcd hac had hbc hbd
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp cert _ (mem_orientedEdges hab))
      _ (mem_orientedEdges hcd)) hac had hbc hbd

theorem icosahedron_edgeCount : edgeCount icosahedron = 30 := by
  have h : ∀ v : Fin 12, (Finset.univ.filter (icosahedron.Adj v)).card = 5 := by decide
  have hn (v : Fin 12) : degree icosahedron v = 5 := by
    rw [← h v, degree, Set.ncard_eq_toFinset_card']
    congr 1
    ext x
    simp
  have hs := sum_degree icosahedron
  simp only [hn, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  omega

private def outerNeighbors (A : Finset (Fin 12)) : Finset (Fin 12) :=
  Finset.univ.filter fun b => b ∉ A ∧ ∃ a ∈ A, icosahedron.Adj a b

private def neighborsList (A : List (Fin 12)) : List (Fin 12) :=
  (List.finRange 12).filter fun b => !(A.contains b) && A.any fun a => decide (icosahedron.Adj a b)

private theorem length_neighborsList (A : List (Fin 12)) :
    (neighborsList A).length = (outerNeighbors A.toFinset).card := by
  have hnd := (List.nodup_finRange 12).filter
    (fun b => !(A.contains b) && A.any fun a => decide (icosahedron.Adj a b))
  change (List.filter _ (List.finRange 12)).length = _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext b
  simp [outerNeighbors]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
/-- Every nonempty shore of order at most half the graph has five exterior neighbours.
The certificate checks all subsets of the twelve vertices. -/
private theorem icosahedron_boundary :
    ∀ A : Finset (Fin 12), 0 < A.card → A.card ≤ 6 → 5 ≤ (outerNeighbors A).card := by
  let check (l : List (Fin 12)) := 0 < l.length → l.length ≤ 6 → 5 ≤ (neighborsList l).length
  have cert : (List.finRange 12).sublists.all (fun l => decide (check l)) = true := by
    decide +kernel
  intro A hA hhalf
  let l := (List.finRange 12).filter (fun a => decide (a ∈ A))
  have hl : l ∈ (List.finRange 12).sublists := List.mem_sublists.mpr List.filter_sublist
  have hlA : l.toFinset = A := by ext a; simp [l]
  have hc : l.length = A.card := by
    rw [← hlA, List.toFinset_card_of_nodup ((List.nodup_finRange 12).filter _)]
  have h := of_decide_eq_true (List.all_eq_true.mp cert l hl)
  change 0 < l.length → l.length ≤ 6 → 5 ≤ (neighborsList l).length at h
  rw [length_neighborsList, hlA] at h
  exact h (hc.symm ▸ hA) (hc.symm ▸ hhalf)

theorem icosahedron_fiveConnected : IsKConnected 5 icosahedron := by
  refine ⟨by simp, ?_⟩
  have cut (A B : Set (Fin 12)) (hA : A.Nonempty) (hsmall : A.ncard ≤ 6)
      (hab : ∀ a ∈ A, ∀ b ∈ B, ¬ icosahedron.Adj a b) : 5 ≤ (A ∪ B)ᶜ.ncard := by
    let s := (Set.toFinite A).toFinset
    have hs : s.card = A.ncard := (Set.ncard_eq_toFinset_card A).symm
    have h5 := icosahedron_boundary s
      (by rw [hs]; exact (Set.ncard_pos (Set.toFinite A)).mpr hA) (hs.symm ▸ hsmall)
    have hsub : (outerNeighbors s : Set (Fin 12)) ⊆ (A ∪ B)ᶜ := by
      intro x hx h
      simp only [Finset.mem_coe, outerNeighbors, Finset.mem_filter, Finset.mem_univ,
        true_and, s, Set.Finite.mem_toFinset] at hx
      obtain ⟨hnA, a, ha, hadj⟩ := hx
      exact h.elim hnA (fun hb => hab a ha x hb hadj)
    exact h5.trans (by simpa using Set.ncard_le_ncard hsub)
  intro A B hA hB hd hab
  have h : (A ∪ B).ncard ≤ 12 := by simpa using Set.ncard_le_card (A ∪ B)
  rw [Set.ncard_union_eq hd] at h
  by_cases ha : A.ncard ≤ 6
  · exact cut A B hA ha hab
  · rw [Set.union_comm]
    exact cut B A hB (by omega) (fun b hb a ha' hadj => hab a ha' b hb hadj.symm)

end Paper2
