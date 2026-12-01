import C21.FiveConnMatchingCut
import C21.FiveConnDegFiveDiamond

/-! The final contraction in the matching case of Lemma 7.4. -/

namespace C21.Graph.FiveConn

open RootedSeparation FragmentEnd SixConnectivity
open private boundary_of_shore from C21.SixConnectivity

variable {G : Graph}

/-- In a matching neighbourhood, a vertex missing a root cannot have a
unique neighbour in the exterior of the closed neighbourhood. Contracting
that exterior edge gives a five-cut in which two boundary vertices share
their unique contact on a nonsingleton side. -/
theorem noUniqueExterior (h : Minimal G) {v y z : Fin G.n} (degree : G.deg v = 5)
    (vy : G.graph.Adj v y) (yz : G.graph.Adj y z) (_zv : z ≠ v) (vz : ¬G.graph.Adj v z)
    (missing : ∃ x, G.graph.Adj v x ∧ x ≠ y ∧ ¬G.graph.Adj y x)
    (only : ∀ w, G.graph.Adj y w → w = v ∨ G.graph.Adj v w ∨ w = z)
    (matching : MatchingAt G v) : False := by
  classical
  obtain ⟨x,vx,xy,yx⟩ := missing
  let S := G.neighbours v
  have few : G.trianglesOn y z ≤ 3 := by
    let T := Finset.univ.filter (fun w => G.graph.Adj y w ∧ G.graph.Adj z w)
    have sub : T ⊆ (S.erase x).erase y := by
      intro w hw
      obtain ⟨yw,zw⟩ := (Finset.mem_filter.mp hw).2
      refine Finset.mem_erase.mpr ⟨yw.ne.symm,Finset.mem_erase.mpr ⟨fun e => yx (e ▸ yw),?_⟩⟩
      rcases only w yw with q|ed|q
      · exact (vz (q ▸ zw.symm)).elim
      · exact (mem_neighbours _ _ _).mpr ed
      · exact (zw.ne q.symm).elim
    have sx : x ∈ S := (mem_neighbours _ _ _).mpr vx
    have sy : y ∈ S.erase x := Finset.mem_erase.mpr ⟨xy.symm,(mem_neighbours _ _ _).mpr vy⟩
    have s0 : S.card = 5 := (card_neighbours _ _).trans degree
    have n₁ := Finset.card_erase_add_one sx
    have n₂ := Finset.card_erase_add_one sy
    exact (Finset.card_le_card sub).trans (by omega)
  obtain ⟨P,proper,ys,zs⟩ := cutThrough h yz few
  have bd (i : Bool) : G.boundary (P.openSide i) = rootSet P.roots :=
    (boundary_of_shore h.five P proper i).trans P.labels
  have avoids {w} (ws : w ∈ rootSet P.roots) (i : Bool) : w ∉ P.openSide i :=
    fun hw => Finset.disjoint_left.mp (cutSide P i).disjoint hw ws
  have sees (i : Bool) : ∃ w ∈ P.openSide i, G.graph.Adj y w := by
    obtain ⟨_,w,hw,ed⟩ := (mem_vertexBoundary _ _ _).mp ((bd i).symm ▸ ys)
    exact ⟨w,hw,ed.symm⟩
  have noV (i : Bool) : v ∉ P.openSide i := by
    intro vi
    obtain ⟨w,hw,ed⟩ := sees (!i)
    rcases only w ed with q|vw|q
    · exact Finset.disjoint_left.mp (opposite_separated P i).1 vi (q ▸ hw)
    · exact (opposite_separated P i).2 v vi w hw vw
    · exact avoids zs _ (q ▸ hw)
  have vs : v ∈ rootSet P.roots := by
    change v ∈ rootSet P.roots
    rw [← P.labels,mem_part]
    cases eq : P.region v with
    | separator => rfl
    | shore i => exact (noV i ((mem_part _ _ _).mpr eq)).elim
  obtain ⟨M⟩ := matchingPartition h.five degree matching P proper vs
  have large : ∃ i, 2 ≤ (P.openSide i).card := by
    have count := vertex_count P false
    change (P.openSide false).card + (P.openSide true).card + 5 = G.n at count
    have n := order h
    by_cases lhs : 2 ≤ (P.openSide false).card
    · exact ⟨false,lhs⟩
    · exact ⟨true,by omega⟩
  obtain ⟨i,size⟩ := large
  apply duplicateContact h.five size (proper (!i)) (opposite_separated P i)
    (by rw [bd]; exact roots_card _) vy.ne
    ((bd i).symm ▸ vs) ((bd i).symm ▸ ys) (M.inside i) (M.unique i)
  · intro w hw yw
    rcases only w yw with q|vw|q
    · exact (noV i (q ▸ hw)).elim
    · exact M.unique i w hw vw
    · exact (avoids zs _ (q ▸ hw)).elim

end C21.Graph.FiveConn
