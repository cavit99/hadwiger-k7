import PaperFour.TransportHost
import C21.Linkage

namespace PaperFour.TransportExpand
open C21 C21.Graph Finset
open scoped Classical
theorem transport_expand : ∀ (G : Graph) (A E : Finset (Fin G.n)), E ⊆ A → (G.boundary A).card = 7 → (G.boundary E).card = 7 → ∀ L R, C21.Linkage.Cut G.graph ((A \ E) ∪ G.boundary A) (G.boundary A) (G.boundary E) L R → G.Separated (univ \ (A ∪ R) ∪ (L \ R)) (E ∪ (R \ L)) := by
  classical
  intro G A E hEA hA hE L R hCut
  have hDisj := (PaperFour.TransportHost.transport_host G A E hEA hA hE).2
  have hCover : L ∪ R ⊆ (A \ E) ∪ G.boundary A := by
    intro v hv
    first
    | exact hCut.cover hv
    | rw [← hCut.cover]
      exact hv
    | rw [hCut.cover]
      exact hv
  have hSource : G.boundary A ⊆ L := by
    first
    | exact hCut.source
    | intro v hv
      exact hCut.source v hv
  have hTarget : G.boundary E ⊆ R := by
    first
    | exact hCut.target
    | intro v hv
      exact hCut.target v hv
  have hNoCross : ∀ {x y : Fin G.n}, x ∈ L \ R → y ∈ R \ L →
      ¬ G.graph.Adj x y := by
    intro x y hx hy hxy
    obtain ⟨hxL, hxR⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hyR, hyL⟩ := Finset.mem_sdiff.mp hy
    have hxU : x ∈ L ∪ R := Finset.mem_union.mpr (Or.inl hxL)
    have hyU : y ∈ L ∪ R := Finset.mem_union.mpr (Or.inr hyR)
    have hxHost := hCover hxU
    have hyHost := hCover hyU
    have hyx := hxy.symm
    have hn := @hCut.noCross
    first
    | exact hn ⟨x, hx, y, hy, hxy⟩
    | exact hn ⟨x, y, hx, hy, hxy⟩
    | solve_by_elim only [hn, hx, hy, hxL, hxR, hyR, hyL, hxHost, hyHost,
        hxU, hyU, hxy, hyx, And.intro, Exists.intro]
    | grind [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    | have h := hn x y
      simp_all [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    | have h := hn x hxL y hyR
      simp_all [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    | have h := hn x hx y hy
      simp_all [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    | aesop
  have hExit {S : Finset (Fin G.n)} {x y : Fin G.n}
      (hx : x ∈ S) (hy : y ∉ S) (hxy : G.graph.Adj x y) :
      y ∈ G.boundary S := by
    unfold C21.Graph.boundary
    first
    | exact (mem_vertexBoundary G.graph S y).mpr ⟨hy, x, hx, hxy⟩
    | unfold vertexBoundary
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy, x, hx, hxy⟩
  have hRightA : ∀ {y : Fin G.n}, y ∈ R \ L → y ∈ A := by
    intro y hy
    obtain ⟨hyR, hyL⟩ := Finset.mem_sdiff.mp hy
    rcases Finset.mem_union.mp (hCover (Finset.mem_union.mpr (Or.inr hyR))) with
      hyA | hyB
    · exact (Finset.mem_sdiff.mp hyA).1
    · exact (hyL (hSource hyB)).elim
  have hLeftR : ∀ {x : Fin G.n}, x ∈ univ \ (A ∪ R) ∪ (L \ R) → x ∉ R := by
    intro x hx hxR
    rcases Finset.mem_union.mp hx with hxOut | hxLeft
    · exact (Finset.mem_sdiff.mp hxOut).2 (Finset.mem_union.mpr (Or.inr hxR))
    · exact (Finset.mem_sdiff.mp hxLeft).2 hxR
  have hLeftE : ∀ {x : Fin G.n}, x ∈ univ \ (A ∪ R) ∪ (L \ R) → x ∉ E := by
    intro x hx hxE
    rcases Finset.mem_union.mp hx with hxOut | hxLeft
    · exact (Finset.mem_sdiff.mp hxOut).2 (Finset.mem_union.mpr (Or.inl (hEA hxE)))
    · have hxHost := hCover
        (Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mp hxLeft).1))
      exact Finset.disjoint_left.mp hDisj hxE hxHost
  refine ⟨Finset.disjoint_left.mpr ?_, ?_⟩
  · intro v hv hvRight
    rcases Finset.mem_union.mp hvRight with hvE | hvR
    · exact hLeftE hv hvE
    · exact hLeftR hv (Finset.mem_sdiff.mp hvR).1
  · intro x hx y hy hxy
    rcases Finset.mem_union.mp hy with hyE | hyRight
    · exact hLeftR hx (hTarget (hExit hyE (hLeftE hx) hxy.symm))
    · have hxLeft : x ∈ L \ R := by
        rcases Finset.mem_union.mp hx with hxOut | hxLeft
        · have hxA : x ∉ A := fun hxA =>
            (Finset.mem_sdiff.mp hxOut).2 (Finset.mem_union.mpr (Or.inl hxA))
          exact Finset.mem_sdiff.mpr
            ⟨hSource (hExit (hRightA hyRight) hxA hxy.symm), hLeftR hx⟩
        · exact hxLeft
      exact hNoCross hxLeft hyRight hxy

end PaperFour.TransportExpand

#print axioms PaperFour.TransportExpand.transport_expand
