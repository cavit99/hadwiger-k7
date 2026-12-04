module

public import Paper2.ExtKNTW18Leaps
import GraphMinor.GM09.Section2e

@[expose] public section

namespace Paper2.ExtKNTW18Nest

open Set Graph GraphMinor.GM09

variable {V E : Type} {S U : Society V E} {N : Neighborhood V E}

/-- Each exterior vertex can reach the host boundary without passing
through any other inner foot before its final vertex. -/
def HasOuterAccess (N : Neighborhood V E) : Prop :=
  ∀ v ∈ V(N.G), ∃ w ∈ N.Ω.bar, ∃ Q, IsGraphPathWithEnds N.G Q v w ∧
    V(Q) ∩ N.Ω₀.bar ⊆ {v, w}

/-- Once the core contains a separator disjoint from the host boundary,
an exterior with outer access lies outside that separator. -/
theorem exterior_disjoint_from_inside (hcomp : S.IsComposition U N) (haccess : HasOuterAccess N)
    {A B : Graph V E} (hsep : S.IsSocietySeparation A B)
    (hX : V(A) ∩ V(B) ⊆ V(U.G)) (hXΩ : Disjoint (V(A) ∩ V(B)) S.Ω.bar) :
    Disjoint (V(A) \ V(B)) V(N.G) := by
  rw [Set.disjoint_left]
  intro v hv hvN
  obtain ⟨w, hw, Q, hQ, hclean⟩ := haccess v hvN
  have hwΩ : w ∈ S.Ω.bar := hcomp.2.1 ▸ hw
  obtain ⟨z, hzQ, hzX⟩ := exists_mem_inter_of_isGraphSeparation_of_path hsep.1
    (hQ.mono hcomp.1.1.2.1) hv.1 (hsep.2 hwΩ)
  have hzN := hQ.le.vertexSet_mono hzQ
  have hzΩ : z ∈ N.Ω₀.bar := hcomp.2.2.1.symm ▸ hcomp.2.2.2.symm ▸ ⟨hX hzX, hzN⟩
  rcases hclean ⟨hzQ, hzΩ⟩ with rfl | rfl
  · exact hv.2 hzX.2
  · exact Set.disjoint_left.mp hXΩ hzX hwΩ

/-- A captured separator with an outer-access exterior forces the whole
inside into the core, provided the core also owns every inside edge
whose ends are both on the separator. -/
theorem inside_le_core_of_outer_access (hcomp : S.IsComposition U N) (haccess : HasOuterAccess N)
    {A B : Graph V E} (hsep : S.IsSocietySeparation A B)
    (hX : V(A) ∩ V(B) ⊆ V(U.G)) (hXΩ : Disjoint (V(A) ∩ V(B)) S.Ω.bar)
    (hlinks : ∀ e x y, A.IsLink e x y → x ∈ V(B) → y ∈ V(B) → e ∈ E(U.G)) :
    A ≤ U.G := by
  have hdis := exterior_disjoint_from_inside hcomp haccess hsep hX hXΩ
  refine (Compatible.of_le_le hsep.1.1 hcomp.1.1.1).le_iff.mpr ⟨?_, ?_⟩
  · intro x hx
    rcases hcomp.1.1.2.2.1.symm ▸ hsep.1.1.vertexSet_mono hx with hxU | hxN
    · exact hxU
    · by_cases hxB : x ∈ V(B)
      · exact hX ⟨hx, hxB⟩
      · exact (Set.disjoint_left.mp hdis ⟨hx, hxB⟩ hxN).elim
  · intro e he
    rcases hcomp.1.1.2.2.2.1.symm ▸ hsep.1.1.edgeSet_mono he with heU | heN
    · exact heU
    · obtain ⟨x, y, hxy⟩ := A.exists_isLink_of_mem_edgeSet he
      have hxyN := (hcomp.1.1.2.1.isLink_iff heN).mpr (hxy.mono hsep.1.1)
      have hB (v : V) (hvA : v ∈ V(A)) (hvN : v ∈ V(N.G)) : v ∈ V(B) :=
        by_contra fun h => Set.disjoint_left.mp hdis ⟨hvA, h⟩ hvN
      exact hlinks e x y hxy (hB x hxy.left_mem hxyN.left_mem) (hB y hxy.right_mem hxyN.right_mem)

end Paper2.ExtKNTW18Nest
