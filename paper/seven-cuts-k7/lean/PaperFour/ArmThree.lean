import PaperFour.ArmRouteCore
import PaperFour.PackingRanges
import PaperFour.PackingStarts

namespace PaperFour.ArmThree
open C21 C21.Graph Finset
open scoped Classical
theorem arm_three : ∀ (G : Graph) (A X Y rSet : Finset (Fin G.n)), KConnected 7 G → 3 ≤ A.card → X.card = 3 → Y.card = 3 → rSet.card ≤ 1 → Disjoint A X → Disjoint A Y → (∀ a ∈ A, ∀ z, G.graph.Adj a z → z ∈ A ∨ z ∈ X ∨ z ∈ Y ∨ z ∈ rSet) → ∀ H : SimpleGraph (Fin G.n), (∀ u v, H.Adj u v ↔ G.graph.Adj u v ∧ (u ∈ A ∨ v ∈ A)) → Disjoint X Y → ∃ (x y : Fin 3 → Fin G.n) (C : Fin 3 → Finset (Fin G.n)), Function.Injective x ∧ Function.Injective y ∧ (∀ u, u ∈ X ↔ ∃ i, x i = u) ∧ (∀ u, u ∈ Y ↔ ∃ i, y i = u) ∧ (∀ i, (C i) ⊆ A ∧ (C i).Nonempty ∧ (∀ u ∈ (C i), ∀ v ∈ (C i), Within G.graph (fun z => z ∈ (C i)) u v) ∧ (∃ a ∈ (C i), G.graph.Adj (x i) a) ∧ (∃ a ∈ (C i), G.graph.Adj (y i) a)) ∧ (∀ i j, i ≠ j → Disjoint (C i) (C j)) := by
  classical
  intro G A X Y rSet hK hA hX hY hr hAX hAY hadj H hH hXY
  have hpack : ∃ P : Linkage.Packing H (A ∪ X ∪ Y) X Y 3,
      ∀ i, Linkage.Trimmed (P.route i) X Y := by
    first
    | apply ArmPacking.arm_packing <;> assumption
    | solve_by_elim [ArmPacking.arm_packing, Disjoint.symm]
    | exact?
  obtain ⟨P, htrim⟩ := hpack
  obtain ⟨hxinj, hyinj⟩ := PackingStarts.packing_starts G (A ∪ X ∪ Y) X Y 3 H P
  obtain ⟨hxrange, hyrange⟩ :=
    PackingRanges.packing_ranges G (A ∪ X ∪ Y) X Y 3 H P hX hY
  have hcore := ArmRouteCore.arm_route_core G A X Y rSet
    hK hA hX hY hr hAX hAY hadj H hH P htrim hXY
  let C (i : Fin 3) := Classical.choose (hcore i)
  have hC (i : Fin 3) := Classical.choose_spec (hcore i)
  have hsupport (i j : Fin 3) (hij : i ≠ j) :
      Disjoint (P.route i).walk.support.toFinset
        (P.route j).walk.support.toFinset := by
    first
    | solve_by_elim [PackingSupport.packing_support]
    | have hs := PackingSupport.packing_support G (A ∪ X ∪ Y) X Y 3 H P
      first
      | exact hs i j hij
      | exact hs hij
      | solve_by_elim [hs.1, hs.2]
      | aesop
    | exact?
  refine ⟨fun i => (P.route i).start, fun i => (P.route i).finish, C,
    hxinj, hyinj, hxrange, hyrange, ?_, ?_⟩
  · intro i
    obtain ⟨hsub, hne, hconn, hleft, hright⟩ := hC i
    refine ⟨?_, hne, hconn, hleft, hright⟩
    intro u hu
    exact (Finset.mem_inter.mp (hsub hu)).1
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro u hui huj
    exact (Finset.disjoint_left.mp (hsupport i j hij))
      (Finset.mem_inter.mp ((hC i).1 hui)).2
      (Finset.mem_inter.mp ((hC j).1 huj)).2

end PaperFour.ArmThree

#print axioms PaperFour.ArmThree.arm_three
