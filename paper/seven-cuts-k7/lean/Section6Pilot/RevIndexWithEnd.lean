import Section6Pilot.RevIndex

namespace Section6Pilot.RevIndex
open C21 C21.Graph Finset Family IndexBasic RevBridge
open scoped Classical
variable {G : Graph} {A B T : Finset (Fin G.n)} {e : V ≃ ↥T}

/-- Retain the stable-end hand rather than ruling it out by a graph guard. -/
theorem splitWithEnd {m : Nat} (agree : Realizes G e m)
    (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : A.Nonempty) (hb : B.Nonempty)
    (alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3)
    (X Y : Finset V) (z : V)
    (cover : X ∪ Y ∪ {z} = univ) (cx : X.card = 3) (cy : Y.card = 3)
    (dis : Disjoint X Y) (hz : z ∉ X ∪ Y)
    (start : both e A X Y) :
    (∀ t ∈ Y, both e A X (Y.erase t)) ∨
    ∃ t ∈ Y,
      (Census.bit m z t = true ∧
        (∀ u ∈ Y.erase t, Census.bit m z u ≠ true) ∧ both e A X (Y.erase t)) ∨
      (Census.bit m z t ≠ true ∧ witness e A X Y t) := by
  have part : T = side e X ∪ side e Y ∪ {pt e z} := by
    unfold side
    rw [← image_union, ← image_singleton (f := pt e), ← image_union,cover]
    ext x
    constructor
    · intro hx
      obtain ⟨i,h⟩ := e.surjective ⟨x,hx⟩
      exact mem_image.mpr ⟨i,mem_univ _,congrArg Subtype.val h⟩
    · intro hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact (e i).property
  have dj : Disjoint (side e X) (side e Y) := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact disjoint_left.mp dis hi (mem_side.mp hy)
  have nz : pt e z ∉ side e X ∪ side e Y := by simpa [mem_side] using hz
  rcases rev_enhanced crit conn sep cut ha hb part
      ((card_image_of_injective _ (inj e)).trans cx)
      ((card_image_of_injective _ (inj e)).trans cy) dj nz alpha start with all|⟨x,hx,hand⟩
  · left
    intro t ht
    unfold both
    rw [← erase_side]
    exact all _ (mem_side.mpr ht)
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
  obtain ⟨st,branch⟩ := hand
  rcases branch with endHand|⟨_,nonadj,detach,_⟩
  · obtain ⟨stable,edge,_⟩ := endHand
    refine .inr ⟨t,ht,.inl ⟨(agree z t).mpr edge,?_,?_⟩⟩
    · intro u hu adj
      have hu' : pt e u ∈ (side e Y).erase (pt e t) := by
        rw [erase_side]; exact mem_side.mpr hu
      have a := (agree z u).mp adj
      exact stable (mem_insert_self _ _) (mem_insert_of_mem hu') a.ne a
    · unfold both
      rw [← erase_side]
      exact st
  · refine .inr ⟨t,ht,.inr ⟨fun h => nonadj ((agree _ _).mp h),?_,?_⟩⟩
    · unfold both
      rw [← erase_side]
      exact st
    · intro d hd
      unfold both
      rw [← erase_side]
      exact (detach _ (mem_side.mpr hd)).2

#print axioms splitWithEnd
end Section6Pilot.RevIndex
