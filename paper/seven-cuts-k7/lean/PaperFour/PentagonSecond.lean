import PaperFour.PentagonOrbit0
import PaperFour.PentagonOrbit1
import PaperFour.PentagonOrbit2

namespace PaperFour.PentagonSecond
open C21 C21.Graph Finset
open scoped Classical
theorem pentagon_second : ∀ (A B : Finset (Fin 5)) (e : Bool), A ∈ [(∅ : Finset (Fin 5)),({0} : Finset (Fin 5)),({0,2} : Finset (Fin 5))] → B ∈ [(∅ : Finset (Fin 5)),({0} : Finset (Fin 5)),({1} : Finset (Fin 5)),({2} : Finset (Fin 5)),({3} : Finset (Fin 5)),({4} : Finset (Fin 5)),({0,2} : Finset (Fin 5)),({0,3} : Finset (Fin 5)),({1,3} : Finset (Fin 5)),({1,4} : Finset (Fin 5)),({2,4} : Finset (Fin 5))] → A.card ≤ B.card → (e = true → Disjoint A B) → ∃ p : Fin 5 ≃ Fin 5, (∀ x y : Fin 5, ((x : Fin 5) + 1 = y ∨ (y : Fin 5) + 1 = x) ↔ (((p x) : Fin 5) + 1 = (p y) ∨ ((p y) : Fin 5) + 1 = (p x))) ∧ (A.image p,B.image p,e) ∈ [((∅ : Finset (Fin 5)),(∅ : Finset (Fin 5)),false),((∅ : Finset (Fin 5)),({0} : Finset (Fin 5)),false),((∅ : Finset (Fin 5)),({0,2} : Finset (Fin 5)),false),((∅ : Finset (Fin 5)),(∅ : Finset (Fin 5)),true),((∅ : Finset (Fin 5)),({0} : Finset (Fin 5)),true),((∅ : Finset (Fin 5)),({0,2} : Finset (Fin 5)),true),(({0} : Finset (Fin 5)),({0} : Finset (Fin 5)),false),(({0} : Finset (Fin 5)),({1} : Finset (Fin 5)),false),(({0} : Finset (Fin 5)),({2} : Finset (Fin 5)),false),(({0} : Finset (Fin 5)),({0,2} : Finset (Fin 5)),false),(({0} : Finset (Fin 5)),({1,3} : Finset (Fin 5)),false),(({0} : Finset (Fin 5)),({1,4} : Finset (Fin 5)),false),(({0} : Finset (Fin 5)),({1} : Finset (Fin 5)),true),(({0} : Finset (Fin 5)),({2} : Finset (Fin 5)),true),(({0} : Finset (Fin 5)),({1,3} : Finset (Fin 5)),true),(({0} : Finset (Fin 5)),({1,4} : Finset (Fin 5)),true),(({0,2} : Finset (Fin 5)),({0,2} : Finset (Fin 5)),false),(({0,2} : Finset (Fin 5)),({1,3} : Finset (Fin 5)),false),(({0,2} : Finset (Fin 5)),({2,4} : Finset (Fin 5)),false),(({0,2} : Finset (Fin 5)),({1,3} : Finset (Fin 5)),true)] := by
  intro A B e hA hB hcard hdis
  let L₀ : List (Finset (Fin 5) × Bool) :=
    [(∅, false), ({0}, false), ({0, 2}, false), (∅, true), ({0}, true), ({0, 2}, true)]
  let L₁ : List (Finset (Fin 5) × Bool) :=
    [({0}, false), ({1}, false), ({2}, false), ({0, 2}, false), ({1, 3}, false),
      ({1, 4}, false), ({1}, true), ({2}, true), ({1, 3}, true), ({1, 4}, true)]
  let L₂ : List (Finset (Fin 5) × Bool) :=
    [({0, 2}, false), ({1, 3}, false), ({2, 4}, false), ({1, 3}, true)]
  let tag (a : Finset (Fin 5)) (q : Finset (Fin 5) × Bool) := (a, q.1, q.2)
  have lift_mem (a b : Finset (Fin 5)) (L : List (Finset (Fin 5) × Bool))
      (h : (b, e) ∈ L) : (a, b, e) ∈ L.map (tag a) :=
    List.mem_map.mpr ⟨(b, e), h, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
  rcases hA with hA | hA | hA
  · subst A
    obtain ⟨p, hp, hfix, horbit⟩ :=
      PaperFour.PentagonOrbit0.pentagon_orbit_0 B e hB hcard hdis
    refine ⟨p, hp, ?_⟩
    rw [hfix]
    change (∅, B.image p, e) ∈ L₀.map (tag ∅) ++ (L₁.map (tag {0}) ++ L₂.map (tag {0, 2}))
    exact List.mem_append.mpr (Or.inl (lift_mem ∅ (B.image p) L₀ horbit))
  · subst A
    obtain ⟨p, hp, hfix, horbit⟩ :=
      PaperFour.PentagonOrbit1.pentagon_orbit_1 B e hB hcard hdis
    refine ⟨p, hp, ?_⟩
    rw [hfix]
    change ({0}, B.image p, e) ∈ L₀.map (tag ∅) ++ (L₁.map (tag {0}) ++ L₂.map (tag {0, 2}))
    exact List.mem_append.mpr
      (Or.inr (List.mem_append.mpr (Or.inl (lift_mem {0} (B.image p) L₁ horbit))))
  · subst A
    obtain ⟨p, hp, hfix, horbit⟩ :=
      PaperFour.PentagonOrbit2.pentagon_orbit_2 B e hB hcard hdis
    refine ⟨p, hp, ?_⟩
    rw [hfix]
    change ({0, 2}, B.image p, e) ∈ L₀.map (tag ∅) ++ (L₁.map (tag {0}) ++ L₂.map (tag {0, 2}))
    exact List.mem_append.mpr
      (Or.inr (List.mem_append.mpr (Or.inr (lift_mem {0, 2} (B.image p) L₂ horbit))))

end PaperFour.PentagonSecond

#print axioms PaperFour.PentagonSecond.pentagon_second
