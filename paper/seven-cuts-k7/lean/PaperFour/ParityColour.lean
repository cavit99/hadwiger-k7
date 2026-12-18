import PaperFour

namespace PaperFour.ParityColour
open C21 C21.Graph Finset
open scoped Classical
theorem parity_colour : ∀ (V : Type) (F : SimpleGraph V), (∀ u, ∀ w : F.Walk u u, ¬ Odd w.length) → F.Colorable 2 := by
  intro V F hodd
  classical
  apply SimpleGraph.colorable_iff_forall_connectedComponent.mpr
  intro c
  obtain ⟨r, hr⟩ := c.nonempty_supp
  let root : c.supp := ⟨r, hr⟩
  let p (a : c.supp) : c.toSimpleGraph.Walk root a :=
    (c.connected_toSimpleGraph root a).some
  let colour (a : c.supp) : Fin 2 :=
    ⟨(p a).length % 2, Nat.mod_lt _ (by decide)⟩
  have proper : ∀ ⦃a b : c.supp⦄, c.toSimpleGraph.Adj a b → colour a ≠ colour b := by
    intro a b hab heq
    have hparity : (p a).length % 2 = (p b).length % 2 :=
      congrArg Fin.val heq
    let q : c.toSimpleGraph.Walk root root :=
      ((p a).concat hab).append (p b).reverse
    let w : F.Walk root.val root.val := q.map c.toSimpleGraph_hom
    have hmap : (q.map c.toSimpleGraph_hom).length = q.length := by
      first
      | exact SimpleGraph.Walk.length_map c.toSimpleGraph_hom q
      | exact SimpleGraph.Walk.length_map q c.toSimpleGraph_hom
      | apply SimpleGraph.Walk.length_map
    have hlength : w.length = (p a).length + 1 + (p b).length := by
      calc
        w.length = q.length := hmap
        _ = ((p a).concat hab).length + (p b).reverse.length := by
          change (((p a).concat hab).append (p b).reverse).length = _
          first
          | exact SimpleGraph.Walk.length_append ((p a).concat hab) (p b).reverse
          | apply SimpleGraph.Walk.length_append
        _ = (p a).length + 1 + (p b).length := by
          rw [SimpleGraph.Walk.length_concat, SimpleGraph.Walk.length_reverse]
    apply hodd root.val w
    rw [hlength]
    refine ⟨(p a).length / 2 + (p b).length / 2 + (p b).length % 2, ?_⟩
    omega
  first
  | exact ⟨SimpleGraph.Coloring.mk colour (fun {_ _} h => proper h)⟩
  | exact ⟨⟨colour, fun {_ _} h => proper h⟩⟩

end PaperFour.ParityColour

#print axioms PaperFour.ParityColour.parity_colour
