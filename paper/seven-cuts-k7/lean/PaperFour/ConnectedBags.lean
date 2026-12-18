import PaperFour

namespace PaperFour.ConnectedBags
open C21 C21.Graph Finset
open scoped Classical
theorem induce_reachable_within {V : Type*} {G : SimpleGraph V} {S : Set V}
    {a b : {x // x ∈ S}} (h : (G.induce S).Reachable a b) :
    Within G (fun z => z ∈ S) a.1 b.1 := by
  obtain ⟨w⟩ := h
  exact SimpleGraph.Walk.rec
    (motive := fun {x y} (_ : (G.induce S).Walk x y) => Within G (fun z => z ∈ S) x.1 y.1)
    (fun {x} => Within.refl x.2)
    (fun {x y _z} hadj _ ih =>
      Within.trans (Within.step (Within.refl x.2) hadj y.2) ih)
    w
theorem connected_bags : ∀ (G : Graph) (t : Fin 7 → Fin G.n) (X Y : Fin 7 → Finset (Fin G.n)), Function.Injective t →
(∀ i, t i ∈ X i ∧ t i ∈ Y i) →
(∀ i, (G.graph.induce (↑(X i) : Set (Fin G.n))).Connected ∧ (G.graph.induce (↑(Y i) : Set (Fin G.n))).Connected) →
(∀ i, (∀ x ∈ X i, ∀ y ∈ X i, Within G.graph (fun z => z ∈ X i) x y) ∧ (∀ x ∈ Y i, ∀ y ∈ Y i, Within G.graph (fun z => z ∈ Y i) x y)) := by
  intro G _t X Y _hinj _hroot hconn i
  constructor
  · intro x hx y hy
    have hxS : x ∈ (↑(X i) : Set (Fin G.n)) := mem_coe.mpr hx
    have hyS : y ∈ (↑(X i) : Set (Fin G.n)) := mem_coe.mpr hy
    exact Within.mono (fun _ hz => mem_coe.mp hz)
      (induce_reachable_within ((hconn i).1.preconnected ⟨x, hxS⟩ ⟨y, hyS⟩))
  · intro x hx y hy
    have hxS : x ∈ (↑(Y i) : Set (Fin G.n)) := mem_coe.mpr hx
    have hyS : y ∈ (↑(Y i) : Set (Fin G.n)) := mem_coe.mpr hy
    exact Within.mono (fun _ hz => mem_coe.mp hz)
      (induce_reachable_within ((hconn i).2.preconnected ⟨x, hxS⟩ ⟨y, hyS⟩))

end PaperFour.ConnectedBags

#print axioms PaperFour.ConnectedBags.connected_bags
