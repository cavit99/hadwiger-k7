import PaperFour
import C21.Linkage

namespace PaperFour.PackingWalk
open C21 C21.Graph Finset
open scoped Classical
theorem packing_walk : ∀ (G : Graph) (H : SimpleGraph (Fin G.n)) (u v : Fin G.n) (p : H.Walk u v), ∀ x ∈ p.support, Within H (fun z => z ∈ p.support) u x := by
  intro G H u v p
  induction p with
  | nil =>
      intro x hx
      simp [SimpleGraph.Walk.support] at hx
      subst x
      exact .refl (by simp [SimpleGraph.Walk.support])
  | @cons a b c e q ih =>
      intro x hx
      change x ∈ (a :: q.support) at hx
      have ha : a ∈ (SimpleGraph.Walk.cons e q).support := by
        change a ∈ (a :: q.support)
        exact List.mem_cons.mpr (Or.inl rfl)
      have liftMem : ∀ z, z ∈ q.support → z ∈ (SimpleGraph.Walk.cons e q).support := by
        intro z hz
        change z ∈ (a :: q.support)
        exact List.mem_cons.mpr (Or.inr hz)
      rcases List.mem_cons.mp hx with heq | htail
      · subst x
        exact .refl ha
      · have hb : b ∈ q.support := by
          cases q <;> simp [SimpleGraph.Walk.support]
        exact ((Within.refl ha).step e (liftMem b hb)).trans
          ((ih x htail).mono liftMem)

end PaperFour.PackingWalk

#print axioms PaperFour.PackingWalk.packing_walk
