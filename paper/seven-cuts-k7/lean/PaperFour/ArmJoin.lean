import PaperFour

namespace PaperFour.ArmJoin
open C21 C21.Graph Finset
open scoped Classical
theorem arm_join : ∀ (G : Graph) (U V : Finset (Fin G.n)), (∀ u ∈ U, ∀ v ∈ U, Within G.graph (fun z => z ∈ U) u v) → (∀ u ∈ V, ∀ v ∈ V, Within G.graph (fun z => z ∈ V) u v) → (∃ a ∈ U, ∃ b ∈ V, G.graph.Adj a b) → (∀ u ∈ (U ∪ V), ∀ v ∈ (U ∪ V), Within G.graph (fun z => z ∈ (U ∪ V)) u v) := by
  intro G U V hU hV hEdge
  obtain ⟨a, ha, b, hb, hab⟩ := hEdge
  have inclU : ∀ z ∈ U, z ∈ U ∪ V :=
    fun _ hz => Finset.mem_union.mpr (Or.inl hz)
  have inclV : ∀ z ∈ V, z ∈ U ∪ V :=
    fun _ hz => Finset.mem_union.mpr (Or.inr hz)
  have pathU : ∀ x ∈ U, ∀ y ∈ U, Within G.graph (fun z => z ∈ U ∪ V) x y :=
    fun x hx y hy => (hU x hx y hy).mono inclU
  have pathV : ∀ x ∈ V, ∀ y ∈ V, Within G.graph (fun z => z ∈ U ∪ V) x y :=
    fun x hx y hy => (hV x hx y hy).mono inclV
  have contact : Within G.graph (fun z => z ∈ U ∪ V) a b :=
    .step (.refl (inclU a ha)) hab (inclV b hb)
  intro u hu v hv
  rcases Finset.mem_union.mp hu with huU | huV <;>
    rcases Finset.mem_union.mp hv with hvU | hvV
  · exact pathU u huU v hvU
  · exact ((pathU u huU a ha).trans contact).trans (pathV b hb v hvV)
  · exact ((pathV u huV b hb).trans contact.reverse).trans (pathU a ha v hvU)
  · exact pathV u huV v hvV

end PaperFour.ArmJoin

#print axioms PaperFour.ArmJoin.arm_join
