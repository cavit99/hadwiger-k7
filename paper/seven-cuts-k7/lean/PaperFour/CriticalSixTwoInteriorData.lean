import PaperFour.TwoCutComponentSides
import PaperFour.ExcludeTwoVertexCutComponent

namespace PaperFour.CriticalSixTwoInteriorData
open C21 C21.Graph Finset
open scoped Classical
private theorem two_interior_side_card
    (G : Graph) (T A B : Finset (Fin G.n))
    (hcritical : SevenColour.CriticalAt 6 G) (hconnected : KConnected 7 G)
    (hT : T.card = 7) (hcut : PaperFour.Cut G T)
    (htwo : 2 ≤ A.card)
    (hpart : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (hsep : ∀ a ∈ A, ∀ b ∈ B, ¬ G.graph.Adj a b)
    (hconn : ∀ x ∈ A, ∀ y ∈ A, Within G.graph (fun z => z ∈ A) x y) :
    3 ≤ A.card := by
  classical
  by_contra hn
  have hcard : A.card = 2 := by omega
  obtain ⟨u, v, huv, hA⟩ := Finset.card_eq_two.mp hcard
  have hmem (x : Fin G.n) : x ∈ A ↔ x = u ∨ x = v := by
    simp [hA]
  have hu : u ∈ A := (hmem u).2 (Or.inl rfl)
  have hv : v ∈ A := (hmem v).2 (Or.inr rfl)
  have hoff (x : Fin G.n) (hx : x ∈ A) : x ∉ T :=
    fun ht => ((hpart x).1 ht).1 hx
  have hstep (a b : Fin G.n) (ha : a ∈ A) (e : G.graph.Adj a b)
      (hb : b ∉ T) : b ∈ A := by
    by_contra hnA
    have hbB : b ∈ B := by
      by_contra hnB
      exact hb ((hpart b).2 ⟨hnA, hnB⟩)
    exact hsep a ha b hbB e
  have hstay {x : Fin G.n}
      (p : Within G.graph (fun z => z ∉ T) u x) : x ∈ A := by
    induction p with
    | refl _ => exact hu
    | step q adj hz ih => exact hstep _ _ ih adj hz
  have hreach (x : Fin G.n) :
      Within G.graph (fun z => z ∉ T) u x ↔ x = u ∨ x = v := by
    constructor
    · intro p
      exact (hmem x).1 (hstay p)
    · intro hx
      exact (hconn u hu x ((hmem x).2 hx)).mono hoff
  exact PaperFour.ExcludeTwoVertexCutComponent.exclude_two_vertex_cut_component
    G T u v hcritical hconnected hT hcut huv (hoff u hu) (hoff v hv) hreach
private theorem two_interior_boundary_contact
    (G : Graph) (A : Finset (Fin G.n)) (t : Fin G.n)
    (ht : t ∈ G.boundary A) : ∃ a ∈ A, G.graph.Adj a t := by
  classical
  first
  | exact ((mem_vertexBoundary G.graph A t).1 ht).2
  | exact ((C21.Graph.mem_boundary G A t).1 ht).2
  | exact (C21.Graph.mem_boundary.mp ht).2
  | have hsymm (a b : Fin G.n) (h : G.graph.Adj a b) : G.graph.Adj b a := h.symm
    simp [C21.Graph.boundary, C21.Graph.neighbours] at ht
    grind
  | have hsymm (a b : Fin G.n) (h : G.graph.Adj a b) : G.graph.Adj b a := h.symm
    simp [C21.Graph.boundary, C21.Graph.neighbours, C21.Graph.graph] at ht hsymm ⊢ <;>
      grind
  | have hb : G.boundary A = vertexBoundary G.graph A := by exact?
    rw [hb] at ht
    exact ((mem_vertexBoundary G.graph A t).1 ht).2

theorem critical_six_two_interior_data : ∀ (G : Graph) (T : Finset (Fin G.n)), SevenColour.CriticalAt 6 G → KConnected 7 G → T.card = 7 → PaperFour.Cut G T → (∀ v, G.neighbours v ≠ T) → (∀ a ∉ T, ∀ b ∉ T, ∀ c ∉ T, Within G.graph (fun z => z ∉ T) a b ∨ Within G.graph (fun z => z ∉ T) a c ∨ Within G.graph (fun z => z ∉ T) b c) → ∃ A B : Finset (Fin G.n), G.Separated A B ∧ 3 ≤ A.card ∧ 3 ≤ B.card ∧ (∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B) ∧ (∀ x ∈ A, ∀ y ∈ A, Within G.graph (fun z => z ∈ A) x y) ∧ (∀ x ∈ B, ∀ y ∈ B, Within G.graph (fun z => z ∈ B) x y) ∧ G.boundary A = T ∧ G.boundary B = T ∧ (∀ t ∈ T, ∃ x ∈ A, G.graph.Adj x t) ∧ (∀ t ∈ T, ∃ y ∈ B, G.graph.Adj y t) := by
  intro G T hcritical hconnected hT hcut hneighbours hpaths
  obtain ⟨A, B, hsep, htwoA, htwoB, hpart, hconnA, hconnB, hboundA, hboundB⟩ :=
    PaperFour.TwoCutComponentSides.two_cut_component_sides
      G T hconnected hT hcut hneighbours hpaths
  have hsepAB : ∀ a ∈ A, ∀ b ∈ B, ¬ G.graph.Adj a b := hsep.2
  have hsepBA : ∀ b ∈ B, ∀ a ∈ A, ¬ G.graph.Adj b a :=
    fun b hb a ha e => hsepAB a ha b hb e.symm
  have hpartBA (x : Fin G.n) : x ∈ T ↔ x ∉ B ∧ x ∉ A :=
    (hpart x).trans and_comm
  have hthreeA := two_interior_side_card G T A B
    hcritical hconnected hT hcut htwoA hpart hsepAB hconnA
  have hthreeB := two_interior_side_card G T B A
    hcritical hconnected hT hcut htwoB hpartBA hsepBA hconnB
  refine ⟨A, B, hsep, hthreeA, hthreeB, hpart, hconnA, hconnB, hboundA, hboundB, ?_, ?_⟩
  · intro t ht
    exact two_interior_boundary_contact G A t (by simpa only [hboundA] using ht)
  · intro t ht
    exact two_interior_boundary_contact G B t (by simpa only [hboundB] using ht)

end PaperFour.CriticalSixTwoInteriorData

#print axioms PaperFour.CriticalSixTwoInteriorData.critical_six_two_interior_data
