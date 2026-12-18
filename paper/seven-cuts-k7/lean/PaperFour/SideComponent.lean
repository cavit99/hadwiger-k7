import PaperFour.LargeInterior
import PaperFour.CrossBags

namespace PaperFour.SideComponent
open C21 C21.Graph Finset
open scoped Classical
theorem boundary_within_mem
    (G : Graph) {T S : Finset (Fin G.n)}
    (hbnd : G.boundary S ⊆ T) {a b : Fin G.n}
    (ha : a ∈ S) (p : Within G.graph (fun z => z ∉ T) a b) : b ∈ S := by
  classical
  induction p with
  | refl _ => exact ha
  | step _ adj hz ih =>
    by_contra hzn
    apply hz
    apply hbnd
    simpa [Graph.boundary, vertexBoundary, mem_vertexBoundary, Graph.neighbours] using
      ⟨hzn, _, ih, adj⟩
theorem within_inComponent (G : Graph) {B : Fin G.n → Prop} {x y : Fin G.n}
    (p : Within G.graph B x y) :
    Within G.graph (fun z => Within G.graph B x z) x y := by
  induction p with
  | refl h => exact Within.refl (Within.refl h)
  | step q adj hz ih => exact Within.step ih adj (Within.step q adj hz)

theorem side_connected (G : Graph) (T A : Finset (Fin G.n)) (a : Fin G.n)
    (hA : ∀ z : Fin G.n, z ∈ A ↔ Within G.graph (fun w => w ∉ T) a z)
    {x y : Fin G.n} (hx : x ∈ A) (hy : y ∈ A) :
    Within G.graph (fun z => z ∈ A) x y := by
  have hax : Within G.graph (fun w => w ∉ T) a x := (hA x).mp hx
  have hay : Within G.graph (fun w => w ∉ T) a y := (hA y).mp hy
  exact Within.mono (fun z hz => (hA z).mpr (hax.trans hz))
    (within_inComponent G (hax.reverse.trans hay))

theorem component_sides : ∀ (G : Graph) (T : Finset (Fin G.n)), G.Critical → KConnected 7 G → T.card = 7 →
    PaperFour.Cut G T → (∀ x, G.neighbours x ≠ T) →
    (∀ a ∉ T, ∀ b ∉ T, ∀ c ∉ T, Within G.graph (fun z => z ∉ T) a b ∨
      Within G.graph (fun z => z ∉ T) a c ∨ Within G.graph (fun z => z ∉ T) b c) →
    ∃ A B : Finset (Fin G.n), G.Separated A B ∧ 3 ≤ A.card ∧ 3 ≤ B.card ∧
      (∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B) ∧
      (∀ x ∈ A, ∀ y ∈ A, Within G.graph (fun z => z ∈ A) x y) ∧
      (∀ x ∈ B, ∀ y ∈ B, Within G.graph (fun z => z ∈ B) x y) ∧
      (∀ t ∈ T, ∃ x ∈ A, G.graph.Adj x t) ∧ (∀ t ∈ T, ∃ y ∈ B, G.graph.Adj y t) := by
  intro G T hCrit hK hcard hCut hno hthree
  have hCutS := hCut
  obtain ⟨S, hSne, hdis, hbnd, hb⟩ := hCutS
  obtain ⟨a, haS⟩ := hSne
  obtain ⟨b, hbS, hbT⟩ := hb
  have haT : a ∉ T := by
    intro hat
    have hx : a ∈ S ∩ T := Finset.mem_inter.mpr ⟨haS, hat⟩
    rw [Finset.disjoint_iff_inter_eq_empty.mp hdis] at hx
    simp at hx
  have hnab : ¬Within G.graph (fun z => z ∉ T) a b := by
    intro p
    exact hbS (boundary_within_mem G hbnd haS p)
  obtain ⟨A, B, _, _, hsep, hAT, hBT, hAmem, hBmem, hAadj, hBadj⟩ :=
    CrossBags.cross_bags G T a b hK hcard hCut haT hbT hnab
  refine ⟨A, B, hsep,
    LargeInterior.large_interior G T hCrit hK hcard hCut hno a haT A hAmem,
    LargeInterior.large_interior G T hCrit hK hcard hCut hno b hbT B hBmem,
    ?_, ?_, ?_, hAadj, hBadj⟩
  · intro x
    constructor
    · intro hxT
      constructor
      · intro hxA
        have hx : x ∈ A ∩ T := Finset.mem_inter.mpr ⟨hxA, hxT⟩
        rw [Finset.disjoint_iff_inter_eq_empty.mp hAT] at hx
        simp at hx
      · intro hxB
        have hx : x ∈ B ∩ T := Finset.mem_inter.mpr ⟨hxB, hxT⟩
        rw [Finset.disjoint_iff_inter_eq_empty.mp hBT] at hx
        simp at hx
    · intro hx
      cases Classical.em (x ∈ T) with
      | inl hxT => exact hxT
      | inr hxT =>
        rcases hthree a haT b hbT x hxT with hab | hax | hbx
        · exact False.elim (hnab hab)
        · exact False.elim (hx.1 ((hAmem x).mpr hax))
        · exact False.elim (hx.2 ((hBmem x).mpr hbx))
  · intro x hx y hy
    exact side_connected G T A a hAmem hx hy
  · intro x hx y hy
    exact side_connected G T B b hBmem hx hy

end PaperFour.SideComponent

#print axioms PaperFour.SideComponent.component_sides
