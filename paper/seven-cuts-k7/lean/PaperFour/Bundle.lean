import PaperFour.Cuts
import PaperFour.Exact

namespace PaperFour.Bundle
open C21 C21.Graph Finset
open scoped Classical
theorem boundary_mem_iff {G : Graph} {A : Finset (Fin G.n)} {v : Fin G.n} :
    v ∈ G.boundary A ↔ v ∉ A ∧ ∃ a ∈ A, G.graph.Adj a v := by
  classical
  unfold boundary
  simp [vertexBoundary, mem_vertexBoundary, mem_filter, mem_sdiff, mem_univ]

theorem cut_minimal (G : Graph) (T : Finset (Fin G.n)) (hK : KConnected 7 G)
    (hcard : T.card = 7) : ∀ S ⊂ T, ¬ PaperFour.Cut G S := by
  intro S hST hCut
  rcases hCut with ⟨A, hA, _, hbound, b, hbA, hbS⟩
  have hbB : b ∉ G.boundary A := fun h => hbS (hbound h)
  have hSep : G.Separated A ({b} : Finset (Fin G.n)) := by
    refine ⟨disjoint_singleton_right.mpr hbA, ?_⟩
    intro a ha x hx hadj
    have hxeq : x = b := mem_singleton.mp hx
    rw [hxeq] at hadj
    exact hbB (boundary_mem_iff.2 ⟨hbA, a, ha, hadj⟩)
  have hge : 7 ≤ (G.boundary A).card := hK.2 A {b} hA (singleton_nonempty b) hSep
  have hlt : (G.boundary A).card < 7 :=
    lt_of_le_of_lt (card_le_card hbound) (lt_of_lt_of_eq (card_lt_card hST) hcard)
  exact lt_irrefl _ (lt_of_lt_of_le hlt hge)
theorem within_component_reachable {V : Type*} {G : SimpleGraph V} {B : V → Prop}
    {a x : V} (ha : B a) (p : Within G B a x) :
    (G.induce {v | Within G B a v}).Reachable ⟨a, Within.refl ha⟩ ⟨x, p⟩ := by
  induction p with
  | refl h =>
    exact SimpleGraph.Reachable.refl _
  | @step y z q adj hz ih =>
    exact ih.trans
      (show (G.induce {v | Within G B a v}).Adj ⟨y, q⟩ ⟨z, Within.step q adj hz⟩ from adj).reachable
theorem within_union_attached_connected {V : Type*} {G : SimpleGraph V}
    {B : V → Prop} {a : V} (ha : B a) {U : Set V}
    (hU : ∀ ⦃u⦄, u ∈ U → ∃ w, Within G B a w ∧ G.Adj w u) :
    (G.induce ({v | Within G B a v} ∪ U)).Connected := by
  let S : Set V := {v | Within G B a v}
  let H := G.induce (S ∪ U)
  let root : {v // v ∈ S ∪ U} := ⟨a, Or.inl (Within.refl ha)⟩
  have lift : ∀ {x : V} (p : Within G B a x),
      H.Reachable root ⟨x, Or.inl p⟩ := by
    intro x p
    induction p with
    | refl _ => exact SimpleGraph.Reachable.refl root
    | step q adj _ ih => exact ih.trans (SimpleGraph.Adj.reachable adj)
  have fromRoot : ∀ w : {v // v ∈ S ∪ U}, H.Reachable root w := by
    intro w
    rcases w.2 with hw | hw
    · exact lift hw
    · obtain ⟨z, hz, hadj⟩ := hU hw
      exact (lift hz).trans (SimpleGraph.Adj.reachable hadj)
  exact @SimpleGraph.Connected.mk _ H (fun x y => (fromRoot x).symm.trans (fromRoot y)) ⟨root⟩
theorem component_exact : ∀ (G : Graph) (T U : Finset (Fin G.n)), G.Critical → KConnected 7 G →
    T.card = 7 → PaperFour.Cut G T → U ⊆ T → U.Nonempty →
    G.graph.IsIndepSet (↑U : Set (Fin G.n)) →
    ∀ a ∉ T, ∃ (f : Fin G.n → Fin 6) (i : Fin 6),
      (∀ x, ¬ Within G.graph (fun v => v ∉ T) a x →
        ∀ y, ¬ Within G.graph (fun v => v ∉ T) a y → G.graph.Adj x y → f x ≠ f y) ∧
      ∀ v ∈ T, (f v = i ↔ v ∈ U) := by
  intro G T U hcrit hK hcard hcut hUT hUne hindep a ha
  let B : Fin G.n → Prop := fun v => v ∉ T
  let C : Set (Fin G.n) := {v | Within G.graph B a v}
  obtain ⟨A, hA, hbnd⟩ :=
    PaperFour.Cuts.full_boundary G T hcut (cut_minimal G T hK hcard) a ha
  have hCne : C.Nonempty := ⟨a, Within.refl ha⟩
  have hdisj : Disjoint C (↑T : Set (Fin G.n)) := by
    refine Set.disjoint_left.mpr ?_
    intro x hxC hxT
    exact Within.finish hxC (Finset.mem_coe.mp hxT)
  have htouch : ∀ v ∈ (↑T : Set (Fin G.n)), ∃ w ∈ C, G.graph.Adj w v := by
    intro v hv
    have hvB : v ∈ G.boundary A := by
      rw [hbnd]
      exact Finset.mem_coe.mp hv
    rw [boundary_mem_iff] at hvB
    rcases hvB with ⟨_, w, hw, hadj⟩
    exact ⟨w, (hA w).mp hw, hadj⟩
  have hattach : ∀ ⦃u : Fin G.n⦄, u ∈ (↑U : Set (Fin G.n)) →
      ∃ w, Within G.graph B a w ∧ G.graph.Adj w u := by
    intro u hu
    have huB : u ∈ G.boundary A := by
      rw [hbnd]
      exact hUT (Finset.mem_coe.mp hu)
    rw [boundary_mem_iff] at huB
    rcases huB with ⟨_, w, hw, hadj⟩
    exact ⟨w, (hA w).mp hw, hadj⟩
  obtain ⟨f, i, hcol, hfix⟩ :=
    PaperFour.Exact.exact_stable_class G C (↑T : Set (Fin G.n)) (↑U : Set (Fin G.n)) hcrit
      hCne (Finset.coe_nonempty.mpr hUne) (Finset.coe_subset.mpr hUT) hdisj
      (within_union_attached_connected (G := G.graph) (B := B) ha hattach) hindep htouch
  refine ⟨f, i, hcol, ?_⟩
  intro v hv
  simpa only [Finset.mem_coe] using hfix v (Finset.mem_coe.mpr hv)

end PaperFour.Bundle

#print axioms PaperFour.Bundle.component_exact
