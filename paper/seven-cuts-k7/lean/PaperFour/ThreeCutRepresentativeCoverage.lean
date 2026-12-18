import PaperFour.CriticalSixFourComponentUpperBound
import PaperFour.SideComponent

namespace PaperFour.ThreeCutRepresentativeCoverage
open C21 C21.Graph Finset
open scoped Classical
theorem three_cut_representative_coverage : ∀ (G : Graph) (T : Finset (Fin G.n)) (r : Fin 3 → Fin G.n), SevenColour.CriticalAt 6 G → KConnected 7 G → T.card = 7 → (∀ i : Fin 3, r i ∉ T) → (∀ i j : Fin 3, i ≠ j → ¬ Within G.graph (fun z => z ∉ T) (r i) (r j)) → let C := fun (i : Fin 3) => (univ : Finset (Fin G.n)).filter (fun x => Within G.graph (fun z => z ∉ T) (r i) x); (∀ x : Fin G.n, x ∉ T ↔ ∃ i : Fin 3, x ∈ C i) ∧ (∀ i j : Fin 3, i ≠ j → G.Separated (C i) (C j)) := by
  classical
  intro G T r hcrit hconn hT hr hsep
  let C : Fin 3 → Finset (Fin G.n) := fun i =>
    univ.filter (fun x => Within G.graph (fun z => z ∉ T) (r i) x)
  change (∀ x : Fin G.n, x ∉ T ↔ ∃ i : Fin 3, x ∈ C i) ∧
    (∀ i j : Fin 3, i ≠ j → G.Separated (C i) (C j))
  have hC (i : Fin 3) (x : Fin G.n) :
      x ∈ C i ↔ Within G.graph (fun z => z ∉ T) (r i) x := by
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro x
    constructor
    · intro hx
      by_contra hnone
      let s : Fin 4 → Fin G.n := fun i =>
        if h : i.val < 3 then r ⟨i.val, h⟩ else x
      have hs (i : Fin 4) : s i ∉ T := by
        by_cases hi : i.val < 3
        · simpa [s, hi] using hr ⟨i.val, hi⟩
        · simpa [s, hi] using hx
      obtain ⟨i, j, hij, p⟩ :=
        PaperFour.CriticalSixFourComponentUpperBound.critical_six_four_component_upper_bound
          G T hcrit hconn hT s hs
      by_cases hi : i.val < 3
      · by_cases hj : j.val < 3
        · simp [s, hi, hj] at p
          have hne : (⟨i.val, hi⟩ : Fin 3) ≠ ⟨j.val, hj⟩ := by
            intro heq
            have hval : i.val = j.val :=
              congrArg (fun k : Fin 3 => k.val) heq
            exact hij (Fin.ext hval)
          exact hsep _ _ hne p
        · simp [s, hi, hj] at p
          exact hnone ⟨⟨i.val, hi⟩, (hC _ _).2 p⟩
      · by_cases hj : j.val < 3
        · simp [s, hi, hj] at p
          exact hnone ⟨⟨j.val, hj⟩, (hC _ _).2 p.reverse⟩
        · have hi4 : i.val < 4 := i.isLt
          have hj4 : j.val < 4 := j.isLt
          exact hij (Fin.ext (by omega))
    · rintro ⟨i, hxi⟩
      exact ((hC i x).1 hxi).finish
  · intro i j hij
    change Disjoint (C i) (C j) ∧
      (∀ a ∈ C i, ∀ b ∈ C j, ¬ G.graph.Adj a b)
    constructor
    · refine Finset.disjoint_left.mpr ?_
      intro x hxi hxj
      have p := (hC i x).1 hxi
      have q := (hC j x).1 hxj
      exact hsep i j hij (p.trans q.reverse)
    · intro a ha b hb e
      have p := (hC i a).1 ha
      have q := (hC j b).1 hb
      exact hsep i j hij ((p.step e q.finish).trans q.reverse)

end PaperFour.ThreeCutRepresentativeCoverage

#print axioms PaperFour.ThreeCutRepresentativeCoverage.three_cut_representative_coverage
