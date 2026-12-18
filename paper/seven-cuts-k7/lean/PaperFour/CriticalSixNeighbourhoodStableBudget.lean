import PaperFour.RetainedColourFromOwnedCutPartition

namespace PaperFour.CriticalSixNeighbourhoodStableBudget
open C21 C21.Graph Finset
open scoped Classical
theorem critical_six_neighbourhood_stable_budget : ∀ (G : Graph) (v : Fin G.n) (S : Finset (Fin G.n)), SevenColour.CriticalAt 6 G → S ⊆ G.neighbours v → G.graph.IsIndepSet (↑S : Set (Fin G.n)) → S.card + 5 ≤ G.deg v := by
  classical
  intro G v S hcrit hS hind
  by_contra hbudget
  have hN (x : Fin G.n) : x ∈ G.neighbours v ↔ G.graph.Adj v x := by
    first
    | rfl
    | simp [C21.Graph.neighbours]
      done
    | exact?
  have hvN : v ∉ G.neighbours v := by
    intro hv
    have hadj := (hN v).mp hv
    first
    | exact hadj.ne rfl
    | exact G.graph.loopless.irrefl v hadj
    | simpa using hadj
    | exact?
  have hvS : v ∉ S := fun hv => hvN (hS hv)
  obtain ⟨a, ha⟩ : ∃ a : Fin G.n, S.Nonempty → a ∈ S := by
    by_cases hs : S.Nonempty
    · obtain ⟨a, ha⟩ := hs
      exact ⟨a, fun _ => ha⟩
    · exact ⟨v, fun h => (hs h).elim⟩
  let B : Finset (Fin G.n) := Finset.univ.erase v \ S
  let R : Finset (Fin G.n) := S.filter (fun x => x = a)
  have hR (i : Fin G.n) (hi : i ∈ R) : i ∈ S ∧ i = a :=
    Finset.mem_filter.mp hi
  have hrep (x : Fin G.n) (hx : x ∈ S) : a ∈ R :=
    Finset.mem_filter.mpr ⟨ha ⟨x, hx⟩, rfl⟩
  have hB (x : Fin G.n) : x ∈ B ∪ S ↔ x ≠ v := by
    constructor
    · intro hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hx).1).1
      · intro he
        rw [he] at hx
        exact hvS hx
    · intro hx
      by_cases hs : x ∈ S
      · exact Finset.mem_union.mpr (Or.inr hs)
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr
          ⟨Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩, hs⟩))
  have hAB : Disjoint ({v} : Finset (Fin G.n)) (B ∪ S) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (hB x).mp hy (Finset.mem_singleton.mp hx)
  have hBS : Disjoint B S := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Finset.mem_sdiff.mp hx).2 hy
  have hpath (x : Fin G.n) (hx : x ∈ insert v S) :
      Within G.graph (fun z => z ∈ insert v S) v x := by
    have hv : v ∈ insert v S := Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp hx with he | hs
    · rw [he]
      exact Within.refl hv
    · exact Within.step (Within.refl hv) ((hN x).mp (hS hs)) hx
  obtain ⟨f, hf, hsame, _⟩ :=
    PaperFour.RetainedColourFromOwnedCutPartition.retained_colour_from_owned_cut_partition
      G {v} B S R (fun _ => a) (fun _ => insert v S)
      hcrit hAB hBS ⟨v, Finset.mem_singleton.mpr rfl⟩
      (fun {i} hi => (hR i hi).1) hrep (fun i hi => (hR i hi).2.symm)
      (by
        intro i hi
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with he | hs
          · exact Finset.mem_union.mpr (Or.inl (Finset.mem_singleton.mpr he))
          · exact Finset.mem_union.mpr (Or.inr hs)
        · intro x hx
          exact ⟨fun _ => (hR i hi).2.symm, fun _ => Finset.mem_insert_of_mem hx⟩
        · intro x hx y hy
          exact (hpath x hx).reverse.trans (hpath y hy)
        · have he : insert v S ∩ S = S := by
            apply Finset.ext
            intro x
            simp only [Finset.mem_inter, Finset.mem_insert]
            exact ⟨fun h => h.2, fun hx => ⟨Or.inr hx, hx⟩⟩
          change G.graph.IsIndepSet (↑(insert v S ∩ S) : Set (Fin G.n))
          simpa only [he] using hind)
      (by
        intro i hi j hj hij
        exact (hij ((hR i hi).2.trans (hR j hj).2.symm)).elim)
  let D : Finset (Fin G.n) := (G.neighbours v \ S) ∪ R
  have hRcard : R.card ≤ 1 := by
    have hsub : R ⊆ ({a} : Finset (Fin G.n)) :=
      fun {i} hi => Finset.mem_singleton.mpr (hR i hi).2
    simpa using Finset.card_le_card hsub
  have hdiff : (G.neighbours v \ S).card = (G.neighbours v).card - S.card := by
    first
    | exact Finset.card_sdiff_of_subset hS
    | exact?
  have hdeg : (G.neighbours v).card = G.deg v := by
    first
    | rfl
    | exact?
  have hDcard : D.card ≤ (G.neighbours v \ S).card + R.card := by
    change ((G.neighbours v \ S) ∪ R).card ≤ _
    first
    | exact Finset.card_union_le _ _
    | exact Finset.card_union_le
  have hfive : D.card ≤ 5 := by omega
  have hused (x : Fin G.n) (hx : x ∈ G.neighbours v) : f x ∈ D.image f := by
    by_cases hs : x ∈ S
    · exact Finset.mem_image.mpr
        ⟨a, Finset.mem_union.mpr (Or.inr (hrep x hs)), hsame a (ha ⟨x, hs⟩) x hs rfl⟩
    · exact Finset.mem_image.mpr
        ⟨x, Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hx, hs⟩)), rfl⟩
  have himage : (D.image f).card ≤ 5 := by
    apply le_trans _ hfive
    first
    | exact Finset.card_image_le
    | exact Finset.card_image_le _ _
  obtain ⟨c, hc⟩ : ∃ c : Fin 6, c ∉ D.image f := by
    by_contra hn
    have hsub : (Finset.univ : Finset (Fin 6)) ⊆ D.image f := by
      intro i _
      by_contra hi
      exact hn ⟨i, hi⟩
    have hcard := Finset.card_le_card hsub
    simp at hcard
    omega
  have hfresh (x : Fin G.n) (hx : x ∈ G.neighbours v) : c ≠ f x := by
    intro he
    apply hc
    rw [he]
    exact hused x hx
  let g : Fin G.n → Fin 6 := fun x => if x = v then c else f x
  have hproper (x y : Fin G.n) (hxy : G.graph.Adj x y) : g x ≠ g y := by
    by_cases hx : x = v
    · have hyN : y ∈ G.neighbours v :=
        (hN y).mpr (by simpa only [hx] using hxy)
      have hy : y ≠ v := by
        intro he
        rw [he] at hyN
        exact hvN hyN
      simpa [g, hx, hy] using hfresh y hyN
    · by_cases hy : y = v
      · have hxN : x ∈ G.neighbours v :=
          (hN x).mpr (by simpa only [hy] using hxy.symm)
        simpa [g, hx, hy] using (hfresh x hxN).symm
      · simpa [g, hx, hy] using hf x ((hB x).mpr hx) y ((hB y).mpr hy) hxy
  have hcol : G.graph.Colorable 6 := by
    refine ⟨⟨g, ?_⟩⟩
    intro x y hxy
    exact hproper x y hxy
  have hp := (C21.Graph.critical_iff_paper2 G).mp ((SevenColour.six_critical G).mp hcrit)
  first
  | exact hp.1 hcol
  | exact hp.2 hcol
  | cases hp
    contradiction
  | have hnot : ¬ G.graph.Colorable 6 := by
      unfold Paper2.MinorMinimalNonSixColourable at hp
      first
      | exact hp.1
      | exact hp.2
      | tauto
    exact hnot hcol
  | exact?

end PaperFour.CriticalSixNeighbourhoodStableBudget

#print axioms PaperFour.CriticalSixNeighbourhoodStableBudget.critical_six_neighbourhood_stable_budget
