import Section6Pilot.Family
import PaperFour.AnyExact
import PaperFour.SmallCutOrder

/-! Basic FamilySAT clauses for a seven-cut. Contraction through one
opposite component suffices, even for disconnected shores. -/
namespace Section6Pilot.Family
open C21 C21.Graph Finset
open scoped Classical

variable {G : Graph} {T A B : Finset (Fin G.n)}
  (t : Fin 7 ≃ ↥T) (crit : SevenColour.CriticalAt 6 G) (sep : G.Separated A B)
  (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B) (ha : A.Nonempty) (hb : B.Nonempty)

include crit sep cut ha hb in
theorem exact_block (s : Finset (Fin 7)) (hne : s.Nonempty)
    (stable : ∀ i ∈ s, ∀ j ∈ s, ¬ G.graph.Adj (t i) (t j)) :
    ∃ p ∈ family G t A, s ∈ p := by
  obtain ⟨b, hB⟩ := hb
  have hbt : b ∉ T := fun ht => ((cut b).mp ht).2 hB
  have hc : PaperFour.Cut G T := by
    refine ⟨A, ha, disjoint_left.mpr (fun x hx ht => ((cut x).mp ht).1 hx),
      ?_, b, fun h => disjoint_left.mp sep.1 h hB, hbt⟩
    intro x hx
    obtain ⟨hxa, y, hy, e⟩ := PaperFour.Bundle.boundary_mem_iff.mp hx
    exact (cut x).mpr ⟨hxa, fun h => sep.2 y hy x h e⟩
  have hc7 : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have hmin := PaperFour.Bundle.cut_minimal G T
    (PaperFour.SmallCutOrder.cut_connected G T crit hc) hc7
  let U := s.image (fun i => (t i).val)
  have hu : U ⊆ T := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact (t i).property
  have hi : G.graph.IsIndepSet (↑U : Set (Fin G.n)) := by
    intro x hx y hy _
    obtain ⟨i, h, rfl⟩ := mem_image.mp hx
    obtain ⟨j, k, rfl⟩ := mem_image.mp hy
    exact stable i h j k
  obtain ⟨f, c, hf, he⟩ := PaperFour.AnyExact.exact_for_palette G 6 T U crit hc hmin
    hu (hne.image _) hi b hbt
  have stay : ∀ x, Within G.graph (fun v => v ∉ T) b x → x ∈ B := by
    intro x h
    induction h with
    | refl => exact hB
    | @step y z _ e hz ih =>
      by_contra hzb
      exact hz ((cut z).mpr ⟨fun hza => sep.2 z hza y ih e.symm, hzb⟩)
  have avoid : ∀ x ∈ A ∪ T, ¬ Within G.graph (fun v => v ∉ T) b x := by
    intro x hx r
    exact (mem_union.mp hx).elim (fun h => disjoint_left.mp sep.1 h (stay x r))
      (fun h => ((cut x).mp h).2 (stay x r))
  have hciff : ∀ i, f (t i) = c ↔ i ∈ s := by
    intro i
    rw [he _ (t i).property]
    constructor
    · intro h
      obtain ⟨j, hj, hij⟩ := mem_image.mp h
      exact t.injective (Subtype.ext hij) ▸ hj
    · exact fun h => mem_image_of_mem _ h
  obtain ⟨i, h⟩ := hne
  refine ⟨_, ⟨f, fun x hx y hy => hf x (avoid x hx) y (avoid y hy), rfl⟩,
    mem_image.mpr ⟨c, mem_image.mpr ⟨i, mem_univ _, (hciff i).mpr h⟩, ?_⟩⟩
  ext j
  simp [hciff]

theorem card_with_block {w : Fin 7 → Fin 6} {s : Finset (Fin 7)}
    (hs : s ∈ blocks w) : (blocks w).card + s.card ≤ 8 := by
  obtain ⟨c, _, rfl⟩ := mem_image.mp hs
  let u := univ.filter fun i => w i = c
  have sub : univ.image w ⊆ insert c ((univ \ u).image w) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    by_cases h : w i = c
    · exact mem_insert.mpr (.inl h)
    · exact mem_insert.mpr (.inr (mem_image_of_mem _ (mem_sdiff.mpr
        ⟨hi, fun he => h (mem_filter.mp he).2⟩)))
  have h₁ : (blocks w).card ≤ (univ \ u).card + 1 :=
    card_image_le.trans ((card_le_card sub).trans
      ((card_insert_le ..).trans (Nat.add_le_add_right card_image_le _)))
  have h₂ : (univ \ u).card + u.card = 7 := by
    simpa using card_sdiff_add_card_eq_card (subset_univ u)
  change (blocks w).card + u.card ≤ 8
  omega

include crit sep cut ha hb in
theorem at_most_five (s : Finset (Fin 7)) (hs : 3 ≤ s.card)
    (stable : ∀ i ∈ s, ∀ j ∈ s, ¬ G.graph.Adj (t i) (t j)) :
    ∃ p ∈ family G t A, p.card ≤ 5 := by
  obtain ⟨p, hp, h⟩ := exact_block t crit sep cut ha hb s (card_pos.mp (by omega)) stable
  refine ⟨p, hp, ?_⟩
  obtain ⟨f, _, rfl⟩ := hp
  have := card_with_block h
  omega

#print axioms exact_block
#print axioms at_most_five
end Section6Pilot.Family
