import Section6Pilot.BasicExact
import Section6Pilot.BasicSplit

/-! The simultaneous spare rule. Collapse each assigned spare name onto its
partner name, fixing all terminal colours. Connected sets with constant
collapsed label contract together, in a single proper minor. -/
namespace Section6Pilot.Family
open C21 C21.Graph Finset
open scoped Classical

private theorem assign {w : Fin 7 → Fin 6} {chosen : Finset (Finset (Fin 7))}
    (budget : chosen.card ≤ 6 - (blocks w).card) (c : ↥chosen → Fin 6) :
    ∃ (d : ↥chosen → Fin 6) (L : Fin 6 → Fin 6),
      (∀ i, L (w i) = w i) ∧ (∀ s i, w i ≠ d s) ∧ ∀ s, L (d s) = c s := by
  let spare := univ \ univ.image w
  have h : Fintype.card ↥chosen ≤ Fintype.card ↥spare := by
    rw [blocks_card] at budget
    rw [Fintype.card_coe, Fintype.card_coe]
    unfold spare
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    exact budget
  let e := (Fintype.equivFin ↥chosen).toEmbedding.trans
    ((Fin.castLEEmb h).trans (Fintype.equivFin ↥spare).symm.toEmbedding)
  let d := fun s => (e s).val
  have inj : Function.Injective d := fun _ _ eq => e.injective (Subtype.ext eq)
  have fresh : ∀ s i, w i ≠ d s := by
    intro s i eq
    exact (mem_sdiff.mp (e s).property).2 (mem_image.mpr ⟨i, mem_univ _, eq⟩)
  let L := fun a => if h : ∃ s, d s = a then c h.choose else a
  refine ⟨d, L, ?_, fresh, ?_⟩
  · intro i
    exact dite_eq_right (fun ⟨s, hs⟩ => fresh s i hs.symm)
  · intro s
    have hd : ∃ z, d z = d s := ⟨s, rfl⟩
    exact (dite_eq_left hd).trans (congrArg c (inj hd.choose_spec))

variable {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}

/-- Every request, not just the maximal ones in rules.py. The split
alternative may only use a chosen block. In the other alternative a
single opposite-family entry witnesses all requested equalities. -/
theorem simultaneous_spare (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : A.Nonempty) (hb : B.Nonempty)
    {p chosen : Finset (Finset (Fin 7))} (hp : p ∈ family G t A)
    (sub : chosen ⊆ p) (rep : ∀ s ∈ chosen, 2 ≤ s.card)
    (budget : chosen.card ≤ 6 - p.card) :
    (∃ s ∈ chosen, CanSplit G t A p s) ∨
    ∃ q ∈ family G t B, ∀ s ∈ chosen, ∃ b ∈ q, s ⊆ b := by
  by_cases hn : chosen.Nonempty
  swap
  · have rev : G.Separated B A :=
      ⟨sep.1.symm, fun x hx y hy e => sep.2 y hy x hx e.symm⟩
    obtain ⟨q, hq, _⟩ := exact_block t crit rev (fun x => (cut x).trans and_comm) hb ha
      {0} (singleton_nonempty _) (by simp)
    exact .inr ⟨q, hq, fun s hs => (hn ⟨s, hs⟩).elim⟩
  obtain ⟨f, hf, rfl⟩ := hp
  let w := fun i => f (t i)
  apply or_iff_not_imp_left.mpr
  intro no
  have classes : ∀ s : ↥chosen, ∃ a, fibre w a = s.val := by
    intro s
    obtain ⟨a, _, h⟩ := mem_image.mp (sub s.property)
    exact ⟨a, h⟩
  choose c hc using classes
  obtain ⟨d, L, fixed, fresh, pair⟩ := assign budget c
  let X : Set (Fin G.n) := ↑(A ∪ T)
  let Y : Set (Fin G.n) := ↑(B ∪ T)
  let label := fun x => L (f x)
  have hfix : ∀ x ∈ T, label x = f x := by
    intro x hx
    obtain ⟨i, hi⟩ := t.surjective ⟨x, hx⟩
    simpa only [w, hi, label] using fixed i
  have ht : ∀ x ∈ X ∩ Y, x ∈ T := by
    intro x hx
    rcases mem_union.mp hx.1 with h | h
    · exact (mem_union.mp hx.2).resolve_left (disjoint_left.mp sep.1 h)
    exact h
  have overlap : ∀ x ∈ X ∩ Y, ∀ y ∈ X ∩ Y, G.graph.Adj x y → label x ≠ label y := by
    intro x hx y hy e
    rw [hfix x (ht x hx), hfix y (ht y hy)]
    exact hf x hx.1 y hy.1 e
  have ne (s : ↥chosen) : s.val.Nonempty :=
    card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (rep _ s.property))
  let a := fun s : ↥chosen => (t (s.val.min' (ne s))).val
  let P := fun s x => x ∈ X ∧ (f x = c s ∨ f x = d s)
  let C := fun s => {x | Within G.graph (P s) (a s) x}
  have terminal (s : ↥chosen) (i) (hi : i ∈ s.val) : (t i).val ∈ C s :=
    unsplit_within hf (fresh s) (ne s) (hc s)
      (fun h => no ⟨s.val, s.property, h⟩) i hi
  have ends (s) (x) (hx : x ∈ C s) : P s x := by
    change Within _ _ _ _ at hx
    cases hx <;> assumption
  have cx (s) : C s ⊆ X := fun x hx => (ends s x hx).1
  have conn (s : ↥chosen) : (G.graph.induce (C s)).Connected := by
    have root : P s (a s) := ends s _ (terminal s _ (min'_mem _ _))
    let v : ↥(C s) := ⟨a s, Within.refl root⟩
    have reach (x : ↥(C s)) : (G.graph.induce (C s)).Reachable v x :=
      PaperFour.Bundle.within_component_reachable root x.property
    exact @SimpleGraph.Connected.mk _ _ (fun x y => (reach x).symm.trans (reach y)) ⟨v⟩
  have const (s) (x) (hx : x ∈ C s) : label x = c s := by
    rcases (ends s x hx).2 with h | h
    · have hcol : w (s.val.min' (ne s)) = c s :=
        mem_fibre.mp (by rw [hc s]; exact min'_mem _ _)
      exact (congrArg L h).trans (by rw [← hcol, fixed])
    · exact (congrArg L h).trans (pair s)
  have same (s) : ∀ x ∈ C s, ∀ y ∈ C s, label x = label y :=
    fun x hx y hy => (const s x hx).trans (const s y hy).symm
  obtain ⟨u, hu⟩ := hn
  let z : ↥chosen := ⟨u, hu⟩
  obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp (rep u hu)
  have two : ∃ x ∈ C z, ∃ y ∈ C z, x ≠ y :=
    ⟨_, terminal z i hi, _, terminal z j hj, fun h => hij (t.injective (Subtype.ext h))⟩
  obtain ⟨g, contract, _, proper⟩ := PaperFour.Labels.colour_labels G 6 crit
    (Fin 6) label X Y (C z) (cx z) (conn z) two (same z) overlap
  refine ⟨_, ⟨g, proper, rfl⟩, ?_⟩
  intro s hs
  let r : ↥chosen := ⟨s, hs⟩
  obtain ⟨k, hk⟩ := ne r
  refine ⟨_, fibre_mem (w := fun l => g (t l)) (c := g (t k))
    ⟨k, mem_fibre.mpr rfl⟩, ?_⟩
  intro l hl
  exact mem_fibre.mpr (contract (C r) (cx r) (conn r) (same r)
    _ (terminal r l hl) _ (terminal r k hk))

/-- FamilySAT.spare in the form used by the clause: any repeated block
may supply the split, while the support tests all pairs in chosen blocks. -/
theorem spare_clause (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : A.Nonempty) (hb : B.Nonempty)
    {p chosen : Finset (Finset (Fin 7))} (hp : p ∈ family G t A)
    (sub : chosen ⊆ p.filter fun s => 2 ≤ s.card)
    (budget : chosen.card ≤ 6 - p.card) :
    (∃ s ∈ p, 2 ≤ s.card ∧ CanSplit G t A p s) ∨
    ∃ q ∈ family G t B, ∀ s ∈ chosen, ∀ i ∈ s, ∀ j ∈ s,
      ∃ b ∈ q, i ∈ b ∧ j ∈ b := by
  have h := fun {s} (hs : s ∈ chosen) => mem_filter.mp (sub hs)
  rcases simultaneous_spare crit sep cut ha hb hp (fun _ hs => (h hs).1)
      (fun _ hs => (h hs).2) budget with ⟨s, hs, sp⟩ | ⟨q, hq, cover⟩
  · exact .inl ⟨s, (h hs).1, (h hs).2, sp⟩
  refine .inr ⟨q, hq, ?_⟩
  intro s hs i hi j hj
  obtain ⟨b, hbq, inc⟩ := cover s hs
  exact ⟨b, hbq, inc hi, inc hj⟩

#print axioms simultaneous_spare
#print axioms spare_clause
end Section6Pilot.Family
