module

public import Paper2.HighTangle.LowContact
import Mathlib.Data.Set.Card.Arithmetic

@[expose] public section

namespace Paper2.HighTangle

open SimpleGraph Set

variable {V : Type} [Finite V] {G : SimpleGraph V}

private theorem few_contacts_one_side {D L R : Set V} (hd : Disjoint L R)
    (h : (boundary G D ∩ (L ∪ R)).ncard ≤ 3) :
    (boundary G D ∩ L).ncard ≤ 1 ∨ (boundary G D ∩ R).ncard ≤ 1 := by
  have hu := ncard_union_eq (hd.mono inter_subset_right inter_subset_right :
    Disjoint (boundary G D ∩ L) (boundary G D ∩ R))
  have hb := ncard_le_ncard
    (show
      (boundary G D ∩ L) ∪ (boundary G D ∩ R) ⊆ boundary G D ∩ (L ∪ R) from by
        rintro _ (⟨hb, hl⟩ | ⟨hb, hr⟩)
        · exact ⟨hb, Or.inl hl⟩
        · exact ⟨hb, Or.inr hr⟩)
  omega

/-- The majority-side replacement in the marked contraction of Lemma 2.1.
A deleted block can be replaced by at most one vertex, while protected
surviving vertices stay on their original sides. -/
theorem small_contact_blocks_do_not_separate_relative {k : ℕ} {I : Type} [Fintype I]
    (hc : IsKConnected k G) (hm : Fintype.card I < k)
    (L R : Set V) (D : I → Set V) (marked : I → Prop)
    (hcover : L ∪ R ∪ ⋃ i, D i = univ)
    (hLR : Disjoint L R) (hL : ∀ i, Disjoint L (D i)) (hR : ∀ i, Disjoint R (D i))
    (hDD : Pairwise fun i j => Disjoint (D i) (D j))
    (hLRadj : ∀ l ∈ L, ∀ r ∈ R, ¬ G.Adj l r)
    (hDsize : ∀ i, ¬ marked i → (D i).ncard ≤ 1)
    (hcontact : ∀ i, marked i → (boundary G (D i) ∩ (L ∪ R)).ncard ≤ 3)
    (hmarkadj : ∀ i j, marked i → marked j → i ≠ j →
      ∀ u ∈ D i, ∀ v ∈ D j, ¬ G.Adj u v)
    (l r : V) (hl : l ∈ L) (hr : r ∈ R)
    (hprotect : ∀ i, marked i → l ∉ boundary G (D i) ∧ r ∉ boundary G (D i)) :
    False := by
  classical
  let goesLeft (i : I) := (boundary G (D i) ∩ R).ncard ≤ 1
  let L' := ⋃ i : I, if marked i ∧ goesLeft i then D i else ∅
  let R' := ⋃ i : I, if marked i ∧ ¬ goesLeft i then D i else ∅
  let cutAt (i : I) : Set V :=
    if marked i then
      if goesLeft i then boundary G (D i) ∩ R else boundary G (D i) ∩ L
    else D i
  let cut := ⋃ i, cutAt i
  have hcutAt (i : I) : (cutAt i).ncard ≤ 1 := by
    by_cases hp : marked i
    · by_cases hleft : goesLeft i
      · simp only [cutAt, hp, hleft, ite_true]
        exact hleft
      · simpa [cutAt, hp, hleft] using (few_contacts_one_side hLR (hcontact i hp)).resolve_right hleft
    · simpa [cutAt, hp] using hDsize i hp
  have hcZ : cut.ncard ≤ Fintype.card I := by
    calc
      _ ≤ ∑ i, (cutAt i).ncard := ncard_iUnion_le_of_fintype _
      _ ≤ ∑ _ : I, 1 := Finset.sum_le_sum fun i _ => hcutAt i
      _ = _ := by simp
  have hkeep {v : V} (hv : v ∈ L ∨ v ∈ R)
      (hvb : ∀ i, marked i → v ∉ boundary G (D i)) : v ∉ cut := by
    intro hvz
    obtain ⟨i, hi⟩ := mem_iUnion.1 hvz
    by_cases hp : marked i
    · by_cases hleft : goesLeft i
      · have hi' : v ∈ boundary G (D i) ∩ R := by simpa [cutAt, hp, hleft] using hi
        exact hvb i hp hi'.1
      · have hi' : v ∈ boundary G (D i) ∩ L := by simpa [cutAt, hp, hleft] using hi
        exact hvb i hp hi'.1
    · have hi' : v ∈ D i := by simpa [cutAt, hp] using hi
      exact hv.elim (fun hv => disjoint_left.1 (hL i) hv hi') (fun hv => disjoint_left.1 (hR i) hv hi')
  let A := (L ∪ L') \ cut
  let B := (R ∪ R') \ cut
  have hlA : l ∈ A := ⟨Or.inl hl, hkeep (Or.inl hl) (fun i hp => (hprotect i hp).1)⟩
  have hrB : r ∈ B := ⟨Or.inl hr, hkeep (Or.inr hr) (fun i hp => (hprotect i hp).2)⟩
  have hlift {v : V} (hv : v ∈ L') : ∃ i, marked i ∧ goesLeft i ∧ v ∈ D i := by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hv
    by_cases hp : marked i ∧ goesLeft i
    · exact ⟨i, hp.1, hp.2, by simpa [hp] using hi⟩
    · simp [hp] at hi
  have hright {v : V} (hv : v ∈ R') : ∃ i, marked i ∧ ¬ goesLeft i ∧ v ∈ D i := by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hv
    by_cases hp : marked i ∧ ¬ goesLeft i
    · exact ⟨i, hp.1, hp.2, by simpa [hp] using hi⟩
    · simp [hp] at hi
  have hdAB : Disjoint A B := by
    refine Set.disjoint_left.2 ?_
    rintro v ⟨hvl | hvl, _⟩ ⟨hvr | hvr, _⟩
    · exact disjoint_left.1 hLR hvl hvr
    · obtain ⟨j, _, _, hj⟩ := hright hvr
      exact disjoint_left.1 (hL j) hvl hj
    · obtain ⟨i, _, _, hi⟩ := hlift hvl
      exact disjoint_left.1 (hR i) hvr hi
    · obtain ⟨i, _, hli, hi⟩ := hlift hvl
      obtain ⟨j, _, hrj, hj⟩ := hright hvr
      have hne : i ≠ j := fun he => hrj (he ▸ hli)
      exact disjoint_left.1 (hDD hne) hi hj
  have heAB : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := by
    rintro a ⟨ha | ha, haz⟩ b ⟨hb | hb, hbz⟩ hab
    · exact hLRadj a ha b hb hab
    · obtain ⟨j, hj, hrj, hbj⟩ := hright hb
      have hboundary : a ∈ boundary G (D j) :=
        ⟨fun he => disjoint_left.1 (hL j) ha he, b, hbj, hab⟩
      exact haz (mem_iUnion.2 ⟨j, by simpa [cutAt, hj, hrj] using
        (show a ∈ boundary G (D j) ∩ L from ⟨hboundary, ha⟩)⟩)
    · obtain ⟨i, hi, hli, hai⟩ := hlift ha
      have hboundary : b ∈ boundary G (D i) :=
        ⟨fun he => disjoint_left.1 (hR i) hb he, a, hai, hab.symm⟩
      exact hbz (mem_iUnion.2 ⟨i, by simpa [cutAt, hi, hli] using
        (show b ∈ boundary G (D i) ∩ R from ⟨hboundary, hb⟩)⟩)
    · obtain ⟨i, hi, hli, hai⟩ := hlift ha
      obtain ⟨j, hj, hrj, hbj⟩ := hright hb
      exact hmarkadj i j hi hj (fun he => hrj (he ▸ hli)) a hai b hbj hab
  have hsep : (A ∪ B)ᶜ ⊆ cut := by
    intro v hv
    by_contra hc'
    have hcv : v ∈ (L ∪ R) ∪ ⋃ i, D i := hcover ▸ mem_univ v
    rcases hcv with (hvl | hvr) | hd
    · exact hv (Or.inl ⟨Or.inl hvl, hc'⟩)
    · exact hv (Or.inr ⟨Or.inl hvr, hc'⟩)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hd
      by_cases hp : marked i
      · by_cases hs : goesLeft i
        · exact hv (Or.inl ⟨Or.inr (mem_iUnion.2 ⟨i, by simpa [hp, hs] using hi⟩), hc'⟩)
        · exact hv (Or.inr ⟨Or.inr (mem_iUnion.2 ⟨i, by simpa [hp, hs] using hi⟩), hc'⟩)
      · exact hc' (mem_iUnion.2 ⟨i, by simpa [cutAt, hp] using hi⟩)
  exact hm.not_ge ((hc.2 A B ⟨l, hlA⟩ ⟨r, hrB⟩ hdAB heAB).trans
    ((ncard_le_ncard hsep).trans hcZ))

/-- Majority-side replacement when the full external neighbourhood of each
marked block has at most three vertices. -/
theorem small_contact_blocks_do_not_separate {k m : ℕ} (hc : IsKConnected k G) (hm : m < k)
    (L R : Set V) (D : Fin m → Set V) (marked : Fin m → Prop)
    (hcover : L ∪ R ∪ ⋃ i, D i = univ)
    (hLR : Disjoint L R) (hL : ∀ i, Disjoint L (D i)) (hR : ∀ i, Disjoint R (D i))
    (hDD : Pairwise fun i j => Disjoint (D i) (D j))
    (hLRadj : ∀ l ∈ L, ∀ r ∈ R, ¬ G.Adj l r)
    (hDsize : ∀ i, ¬ marked i → (D i).ncard ≤ 1)
    (hcontact : ∀ i, marked i → (boundary G (D i)).ncard ≤ 3)
    (hmarkadj : ∀ i j, marked i → marked j → i ≠ j →
      ∀ u ∈ D i, ∀ v ∈ D j, ¬ G.Adj u v)
    (l r : V) (hl : l ∈ L) (hr : r ∈ R)
    (hprotect : ∀ i, marked i → l ∉ boundary G (D i) ∧ r ∉ boundary G (D i)) :
    False := by
  apply small_contact_blocks_do_not_separate_relative hc (by simpa using hm) L R D marked
    hcover hLR hL hR hDD hLRadj hDsize _ hmarkadj l r hl hr hprotect
  exact fun i hi => (ncard_le_ncard inter_subset_left).trans (hcontact i hi)

end Paper2.HighTangle
