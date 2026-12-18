import PaperFour.TwoBlockRetainedColour
import PaperFour.CutColourMatching

namespace PaperFour.LinkedDoubleOwnedMatching
open C21 C21.Graph Finset
open scoped Classical
theorem linked_double_owned_matching : ∀ (G : Graph) (T A B X Y : Finset (Fin G.n)) (t : Fin 7 → Fin G.n) (E : Finset (Fin 7 × Fin 7)) (a b c d : Fin 7), SevenColour.CriticalAt 6 G → Function.Injective t → (∀ x, x ∈ T ↔ ∃ i, t i = x) → (∀ i j, (i,j) ∈ E ↔ i < j ∧ ¬ G.graph.Adj (t i) (t j)) → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 2) → [a,b,c,d].Nodup → (a,b) ∈ E → (c,d) ∈ E → Disjoint A (B ∪ T) → X ⊆ A ∪ T → Y ⊆ A ∪ T → Disjoint X Y → X ∩ T = {t a,t b} → Y ∩ T = {t c,t d} → (∀ W ∈ [X,Y], ∀ u ∈ W, ∀ v ∈ W, Within G.graph (fun z => z ∈ W) u v) → ∃ f : Fin G.n → Fin 6, (∀ u ∈ B ∪ T, ∀ v ∈ B ∪ T, G.graph.Adj u v → f u ≠ f v) ∧ let m := E.filter (fun e => f (t e.1) = f (t e.2)); {(a,b),(c,d)} ⊆ m ∧ (m.card = 2 ∨ m.card = 3) ∧ (∀ e ∈ m, ∀ p ∈ m, e ≠ p → Disjoint ({e.1,e.2} : Finset (Fin 7)) {p.1,p.2}) ∧ (∀ i j, i ≠ j → (f (t i) = f (t j) ↔ (i,j) ∈ m ∨ (j,i) ∈ m)) := by
  classical
  intro G T A B X Y t E a b c d hcrit ht hT hE hind hnodup hab hcd
    hA hX hY hXY hXT hYT hconn
  have habData := (hE a b).mp hab
  have hcdData := (hE c d).mp hcd
  have cardTwo {α : Type} [DecidableEq α] (x y : α) (h : x ≠ y) :
      ({x, y} : Finset α).card = 2 := by
    have hx : x ∉ ({y} : Finset α) := by simpa using h
    first
    | exact Finset.card_pair h
    | rw [Finset.card_insert_of_notMem hx, Finset.card_singleton]
    | rw [Finset.card_insert_of_not_mem hx, Finset.card_singleton]
  have indepTwo (p q : Fin G.n) (h : ¬ G.graph.Adj p q) :
      G.graph.IsIndepSet (↑({p, q} : Finset (Fin G.n)) : Set (Fin G.n)) := by
    have hsym : ¬ G.graph.Adj q p := fun e => h e.symm
    intro u hu v hv huv
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with hu | hu <;> rcases hv with hv | hv <;> subst u <;> subst v
    · first | exact (huv rfl).elim | simpa using huv
    · first | exact h | exact h huv | exact ⟨huv, h⟩
    · first | exact hsym | exact hsym huv | exact ⟨huv, hsym⟩
    · first | exact (huv rfl).elim | simpa using huv
  have hXcard : 2 ≤ X.card := by
    have hne : t a ≠ t b := fun h => (ne_of_lt habData.1) (ht h)
    have hsub : ({t a, t b} : Finset (Fin G.n)) ⊆ X := by
      intro v hv
      rw [← hXT] at hv
      exact (Finset.mem_inter.mp hv).1
    calc
      2 = ({t a, t b} : Finset (Fin G.n)).card := (cardTwo _ _ hne).symm
      _ ≤ X.card := Finset.card_le_card hsub
  have hXa : t a ∈ X ∩ T := by rw [hXT]; simp
  have hXb : t b ∈ X ∩ T := by rw [hXT]; simp
  have hYc : t c ∈ Y ∩ T := by rw [hYT]; simp
  have hYd : t d ∈ Y ∩ T := by rw [hYT]; simp
  have hYne : Y.Nonempty := ⟨t c, (Finset.mem_inter.mp hYc).1⟩
  have hblocks : ∀ W ∈ [X, Y],
      (∀ u ∈ W, ∀ v ∈ W, Within G.graph (fun z => z ∈ W) u v) ∧
        G.graph.IsIndepSet (↑(W ∩ T) : Set (Fin G.n)) := by
    intro W hW
    refine ⟨hconn W hW, ?_⟩
    have hcases : W = X ∨ W = Y := by simpa using hW
    rcases hcases with heq | heq
    · rw [heq, hXT]
      exact indepTwo (t a) (t b) habData.2
    · rw [heq, hYT]
      exact indepTwo (t c) (t d) hcdData.2
  obtain ⟨f, hf, hret⟩ :=
    PaperFour.TwoBlockRetainedColour.two_block_retained_colour G T A B X Y
      hcrit hA hX hY hXY hXcard hYne hblocks
  have hfab : f (t a) = f (t b) :=
    (hret X (by simp) (t a) hXa).1 (t b) hXb
  have hfcd : f (t c) = f (t d) :=
    (hret Y (by simp) (t c) hYc).1 (t d) hYd
  have hfT : ∀ u ∈ T, ∀ v ∈ T, G.graph.Adj u v → f u ≠ f v := by
    intro u hu v hv huv
    exact hf u (Finset.mem_union.mpr (Or.inr hu))
      v (Finset.mem_union.mpr (Or.inr hv)) huv
  let m := E.filter (fun e => f (t e.1) = f (t e.2))
  have hm : 1 ≤ m.card ∧ m.card ≤ 3 ∧
      (∀ e ∈ m, ∀ p ∈ m, e ≠ p →
        Disjoint ({e.1, e.2} : Finset (Fin 7)) {p.1, p.2}) ∧
      (∀ i j, i ≠ j → (f (t i) = f (t j) ↔ (i, j) ∈ m ∨ (j, i) ∈ m)) :=
    PaperFour.CutColourMatching.cut_colour_matching G T t E f ht hT hE hind hfT
  have hmab : (a, b) ∈ m := Finset.mem_filter.mpr ⟨hab, hfab⟩
  have hmcd : (c, d) ∈ m := Finset.mem_filter.mpr ⟨hcd, hfcd⟩
  have hsub : ({(a, b), (c, d)} : Finset (Fin 7 × Fin 7)) ⊆ m := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with he | he
    · rw [he]
      exact hmab
    · rw [he]
      exact hmcd
  have hdistinct : (a, b) ≠ (c, d) := by
    intro he
    have hac : a = c := congrArg Prod.fst he
    have hnot : a ∉ [b, c, d] := (List.nodup_cons.mp hnodup).1
    exact hnot (by simp [hac])
  have hlower : 2 ≤ m.card := by
    calc
      2 = ({(a, b), (c, d)} : Finset (Fin 7 × Fin 7)).card :=
        (cardTwo _ _ hdistinct).symm
      _ ≤ m.card := Finset.card_le_card hsub
  have hsize : m.card = 2 ∨ m.card = 3 := by
    by_cases h : m.card = 3
    · exact Or.inr h
    · exact Or.inl (Nat.le_antisymm
        (Nat.le_of_lt_succ (lt_of_le_of_ne hm.2.1 h)) hlower)
  refine ⟨f, hf, ?_⟩
  exact ⟨hsub, hsize, hm.2.2.1, hm.2.2.2⟩

end PaperFour.LinkedDoubleOwnedMatching

#print axioms PaperFour.LinkedDoubleOwnedMatching.linked_double_owned_matching
