import PaperFour.ElevenMinor

namespace PaperFour.ElevenGraph
open C21 C21.Graph Finset
open scoped Classical
theorem eleven_graph : ∀ (G : Graph) (B : Fin 11 → Finset (Fin G.n)), let inc := fun i : Fin 7 => (⟨i.val, by omega⟩ : Fin 11); let touch := fun i j : Fin 11 => (∃ a ∈ (B i), ∃ b ∈ (B j), G.graph.Adj a b); ((∀ i, (B i).Nonempty) ∧ (∀ i, (∀ u ∈ (B i), ∀ v ∈ (B i), Within G.graph (fun z => z ∈ (B i)) u v)) ∧ (∀ i j, i ≠ j → Disjoint (B i) (B j))) → (∀ i j : Fin 7, i ≠ j → i + 1 ≠ j → j + 1 ≠ i → touch (inc i) (inc j)) → ∃ H : SimpleGraph (Fin 11), C21.IsMinor H G.graph ∧ (∀ i j, Hᶜ.Adj (inc i) (inc j) ↔ i + 1 = j ∨ j + 1 = i) ∧ (∀ i j, i ≠ j → (7 ≤ i.val ∨ 7 ≤ j.val) → touch i j → H.Adj i j) := by
  intro G B inc touch hB htouch
  have inc_injective : Function.Injective inc := by
    intro i j hij
    have hval : (inc i).val = (inc j).val :=
      congrArg (fun x : Fin 11 => x.val) hij
    exact Fin.ext hval
  have inc_lt (i : Fin 7) : (inc i).val < 7 := i.isLt
  have succ_ne : ∀ i : Fin 7, i + 1 ≠ i := by decide
  let R : Fin 11 → Fin 11 → Prop := fun i j =>
    i ≠ j ∧ touch i j ∧
      ∀ a b : Fin 7, inc a = i → inc b = j → a + 1 ≠ b ∧ b + 1 ≠ a
  let H : SimpleGraph (Fin 11) :=
    { Adj := R
      symm := by
        constructor
        intro i j hij
        rcases hij with ⟨hne, ⟨a, ha, b, hb, hab⟩, hsep⟩
        refine ⟨Ne.symm hne, ⟨b, hb, a, ha, hab.symm⟩, ?_⟩
        intro p q hp hq
        obtain ⟨hqp, hpq⟩ := hsep q p hq hp
        exact ⟨hpq, hqp⟩
      loopless := by
        constructor
        intro i hi
        exact hi.1 rfl }
  refine ⟨H, ?_, ?_, ?_⟩
  · apply PaperFour.ElevenMinor.eleven_minor G B hB H
    intro i j hij
    change R i j at hij
    exact hij.2.1
  · intro i j
    have hcompl :
        Hᶜ.Adj (inc i) (inc j) ↔ inc i ≠ inc j ∧ ¬ R (inc i) (inc j) := by
      first
      | rfl
      | change (¬ R (inc i) (inc j) ∧ inc i ≠ inc j) ↔ _
        exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
    rw [hcompl]
    constructor
    · rintro ⟨hne, hn⟩
      by_contra h
      have hij : i + 1 ≠ j := fun e => h (Or.inl e)
      have hji : j + 1 ≠ i := fun e => h (Or.inr e)
      apply hn
      refine ⟨hne, htouch i j (fun e => hne (congrArg inc e)) hij hji, ?_⟩
      intro a b ha hb
      have hai : a = i := inc_injective ha
      have hbj : b = j := inc_injective hb
      rw [hai, hbj]
      exact ⟨hij, hji⟩
    · intro h
      refine ⟨?_, ?_⟩
      · intro e
        have eij : i = j := inc_injective e
        rcases h with hij | hji
        · exact succ_ne i (hij.trans eij.symm)
        · exact succ_ne j (hji.trans eij)
      · intro hadj
        obtain ⟨hij, hji⟩ := hadj.2.2 i j rfl rfl
        exact h.elim hij hji
  · intro i j hne hlarge ht
    change R i j
    refine ⟨hne, ht, ?_⟩
    intro a b ha hb
    have hai := inc_lt a
    have hbj := inc_lt b
    rw [ha] at hai
    rw [hb] at hbj
    rcases hlarge with hi | hj
    · exact (not_lt_of_ge hi hai).elim
    · exact (not_lt_of_ge hj hbj).elim

end PaperFour.ElevenGraph

#print axioms PaperFour.ElevenGraph.eleven_graph
