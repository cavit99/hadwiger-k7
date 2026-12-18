import PaperFour.HeptMergeConnected
import PaperFour.HeptMergeExtras
import PaperFour.HeptMergeContacts
import PaperFour.ElevenHost

namespace PaperFour.HeptMerge
open C21 C21.Graph Finset
open scoped Classical
theorem hept_merge_terminal_contacts (G : Graph) (t : Fin 7 → Fin G.n)
    (M : Fin 7 → Finset (Fin G.n)) (ht : Function.Injective t)
    (hm : ∀ i, t i ∈ M i)
    (hc : ∀ i j, G.graphᶜ.Adj (t i) (t j) ↔ i + 1 = j ∨ j + 1 = i) :
    (∀ i j, G.graph.Adj (t i) (t j) ↔ i ≠ j ∧ i + 1 ≠ j ∧ j + 1 ≠ i) ∧
    (∀ i j, i ≠ j → i + 1 ≠ j → j + 1 ≠ i →
      ∃ a ∈ M i, ∃ b ∈ M j, G.graph.Adj a b) := by
  have ha (i j : Fin 7) :
      G.graph.Adj (t i) (t j) ↔ i ≠ j ∧ i + 1 ≠ j ∧ j + 1 ≠ i := by
    constructor
    · intro h
      have hnot : ¬ (i + 1 = j ∨ j + 1 = i) := by
        intro hcycle
        have hn := (hc i j).2 hcycle
        change t i ≠ t j ∧ ¬ G.graph.Adj (t i) (t j) at hn
        exact hn.2 h
      exact ⟨fun e => h.ne (congrArg t e),
        fun e => hnot (Or.inl e), fun e => hnot (Or.inr e)⟩
    · rintro ⟨hne, hij, hji⟩
      by_contra hn
      have hcompl : G.graphᶜ.Adj (t i) (t j) := by
        change t i ≠ t j ∧ ¬ G.graph.Adj (t i) (t j)
        exact ⟨fun e => hne (ht e), hn⟩
      exact ((hc i j).1 hcompl).elim hij hji
  refine ⟨ha, ?_⟩
  intro i j hne hij hji
  exact ⟨t i, hm i, t j, hm j, (ha i j).2 ⟨hne, hij, hji⟩⟩
theorem hept_merge : ∀ (G : Graph) (t : Fin 7 → Fin G.n) (A B W : Finset (Fin G.n)) (P Q : Fin 7 → Finset (Fin G.n)) (X Y Z R : Finset (Fin G.n)), Function.Injective t → Disjoint A B → (∀ i, t i ∉ A ∧ t i ∉ B) → let side := fun (A : Finset (Fin G.n)) (M : Fin 7 → Finset (Fin G.n)) (X Y : Finset (Fin G.n)) => (∀ i, t i ∈ M i ∧ M i ⊆ insert (t i) A ∧ (t i ∈ W → M i = {t i})) ∧ (∀ i j, i ≠ j → Disjoint (M i) (M j)) ∧ (∀ i, (∀ u ∈ (M i), ∀ v ∈ (M i), Within G.graph (fun z => z ∈ (M i)) u v)) ∧ X ⊆ A ∧ Y ⊆ A ∧ X.Nonempty ∧ Y.Nonempty ∧ Disjoint X Y ∧ (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧ (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ Y) u v) ∧ (∃ a ∈ X, ∃ b ∈ Y, G.graph.Adj a b) ∧ (∀ i, Disjoint (M i) X ∧ Disjoint (M i) Y) ∧ (∀ i, (∃ a ∈ (M i), ∃ b ∈ X, G.graph.Adj a b) ∨ (∃ a ∈ (M i), ∃ b ∈ Y, G.graph.Adj a b)) ∧ (∀ i, t i ∉ W → (∃ a ∈ (M i), ∃ b ∈ X, G.graph.Adj a b) ∧ (∃ a ∈ (M i), ∃ b ∈ Y, G.graph.Adj a b)); side A P X Y → side B Q Z R → let M := fun i => P i ∪ Q i; (∀ i j, G.graphᶜ.Adj (t i) (t j) ↔ i + 1 = j ∨ j + 1 = i) → (∀ i, t i ∈ W ↔ i ∈ ([2,3,5,6] : List (Fin 7))) → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  intro G t A B W P Q X Y Z R ht hAB hout
  dsimp only
  intro hP hQ hc hW
  let M : Fin 7 → Finset (Fin G.n) := fun i => P i ∪ Q i
  have hmerged := PaperFour.HeptMergeConnected.hept_merge_connected
    G t A B W P Q X Y Z R ht hAB hout hP hQ
  have hmem : ∀ i, t i ∈ M i := hmerged.1
  have hnonempty : ∀ i, (M i).Nonempty := fun i => ⟨t i, hmem i⟩
  have hconn := hmerged.2.1
  have hdisj := hmerged.2.2
  have hextras := PaperFour.HeptMergeExtras.hept_merge_extras
    G t A B W P Q X Y Z R ht hAB hout hP hQ
  have hcontacts := PaperFour.HeptMergeContacts.hept_merge_contacts
    G t A B W P Q X Y Z R ht hAB hout hP hQ hW
  have hterminal := hept_merge_terminal_contacts G t M ht hmem hc
  have hterminalAdj := hterminal.1
  have hterminalContact := hterminal.2
  have hX := hextras.1
  have hY := hextras.2.1
  have hZ := hextras.2.2.1
  have hR := hextras.2.2.2.1
  have hExtraDisj := hextras.2.2.2.2
  have hXY := hcontacts.1
  have hZR := hcontacts.2
  obtain ⟨hXne, hXconn, hMX⟩ := hX
  obtain ⟨hYne, hYconn, hMY⟩ := hY
  obtain ⟨hZne, hZconn, hMZ⟩ := hZ
  obtain ⟨hRne, hRconn, hMR⟩ := hR
  obtain ⟨hdXY, hdXZ, hdXR, hdYZ, hdYR, hdZR⟩ := hExtraDisj
  obtain ⟨heXY, hbXY, hoXY⟩ := hXY
  obtain ⟨heZR, hbZR, hoZR⟩ := hZR
  first
  | have host := @PaperFour.ElevenHost.eleven_host
  | have host := @PaperFour.eleven_host
  | have host := @eleven_host
  first
  | apply host (t := t) (M := M) (X := X) (Y := Y) (Z := Z) (R := R)
  | apply host (M := M) (X := X) (Y := Y) (Z := Z) (R := R)
  | apply host (M := M)
  | apply host
  all_goals try assumption
  all_goals
    first
    | solve_by_elim (maxDepth := 12) [And.intro, Disjoint.symm]
    | aesop

end PaperFour.HeptMerge

#print axioms PaperFour.HeptMerge.hept_merge
