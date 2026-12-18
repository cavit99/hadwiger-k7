import PaperFour.JoinSeven
import PaperFour.NoSeven

namespace PaperFour.NoFive
open C21 C21.Graph Finset
open scoped Classical
theorem within_insert_neighbor (G : Graph) (A : Finset (Fin G.n)) (t : Fin G.n)
    (hA : ∀ x ∈ A, ∀ y ∈ A, Within G.graph (fun z => z ∈ A) x y)
    (hneigh : ∃ x ∈ A, G.graph.Adj x t) :
    ∀ a ∈ insert t A, ∀ b ∈ insert t A,
      Within G.graph (fun z => z ∈ insert t A) a b := by
  intro a ha b hb
  have hmem : ∀ v, v ∈ A → v ∈ insert t A := fun v hv => mem_insert_of_mem hv
  have hlift : ∀ x ∈ A, ∀ y ∈ A, Within G.graph (fun z => z ∈ insert t A) x y :=
    fun x hx y hy => Within.mono hmem (hA x hx y hy)
  obtain ⟨n, hnA, hnt⟩ := hneigh
  have hnI : n ∈ insert t A := hmem n hnA
  have htI : t ∈ insert t A := mem_insert_self t A
  have htn : Within G.graph (fun z => z ∈ insert t A) t n :=
    Within.step (Within.refl htI) (G.graph.adj_symm hnt) hnI
  have hntW : Within G.graph (fun z => z ∈ insert t A) n t := Within.reverse htn
  have ha' : a = t ∨ a ∈ A := mem_insert.mp ha
  have hb' : b = t ∨ b ∈ A := mem_insert.mp hb
  rcases ha' with hat | haA
  · rcases hb' with hbt | hbA
    · rw [hat, hbt]
      exact Within.refl htI
    · rw [hat]
      exact Within.trans htn (hlift n hnA b hbA)
  · rcases hb' with hbt | hbA
    · rw [hbt]
      exact Within.trans (hlift a haA n hnA) hntW
    · exact hlift a haA b hbA
theorem no_five_clique : ∀ (G : Graph) (T A B : Finset (Fin G.n)), G.Critical → KConnected 7 G → T.card = 7 →
    G.Separated A B ∧ 3 ≤ A.card ∧ 3 ≤ B.card ∧
      (∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B) ∧
      (∀ x ∈ A, ∀ y ∈ A, Within G.graph (fun z => z ∈ A) x y) ∧
      (∀ x ∈ B, ∀ y ∈ B, Within G.graph (fun z => z ∈ B) x y) ∧
      (∀ t ∈ T, ∃ x ∈ A, G.graph.Adj x t) ∧ (∀ t ∈ T, ∃ y ∈ B, G.graph.Adj y t) →
    ∀ S ⊆ T, S.card = 5 → (∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.graph.Adj x y) → False := by
  intro G T A B hcrit hk hT hpack S hSsub hScard hclique
  rcases hpack with ⟨hsep, _, _, hTmem, hAwithin, hBwithin, hTA, hTB⟩
  have hpos : 0 < (T \ S).card := by
    have hcap : S ∩ T = S := inter_eq_left.mpr hSsub
    rw [card_sdiff, hcap, hT, hScard]
    decide
  obtain ⟨t, ht⟩ := card_pos.mp hpos
  have htT : t ∈ T := (mem_sdiff.mp ht).1
  have htS : t ∉ S := (mem_sdiff.mp ht).2
  have htB : t ∉ B := ((hTmem t).mp htT).2
  have hSA : Disjoint S A := by
    rw [disjoint_left]
    intro x hx
    exact ((hTmem x).mp (hSsub hx)).1
  have hSB : Disjoint S B := by
    rw [disjoint_left]
    intro x hx
    exact ((hTmem x).mp (hSsub hx)).2
  have hSins : Disjoint S (insert t A) := disjoint_insert_right.mpr ⟨htS, hSA⟩
  have hInsB : Disjoint (insert t A) B := disjoint_insert_left.mpr ⟨htB, hsep.1⟩
  have hSAadj : ∀ x ∈ S, ∃ y ∈ insert t A, G.graph.Adj x y := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hTA x (hSsub hx)
    exact ⟨y, mem_insert_of_mem hy, hxy.symm⟩
  have hSBadj : ∀ x ∈ S, ∃ y ∈ B, G.graph.Adj x y := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hTB x (hSsub hx)
    exact ⟨y, hy, hxy.symm⟩
  have hbridge : ∃ x ∈ insert t A, ∃ y ∈ B, G.graph.Adj x y := by
    obtain ⟨y, hy, hxy⟩ := hTB t htT
    exact ⟨t, mem_insert_self t A, y, hy, hxy.symm⟩
  exact NoSeven.exclude_clique_minor G hcrit hk
    (JoinSeven.clique_plus_two G S (insert t A) B hScard hclique hSins hSB hInsB
      (within_insert_neighbor G A t hAwithin (hTA t htT)) hBwithin hSAadj hSBadj hbridge)

end PaperFour.NoFive

#print axioms PaperFour.NoFive.no_five_clique
