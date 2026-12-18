import PaperFour.CompletionC11
import PaperFour.CompletionC12

namespace PaperFour.NonbipartiteCompletionDoublesFromDiskRestriction
open C21 C21.Graph Finset
open scoped Classical
private abbrev edges11 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,4),(1,3),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)]

private abbrev edges12 : List (Fin 7 × Fin 7) :=
  [(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(4,6),(5,6)]

private abbrev missing (E : List (Fin 7 × Fin 7)) (a b : Fin 7) : Prop :=
  (a,b) ∈ E ∨ (b,a) ∈ E

private abbrev crossMissing (E : List (Fin 7 × Fin 7)) (q e : Fin 7 × Fin 7) : Prop :=
  missing E q.1 e.1 ∨ missing E q.1 e.2 ∨
    missing E q.2 e.1 ∨ missing E q.2 e.2

private abbrev hasThird (E : List (Fin 7 × Fin 7)) (q e : Fin 7 × Fin 7) : Bool :=
  E.any (fun p => decide [q.1,q.2,e.1,e.2,p.1,p.2].Nodup)

private theorem noCross11 (q e : Fin 7 × Fin 7)
    (hq : q ∈ edges11) (he : e ∈ edges11) (h : hasThird edges11 q e = true) :
    (¬ crossMissing edges11 q e) ↔
      (q = (1,3) ∧ e = (2,4)) ∨ (q = (2,4) ∧ e = (1,3)) := by
  clear h
  simp only [edges11, List.mem_cons, List.not_mem_nil, or_false] at hq he
  rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq
  all_goals
    rcases he with he | he | he | he | he | he | he | he | he
  all_goals
    subst q
    subst e
    first
    | decide
    | simp [crossMissing, missing, edges11]
private theorem noCross12 (q e : Fin 7 × Fin 7)
    (hq : q ∈ edges12) (he : e ∈ edges12) (h : hasThird edges12 q e = true) :
    (¬ crossMissing edges12 q e) ↔
      (q = (0,3) ∧ e = (1,4)) ∨ (q = (1,4) ∧ e = (0,3)) := by
  simp only [edges12, List.mem_cons, List.not_mem_nil, or_false] at hq he
  rcases hq with hq | hq | hq | hq | hq | hq | hq | hq
  all_goals
    rcases he with he | he | he | he | he | he | he | he
  all_goals
    subst q
    subst e
    first
    | simp [crossMissing, missing, edges12] <;> decide
    | exfalso
      obtain ⟨p, hp, hn⟩ := List.any_eq_true.mp h
      have hd := of_decide_eq_true hn
      simp only [edges12, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with hp | hp | hp | hp | hp | hp | hp | hp
      all_goals
        subst p
        simp [List.nodup_cons] at hd
private theorem extendSix (a b c d i j : Fin 7)
    (h : [a,b,c,d,i,j].Nodup) : ∃ k : Fin 7, [a,b,c,d,i,j,k].Nodup := by
  have hex : ∃ k : Fin 7, k ∉ [a,b,c,d,i,j] := by
    by_contra hn
    have hall (k : Fin 7) : k ∈ [a,b,c,d,i,j] := by
      by_contra hk
      exact hn ⟨k, hk⟩
    have hu : ([a,b,c,d,i,j] : List (Fin 7)).toFinset = Finset.univ := by
      apply Finset.ext
      intro k
      exact ⟨fun _ => Finset.mem_univ k, fun _ => List.mem_toFinset.mpr (hall k)⟩
    have hc : ([a,b,c,d,i,j] : List (Fin 7)).toFinset.card = 6 := by
      exact List.toFinset_card_of_nodup h
    rw [hu] at hc
    have h7 : (Finset.univ : Finset (Fin 7)).card = 7 := by simp
    omega
  obtain ⟨k, hk⟩ := hex
  have ha : a ≠ k := fun h' => hk (by simp [h'])
  have hb : b ≠ k := fun h' => hk (by simp [h'])
  have hcc : c ≠ k := fun h' => hk (by simp [h'])
  have hd : d ≠ k := fun h' => hk (by simp [h'])
  have hi : i ≠ k := fun h' => hk (by simp [h'])
  have hj : j ≠ k := fun h' => hk (by simp [h'])
  refine ⟨k, ?_⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  tauto
theorem nonbipartite_completion_doubles_from_disk_restriction : ∀ (G : Graph) (A : Finset (Fin G.n)) (t : Fin 7 → Fin G.n) (E : List (Fin 7 × Fin 7)), Function.Injective t → (∀ i j : Fin 7, (i,j) ∈ E ↔ i < j ∧ ¬ G.graph.Adj (t i) (t j)) → (E = [(0,1),(0,4),(1,3),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)] ∨ E = [(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(4,6),(5,6)]) → let linked := fun a b c d : Fin 7 => ∃ X Y : Finset (Fin G.n), Disjoint X Y ∧ t a ∈ X ∧ t b ∈ X ∧ t c ∈ Y ∧ t d ∈ Y ∧ X ⊆ insert (t a) (insert (t b) A) ∧ Y ⊆ insert (t c) (insert (t d) A) ∧ (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧ (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ Y) u v); (∀ a b c d i j k : Fin 7, [a,b,c,d,i,j,k].Nodup → ¬ linked a b c d → ¬ G.graph.Adj (t i) (t j) → (∀ u ∈ [a,b,c,d], G.graph.Adj (t k) (t u)) ∧ G.graph.Adj (t a) (t c) ∧ G.graph.Adj (t a) (t d) ∧ G.graph.Adj (t b) (t c) ∧ G.graph.Adj (t b) (t d)) → ∀ q ∈ E, ∀ e ∈ E, ∀ p ∈ E, [q.1,q.2,e.1,e.2,p.1,p.2].Nodup → linked q.1 q.2 e.1 e.2 := by
  intro G A t E ht hmem hE
  dsimp only
  intro hdisk q hq e he p hp h6
  have hmiss {a b : Fin 7} (h : missing E a b) :
      ¬ G.graph.Adj (t a) (t b) := by
    rcases h with h | h
    · exact ((hmem a b).mp h).2
    · intro hab
      exact ((hmem b a).mp h).2 hab.symm
  have hthird : hasThird E q e = true := by
    apply List.any_eq_true.mpr
    exact ⟨p, hp, by simpa only [decide_eq_true_eq] using h6⟩
  apply Classical.byContradiction
  intro hbad
  obtain ⟨k, hk⟩ := extendSix q.1 q.2 e.1 e.2 p.1 p.2 h6
  have hforced := hdisk q.1 q.2 e.1 e.2 p.1 p.2 k hk hbad ((hmem _ _).mp hp).2
  have hcross : ¬ crossMissing E q e := by
    intro h
    rcases h with h | h | h | h
    · exact hmiss h hforced.2.1
    · exact hmiss h hforced.2.2.1
    · exact hmiss h hforced.2.2.2.1
    · exact hmiss h hforced.2.2.2.2
  have hex : ∃ k' u : Fin 7, (5,6) ∈ E ∧
      [q.1,q.2,e.1,e.2,5,6,k'].Nodup ∧
      u ∈ [q.1,q.2,e.1,e.2] ∧ missing E k' u := by
    rcases hE with hE | hE
    · subst E
      rcases (noCross11 q e hq he hthird).mp hcross with
        ⟨hq', he'⟩ | ⟨hq', he'⟩
      all_goals
        rw [hq', he']
        exact ⟨0, 1, by simp, by simp [List.nodup_cons], by simp, by simp [missing]⟩
    · subst E
      rcases (noCross12 q e hq he hthird).mp hcross with
        ⟨hq', he'⟩ | ⟨hq', he'⟩
      all_goals
        rw [hq', he']
        exact ⟨2, 0, by simp, by simp [List.nodup_cons], by simp, by simp [missing]⟩
  obtain ⟨k', u, h56, hk', hu, hku⟩ := hex
  exact hmiss hku ((hdisk q.1 q.2 e.1 e.2 5 6 k' hk' hbad
    ((hmem 5 6).mp h56).2).1 u hu)

end PaperFour.NonbipartiteCompletionDoublesFromDiskRestriction

#print axioms PaperFour.NonbipartiteCompletionDoublesFromDiskRestriction.nonbipartite_completion_doubles_from_disk_restriction
