import PaperFour.TwoAdjacentSetsFromSelectedTripod
import PaperFour.CSevenAbsorptionFromTwoRowCompletions
import PaperFour.CNineFinishWithTransportedTwoSets

namespace PaperFour.DegreeOneFinalMinorFromSelectedTripod
open C21 C21.Graph Finset
open scoped Classical
theorem degree_one_final_minor_from_selected_tripod : ∀ (G : Graph) (A B T S : Finset (Fin G.n)) (t : Fin 7 → Fin G.n) (c7 : Bool), KConnected 7 G → Function.Injective t → (∀ x : Fin G.n, x ∈ T ↔ ∃ i : Fin 7, t i = x) → Disjoint A B → (∀ i : Fin 7, t i ∉ A ∧ t i ∉ B) → G.boundary B = T → let E : List (Fin 7 × Fin 7) := if c7 = true then [(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] else [(0,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)]; (∀ i j : Fin 7, (i,j) ∈ E ↔ i < j ∧ ¬ G.graph.Adj (t i) (t j)) → let D : Finset (Fin 7) := if c7 = true then {2,3,6} else {3,4,6}; let W := T \ D.image t; S ⊆ B → 3 ≤ S.card → (G.boundary S).card = 7 → W ⊆ G.boundary S → (∀ u ∈ S, ∀ v ∈ S, Within G.graph (fun z => z ∈ S) u v) → (∃ H L : Finset (Fin G.n), H ⊆ S ∧ L ⊆ S ∧ H.Nonempty ∧ L.Nonempty ∧ Disjoint H L ∧ (∀ u ∈ H, ∀ v ∈ H, Within G.graph (fun z => z ∈ H) u v) ∧ (∀ u ∈ L, ∀ v ∈ L, Within G.graph (fun z => z ∈ L) u v) ∧ (∀ d ∈ G.boundary S \ W, (∃ u ∈ H, G.graph.Adj d u) ∧ (∃ v ∈ L, G.graph.Adj d v))) → (∀ x k : Fin 7, (if c7 = true then (x = 1 ∨ x = 6) ∧ (k = 2 ∨ k = 4) else x = 1 ∧ (k = 3 ∨ k = 5)) → ∃ X : Fin 7 → Finset (Fin G.n), (∀ i : Fin 7, t i ∈ X i ∧ X i ⊆ insert (t i) A) ∧ (∀ i j : Fin 7, i ≠ j → Disjoint (X i) (X j)) ∧ (∀ i : Fin 7, ∀ u ∈ X i, ∀ v ∈ X i, Within G.graph (fun z => z ∈ X i) u v) ∧ (∀ i j : Fin 7, i ≠ j → i ∉ ({x,k} : Finset (Fin 7)) → j ∉ ({x,k} : Finset (Fin 7)) → ¬ G.graph.Adj (t i) (t j) → ∃ u ∈ X i, ∃ v ∈ X j, G.graph.Adj u v)) → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  classical
  intro G A B T S t c7 hG ht htT hAB hout hBT
  dsimp only
  intro hE hSB hSc hboundary hWS hS htrip hrows
  let D : Finset (Fin 7) := if c7 = true then {2,3,6} else {3,4,6}
  let W := T \ D.image t
  have hWB : W ⊆ G.boundary B := by
    rw [hBT]
    intro x hx
    exact (Finset.mem_sdiff.mp hx).1
  have hlabels (x : Fin G.n) : x ∈ G.boundary B ↔ ∃ i : Fin 7, t i = x := by
    rw [hBT]
    exact htT x
  have hlabel (i : Fin 7) : t i ∉ W ↔ i ∈ D := by
    constructor
    · intro hi
      by_contra hn
      apply hi
      refine Finset.mem_sdiff.mpr ⟨(htT (t i)).2 ⟨i, rfl⟩, ?_⟩
      intro him
      obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp him
      exact hn (by simpa only [ht hji] using hj)
    · intro hi hw
      exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
  obtain ⟨P, X, Y, hXS, hYS, hXn, hYn, hXY, hXc, hYc, hXYe,
      hP, hPP, hsome, hdouble⟩ :=
    TwoAdjacentSetsFromSelectedTripod.two_adjacent_sets_from_selected_tripod
      G B S W t hG hSB hSc hS hboundary hWB hWS ht hlabels htrip
  let touch : Finset (Fin G.n) → Finset (Fin G.n) → Prop :=
    fun U V => ∃ u ∈ U, ∃ v ∈ V, G.graph.Adj u v
  have hsymm {U V : Finset (Fin G.n)} (h : touch U V) : touch V U := by
    obtain ⟨u, hu, v, hv, huv⟩ := h
    exact ⟨v, hv, u, hu, huv.symm⟩
  have hroot (i : Fin 7) : t i ∈ P i ∧ P i ⊆ insert (t i) B :=
    ⟨(hP i).1, (hP i).2.1⟩
  have hPc (i : Fin 7) : ∀ u ∈ P i, ∀ v ∈ P i,
      Within G.graph (fun z => z ∈ P i) u v :=
    (hP i).2.2.2.2
  have hpDisj {U V : Finset (Fin G.n)} (hU : U ⊆ S) (hV : V ⊆ S) :
      ∀ i : Fin 7, Disjoint (P i) U ∧ Disjoint (P i) V := by
    intro i
    exact ⟨Disjoint.mono_right hU (hP i).2.2.1,
      Disjoint.mono_right hV (hP i).2.2.1⟩
  have hpair {U V : Finset (Fin G.n)}
      (hU : ∀ u ∈ U, ∀ v ∈ U, Within G.graph (fun z => z ∈ U) u v)
      (hV : ∀ u ∈ V, ∀ v ∈ V, Within G.graph (fun z => z ∈ V) u v) :
      ∀ Z ∈ [U, V], ∀ u ∈ Z, ∀ v ∈ Z, Within G.graph (fun z => z ∈ Z) u v := by
    intro Z hZ
    simp at hZ
    rcases hZ with he | he
    · rw [he]
      exact hU
    · rw [he]
      exact hV
  have hsees (i : Fin 7) : touch X (P i) ∨ touch Y (P i) :=
    (hsome i).elim (fun h => Or.inl (hsymm h)) (fun h => Or.inr (hsymm h))
  have hboth (i : Fin 7) (hi : i ∈ D) : touch X (P i) ∧ touch Y (P i) := by
    obtain ⟨hx, hy⟩ := hdouble i ((hlabel i).2 hi)
    exact ⟨hsymm hx, hsymm hy⟩
  cases c7 with
  | true =>
    have hboth' (i : Fin 7) (hi : i ∈ ([2,3,6] : List (Fin 7))) :
        touch X (P i) ∧ touch Y (P i) := by
      apply hboth
      simpa [D] using hi
    exact CSevenAbsorptionFromTwoRowCompletions.cseven_absorption_from_two_row_completions
      G A B X Y t P ht hAB hout hE hroot hPP hPc
      (hXS.trans hSB) (hYS.trans hSB) hXY (hpDisj hXS hYS)
      (hpair hXc hYc) hXYe hboth' hsees (fun u v hu hv => hrows u v ⟨hu, hv⟩)
  | false =>
    have hrow (k : Fin 7) (hk : k = 3 ∨ k = 5) := hrows 1 k ⟨rfl, hk⟩
    have hrowTwo (x k : Fin 7) (hx : x = 1) (hk : k = 3 ∨ k = 5) :=
      hrows x k ⟨hx, hk⟩
    have hrowList (k : Fin 7) (hk : k ∈ ([3,5] : List (Fin 7))) :=
      hrow k (by simpa using hk)
    have hrowSet (k : Fin 7) (hk : k ∈ ({3,5} : Finset (Fin 7))) :=
      hrow k (by simpa using hk)
    have hrow₃ := hrow 3 (Or.inl rfl)
    have hrow₅ := hrow 5 (Or.inr rfl)
    have finish (H L : Finset (Fin G.n))
        (hHS : H ⊆ S) (hLS : L ⊆ S)
        (hHn : H.Nonempty) (hLn : L.Nonempty) (hHL : Disjoint H L)
        (hHc : ∀ u ∈ H, ∀ v ∈ H, Within G.graph (fun z => z ∈ H) u v)
        (hLc : ∀ u ∈ L, ∀ v ∈ L, Within G.graph (fun z => z ∈ L) u v)
        (hHLe : touch H L) (hHone : touch H (P 1))
        (hall : ∀ i : Fin 7, touch H (P i) ∨ touch L (P i))
        (hdbl : ∀ i ∈ D, touch H (P i) ∧ touch L (P i)) :
        C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
      have hHB : H ⊆ B := hHS.trans hSB
      have hLB : L ⊆ B := hLS.trans hSB
      have hPHL := hpDisj hHS hLS
      have hHLc := hpair hHc hLc
      have hall' (i : Fin 7) : touch (P i) H ∨ touch (P i) L :=
        (hall i).elim (fun h => Or.inl (hsymm h)) (fun h => Or.inr (hsymm h))
      have hfive (h : ¬ touch H (P 5)) : touch L (P 5) :=
        (hall 5).resolve_left h
      have h₃ := hdbl 3 (by simp [D])
      have h₄ := hdbl 4 (by simp [D])
      have h₆ := hdbl 6 (by simp [D])
      have hlist (i : Fin 7) (hi : i ∈ ([3,4,6] : List (Fin 7))) :
          touch H (P i) ∧ touch L (P i) := by
        apply hdbl
        simpa [D] using hi
      have hlist' (i : Fin 7) (hi : i ∈ ([6,3,4] : List (Fin 7))) :
          touch H (P i) ∧ touch L (P i) := by
        apply hdbl
        simpa [D, or_comm, or_left_comm, or_assoc] using hi
      first
      | apply CNineFinishWithTransportedTwoSets.cnine_finish_with_transported_two_sets
          (G := G) (A := A) (B := B) (H := H) (L := L) (t := t) (P := P)
      | apply CNineFinishWithTransportedTwoSets.cnine_finish_with_transported_two_sets
          G A B H L t P
      | apply CNineFinishWithTransportedTwoSets.cnine_finish_with_transported_two_sets
          G A B t P H L
      all_goals
        first
        | assumption
        | solve_by_elim [h₃.1, h₃.2, h₄.1, h₄.2, h₆.1, h₆.2, hsymm, And.intro]
        | intro i hi
          exact hdbl i (by simpa [D, or_comm, or_left_comm, or_assoc] using hi)
        | intro i hi
          obtain ⟨hh, hl⟩ := hdbl i (by simpa [D, or_comm, or_left_comm, or_assoc] using hi)
          exact ⟨hsymm hh, hsymm hl⟩
        | intro x k hx hk
          exact hrows x k ⟨hx, hk⟩
        | intro k hk
          have hk' : k = 3 ∨ k = 5 := by
            simpa [or_comm, or_left_comm, or_assoc] using hk
          exact hrow k hk'
        | intro i j
          simpa only [List.mem_cons, List.mem_singleton, or_comm, or_left_comm, or_assoc]
            using hE i j
        | intro i j hij
          exact ⟨fun h => (hE i j).2 ⟨hij, h⟩, fun h => ((hE i j).1 h).2⟩
        | simpa only [Finset.mem_insert, Finset.mem_singleton, or_comm] using hrow₃
        | simpa only [Finset.mem_insert, Finset.mem_singleton, or_comm] using hrow₅
        | intro k hk
          have hk' : k = 3 ∨ k = 5 := by
            simpa [or_comm, or_left_comm, or_assoc] using hk
          obtain ⟨R, hr, hdr, hc, he⟩ := hrow k hk'
          refine ⟨R, hr, hdr, hc, ?_⟩
          intros
          apply he <;> first | assumption | solve_by_elim | simp_all
          done
        | intros
          solve_by_elim [h₃.1, h₃.2, h₄.1, h₄.2, h₆.1, h₆.2, hsymm,
            And.intro, Or.intro_left, Or.intro_right, Or.symm]
        | aesop
    rcases hsees 1 with hx | hy
    · exact finish X Y hXS hYS hXn hYn hXY hXc hYc hXYe hx hsees hboth
    · exact finish Y X hYS hXS hYn hXn hXY.symm hYc hXc (hsymm hXYe) hy
        (fun i => (hsees i).symm) (fun i hi => (hboth i hi).symm)

end PaperFour.DegreeOneFinalMinorFromSelectedTripod

#print axioms PaperFour.DegreeOneFinalMinorFromSelectedTripod.degree_one_final_minor_from_selected_tripod
