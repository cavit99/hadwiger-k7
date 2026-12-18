import PaperFour

namespace PaperFour.IntersectingFewMoves
open C21 C21.Graph Finset
open scoped Classical
theorem intersecting_few_moves : ∀ (G : Graph) (T : Finset (Fin G.n)) (mark : Fin 2 → Finset (Fin G.n) → Prop) (uses : Fin 2 → Finset (Fin G.n) → Finset (Fin G.n) → Prop), let S := (T.powersetCard 3).filter (fun U : Finset (Fin G.n) => G.graph.IsIndepSet (↑U : Set (Fin G.n))); S.Nonempty → (∀ U ∈ S, mark 0 U ∨ mark 1 U) → (∀ i : Fin 2, ∀ U ∈ S, mark i U → ∃ P, uses i U P) → (∀ i : Fin 2, ∀ U ∈ S, ∀ P, uses i U P → ∃ u t z h : Fin G.n, u ∈ U ∧ h ∈ U ∧ P ⊆ T \ U ∧ P.card = 2 ∧ t ≠ z ∧ T \ (U ∪ P) = {t,z} ∧ ¬ G.graph.Adj t z ∧ ¬ G.graph.Adj z h ∧ let V := insert t (U.erase u); V ∈ S ∧ mark i V ∧ (h = u → uses i U {t,z} ∨ uses i V {u,z})) → 3 ≤ S.card := by
  intro G T mark uses S hS hmark huses hmove
  classical
  by_contra hlarge
  have card_three {α : Type} [DecidableEq α] (a b c : α)
      (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
      ({a,b,c} : Finset α).card = 3 := by
    have ha : a ∉ ({b,c} : Finset α) := by simp [hab, hac]
    have hb : b ∉ ({c} : Finset α) := by simp [hbc]
    simp only [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hb,
      Finset.card_singleton]
  obtain ⟨U, hU⟩ := hS
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, mark i U := by
    rcases hmark U hU with hi | hi
    · exact ⟨0, hi⟩
    · exact ⟨1, hi⟩
  obtain ⟨P, hP⟩ := huses i U hU hi
  obtain ⟨u, t, z, h, hu, hh, _, _, htz, hrest, hnTZ, hnZH, hnext⟩ :=
    hmove i U hU P hP
  let V := insert t (U.erase u)
  change V ∈ S ∧ mark i V ∧ (h = u → uses i U {t,z} ∨ uses i V {u,z}) at hnext
  obtain ⟨hV, _, hadjacent⟩ := hnext
  have hout (v : Fin G.n) (hv : v ∈ ({t,z} : Finset (Fin G.n))) :
      v ∈ T ∧ v ∉ U := by
    rw [← hrest] at hv
    obtain ⟨hvT, hvout⟩ := Finset.mem_sdiff.mp hv
    exact ⟨hvT, fun hvU => hvout (Finset.mem_union.mpr (Or.inl hvU))⟩
  obtain ⟨htT, htU⟩ := hout t (by simp)
  obtain ⟨hzT, hzU⟩ := hout z (by simp)
  have htV : t ∈ V := Finset.mem_insert_self _ _
  have hzV : z ∉ V := by
    intro hz
    change z ∈ insert t (U.erase u) at hz
    rcases Finset.mem_insert.mp hz with he | he
    · exact htz he.symm
    · exact hzU (Finset.mem_erase.mp he).2
  have hUV : U ≠ V := by
    intro he
    exact htU (by simpa only [he] using htV)
  have honly (W : Finset (Fin G.n)) (hW : W ∈ S) : W = U ∨ W = V := by
    by_cases hWU : W = U
    · exact Or.inl hWU
    by_cases hWV : W = V
    · exact Or.inr hWV
    exfalso
    apply hlarge
    have hsub : ({W,U,V} : Finset (Finset (Fin G.n))) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with he | he | he
      · simpa only [he] using hW
      · simpa only [he] using hU
      · simpa only [he] using hV
    calc
      3 = ({W,U,V} : Finset (Finset (Fin G.n))).card :=
        (card_three W U V hWU hWV hUV).symm
      _ ≤ S.card := Finset.card_le_card hsub
  have hhu : h = u := by
    by_contra hne
    have hhV : h ∈ V := by
      change h ∈ insert t (U.erase u)
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hne, hh⟩))
    have hth : t ≠ h := fun he => htU (by simpa only [he] using hh)
    have hzh : z ≠ h := fun he => hzU (by simpa only [he] using hh)
    have hVind : G.graph.IsIndepSet (↑V : Set (Fin G.n)) :=
      (Finset.mem_filter.mp hV).2
    have hnTH : ¬ G.graph.Adj t h :=
      hVind (show t ∈ (↑V : Set (Fin G.n)) from htV)
        (show h ∈ (↑V : Set (Fin G.n)) from hhV) hth
    have hnHT : ¬ G.graph.Adj h t := fun e => hnTH e.symm
    have hnHZ : ¬ G.graph.Adj h z := fun e => hnZH e.symm
    have hnZT : ¬ G.graph.Adj z t := fun e => hnTZ e.symm
    have hUT : U ⊆ T :=
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hU).1).1
    let W : Finset (Fin G.n) := {h,t,z}
    have hW : W ∈ S := by
      apply Finset.mem_filter.mpr
      constructor
      · apply Finset.mem_powersetCard.mpr
        refine ⟨?_, card_three h t z hth.symm hzh.symm htz⟩
        intro x hx
        have hx' : x = h ∨ x = t ∨ x = z := by simpa [W] using hx
        rcases hx' with he | he | he
        · simpa only [he] using hUT hh
        · simpa only [he] using htT
        · simpa only [he] using hzT
      · intro a ha b hb hab
        change a ∈ W at ha
        change b ∈ W at hb
        have ha' : a = h ∨ a = t ∨ a = z := by simpa [W] using ha
        have hb' : b = h ∨ b = t ∨ b = z := by simpa [W] using hb
        rcases ha' with ea | ea | ea <;> rcases hb' with eb | eb | eb <;>
          subst a <;> subst b <;>
          first
          | exact (hab rfl).elim
          | exact hnHT
          | exact hnHZ
          | exact hnTH
          | exact hnTZ
          | exact hnZH
          | exact hnZT
    have hzW : z ∈ W := by simp [W]
    rcases honly W hW with he | he
    · exact hzU (by simpa only [he] using hzW)
    · exact hzV (by simpa only [he] using hzW)
  have replacement (X Q : Finset (Fin G.n)) (hX : X ∈ S) (hQ : uses i X Q) :
      ∃ p, p ∉ X ∧ p ∉ Q ∧ ∃ Y ∈ S, p ∈ Y := by
    obtain ⟨a, p, q, b, _, _, _, _, _, he, _, _, hnext'⟩ := hmove i X hX Q hQ
    have hp : p ∈ ({p,q} : Finset (Fin G.n)) := by simp
    rw [← he] at hp
    have hpout := (Finset.mem_sdiff.mp hp).2
    exact ⟨p, fun hx => hpout (Finset.mem_union.mpr (Or.inl hx)),
      fun hq => hpout (Finset.mem_union.mpr (Or.inr hq)), insert p (X.erase a),
      hnext'.1, Finset.mem_insert_self _ _⟩
  rcases hadjacent hhu with hQ | hQ
  · obtain ⟨p, hpU, hpQ, Y, hY, hpY⟩ := replacement U {t,z} hU hQ
    have hYV : Y = V :=
      (honly Y hY).resolve_left (fun he => hpU (by simpa only [he] using hpY))
    rw [hYV] at hpY
    change p ∈ insert t (U.erase u) at hpY
    rcases Finset.mem_insert.mp hpY with he | hp
    · exact hpQ (by simp [he])
    · exact hpU (Finset.mem_erase.mp hp).2
  · obtain ⟨p, hpV, hpQ, Y, hY, hpY⟩ := replacement V {u,z} hV hQ
    have hYU : Y = U :=
      (honly Y hY).resolve_right (fun he => hpV (by simpa only [he] using hpY))
    rw [hYU] at hpY
    by_cases hpu : p = u
    · exact hpQ (by simp [hpu])
    · apply hpV
      change p ∈ insert t (U.erase u)
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hpu, hpY⟩))

end PaperFour.IntersectingFewMoves

#print axioms PaperFour.IntersectingFewMoves.intersecting_few_moves
