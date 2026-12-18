import PaperFour.Palette

namespace PaperFour.Spare
open C21 C21.Graph Finset
open scoped Classical
noncomputable def sideReach (G : Graph) (q : ℕ) (c : Fin G.n → Fin q)
    (s i : Fin q) (u0 : Fin G.n) : Finset (Fin G.n) :=
  Finset.univ.filter (fun x => Within G.graph (fun y => c y = s ∨ c y = i) u0 x)

lemma mem_sideReach {G : Graph} {q : ℕ} {c : Fin G.n → Fin q} {s i : Fin q}
    {u0 x : Fin G.n} :
    x ∈ sideReach G q c s i u0 ↔
      Within G.graph (fun y => c y = s ∨ c y = i) u0 x := by
  classical
  simp only [sideReach, Finset.mem_filter, Finset.mem_univ, true_and]

lemma sideColor_notin_deleted {G : Graph} {q : ℕ} {c : Fin G.n → Fin q}
    {s h i : Fin q} {I : Finset (Fin q)} {D : Fin q → Finset (Fin G.n)}
    {x : Fin G.n}
    (hD : ∀ k ∈ I, ∀ z ∈ D k, c z ≠ s ∧ ∀ j ∈ I, j ≠ k → c z ≠ j)
    (hh : h ∈ I) (hi : i ∈ I) (hne : i ≠ h)
    (hcol : c x = s ∨ c x = i) : x ∉ D h := by
  intro hx
  rcases hcol with hs | hxi
  · exact (hD h hh x hx).1 hs
  · exact (hD h hh x hx).2 i hi hne hxi

lemma exists_other_index {q : ℕ} {I : Finset (Fin q)} {i : Fin q}
    (hcard : 3 ≤ I.card) (hi : i ∈ I) : ∃ h, h ∈ I ∧ h ≠ i := by
  have h2 : 2 ≤ I.card := Nat.le_trans (Nat.le_succ 2) hcard
  have hpos : 0 < (I.erase i).card := by
    rw [Finset.card_erase_of_mem hi]
    exact Nat.sub_pos_of_lt (Nat.lt_of_succ_le h2)
  obtain ⟨h, hh⟩ := Finset.card_pos.mp hpos
  rcases Finset.mem_erase.mp hh with ⟨hne, hI⟩
  exact ⟨h, hI, hne⟩

lemma exists_third_index {q : ℕ} {I : Finset (Fin q)} {i j : Fin q}
    (hcard : 3 ≤ I.card) (hi : i ∈ I) (hj : j ∈ I) (hij : i ≠ j) :
    ∃ h, h ∈ I ∧ h ≠ i ∧ h ≠ j := by
  have h2 : 2 ≤ (I.erase i).card := by
    rw [Finset.card_erase_of_mem hi]
    exact Nat.sub_le_sub_right hcard 1
  have hj' : j ∈ I.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
  have hpos : 0 < ((I.erase i).erase j).card := by
    rw [Finset.card_erase_of_mem hj']
    exact Nat.sub_pos_of_lt (Nat.lt_of_succ_le h2)
  obtain ⟨h, hh⟩ := Finset.card_pos.mp hpos
  rcases Finset.mem_erase.mp hh with ⟨hnj, hh'⟩
  rcases Finset.mem_erase.mp hh' with ⟨hni, hI⟩
  exact ⟨h, hI, hni, hnj⟩

lemma sideReach_colors (G : Graph) (q : ℕ) (c : Fin G.n → Fin q) (s : Fin q)
    (I : Finset (Fin q)) (u : Fin q → Fin G.n) :
    ∀ i ∈ I, ∀ x ∈ sideReach G q c s i (u i), c x = s ∨ c x = i := by
  intro i _ x hx
  have h := mem_sideReach.mp hx
  cases h <;> assumption
lemma sideReach_outside
    {G : Graph} {q : ℕ} {c : Fin G.n → Fin q} {s h i : Fin q}
    {I : Finset (Fin q)} {D : Fin q → Finset (Fin G.n)} {u0 x : Fin G.n}
    (hD : ∀ k ∈ I, ∀ z ∈ D k, c z ≠ s ∧ ∀ j ∈ I, j ≠ k → c z ≠ j)
    (hh : h ∈ I) (hi : i ∈ I) (hne : i ≠ h)
    (hx : x ∈ sideReach G q c s i u0) :
    Within G.graph (fun y => y ∉ D h) u0 x := by
  rw [mem_sideReach] at hx
  exact Within.mono (fun v hv => sideColor_notin_deleted hD hh hi hne hv) hx

lemma sideReach_closed {G : Graph} {q : ℕ} {c : Fin G.n → Fin q} {s i : Fin q}
    {u0 x y : Fin G.n} (hx : x ∈ sideReach G q c s i u0)
    (hxy : G.graph.Adj x y) (hy : c y = s ∨ c y = i) :
    y ∈ sideReach G q c s i u0 := by
  rw [mem_sideReach] at hx ⊢
  exact Within.step hx hxy hy

lemma sideReach_separated (G : Graph) (q : ℕ) (c : Fin G.n → Fin q)
    (s : Fin q) (I : Finset (Fin q)) (u : Fin q → Fin G.n)
    (D : Fin q → Finset (Fin G.n)) (hcard : 3 ≤ I.card)
    (hD : ∀ h ∈ I, ∀ x ∈ D h, c x ≠ s ∧ ∀ i ∈ I, i ≠ h → c x ≠ i)
    (hpath : ∀ h ∈ I, ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      ¬ Within G.graph (fun x => x ∉ D h) (u i) (u j)) :
    ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      G.Separated (sideReach G q c s i (u i)) (sideReach G q c s j (u j)) := by
  intro i hi j hj hij
  obtain ⟨h, hh, hni, hnj⟩ := exists_third_index hcard hi hj hij
  have hWi (x : Fin G.n) (hx : x ∈ sideReach G q c s i (u i)) :
      Within G.graph (fun y => y ∉ D h) (u i) x :=
    sideReach_outside hD hh hi hni.symm hx
  have hWj (x : Fin G.n) (hx : x ∈ sideReach G q c s j (u j)) :
      Within G.graph (fun y => y ∉ D h) (u j) x :=
    sideReach_outside hD hh hj hnj.symm hx
  refine ⟨?_, ?_⟩
  · apply disjoint_left.mpr
    intro x hxi hxj
    exact hpath h hh i hi j hj hij
      (Within.trans (hWi x hxi) (Within.reverse (hWj x hxj)))
  · intro x hxi y hyj hxy
    have hyOut : y ∉ D h := by cases hWj y hyj <;> assumption
    exact hpath h hh i hi j hj hij
      (Within.trans
        (Within.step (hWi x hxi) hxy hyOut)
        (Within.reverse (hWj y hyj)))
theorem third_spare_classes : ∀ (G : Graph) (q : ℕ) (c : Fin G.n → Fin q)
    (s : Fin q) (I : Finset (Fin q)) (u : Fin q → Fin G.n)
    (w : Fin G.n) (D : Fin q → Finset (Fin G.n)),
    (∀ x y, G.graph.Adj x y → c x ≠ c y) →
    s ∉ I → 3 ≤ I.card → (∀ i ∈ I, c (u i) = s) → c w = s →
    (∀ h ∈ I, ∀ x ∈ D h, c x ≠ s ∧ ∀ i ∈ I, i ≠ h → c x ≠ i) →
    (∀ h ∈ I, ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      ¬ Within G.graph (fun x => x ∉ D h) (u i) (u j)) →
    (∀ h ∈ I, ∀ i ∈ I, ¬ Within G.graph (fun x => x ∉ D h) (u i) w) →
    ∃ d : Fin G.n → Fin q, (∀ x y, G.graph.Adj x y → d x ≠ d y) ∧
      (∀ i ∈ I, d (u i) = i) ∧ d w = s ∧ (∀ r, r ≠ s → r ∉ I → ∀ x, d x = r ↔ c x = r) ∧
      ∀ x, c x ≠ s → c x ∉ I → d x = c x := by
  intro G q c s I u w D hadj hsI hcard hu hw hD hpath hwpath
  obtain ⟨d, hdadj, hdS, hdrest⟩ :=
    PaperFour.Palette.simultaneous G q c hadj s I
      (fun i => sideReach G q c s i (u i)) hsI
      (sideReach_separated G q c s I u D hcard hD hpath)
      (sideReach_colors G q c s I u)
      (fun i hi x hx y hxy hy => sideReach_closed hx hxy hy)
  refine ⟨d, hdadj, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hu_mem : u i ∈ sideReach G q c s i (u i) := by
      exact mem_sideReach.mpr (Within.refl (Or.inl (hu i hi)))
    rw [hdS i hi (u i) hu_mem, hu i hi]
    exact Equiv.swap_apply_left s i
  · refine (hdrest w ?_).trans hw
    intro i hi hwmem
    obtain ⟨h, hh, hne⟩ := exists_other_index hcard hi
    exact hwpath h hh i hi (sideReach_outside hD hh hi (Ne.symm hne) hwmem)
  · intro r hrs hrI x
    by_cases h : ∃ i ∈ I, x ∈ sideReach G q c s i (u i)
    · obtain ⟨i, hi, hx⟩ := h
      have hri : r ≠ i := fun e => hrI (e.symm ▸ hi)
      rw [hdS i hi x hx]
      rcases sideReach_colors G q c s I u i hi x hx with e | e
      · rw [e, Equiv.swap_apply_left]
        simp [hri.symm, hrs.symm]
      · rw [e, Equiv.swap_apply_right]
        simp [hri.symm, hrs.symm]
    · rw [hdrest x (fun i hi hx => h ⟨i,hi,hx⟩)]
  · intro x hxs hxI
    refine hdrest x ?_
    intro i hi hxmem
    rcases sideReach_colors G q c s I u i hi x hxmem with hcs | hci
    · exact hxs hcs
    · apply hxI
      rw [hci]
      exact hi

theorem third_spare : ∀ (G : Graph) (q : ℕ) (c : Fin G.n → Fin q)
    (s : Fin q) (I : Finset (Fin q)) (u : Fin q → Fin G.n)
    (w : Fin G.n) (D : Fin q → Finset (Fin G.n)),
    (∀ x y, G.graph.Adj x y → c x ≠ c y) →
    s ∉ I → 3 ≤ I.card → (∀ i ∈ I, c (u i) = s) → c w = s →
    (∀ h ∈ I, ∀ x ∈ D h, c x ≠ s ∧ ∀ i ∈ I, i ≠ h → c x ≠ i) →
    (∀ h ∈ I, ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      ¬ Within G.graph (fun x => x ∉ D h) (u i) (u j)) →
    (∀ h ∈ I, ∀ i ∈ I, ¬ Within G.graph (fun x => x ∉ D h) (u i) w) →
    ∃ d : Fin G.n → Fin q, (∀ x y, G.graph.Adj x y → d x ≠ d y) ∧
      (∀ i ∈ I, d (u i) = i) ∧ d w = s ∧ ∀ x, c x ≠ s → c x ∉ I → d x = c x := by
  intro G q c s I u w D hadj hsI hcard hu hw hD hpath hwpath
  obtain ⟨d, ha, hb, hc1, _, hd⟩ := third_spare_classes G q c s I u w D hadj hsI hcard hu hw hD hpath hwpath
  exact ⟨d, ha, hb, hc1, hd⟩

end PaperFour.Spare

#print axioms PaperFour.Spare.third_spare_classes
