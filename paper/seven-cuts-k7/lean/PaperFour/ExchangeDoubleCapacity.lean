import PaperFour

namespace PaperFour.ExchangeDoubleCapacity
open C21 C21.Graph Finset
open scoped Classical
private theorem exchange_remaining_capacity
    (F : SimpleGraph (Fin 7)) (E : Finset (Fin 7 × Fin 7))
    (hE : ∀ i j : Fin 7, (i, j) ∈ E ↔ i < j ∧ F.Adj i j)
    (ht : ∀ i j k : Fin 7, F.Adj i j → F.Adj j k → ¬ F.Adj k i)
    (R : Finset (Fin 7)) (hR : R.card = 3) :
    (E.filter (fun e => e.1 ∈ R ∧ e.2 ∈ R)).card ≤ 2 := by
  have hpos : 0 < R.card := by omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  have herase : (R.erase x).card = 2 := by
    rw [Finset.card_erase_of_mem hx, hR]
  obtain ⟨y, z, _, hyz⟩ := Finset.card_eq_two.mp herase
  have hxyz : R = {x, y, z} := by
    rw [← hyz, Finset.insert_erase hx]
  let D := E.filter (fun e => e.1 ∈ R ∧ e.2 ∈ R)
  change D.card ≤ 2
  let ord (u v : Fin 7) : Fin 7 × Fin 7 :=
    if u < v then (u, v) else (v, u)
  have adj_of_ord (u v : Fin 7) (he : ord u v ∈ E) : F.Adj u v := by
    by_cases huv : u < v
    · have h : (u, v) ∈ E := by simpa [ord, huv] using he
      exact ((hE u v).mp h).2
    · have h : (v, u) ∈ E := by simpa [ord, huv] using he
      exact ((hE v u).mp h).2.symm
  have classify (e : Fin 7 × Fin 7) (he : e ∈ D) :
      e = ord x y ∨ e = ord y z ∨ e = ord z x := by
    rcases e with ⟨u, v⟩
    have hh : (u, v) ∈ E ∧ u ∈ R ∧ v ∈ R := Finset.mem_filter.mp he
    obtain ⟨heE, hu, hv⟩ := hh
    have huv := ((hE u v).mp heE).1
    have hs : (u, v) = ord u v := by simp [ord, huv]
    have hr : (u, v) = ord v u := by simp [ord, not_lt_of_ge (le_of_lt huv)]
    rw [hxyz] at hu hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv <;>
      subst u <;> subst v
    all_goals
      first
      | exact (lt_irrefl _ huv).elim
      | exact Or.inl hs
      | exact Or.inl hr
      | exact Or.inr (Or.inl hs)
      | exact Or.inr (Or.inl hr)
      | exact Or.inr (Or.inr hs)
      | exact Or.inr (Or.inr hr)
  have exclude (u v : Fin 7) (h : ¬ F.Adj u v) {e : Fin 7 × Fin 7}
      (he : e ∈ D) (heq : e = ord u v) : False := by
    have heE : e ∈ E := (Finset.mem_filter.mp he).1
    rw [heq] at heE
    exact h (adj_of_ord u v heE)
  have bound (p r : Fin 7 × Fin 7)
      (h : ∀ e ∈ D, e = p ∨ e = r) : D.card ≤ 2 := by
    have hsub : D ⊆ {p, r} := by
      intro e he
      simpa only [Finset.mem_insert, Finset.mem_singleton] using h e he
    refine (Finset.card_le_card hsub).trans ?_
    by_cases hpr : p = r
    · simp [hpr]
    · have hp : p ∉ ({r} : Finset (Fin 7 × Fin 7)) := by simpa using hpr
      rw [Finset.card_insert_of_notMem hp] <;> simp
  by_cases hxy : F.Adj x y
  · by_cases hyz' : F.Adj y z
    · apply bound (ord x y) (ord y z)
      intro e he
      rcases classify e he with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact (exclude z x (ht x y z hxy hyz') he h).elim
    · apply bound (ord x y) (ord z x)
      intro e he
      rcases classify e he with h | h | h
      · exact Or.inl h
      · exact (exclude y z hyz' he h).elim
      · exact Or.inr h
  · apply bound (ord y z) (ord z x)
    intro e he
    rcases classify e he with h | h | h
    · exact (exclude x y hxy he h).elim
    · exact Or.inl h
    · exact Or.inr h

theorem exchange_double_capacity : ∀ (F : SimpleGraph (Fin 7)) (E : Finset (Fin 7 × Fin 7)), (∀ i j : Fin 7, (i,j) ∈ E ↔ i < j ∧ F.Adj i j) → (∀ i j k : Fin 7, F.Adj i j → F.Adj j k → ¬ F.Adj k i) → let S := (E.powersetCard 3).filter (fun m => ∀ e ∈ m, ∀ p ∈ m, e ≠ p → Disjoint ({e.1,e.2} : Finset (Fin 7)) {p.1,p.2}); ∀ q : Finset (Fin 7 × Fin 7), q.card = 2 → (S.filter (fun m => q ⊆ m)).card ≤ 2 := by
  intro F E hE ht
  let good (m : Finset (Fin 7 × Fin 7)) :=
    ∀ e ∈ m, ∀ p ∈ m, e ≠ p →
      Disjoint ({e.1, e.2} : Finset (Fin 7)) {p.1, p.2}
  let S := (E.powersetCard 3).filter good
  change ∀ q : Finset (Fin 7 × Fin 7), q.card = 2 →
    (S.filter (fun m => q ⊆ m)).card ≤ 2
  intro q hq
  let M := S.filter (fun m => q ⊆ m)
  change M.card ≤ 2
  have facts {m : Finset (Fin 7 × Fin 7)} (hm : m ∈ M) :
      q ⊆ m ∧ m ⊆ E ∧ m.card = 3 ∧ good m := by
    have hM : m ∈ S ∧ q ⊆ m := Finset.mem_filter.mp hm
    have hS : m ∈ E.powersetCard 3 ∧ good m := Finset.mem_filter.mp hM.1
    have hP := Finset.mem_powersetCard.mp hS.1
    exact ⟨hM.2, hP.1, hP.2, hS.2⟩
  by_cases hM : M.Nonempty
  · obtain ⟨m₀, hm₀⟩ := hM
    obtain ⟨a, b, hab, hqab⟩ := Finset.card_eq_two.mp hq
    have haq : a ∈ q := by rw [hqab]; simp
    have hbq : b ∈ q := by rw [hqab]; simp
    obtain ⟨hqm₀, hm₀E, _, hg₀⟩ := facts hm₀
    have ha : a.1 ≠ a.2 :=
      ne_of_lt ((hE a.1 a.2).mp (hm₀E (hqm₀ haq))).1
    have hb : b.1 ∉ ({b.2} : Finset (Fin 7)) := by
      simpa only [Finset.mem_singleton] using
        ne_of_lt ((hE b.1 b.2).mp (hm₀E (hqm₀ hbq))).1
    have hd := hg₀ a (hqm₀ haq) b (hqm₀ hbq) hab
    have h₁ : a.1 ∉ ({b.1, b.2} : Finset (Fin 7)) :=
      Finset.disjoint_left.mp hd (by simp)
    have h₂ : a.2 ∉ ({b.1, b.2} : Finset (Fin 7)) :=
      Finset.disjoint_left.mp hd (by simp)
    have h₃ : a.1 ∉ ({a.2, b.1, b.2} : Finset (Fin 7)) := by
      intro h
      rcases Finset.mem_insert.mp h with h | h
      · exact ha h
      · exact h₁ h
    let B : Finset (Fin 7) := {a.1, a.2, b.1, b.2}
    have hB : B.card = 4 := by
      change ({a.1, a.2, b.1, b.2} : Finset (Fin 7)).card = 4
      rw [Finset.card_insert_of_notMem h₃, Finset.card_insert_of_notMem h₂,
        Finset.card_insert_of_notMem hb] <;> simp
    let R : Finset (Fin 7) := Finset.univ \ B
    have hR : R.card = 3 := by
      change (Finset.univ \ B).card = 3
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), hB] <;> simp
    let D := E.filter (fun e => e.1 ∈ R ∧ e.2 ∈ R)
    have hD : D.card ≤ 2 := exchange_remaining_capacity F E hE ht R hR
    have hsub : M ⊆ D.image (fun e => insert e q) := by
      intro m hm
      obtain ⟨hqm, hmE, hmcard, hgm⟩ := facts hm
      have hpos : 0 < (m \ q).card := by
        rw [Finset.card_sdiff_of_subset hqm, hmcard, hq] <;> decide
      obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
      obtain ⟨hem, henq⟩ := Finset.mem_sdiff.mp he
      have hea : e ≠ a := by
        intro h
        exact henq (h.symm ▸ haq)
      have heb : e ≠ b := by
        intro h
        exact henq (h.symm ▸ hbq)
      have hda := hgm e hem a (hqm haq) hea
      have hdb := hgm e hem b (hqm hbq) heb
      have hrest (u : Fin 7) (hu : u ∈ ({e.1, e.2} : Finset (Fin 7))) :
          u ∈ R := by
        have hna := Finset.disjoint_left.mp hda hu
        have hnb := Finset.disjoint_left.mp hdb hu
        change u ∈ Finset.univ \ B
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, ?_⟩
        change u ∉ ({a.1, a.2, b.1, b.2} : Finset (Fin 7))
        intro hh
        rcases Finset.mem_insert.mp hh with hh | hh
        · exact hna (Finset.mem_insert.mpr (Or.inl hh))
        · rcases Finset.mem_insert.mp hh with hh | hh
          · exact hna (by simp [hh])
          · exact hnb hh
      have heD : e ∈ D :=
        Finset.mem_filter.mpr ⟨hmE hem, hrest _ (by simp), hrest _ (by simp)⟩
      refine Finset.mem_image.mpr ⟨e, heD, ?_⟩
      apply Finset.eq_of_subset_of_card_le
      · intro u hu
        rcases Finset.mem_insert.mp hu with hu | hu
        · simpa only [hu] using hem
        · exact hqm hu
      · rw [Finset.card_insert_of_notMem henq, hq, hmcard] <;> omega
    calc
      M.card ≤ (D.image (fun e => insert e q)).card := Finset.card_le_card hsub
      _ ≤ D.card := Finset.card_image_le
      _ ≤ 2 := hD
  · rw [Finset.not_nonempty_iff_eq_empty.mp hM]
    simp

end PaperFour.ExchangeDoubleCapacity

#print axioms PaperFour.ExchangeDoubleCapacity.exchange_double_capacity
