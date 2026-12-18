import PaperFour.RetainedColourFromOwnedCutPartition

namespace PaperFour.TransportedPairAndSingletonQuotientColour
open C21 C21.Graph Finset
open scoped Classical
private theorem within_union_of_contact {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {U W : Finset V}
    (hU : ∀ x ∈ U, ∀ y ∈ U, Within G (fun z => z ∈ U) x y)
    (hW : ∀ x ∈ W, ∀ y ∈ W, Within G (fun z => z ∈ W) x y)
    (hUW : ∃ u ∈ U, ∃ v ∈ W, G.Adj u v) :
    ∀ x ∈ U ∪ W, ∀ y ∈ U ∪ W, Within G (fun z => z ∈ U ∪ W) x y := by
  obtain ⟨u, hu, v, hv, e⟩ := hUW
  have toU : ∀ x ∈ U ∪ W, Within G (fun z => z ∈ U ∪ W) x u := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · exact (hU x hx u hu).mono (fun _ hz => mem_union.mpr (Or.inl hz))
    · have p : Within G (fun z => z ∈ U ∪ W) x v :=
        (hW x hx v hv).mono (fun _ hz => mem_union.mpr (Or.inr hz))
      exact p.step e.symm (mem_union.mpr (Or.inl hu))
  intro x hx y hy
  exact (toU x hx).trans (toU y hy).reverse

theorem transported_pair_and_singleton_quotient_colour : ∀ (G : Graph) (A B T H L : Finset (Fin G.n)) (t : Fin 7 → Fin G.n) (P : Fin 7 → Finset (Fin G.n)) (a b w : Fin 7), SevenColour.CriticalAt 6 G → Function.Injective t → (∀ x, x ∈ T ↔ ∃ i, t i = x) → Disjoint B (A ∪ T) → [a,b,w].Nodup → ¬ G.graph.Adj (t a) (t b) → (∀ i, t i ∈ P i ∧ P i ⊆ insert (t i) B) → (∀ i j, i ≠ j → Disjoint (P i) (P j)) → (∀ i, ∀ x ∈ P i, ∀ y ∈ P i, Within G.graph (fun z => z ∈ P i) x y) → H ⊆ B → L ⊆ B → Disjoint H L → (∀ i, Disjoint (P i) H ∧ Disjoint (P i) L) → (∀ W ∈ [H,L], ∀ x ∈ W, ∀ y ∈ W, Within G.graph (fun z => z ∈ W) x y) → let touch := fun (U V : Finset (Fin G.n)) => ∃ x ∈ U, ∃ y ∈ V, G.graph.Adj x y; touch H (P a) → touch H (P b) → touch L (P w) → ∃ f : Fin G.n → Fin 6, (∀ x ∈ A ∪ T, ∀ y ∈ A ∪ T, G.graph.Adj x y → f x ≠ f y) ∧ f (t a) = f (t b) ∧ (∀ i, i ≠ w → touch L (P i) → f (t w) ≠ f (t i)) := by
  classical
  intro G A B T H L t P a b w hc ht hT hsep hnodup hnab hP hPP hPc
    hHB hLB hHL hPHL hW
  dsimp only
  intro hHa hHb hLw
  have hne : (a ≠ b ∧ a ≠ w) ∧ b ≠ w := by
    simpa [List.nodup_cons] using hnodup
  obtain ⟨⟨hab, haw⟩, hbw⟩ := hne
  have htT (i) : t i ∈ T := (hT _).mpr ⟨i, rfl⟩
  have htB (i) : t i ∉ B := by
    intro hi
    exact Finset.disjoint_left.mp hsep hi (mem_union.mpr (Or.inr (htT i)))
  have htH (i) : t i ∉ H := fun hi => htB i (hHB hi)
  have htL (i) : t i ∉ L := fun hi => htB i (hLB hi)
  have htermP (i j) : t j ∈ P i ↔ j = i := by
    constructor
    · intro hj
      rcases mem_insert.mp ((hP i).2 hj) with e | h
      · exact ht e
      · exact (htB j h).elim
    · intro e
      rw [e]
      exact (hP i).1
  have hPsub (i) : P i ⊆ B ∪ T := by
    intro x hx
    rcases mem_insert.mp ((hP i).2 hx) with e | h
    · rw [e]
      exact mem_union.mpr (Or.inr (htT i))
    · exact mem_union.mpr (Or.inl h)
  let q (i : Fin 7) : Fin 7 := if i = b then a else i
  let Q (i : Fin 7) : Finset (Fin G.n) :=
    if i = a then (H ∪ P a) ∪ P b else if i = w then L ∪ P w else P i
  have hqfix (i) (hi : i ≠ b) : q i = i := by simp [q, hi]
  have hqa : q a = a := hqfix a hab
  have hqb : q b = a := by simp [q]
  have hqw : q w = w := hqfix w (Ne.symm hbw)
  have hQa : Q a = (H ∪ P a) ∪ P b := by simp [Q]
  have hQw : Q w = L ∪ P w := by simp [Q, Ne.symm haw]
  have hQo (i) (hia : i ≠ a) (hiw : i ≠ w) : Q i = P i := by simp [Q, hia, hiw]
  have hqeq (i j) (hi : i ≠ b) : q j = i ↔ j = i ∨ (i = a ∧ j = b) := by
    by_cases hj : j = b
    · subst j
      simpa [hqb, Ne.symm hi] using (eq_comm : a = i ↔ i = a)
    · simp [q, hj]
  have htermQ (i j) (hi : i ≠ b) : t j ∈ Q i ↔ q j = i := by
    rw [hqeq i j hi]
    by_cases hia : i = a
    · subst i
      simp [hQa, htermP, htH j]
    · by_cases hiw : i = w
      · subst i
        simp [hQw, hia, htermP, htL j]
      · simp [hQo i hia hiw, hia, htermP]
  have hclass (i : Fin 7) (hi : i ≠ b) {x : Fin G.n} (hx : x ∈ Q i) :
      (∃ j, x ∈ P j ∧ q j = i) ∨ (i = a ∧ x ∈ H) ∨ (i = w ∧ x ∈ L) := by
    by_cases hia : i = a
    · subst i
      rw [hQa] at hx
      rcases mem_union.mp hx with hx | hx
      · rcases mem_union.mp hx with hx | hx
        · exact Or.inr (Or.inl ⟨rfl, hx⟩)
        · exact Or.inl ⟨a, hx, hqa⟩
      · exact Or.inl ⟨b, hx, hqb⟩
    · by_cases hiw : i = w
      · subst i
        rw [hQw] at hx
        rcases mem_union.mp hx with hx | hx
        · exact Or.inr (Or.inr ⟨rfl, hx⟩)
        · exact Or.inl ⟨w, hx, hqw⟩
      · rw [hQo i hia hiw] at hx
        exact Or.inl ⟨i, hx, hqfix i hi⟩
  have hQsub (i) (hi : i ≠ b) : Q i ⊆ B ∪ T := by
    intro x hx
    rcases hclass i hi hx with ⟨j, hj, _⟩ | ⟨_, hH⟩ | ⟨_, hL⟩
    · exact hPsub j hj
    · exact mem_union.mpr (Or.inl (hHB hH))
    · exact mem_union.mpr (Or.inl (hLB hL))
  have hQdisj (i j) (hi : i ≠ b) (hj : j ≠ b) (hij : i ≠ j) :
      Disjoint (Q i) (Q j) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    rcases hclass i hi hx with ⟨k, hk, hki⟩ | ⟨hia, hh⟩ | ⟨hiw, hl⟩ <;>
      rcases hclass j hj hy with ⟨l, hl', hlj⟩ | ⟨hja, hh'⟩ | ⟨hjw, hw'⟩
    · have hkl : k ≠ l := by
        intro e
        rw [e] at hki
        exact hij (hki.symm.trans hlj)
      exact Finset.disjoint_left.mp (hPP k l hkl) hk hl'
    · exact Finset.disjoint_left.mp (hPHL k).1 hk hh'
    · exact Finset.disjoint_left.mp (hPHL k).2 hk hw'
    · exact Finset.disjoint_left.mp (hPHL l).1 hl' hh
    · exact hij (hia.trans hja.symm)
    · exact Finset.disjoint_left.mp hHL hh hw'
    · exact Finset.disjoint_left.mp (hPHL l).2 hl' hl
    · exact Finset.disjoint_left.mp hHL hh' hl
    · exact hij (hiw.trans hjw.symm)
  have hQconn (i) : ∀ x ∈ Q i, ∀ y ∈ Q i,
      Within G.graph (fun z => z ∈ Q i) x y := by
    by_cases hia : i = a
    · subst i
      rw [hQa]
      have hfirst := within_union_of_contact (hW H (by simp)) (hPc a) hHa
      have hsecond : ∃ x ∈ H ∪ P a, ∃ y ∈ P b, G.graph.Adj x y := by
        obtain ⟨x, hx, y, hy, e⟩ := hHb
        exact ⟨x, mem_union.mpr (Or.inl hx), y, hy, e⟩
      exact within_union_of_contact hfirst (hPc b) hsecond
    · by_cases hiw : i = w
      · subst i
        rw [hQw]
        exact within_union_of_contact (hW L (by simp)) (hPc w) hLw
      · rw [hQo i hia hiw]
        exact hPc i
  have hlo (v : Fin G.n) : ¬ G.graph.Adj v v := by
    obtain ⟨h⟩ := G.graph.loopless
    first | exact h v | exact h
  have hQindep (i) (hi : i ≠ b) : G.graph.IsIndepSet ↑(Q i ∩ T) := by
    intro x hx y hy
    have hx' : x ∈ Q i ∩ T := hx
    have hy' : y ∈ Q i ∩ T := hy
    obtain ⟨j, ej⟩ := (hT x).mp (mem_inter.mp hx').2
    obtain ⟨k, ek⟩ := (hT y).mp (mem_inter.mp hy').2
    have hj := (mem_inter.mp hx').1
    have hk := (mem_inter.mp hy').1
    rw [← ej, htermQ i j hi, hqeq i j hi] at hj
    rw [← ek, htermQ i k hi, hqeq i k hi] at hk
    have hxy : ¬ G.graph.Adj x y := by
      rw [← ej, ← ek]
      rcases hj with hj | ⟨hia, hj⟩ <;> rcases hk with hk | ⟨hia', hk⟩
      · rw [hj, hk]
        exact hlo _
      · rw [hj, hia', hk]
        exact hnab
      · rw [hj, hk, hia]
        exact fun e => hnab e.symm
      · rw [hj, hk]
        exact hlo _
    first
    | exact hxy
    | exact fun _ => hxy
    | intro hxy'
      exact ⟨hxy', hxy⟩
  let R := T.erase (t b)
  let idx (x : Fin G.n) : Fin 7 :=
    if h : ∃ i, t i = x then Classical.choose h else a
  have hidx (i) : idx (t i) = i := by
    have h : ∃ j, t j = t i := ⟨i, rfl⟩
    dsimp only [idx]
    rw [dite_eq_left h]
    exact ht (Classical.choose_spec h)
  let r (x : Fin G.n) := t (q (idx x))
  let M (x : Fin G.n) := Q (idx x)
  have hr (i) : r (t i) = t (q i) := by simp only [r, hidx]
  have hm (i) : M (t i) = Q i := by simp only [M, hidx]
  have hRT : R ⊆ T := by
    intro x hx
    exact (mem_erase.mp hx).2
  have hroot (i) : t i ∈ R ↔ i ≠ b := by
    change t i ∈ T.erase (t b) ↔ i ≠ b
    simp only [mem_erase, htT, and_true]
    exact ⟨fun h e => h (congrArg t e), fun h e => h (ht e)⟩
  have hrR : ∀ x ∈ T, r x ∈ R := by
    intro x hx
    obtain ⟨i, ei⟩ := (hT x).mp hx
    rw [← ei, hr, hroot]
    by_cases hi : i = b
    · simpa [q, hi] using hab
    · rwa [hqfix i hi]
  have hrfix : ∀ x ∈ R, r x = x := by
    intro x hx
    obtain ⟨i, ei⟩ := (hT x).mp (hRT hx)
    have hi : i ≠ b := (hroot i).mp (by rw [ei]; exact hx)
    rw [← ei, hr, hqfix i hi]
  have hM : ∀ x ∈ R,
      M x ⊆ B ∪ T ∧
        (∀ y ∈ T, y ∈ M x ↔ r y = x) ∧
        (∀ u ∈ M x, ∀ v ∈ M x, Within G.graph (fun z => z ∈ M x) u v) ∧
        G.graph.IsIndepSet ↑(M x ∩ T) := by
    intro x hx
    obtain ⟨i, ei⟩ := (hT x).mp (hRT hx)
    have hi : i ≠ b := (hroot i).mp (by rw [ei]; exact hx)
    rw [← ei, hm]
    refine ⟨hQsub i hi, ?_, hQconn i, hQindep i hi⟩
    intro y hy
    obtain ⟨j, ej⟩ := (hT y).mp hy
    rw [← ej, hr, htermQ i j hi]
    exact ⟨fun e => congrArg t e, fun e => ht e⟩
  have hMd : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → Disjoint (M x) (M y) := by
    intro x hx y hy hxy
    obtain ⟨i, ei⟩ := (hT x).mp (hRT hx)
    obtain ⟨j, ej⟩ := (hT y).mp (hRT hy)
    have hi : i ≠ b := (hroot i).mp (by rw [ei]; exact hx)
    have hj : j ≠ b := (hroot j).mp (by rw [ej]; exact hy)
    rw [← ei, ← ej, hm i, hm j]
    exact hQdisj i j hi hj (fun e => hxy (ei.symm.trans ((congrArg t e).trans ej)))
  have hside : (A \ T) ∪ T = A ∪ T := by
    ext x
    simp only [mem_union, mem_sdiff]
    tauto
  have hsep' : Disjoint B ((A \ T) ∪ T) := by rwa [hside]
  have hsT : Disjoint (A \ T) T := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (mem_sdiff.mp hx).2 hy
  have hB : B.Nonempty := by
    obtain ⟨x, hx, _⟩ := hHa
    exact ⟨x, hHB hx⟩
  obtain ⟨f, hf, heq, hneq⟩ :=
    PaperFour.RetainedColourFromOwnedCutPartition.retained_colour_from_owned_cut_partition
      G B (A \ T) T R r M hc hsep' hsT hB hRT hrR hrfix hM hMd
  rw [hside] at hf
  refine ⟨f, hf, heq _ (htT a) _ (htT b) (by simp only [hr, hqa, hqb]), ?_⟩
  intro i hiw hLi
  have hqi : q i ≠ w := by
    by_cases hib : i = b
    · simpa [q, hib] using haw
    · rwa [hqfix i hib]
  have hmr (j) : M (r (t j)) = Q (q j) := by rw [hr, hm]
  apply hneq _ (htT w) _ (htT i)
  · intro e
    have e' : t w = t (q i) := by simpa only [hr, hqw] using e
    exact hqi (ht e').symm
  · rw [hmr w, hmr i, hqw, hQw]
    obtain ⟨x, hx, y, hy, e⟩ := hLi
    refine ⟨x, mem_union.mpr (Or.inl hx), y, ?_, e⟩
    by_cases hib : i = b
    · subst i
      rw [hqb, hQa]
      exact mem_union.mpr (Or.inr hy)
    · rw [hqfix i hib]
      by_cases hia : i = a
      · subst i
        rw [hQa]
        exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr hy)))
      · rwa [hQo i hia hiw]

end PaperFour.TransportedPairAndSingletonQuotientColour

#print axioms PaperFour.TransportedPairAndSingletonQuotientColour.transported_pair_and_singleton_quotient_colour
