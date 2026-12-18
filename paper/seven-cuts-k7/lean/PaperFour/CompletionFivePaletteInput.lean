import PaperFour.FixedSingleMatePath

namespace PaperFour.CompletionFivePaletteInput
open C21 C21.Graph Finset
open scoped Classical
private def fiveRequestEdges : Finset (Fin 5 × Fin 5) :=
  {(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)}

private def fiveRequestTriangles : Finset (Fin 5 × Fin 5 × Fin 5) :=
  {(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 2, 3), (0, 2, 4), (0, 3, 4),
    (1, 2, 3), (1, 2, 4), (1, 3, 4), (2, 3, 4)}

private def fiveRequestTrianglesAt (e : Fin 5 × Fin 5) :
    Finset (Fin 5 × Fin 5 × Fin 5) :=
  fiveRequestTriangles.filter fun q =>
    e = (q.1, q.2.1) ∨ e = (q.1, q.2.2) ∨ e = (q.2.1, q.2.2)

private theorem fiveRequest_card_le (E : Finset (Fin 5 × Fin 5))
    (hord : ∀ e ∈ E, e.1 < e.2)
    (htri : ∀ i j k : Fin 5, (i, j) ∈ E → (i, k) ∈ E → (j, k) ∈ E → False) :
    E.card ≤ 6 := by
  have hedge : ∀ i j : Fin 5, i < j → (i, j) ∈ fiveRequestEdges := by decide
  have horder : ∀ i j k : Fin 5, (i, j, k) ∈ fiveRequestTriangles →
      i < j ∧ j < k := by decide
  have hthrough : ∀ i j : Fin 5, (fiveRequestTrianglesAt (i, j)).card ≤ 3 := by
    decide
  have hsub : E ⊆ fiveRequestEdges := by
    intro e he
    exact hedge e.1 e.2 (hord e he)
  let M := fiveRequestEdges \ E
  have hcover : fiveRequestTriangles ⊆ M.biUnion fiveRequestTrianglesAt := by
    intro q hq
    have ho := horder q.1 q.2.1 q.2.2 hq
    have put (e : Fin 5 × Fin 5) (he : e ∈ fiveRequestEdges) (hn : e ∉ E)
        (hq' : e = (q.1, q.2.1) ∨ e = (q.1, q.2.2) ∨ e = (q.2.1, q.2.2)) :
        q ∈ M.biUnion fiveRequestTrianglesAt := by
      refine Finset.mem_biUnion.mpr ⟨e, Finset.mem_sdiff.mpr ⟨he, hn⟩, ?_⟩
      exact Finset.mem_filter.mpr ⟨hq, hq'⟩
    by_cases h₁ : (q.1, q.2.1) ∈ E
    · by_cases h₂ : (q.1, q.2.2) ∈ E
      · exact put _ (hedge _ _ ho.2) (htri _ _ _ h₁ h₂) (Or.inr (Or.inr rfl))
      · exact put _ (hedge _ _ (ho.1.trans ho.2)) h₂ (Or.inr (Or.inl rfl))
    · exact put _ (hedge _ _ ho.1) h₁ (Or.inl rfl)
  have hcount : fiveRequestTriangles.card ≤ M.card * 3 := calc
    _ ≤ (M.biUnion fiveRequestTrianglesAt).card := Finset.card_le_card hcover
    _ ≤ Finset.sum M (fun e => (fiveRequestTrianglesAt e).card) := by
      first
      | exact Finset.card_biUnion_le
      | exact Finset.card_biUnion_le M fiveRequestTrianglesAt
      | exact?
    _ ≤ Finset.sum M (fun _ => (3 : ℕ)) :=
      Finset.sum_le_sum fun e _ => hthrough e.1 e.2
    _ = _ := by simp [nsmul_eq_mul]
  have hedges : fiveRequestEdges.card = 10 := by decide
  have htriangles : fiveRequestTriangles.card = 10 := by decide
  have hmissing : M.card = 10 - E.card := by
    change (fiveRequestEdges \ E).card = 10 - E.card
    rw [Finset.card_sdiff_of_subset hsub, hedges]
  omega

theorem completion_five_palette_input : ∀ (G : Graph) (A T : Finset (Fin G.n)) (u v : Fin G.n) (t : Fin 5 → Fin G.n) (E : Finset (Fin 5 × Fin 5)) (f : Fin G.n → Fin 6), Disjoint A T → u ∈ T → v ∈ T → u ≠ v → Function.Injective t → (∀ x, x ∈ (T.erase u).erase v ↔ ∃ i, t i = x) → (∀ e ∈ E, e.1 < e.2 ∧ ¬ G.graph.Adj (t e.1) (t e.2)) → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 2) → let exactOn := fun (m : Finset (Finset (Fin G.n))) (g : Fin G.n → Fin 6) => (∀ x ∈ A ∪ T, ∀ y ∈ A ∪ T, G.graph.Adj x y → g x ≠ g y) ∧ (∀ x ∈ T, ∀ y ∈ T, x ≠ y → (g x = g y ↔ ({x,y} : Finset (Fin G.n)) ∈ m)); exactOn {{u,v}} f → (∀ e ∈ E, ¬ ∃ g : Fin G.n → Fin 6, exactOn {{u,v},{t e.1,t e.2}} g) → let D := (A ∪ T).filter (fun x => f x ≠ f u); ∃ c : Fin G.n → Fin 5, (∀ i, t i ∈ D ∧ c (t i) = i) ∧ (∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → c x ≠ c y) ∧ (∀ e ∈ E, Within G.graph (fun x => x ∈ D ∧ (c x = e.1 ∨ c x = e.2)) (t e.1) (t e.2)) ∧ E.card ≤ 6 := by
  intro G A T u v t E f hAT hu hv huv htinj ht hE hind
  dsimp only
  intro hf hfail
  let D := (A ∪ T).filter (fun x => f x ≠ f u)
  have htmem (i : Fin 5) : t i ∈ (T.erase u).erase v :=
    (ht _).mpr ⟨i, rfl⟩
  have htT (i : Fin 5) : t i ∈ T :=
    (Finset.mem_erase.mp (Finset.mem_erase.mp (htmem i)).2).2
  have htu (i : Fin 5) : t i ≠ u :=
    (Finset.mem_erase.mp (Finset.mem_erase.mp (htmem i)).2).1
  have htv (i : Fin 5) : t i ≠ v := (Finset.mem_erase.mp (htmem i)).1
  have hfu (i : Fin 5) : f (t i) ≠ f u := by
    intro h
    have he : ({t i, u} : Finset (Fin G.n)) = {u, v} :=
      Finset.mem_singleton.mp ((hf.2 _ (htT i) _ hu (htu i)).mp h)
    have hm : v ∈ ({t i, u} : Finset (Fin G.n)) := by
      rw [he]
      simp
    simpa [(htv i).symm, huv.symm] using hm
  have hft : Function.Injective (fun i : Fin 5 => f (t i)) := by
    intro i j h
    by_contra hij
    have hne : t i ≠ t j := fun he => hij (htinj he)
    have he : ({t i, t j} : Finset (Fin G.n)) = {u, v} :=
      Finset.mem_singleton.mp ((hf.2 _ (htT i) _ (htT j) hne).mp h)
    have hm : u ∈ ({t i, t j} : Finset (Fin G.n)) := by
      rw [he]
      simp
    simpa [(htu i).symm, (htu j).symm] using hm
  let R : Finset (Fin 6) := Finset.univ.image (fun i : Fin 5 => f (t i))
  let P : Finset (Fin 6) := Finset.univ.erase (f u)
  have hRPsub : R ⊆ P := by
    intro z hz
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hz
    exact Finset.mem_erase.mpr ⟨hi ▸ hfu i, Finset.mem_univ z⟩
  have hR : R.card = 5 := by
    change (Finset.univ.image (fun i : Fin 5 => f (t i))).card = 5
    rw [Finset.card_image_of_injective _ hft] <;> simp
  have hP : P.card = 5 := by
    change (Finset.univ.erase (f u)).card = 5
    rw [Finset.card_erase_of_mem (Finset.mem_univ (f u))] <;> simp
  have hRP : R = P := Finset.eq_of_subset_of_card_le hRPsub (by rw [hP, hR])
  have hex (x : Fin G.n) : ∃ i : Fin 5, x ∈ D → f (t i) = f x := by
    by_cases hx : x ∈ D
    · have hm : f x ∈ P :=
        Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hx).2, Finset.mem_univ _⟩
      rw [← hRP] at hm
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
      exact ⟨i, fun _ => hi⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  choose c hc using hex
  refine ⟨c, ?_, ?_, ?_, ?_⟩
  · intro i
    have hm : t i ∈ D := Finset.mem_filter.mpr
      ⟨Finset.mem_union.mpr (Or.inr (htT i)), hfu i⟩
    exact ⟨hm, hft (hc _ hm)⟩
  · intro x hx y hy hadj he
    apply hf.1 x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hadj
    exact (hc x hx).symm.trans ((congrArg (fun i => f (t i)) he).trans (hc y hy))
  · intro e he
    have hab : t e.1 ≠ t e.2 := fun h => (ne_of_lt (hE e he).1) (htinj h)
    have hn : [u, v, t e.1, t e.2].Nodup := by
      simp [huv, (htu e.1).symm, (htu e.2).symm, (htv e.1).symm,
        (htv e.2).symm, hab]
    have hs : ({u, v, t e.1, t e.2} : Finset (Fin G.n)) ⊆ T := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with h | h | h | h
      · exact h.symm ▸ hu
      · exact h.symm ▸ hv
      · exact h.symm ▸ htT e.1
      · exact h.symm ▸ htT e.2
    have hw := PaperFour.FixedSingleMatePath.fixed_single_mate_path
      G T A u v (t e.1) (t e.2) f hn hs hAT hf (hfail e he)
    refine C21.Within.mono ?_ hw
    intro x hx
    have hd : x ∈ D := by
      refine Finset.mem_filter.mpr ⟨hx.1, ?_⟩
      intro h
      rcases hx.2 with ha | hb
      · exact hfu e.1 (ha.symm.trans h)
      · exact hfu e.2 (hb.symm.trans h)
    refine ⟨hd, ?_⟩
    rcases hx.2 with ha | hb
    · exact Or.inl (hft ((hc x hd).trans ha))
    · exact Or.inr (hft ((hc x hd).trans hb))
  · apply fiveRequest_card_le E (fun e he => (hE e he).1)
    intro i j k heij heik hejk
    have hij := hE (i, j) heij
    have hik := hE (i, k) heik
    have hjk := hE (j, k) hejk
    have hnij : t i ≠ t j := fun h => (ne_of_lt hij.1) (htinj h)
    have hnik : t i ≠ t k := fun h => (ne_of_lt hik.1) (htinj h)
    have hnjk : t j ≠ t k := fun h => (ne_of_lt hjk.1) (htinj h)
    let I : Finset (Fin G.n) := {t i, t j, t k}
    have hIT : I ⊆ T := by
      intro x hx
      simp only [I, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with h | h | h
      · exact h.symm ▸ htT i
      · exact h.symm ▸ htT j
      · exact h.symm ▸ htT k
    have hI : G.graph.IsIndepSet (↑I : Set (Fin G.n)) := by
      intro x hx y hy hxy
      change x ∈ I at hx
      change y ∈ I at hy
      simp only [I, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
        rw [hx, hy] at hxy ⊢
      all_goals
        first
        | exact (hxy rfl).elim
        | exact hij.2
        | exact hik.2
        | exact hjk.2
        | exact fun h => hij.2 h.symm
        | exact fun h => hik.2 h.symm
        | exact fun h => hjk.2 h.symm
    have hcard : I.card = 3 := by
      simp [I, Finset.card_insert_of_notMem, hnij, hnik, hnjk]
    have hle := hind I hIT hI
    omega

end PaperFour.CompletionFivePaletteInput

#print axioms PaperFour.CompletionFivePaletteInput.completion_five_palette_input
