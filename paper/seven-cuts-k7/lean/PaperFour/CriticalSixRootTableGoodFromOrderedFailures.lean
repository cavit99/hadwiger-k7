import PaperFour.CriticalSixOmittedPairConsecutiveContacts
import PaperFour.FourRootAllPairingsModel

namespace PaperFour.CriticalSixRootTableGoodFromOrderedFailures
open C21 C21.Graph Finset
open scoped Classical
private theorem orderedRootNodupSplit {α : Type*} (L R : List α)
    (h : (L ++ R).Nodup) :
    L.Nodup ∧ R.Nodup ∧ ∀ x ∈ R, x ∉ L := by
  induction L with
  | nil => exact ⟨by simp, h, by simp⟩
  | cons a L ih =>
    change (a :: (L ++ R)).Nodup at h
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp h
    obtain ⟨hL, hR, hd⟩ := ih ht
    refine ⟨List.nodup_cons.mpr ⟨?_, hL⟩, hR, ?_⟩
    · intro hm
      exact ha (List.mem_append.mpr (Or.inl hm))
    · intro x hx hm
      rcases List.mem_cons.mp hm with e | hm
      · exact ha (List.mem_append.mpr (Or.inr (e ▸ hx)))
      · exact hd x hx hm

theorem critical_six_root_table_good_from_ordered_failures : ∀ (G : Graph) (A : Finset (Fin G.n)) (t : Fin 7 → Fin G.n) (f : Fin 7 → Fin 7 → Bool), SevenColour.CriticalAt 6 G → Function.Injective t → (∀ x, x ∈ G.boundary A ↔ ∃ i, t i = x) → (∀ i j, i ≠ j → (f i j = true ↔ ¬ G.graph.Adj (t i) (t j))) → let linked := fun a b c d : Fin 7 => ∃ X Y : Finset (Fin G.n), Disjoint X Y ∧ t a ∈ X ∧ t b ∈ X ∧ t c ∈ Y ∧ t d ∈ Y ∧ X ⊆ insert (t a) (insert (t b) A) ∧ Y ⊆ insert (t c) (insert (t d) A) ∧ (∀ x ∈ X, ∀ y ∈ X, Within G.graph (fun z => z ∈ X) x y) ∧ (∀ x ∈ Y, ∀ y ∈ Y, Within G.graph (fun z => z ∈ Y) x y); (∀ a b c d i j k : Fin 7, [a,b,c,d,i,j,k].Nodup → ¬ linked a b c d → ∃ (r : Fin 4 → Fin 7) (H : SimpleGraph (Fin G.n)), Function.Injective r ∧ ({r 0,r 2} : Finset (Fin 7)) = {a,b} ∧ ({r 1,r 3} : Finset (Fin 7)) = {c,d} ∧ (∀ l, H.Adj (t (r l)) (t (r (l + 1)))) ∧ (∀ x ∈ A, ∀ y ∈ A, G.graph.Adj x y → H.Adj x y) ∧ (∀ x ∈ A, ∀ l, G.graph.Adj x (t (r l)) → H.Adj x (t (r l))) ∧ (∀ (I : Finset (Fin 4)) (J : SimpleGraph (Sum (↥A) (↥I))), Nonempty (C21.Model J H) → ∃ h : Sum (↥A) (↥I) → Fin 4, ∀ x y, J.Adj x y → h x ≠ h y)) → (∀ a b c d i j x y : Fin 7, [a,b,c,d].Nodup → [i,j,x,y].Nodup → ¬ linked a b c d → (({a,b,c,d} : Finset (Fin 7)) ∩ {i,j,x,y}).card ≤ 2 → linked i j x y) → (∀ a b c d i j k : Fin 7, [a,b,c,d,i,j,k].Nodup → ¬ linked a b c d → f i j = true → [a,b,c,d].any (f k) = false ∧ f a c = false ∧ f a d = false ∧ f b c = false ∧ f b d = false) ∧ (∀ a b c d : Fin 7, [a,b,c,d].Nodup → ((f a b = false ∧ f c d = false) ∨ (f a c = false ∧ f b d = false) ∨ (f a d = false ∧ f b c = false)) → linked a b c d ∧ linked a c b d ∧ linked a d b c → let R := ([a,b,c,d] : List (Fin 7)).toFinset; ∃ M : C21.Model (⊤ : SimpleGraph (↥R)) G.graph, (∀ i : ↥R, M.bag i (t i.val)) ∧ (∀ i x, M.bag i x → x ∈ A ∪ R.image t)) := by
  classical
  intro G A t f hcrit ht hT hf
  dsimp only
  intro horder hshare
  have falseOfAdj (p q : Fin 7) (h : G.graph.Adj (t p) (t q)) : f p q = false := by
    have hpq : p ≠ q := by
      intro e
      rw [e] at h
      first
      | exact G.graph.loopless _ h
      | simpa using h
    cases he : f p q with
    | false => rfl
    | true => exact (((hf p q hpq).mp he) h).elim
  have adjOfFalse (p q : Fin 7) (hne : p ≠ q) (h : f p q = false) :
      G.graph.Adj (t p) (t q) := by
    by_contra hn
    have hh := (hf p q hne).mpr hn
    simp [h] at hh
  constructor
  · intro a b c d i j k hn hfail hfij
    obtain ⟨r, H, hr, heven, hodd, hcycle, hinside, hcontact, hcolor⟩ :=
      horder a b c d i j k hn hfail
    obtain ⟨hn₄, hn₃, hsep⟩ := orderedRootNodupSplit [a,b,c,d] [i,j,k] hn
    let U : Finset (Fin 7) := {a,b,c,d}
    let O : Finset (Fin 7) := {i,j,k}
    have hOU (z : Fin 7) (hz : z ∈ O) : z ∉ U := by
      have ho : z ∈ ([i,j,k] : List (Fin 7)) := by
        simpa only [O, Finset.mem_insert, Finset.mem_singleton, List.mem_cons,
          List.not_mem_nil, or_false] using hz
      simpa only [U, Finset.mem_insert, Finset.mem_singleton, List.mem_cons,
        List.not_mem_nil, or_false] using hsep z ho
    have hcover (z : Fin 7) : z ∈ U ∨ z ∈ O := by
      let L : List (Fin 7) := [a,b,c,d,i,j,k]
      have hnL : L.Nodup := hn
      have hc : L.toFinset.card = L.length := by
        first
        | exact List.toFinset_card_of_nodup hnL
        | exact hnL.toFinset_card
        | exact?
      have hcu : (Finset.univ : Finset (Fin 7)).card = 7 := by
        first | simp | decide
      have heq : L.toFinset = Finset.univ := by
        refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
        rw [hc, hcu]
        exact Nat.le_refl 7
      have hz : z ∈ L.toFinset := heq.symm ▸ Finset.mem_univ z
      simp only [L, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
      simp only [U, O, Finset.mem_insert, Finset.mem_singleton]
      rcases hz with e | e | e | e | e
      · exact Or.inl (Or.inl e)
      · exact Or.inl (Or.inr (Or.inl e))
      · exact Or.inl (Or.inr (Or.inr (Or.inl e)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr e)))
      · exact Or.inr e
    have hU (z : Fin 7) :
        z ∈ U ↔ z ∈ ({a,b} : Finset (Fin 7)) ∨ z ∈ ({c,d} : Finset (Fin 7)) := by
      simp only [U, Finset.mem_insert, Finset.mem_singleton, or_assoc]
    have hrU (l : Fin 4) : r l ∈ U := by
      have hall : ∀ m : Fin 4, m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by decide
      rcases hall l with e | e | e | e
      · rw [e]
        exact (hU _).mpr (Or.inl (by rw [← heven]; simp))
      · rw [e]
        exact (hU _).mpr (Or.inr (by rw [← hodd]; simp))
      · rw [e]
        exact (hU _).mpr (Or.inl (by rw [← heven]; simp))
      · rw [e]
        exact (hU _).mpr (Or.inr (by rw [← hodd]; simp))
    have hUr (z : Fin 7) (hz : z ∈ U) : ∃ l : Fin 4, r l = z := by
      have hs := (hU z).mp hz
      rw [← heven, ← hodd] at hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with hs | hs <;> rcases hs with e | e
      · exact ⟨0, e.symm⟩
      · exact ⟨2, e.symm⟩
      · exact ⟨1, e.symm⟩
      · exact ⟨3, e.symm⟩
    have hS : Finset.image (t ∘ r) Finset.univ ⊆ G.boundary A := by
      intro x hx
      obtain ⟨l, _, hl⟩ := Finset.mem_image.mp hx
      exact (hT x).mpr ⟨r l, hl⟩
    have hdiff :
        G.boundary A \ Finset.image (t ∘ r) Finset.univ = {t i,t j,t k} := by
      have hOimage : O.image t = {t i,t j,t k} := by
        simp only [O, Finset.image_insert, Finset.image_singleton]
      rw [← hOimage]
      ext x
      constructor
      · intro hx
        obtain ⟨hxT, hxS⟩ := Finset.mem_sdiff.mp hx
        obtain ⟨z, hz⟩ := (hT x).mp hxT
        rcases hcover z with hu | ho
        · obtain ⟨l, hl⟩ := hUr z hu
          exact (hxS (Finset.mem_image.mpr
            ⟨l, Finset.mem_univ _, (congrArg t hl).trans hz⟩)).elim
        · exact Finset.mem_image.mpr ⟨z, ho, hz⟩
      · intro hx
        obtain ⟨z, ho, hz⟩ := Finset.mem_image.mp hx
        refine Finset.mem_sdiff.mpr ⟨(hT x).mpr ⟨z, hz⟩, ?_⟩
        intro hxS
        obtain ⟨l, _, hl⟩ := Finset.mem_image.mp hxS
        have e : r l = z := ht (hl.trans hz.symm)
        exact hOU z ho (e ▸ hrU l)
    have hi : i ∈ O := by simp [O]
    have hj : j ∈ O := by simp [O]
    have hk : k ∈ O := by simp [O]
    have hiR (l : Fin 4) : i ≠ r l := fun e => hOU i hi (e.symm ▸ hrU l)
    have hjR (l : Fin 4) : j ≠ r l := fun e => hOU j hj (e.symm ▸ hrU l)
    have hkR (l : Fin 4) : k ≠ r l := fun e => hOU k hk (e.symm ▸ hrU l)
    have hij : i ≠ j := fun e => (List.nodup_cons.mp hn₃).1 (by simp [e])
    have hik : i ≠ k := fun e => (List.nodup_cons.mp hn₃).1 (by simp [e])
    have hjk : j ≠ k := fun e =>
      (List.nodup_cons.mp (List.nodup_cons.mp hn₃).2).1 (by simp [e])
    have htn : [t i,t j,t k].Nodup := by
      simp [List.nodup_cons, ht.eq_iff, hij, hik, hjk]
    have hsmall (x y : Fin 7) : (U ∩ {i,j,x,y}).card ≤ 2 := by
      have hs : U ∩ {i,j,x,y} ⊆ ({x,y} : Finset (Fin 7)) := by
        intro z hz
        obtain ⟨hu, hm⟩ := Finset.mem_inter.mp hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with e | e | e | e
        · exact (hOU i hi (e ▸ hu)).elim
        · exact (hOU j hj (e ▸ hu)).elim
        · exact Or.inl e
        · exact Or.inr e
      refine (Finset.card_le_card hs).trans ?_
      have hp :
          ({x,y} : Finset (Fin 7)).card ≤ ({y} : Finset (Fin 7)).card + 1 := by
        first | exact Finset.card_insert_le _ _ | exact?
      simpa only [Finset.card_singleton] using hp
    have hdemand (x y : Fin 7) (hix : i ≠ x) (hiy : i ≠ y)
        (hjx : j ≠ x) (hjy : j ≠ y) (hxy : x ≠ y) :=
      hshare a b c d i j x y hn₄
        (by simp [List.nodup_cons, hij, hix, hiy, hjx, hjy, hxy]) hfail (hsmall x y)
    have hnext : ∀ l : Fin 4, l ≠ l + 1 := by decide
    have hcon :=
      PaperFour.CriticalSixOmittedPairConsecutiveContacts.critical_six_omitted_pair_consecutive_contacts
        G A (t ∘ r) H (t i) (t j) (t k) hcrit (ht.comp hr) hS hdiff htn
        ((hf i j hij).mp hfij) hcycle hinside hcontact hcolor
        (by
          intro l _
          obtain ⟨X, Y, hXY, hXi, hXj, hYk, hYr, hX, hY, hCX, hCY⟩ :=
            hdemand k (r l) hik (hiR l) hjk (hjR l) (hkR l)
          exact ⟨X, Y, hXY, hX, hY, hXi, hXj, hYk, hYr, hCX, hCY⟩)
        (by
          intro l _
          obtain ⟨X, Y, hXY, hXi, hXj, hYl, hYr, hX, hY, hCX, hCY⟩ :=
            hdemand (r l) (r (l + 1)) (hiR l) (hiR (l + 1))
              (hjR l) (hjR (l + 1)) (fun e => hnext l (hr e))
          exact ⟨X, Y, hXY, hX, hY, hXi, hXj, hYl, hYr, hCX, hCY⟩)
    have hval (z : Fin 7) (hz : z ∈ U) : f k z = false := by
      obtain ⟨l, e⟩ := hUr z hz
      rw [← e]
      exact falseOfAdj k (r l) (hcon.1 l)
    have hcross (p q : Fin 7) (hp : p ∈ ({a,b} : Finset (Fin 7)))
        (hq : q ∈ ({c,d} : Finset (Fin 7))) : G.graph.Adj (t p) (t q) := by
      rw [← heven] at hp
      rw [← hodd] at hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with ep | ep <;> rcases hq with eq | eq <;> rw [ep, eq]
      · exact hcon.2 0
      · exact (hcon.2 3).symm
      · exact (hcon.2 1).symm
      · exact hcon.2 2
    refine ⟨?_, falseOfAdj a c (hcross a c (by simp) (by simp)),
      falseOfAdj a d (hcross a d (by simp) (by simp)),
      falseOfAdj b c (hcross b c (by simp) (by simp)),
      falseOfAdj b d (hcross b d (by simp) (by simp))⟩
    have ha := hval a (by simp [U])
    have hb := hval b (by simp [U])
    have hc := hval c (by simp [U])
    have hd := hval d (by simp [U])
    simp [List.any, ha, hb, hc, hd]
  · intro a b c d hn hm hlinks
    have hout (l : Fin 7) : t l ∉ A := by
      have hz : t l ∈ G.boundary A := (hT _).mpr ⟨l, rfl⟩
      first
      | exact ((mem_vertexBoundary G.graph A (t l)).mp hz).1
      | exact (Finset.mem_sdiff.mp hz).2
      | exact (Finset.mem_filter.mp hz).2.1
      | exact (Finset.mem_filter.mp hz).2.2
      | solve
        | intro ha
          simp [C21.Graph.boundary, ha] at hz <;> aesop
      | exact?
    have ha := (List.nodup_cons.mp hn).1
    have hn' := (List.nodup_cons.mp hn).2
    have hb := (List.nodup_cons.mp hn').1
    have hc := (List.nodup_cons.mp (List.nodup_cons.mp hn').2).1
    have hadj :
        G.graph.Adj (t a) (t b) ∧ G.graph.Adj (t c) (t d) ∨
        G.graph.Adj (t a) (t c) ∧ G.graph.Adj (t b) (t d) ∨
        G.graph.Adj (t a) (t d) ∧ G.graph.Adj (t b) (t c) := by
      rcases hm with ⟨hab, hcd⟩ | ⟨hac, hbd⟩ | ⟨had, hbc⟩
      · exact Or.inl ⟨adjOfFalse a b (fun e => ha (by simp [e])) hab,
          adjOfFalse c d (fun e => hc (by simp [e])) hcd⟩
      · exact Or.inr (Or.inl ⟨adjOfFalse a c (fun e => ha (by simp [e])) hac,
          adjOfFalse b d (fun e => hb (by simp [e])) hbd⟩)
      · exact Or.inr (Or.inr ⟨adjOfFalse a d (fun e => ha (by simp [e])) had,
          adjOfFalse b c (fun e => hb (by simp [e])) hbc⟩)
    exact PaperFour.FourRootAllPairingsModel.four_root_all_pairings_model
      G t A a b c d ht hn hout hadj hlinks

end PaperFour.CriticalSixRootTableGoodFromOrderedFailures

#print axioms PaperFour.CriticalSixRootTableGoodFromOrderedFailures.critical_six_root_table_good_from_ordered_failures
