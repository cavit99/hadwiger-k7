import PaperFour.CommonWitness
import PaperFour.CommonClique
import PaperFour.OddAlternatives
import PaperFour.InducedOdd

namespace PaperFour.IntersectingCommonLabelShape
open C21 C21.Graph Finset
open scoped Classical
private theorem common_root_of_intersecting_stable_triples
    (G : Graph) (T : Finset (Fin G.n)) :
    let stable := fun (X : Finset (Fin G.n)) =>
      G.graph.IsIndepSet (↑X : Set (Fin G.n))
    let S := (T.powersetCard 3).filter stable
    T.card = 7 →
    (∀ U ∈ S, ∀ V ∈ S, ¬ Disjoint U V) →
    (∀ X ⊆ T, X.card = 4 → ¬ stable X) →
    (∀ r a b c d : Fin G.n, [r,a,b,c,d].Nodup →
      ({r,a,b,c,d} : Finset (Fin G.n)) ⊆ T →
      (∀ x ∈ ({a,b,c,d} : Finset (Fin G.n)), ¬ G.graph.Adj r x) →
      ¬ (¬ G.graph.Adj a b ∧ ¬ G.graph.Adj b c ∧
        ¬ G.graph.Adj c d ∧ ¬ G.graph.Adj d a)) →
    (∀ U ∈ S, ∃ X Y : Finset (Fin G.n),
      X.card = 2 ∧ Y.card = 2 ∧ stable X ∧ stable Y ∧ X ∪ Y = T \ U) →
    ∃ r ∈ T, ∀ U ∈ S, r ∈ U := by
  classical
  intro stable S hT hinter hfour hcycle hpairs
  have data {A : Finset (Fin G.n)} (hA : A ∈ S) :
      A ⊆ T ∧ A.card = 3 ∧ stable A := by
    simpa only [S, Finset.mem_filter, Finset.mem_powersetCard, and_assoc] using hA
  have small (A : Finset (Fin G.n)) (hA : A ⊆ T) (hs : stable A) :
      A.card ≤ 3 := by
    by_contra h
    obtain ⟨B, hBA, hB⟩ := Finset.exists_subset_card_eq (show 4 ≤ A.card by omega)
    exact hfour B (fun _ hx => hA (hBA hx)) hB
      (fun x hx y hy hxy => hs (hBA hx) (hBA hy) hxy)
  by_contra hroot
  let cover := fun F : Finset (Finset (Fin G.n)) =>
    ∀ x ∈ T, ∃ A ∈ F, x ∉ A
  have hcoverS : cover S := by
    intro x hx
    by_contra h
    exact hroot ⟨x, hx, fun A hA => by
      by_contra hxA
      exact h ⟨A, hA, hxA⟩⟩
  let D := S.powerset.filter cover
  have hD : D.Nonempty :=
    ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun _ h => h), hcoverS⟩⟩
  obtain ⟨F, hFD, hmin⟩ := Finset.exists_min_image D Finset.card hD
  have hFS : F ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hFD).1
  have hcov : cover F := (Finset.mem_filter.mp hFD).2
  have hpriv : ∀ A ∈ F, ∃ x ∈ T, ∀ B ∈ F, B ≠ A → x ∈ B := by
    intro A hA
    have hno : ¬ cover (F.erase A) := by
      intro hc
      have hm : F.erase A ∈ D := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (fun _ hb => hFS (Finset.mem_erase.mp hb).2), hc⟩
      have hh := hmin (F.erase A) hm
      change F.card ≤ (F.erase A).card at hh
      rw [Finset.card_erase_of_mem hA] at hh
      have hp := Finset.card_pos.mpr ⟨A, hA⟩
      omega
    unfold cover at hno
    push_neg at hno
    obtain ⟨x, hx, hh⟩ := hno
    exact ⟨x, hx, fun B hB hBA => hh B (Finset.mem_erase.mpr ⟨hBA, hB⟩)⟩
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  obtain ⟨A₀, hA₀, _⟩ := hcov z hz
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < A₀.card by
    rw [(data (hFS hA₀)).2.1]
    decide)
  obtain ⟨B₀, hB₀, hxB⟩ := hcov x ((data (hFS hA₀)).1 hx)
  have hBA₀ : B₀ ≠ A₀ := fun e => hxB (e.symm ▸ hx)
  have hab : ∃ y, y ∈ A₀ ∧ y ∈ B₀ := by
    by_contra h
    apply hinter A₀ (hFS hA₀) B₀ (hFS hB₀)
    apply Finset.disjoint_left.mpr
    intro v hvA hvB
    exact h ⟨v, hvA, hvB⟩
  obtain ⟨y, hyA, hyB⟩ := hab
  obtain ⟨C₀, hC₀, hyC⟩ := hcov y ((data (hFS hA₀)).1 hyA)
  have hCA₀ : C₀ ≠ A₀ := fun e => hyC (e.symm ▸ hyA)
  have hCB₀ : C₀ ≠ B₀ := fun e => hyC (e.symm ▸ hyB)
  have hF3 : 3 ≤ F.card := by
    have hs : ({C₀,B₀,A₀} : Finset _) ⊆ F := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with e | e | e
      · exact e.symm ▸ hC₀
      · exact e.symm ▸ hB₀
      · exact e.symm ▸ hA₀
    have hc : ({C₀,B₀,A₀} : Finset _).card = 3 := by
      simp [Finset.card_insert_of_notMem, hCA₀, hCB₀, hBA₀]
    simpa only [hc] using Finset.card_le_card hs
  obtain ⟨f, hf, hmem⟩ :=
    CommonWitness.empty_intersection_witness (Fin G.n) F T hcov hpriv
  let w : ↥F → Fin G.n := fun A => (f A).val
  have hw : Function.Injective w := fun _ _ e => hf (Subtype.ext e)
  let W : Finset (Fin G.n) := Finset.univ.image w
  have hwW (A : ↥F) : w A ∈ W := Finset.mem_image.mpr ⟨A, Finset.mem_univ _, rfl⟩
  have hWT : W ⊆ T := by
    intro a ha
    obtain ⟨A, _, e⟩ := Finset.mem_image.mp ha
    exact e ▸ (f A).property
  have hcardW : W.card = F.card := by
    dsimp [W]
    rw [Finset.card_image_of_injective _ hw, Finset.card_attach]
  have third (A B : ↥F) (hAB : A ≠ B) : ∃ C : ↥F, C ≠ A ∧ C ≠ B := by
    have hB : B.val ∈ F.erase A.val :=
      Finset.mem_erase.mpr ⟨fun e => hAB (Subtype.ext e.symm), B.property⟩
    have hp : 0 < ((F.erase A.val).erase B.val).card := by
      rw [Finset.card_erase_of_mem hB, Finset.card_erase_of_mem A.property]
      omega
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hp
    obtain ⟨hcB, hc'⟩ := Finset.mem_erase.mp hc
    obtain ⟨hcA, hcF⟩ := Finset.mem_erase.mp hc'
    exact ⟨⟨c, hcF⟩, fun e => hcA (congrArg Subtype.val e),
      fun e => hcB (congrArg Subtype.val e)⟩
  have wmem (A B : ↥F) : w A ∈ B.val ↔ A ≠ B := hmem A B
  have hsF (A : ↥F) : stable A.val := (data (hFS A.property)).2.2
  have hsW : stable W := by
    intro a ha b hb hab'
    obtain ⟨A, _, ea⟩ := Finset.mem_image.mp (show a ∈ W from ha)
    obtain ⟨B, _, eb⟩ := Finset.mem_image.mp (show b ∈ W from hb)
    have hAB : A ≠ B := fun e => hab' (ea.symm.trans ((congrArg w e).trans eb))
    obtain ⟨C, hCA, hCB⟩ := third A B hAB
    rw [← ea, ← eb] at hab' ⊢
    exact hsF C ((wmem A C).2 hCA.symm) ((wmem B C).2 hCB.symm) hab'
  have hW3 : W.card = 3 := by
    have h := small W hWT hsW
    omega
  have hWS : W ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_powersetCard.mpr ⟨hWT, hW3⟩, hsW⟩
  have hextra (A : ↥F) : ∃ u ∈ A.val, u ∉ W := by
    by_contra! h
    have he : A.val = W := Finset.eq_of_subset_of_card_le h (by
      rw [hW3, (data (hFS A.property)).2.1])
    have hm := hwW A
    rw [← he] at hm
    exact (wmem A A).mp hm rfl
  choose u hu using hextra
  have huT (A : ↥F) : u A ∈ T := (data (hFS A.property)).1 (hu A).1
  have hwu (A B : ↥F) : w A ≠ u B := fun e => (hu B).2 (e ▸ hwW A)
  have huu (A B : ↥F) (hAB : A ≠ B) : u A ≠ u B := by
    intro e
    have hcross (v : Fin G.n) (hv : v ∈ W) : ¬ G.graph.Adj (u A) v := by
      obtain ⟨E, _, he⟩ := Finset.mem_image.mp hv
      rw [← he]
      by_cases hEA : E = A
      · have hEB : E ≠ B := fun e' => hAB (hEA.symm.trans e')
        rw [e]
        exact hsF B (hu B).1 ((wmem E B).2 hEB) (Ne.symm (hwu E B))
      · exact hsF A (hu A).1 ((wmem E A).2 hEA) (Ne.symm (hwu E A))
    have hs : stable (insert (u A) W) := by
      intro a ha b hb hab'
      rcases Finset.mem_insert.mp ha with ea | ha
      · rcases Finset.mem_insert.mp hb with eb | hb
        · exact False.elim (hab' (ea.trans eb.symm))
        · rw [ea]
          exact hcross b hb
      · rcases Finset.mem_insert.mp hb with eb | hb
        · rw [eb]
          exact fun hadj => hcross a ha hadj.symm
        · exact hsW ha hb hab'
    have hsub : insert (u A) W ⊆ T := by
      intro v hv
      rcases Finset.mem_insert.mp hv with ev | hv
      · exact ev.symm ▸ huT A
      · exact hWT hv
    exact hfour _ hsub (by rw [Finset.card_insert_of_notMem (hu A).2, hW3]) hs
  have adjExtra (A B : ↥F) (hAB : A ≠ B) : G.graph.Adj (u A) (u B) := by
    by_contra hn
    obtain ⟨C, hCA, hCB⟩ := third A B hAB
    have hn₀ : [w C,w A,w B,u A,u B].Nodup := by
      simp [List.nodup_cons, hw.ne hCA, hw.ne hCB, hw.ne hAB, hwu, huu A B hAB]
    have hn₁ : ({w C,w A,w B,u A,u B} : Finset _) ⊆ T := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with e | e | e | e | e
      · exact e.symm ▸ hWT (hwW C)
      · exact e.symm ▸ hWT (hwW A)
      · exact e.symm ▸ hWT (hwW B)
      · exact e.symm ▸ huT A
      · exact e.symm ▸ huT B
    have hn₂ : ∀ v ∈ ({w A,w B,u A,u B} : Finset _), ¬ G.graph.Adj (w C) v := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with e | e | e | e
      · exact e.symm ▸ hsW (hwW C) (hwW A) (hw.ne hCA)
      · exact e.symm ▸ hsW (hwW C) (hwW B) (hw.ne hCB)
      · exact e.symm ▸ hsF A ((wmem C A).2 hCA) (hu A).1 (hwu C A)
      · exact e.symm ▸ hsF B ((wmem C B).2 hCB) (hu B).1 (hwu C B)
    exact hcycle _ _ _ _ _ hn₀ hn₁ hn₂
      ⟨hsW (hwW A) (hwW B) (hw.ne hAB),
        hsF A ((wmem B A).2 hAB.symm) (hu A).1 (hwu B A), hn,
        hsF B (hu B).1 ((wmem A B).2 hAB) (Ne.symm (hwu A B))⟩
  obtain ⟨X, Y, _, _, hX, hY, he⟩ := hpairs W hWS
  have side (A : ↥F) : u A ∈ X ∨ u A ∈ Y := by
    apply Finset.mem_union.mp
    rw [he]
    exact Finset.mem_sdiff.mpr ⟨huT A, (hu A).2⟩
  have separate {P : Finset (Fin G.n)} (hs : stable P) {A B : ↥F}
      (hAB : A ≠ B) (ha : u A ∈ P) (hb : u B ∈ P) : False :=
    hs ha hb (huu A B hAB) (adjExtra A B hAB)
  let A : ↥F := ⟨A₀, hA₀⟩
  let B : ↥F := ⟨B₀, hB₀⟩
  let C : ↥F := ⟨C₀, hC₀⟩
  have hBA : B ≠ A := fun e => hBA₀ (congrArg Subtype.val e)
  have hCA : C ≠ A := fun e => hCA₀ (congrArg Subtype.val e)
  have hCB : C ≠ B := fun e => hCB₀ (congrArg Subtype.val e)
  rcases side A with ha | ha
  · have hb := (side B).resolve_left (fun hb => separate hX hBA hb ha)
    have hc := (side C).resolve_left (fun hc => separate hX hCA hc ha)
    exact separate hY hCB hc hb
  · have hb := (side B).resolve_right (fun hb => separate hY hBA hb ha)
    have hc := (side C).resolve_right (fun hc => separate hY hCA hc ha)
    exact separate hX hCB hc hb
private theorem triangle_free_six_colouring_or_pentagon
    (V : Type) [Fintype V] (H : SimpleGraph V)
    (hcard : Fintype.card V = 6)
    (htri : ∀ a b c : V, H.Adj a b → H.Adj b c → ¬ H.Adj c a)
    (hincident : ∀ a : V, ∃ b, H.Adj a b) :
    (∃ c : V → Fin 2, ∀ a b, H.Adj a b → c a ≠ c b) ∨
    ∃ (p : Fin 5 → V) (x : V), Function.Injective p ∧
      (∀ i, p i ≠ x) ∧ (∀ v, v = x ∨ ∃ i, p i = v) ∧
      (∀ i j : Fin 5, H.Adj (p i) (p j) ↔ i + 1 = j ∨ j + 1 = i) ∧
      ((∀ i : Fin 5, H.Adj x (p i) ↔ i = 0) ∨
       (∀ i : Fin 5, H.Adj x (p i) ↔ i = 0 ∨ i = 2)) := by
  have normalize : ∀ s : Finset (Fin 5), s.Nonempty →
      (∀ i ∈ s, ∀ j ∈ s, ¬ (i + 1 = j ∨ j + 1 = i)) →
      ∃ k : Fin 5, (∀ i : Fin 5, k + i ∈ s ↔ i = 0) ∨
        (∀ i : Fin 5, k + i ∈ s ↔ i = 0 ∨ i = 2) := by decide
  have rotation : ∀ k i j : Fin 5,
      (k + i) + 1 = k + j ∨ (k + j) + 1 = k + i ↔
        i + 1 = j ∨ j + 1 = i := by decide
  have rotation_inj : ∀ k i j : Fin 5, k + i = k + j → i = j := by decide
  have rotation_surj : ∀ k i : Fin 5, ∃ j : Fin 5, k + j = i := by decide
  classical
  have hloop (u : V) (h : H.Adj u u) : False := htri u u u h h h
  let Q : SimpleGraph (Option V) :=
    { Adj := fun a b : Option V => ∃ u v : V, a = some u ∧ b = some v ∧ H.Adj u v
      symm := by
        constructor
        intro a b h
        obtain ⟨u, v, hu, hv, huv⟩ := h
        exact ⟨v, u, hv, hu, huv.symm⟩
      loopless := by
        constructor
        intro a h
        obtain ⟨u, v, hu, hv, huv⟩ := h
        have e : u = v := Option.some.inj (hu.symm.trans hv)
        exact hloop u (by simpa only [← e] using huv) }
  have qadj (a b : V) : Q.Adj (some a) (some b) ↔ H.Adj a b := by
    change (∃ u v : V, some a = some u ∧ some b = some v ∧ H.Adj u v) ↔ _
    constructor
    · rintro ⟨u, v, hu, hv, h⟩
      rw [← Option.some.inj hu, ← Option.some.inj hv] at h
      exact h
    · exact fun h => ⟨a, b, rfl, rfl, h⟩
  have some_of_adj {a b : Option V} (h : Q.Adj a b) : ∃ u : V, a = some u := by
    change (∃ u v : V, a = some u ∧ b = some v ∧ H.Adj u v) at h
    obtain ⟨u, v, hu, hv, huv⟩ := h
    exact ⟨u, hu⟩
  have qtri (a b c : Option V) (hab : Q.Adj a b) (hbc : Q.Adj b c) :
      ¬ Q.Adj c a := by
    obtain ⟨u, hu⟩ := some_of_adj hab
    obtain ⟨v, hv⟩ := some_of_adj hbc
    obtain ⟨w, hw⟩ := some_of_adj hbc.symm
    rw [hu, hv] at hab
    rw [hv, hw] at hbc
    rw [hw, hu, qadj]
    exact htri u v w ((qadj u v).1 hab) ((qadj v w).1 hbc)
  have strip {m : ℕ} (t : Fin m → Option V) (ht : Function.Injective t)
      (hh : ∀ i, ∃ j, Q.Adj (t i) (t j)) :
      ∃ p : Fin m → V, Function.Injective p ∧ ∀ i, t i = some (p i) := by
    have he (i : Fin m) : ∃ v, t i = some v := by
      obtain ⟨j, hj⟩ := hh i
      exact some_of_adj hj
    choose p hp using he
    refine ⟨p, ?_, hp⟩
    intro i j e
    apply ht
    rw [hp i, hp j, e]
  have hcardQ : Fintype.card (Option V) = 7 := by simp [hcard]
  rcases OddAlternatives.odd_alternatives (Option V) Q hcardQ qtri with
    hc | ⟨t, ht, htadj⟩ | ⟨t, ht, htadj⟩
  · obtain ⟨c⟩ := hc
    refine Or.inl ⟨fun v => c (some v), ?_⟩
    intro a b hab
    first
    | exact c.valid ((qadj a b).2 hab)
    | exact c.map_rel' ((qadj a b).2 hab)
    | exact c.map_rel ((qadj a b).2 hab)
  · obtain ⟨p, hp, he⟩ := strip t ht
      (fun i => ⟨i + 1, (htadj i (i + 1)).2 (Or.inl rfl)⟩)
    have hadj (i j : Fin 5) : H.Adj (p i) (p j) ↔ i + 1 = j ∨ j + 1 = i := by
      have h := htadj i j
      rw [he i, he j, qadj] at h
      exact h
    let R : Finset V := Finset.univ.image p
    have hR : R.card = 5 := by
      change (Finset.univ.image p).card = 5
      rw [Finset.card_image_of_injective _ hp, Finset.card_univ, Fintype.card_fin]
    have hrest : (Finset.univ \ R).card = 1 := by
      simp [Finset.card_sdiff, hcard, hR]
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hrest
    have hxout : x ∉ R := (Finset.mem_sdiff.mp (show x ∈ Finset.univ \ R by
      rw [hx]
      simp)).2
    have hpx (i : Fin 5) : p i ≠ x := fun e =>
      hxout (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, e⟩)
    have hspan (v : V) : v = x ∨ ∃ i, p i = v := by
      by_cases hv : v ∈ R
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hv
        exact Or.inr ⟨i, hi⟩
      · have hm : v ∈ Finset.univ \ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩
        rw [hx] at hm
        exact Or.inl (Finset.mem_singleton.mp hm)
    let N : Finset (Fin 5) := Finset.univ.filter (fun i => H.Adj x (p i))
    have hN (i : Fin 5) : i ∈ N ↔ H.Adj x (p i) := by simp [N]
    have hn : N.Nonempty := by
      obtain ⟨v, hv⟩ := hincident x
      rcases hspan v with e | ⟨i, hi⟩
      · rw [e] at hv
        exact False.elim (hloop x hv)
      · rw [← hi] at hv
        exact ⟨i, (hN i).2 hv⟩
    have hnind : ∀ i ∈ N, ∀ j ∈ N, ¬ (i + 1 = j ∨ j + 1 = i) := by
      intro i hi j hj hij
      exact htri x (p i) (p j) ((hN i).1 hi) ((hadj i j).2 hij) ((hN j).1 hj).symm
    obtain ⟨k, hk⟩ := normalize N hn hnind
    refine Or.inr ⟨fun i => p (k + i), x, ?_, fun i => hpx (k + i), ?_, ?_, ?_⟩
    · intro i j hij
      exact rotation_inj k i j (hp hij)
    · intro v
      rcases hspan v with hv | ⟨i, hi⟩
      · exact Or.inl hv
      · obtain ⟨j, hj⟩ := rotation_surj k i
        exact Or.inr ⟨j, (congrArg p hj).trans hi⟩
    · intro i j
      exact (hadj (k + i) (k + j)).trans (rotation k i j)
    · rcases hk with hk | hk
      · exact Or.inl (fun i => (hN (k + i)).symm.trans (hk i))
      · exact Or.inr (fun i => (hN (k + i)).symm.trans (hk i))
  · obtain ⟨p, hp, _⟩ := strip t ht
      (fun i => ⟨i + 1, (htadj i (i + 1)).2 (Or.inl rfl)⟩)
    have h := Fintype.card_le_of_injective p hp
    rw [Fintype.card_fin, hcard] at h
    omega
private def pentagonBase (two : Bool) : Fin 6 → Fin 6 → Bool :=
  Fin.lastCases
    (Fin.lastCases false (fun j => decide (j = 0 ∨ two = true ∧ j = 2)))
    (fun i => Fin.lastCases (decide (i = 0 ∨ two = true ∧ i = 2))
      (fun j => decide (i + 1 = j ∨ j + 1 = i)))

private def pentagonWithRoot (two : Bool) (N : Finset (Fin 6)) : Fin 7 → Fin 7 → Bool :=
  Fin.lastCases
    (Fin.lastCases false (fun j => decide (j ∈ N)))
    (fun i => Fin.lastCases (decide (i ∈ N)) (pentagonBase two i))

private def pentagonMatchable (two : Bool) (i j : Fin 6) : Bool :=
  decide ((i,j) ∈ ([(0,5),(5,0),(1,2),(2,1),(3,4),(4,3)] : List (Fin 6 × Fin 6)) ∨
    two = true ∧
      (i,j) ∈ ([(0,1),(1,0),(2,5),(5,2)] : List (Fin 6 × Fin 6)))

private theorem pentagon_matching_edge (two : Bool) (i j a b c d : Fin 6)
    (hij : pentagonBase two i j = true)
    (hab : pentagonBase two a b = true) (hcd : pentagonBase two c d = true)
    (hd : [i,j,a,b,c,d].Nodup) :
    pentagonMatchable two i j = true := by
  have table : ∀ (s : Bool) (u v : Fin 6),
      if pentagonBase s u v && !(pentagonMatchable s u v) then
        ∀ a b c d : Fin 6, pentagonBase s a b = true →
          pentagonBase s c d = true → ¬ [u,v,a,b,c,d].Nodup
      else True := by decide
  cases h : pentagonMatchable two i j with
  | true => rfl
  | false =>
      have hh := table two i j
      simp only [hij, h, Bool.not_false, Bool.and_self, if_true] at hh
      exact False.elim (hh a b c d hab hcd hd)

private def pentagonRelabel (swap : Bool) (i : Fin 7) : Fin 7 :=
  if swap then Equiv.swap (1 : Fin 7) 5 i else i

private theorem pentagon_relabel_injective (swap : Bool) :
    Function.Injective (pentagonRelabel swap) := by
  cases swap <;> intro i j h
  · exact h
  · exact (Equiv.swap (1 : Fin 7) 5).injective h

private theorem pentagon_relabel_root (swap : Bool) :
    pentagonRelabel swap 6 = 6 := by
  cases swap <;> decide

private abbrev pentagonCommon (two : Bool) (N : Finset (Fin 6)) (r : Fin 7) : Prop :=
  ∀ i ∈ N, ∀ j ∈ N, pentagonBase two i j = true →
    r = 6 ∨ r = i.castSucc ∨ r = j.castSucc

private abbrev pentagonSplit (two : Bool) (N : Finset (Fin 6))
    (r : Fin 7) (X Y : Finset (Fin 7)) : Prop :=
  pentagonCommon two N r ∧
    X.card = 3 ∧ Y.card = 3 ∧ Disjoint X Y ∧ X ∪ Y = Finset.univ.erase r ∧
    (∀ i ∈ X, ∀ j ∈ X, pentagonWithRoot two N i j = false) ∧
    (∀ i ∈ Y, ∀ j ∈ Y, pentagonWithRoot two N i j = false)

private theorem pentagon_root_shapes (two : Bool) (N : Finset (Fin 6))
    (htriangle : ∃ i ∈ N, ∃ j ∈ N, pentagonBase two i j = true)
    (hmatch : ∀ i ∈ N, ∀ j ∈ N, pentagonBase two i j = true →
      pentagonMatchable two i j = true)
    (hcycle : two = true → ¬ (0 ∈ N ∧ 1 ∈ N ∧ 2 ∈ N ∧ 5 ∈ N)) :
    (∃ r X Y, pentagonSplit two N r X Y) ∨
    ∃ swap : Bool, ∀ i j : Fin 7, i < j →
      (pentagonWithRoot two N (pentagonRelabel swap i) (pentagonRelabel swap j) = true ↔
        (i,j) ∈ ([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(2,5),(0,6),(1,6),(2,6)] :
          List (Fin 7 × Fin 7))) := by
  let all6 := fun f : Fin 6 → Bool => (List.finRange 6).all f
  let any6 := fun f : Fin 6 → Bool => (List.finRange 6).any f
  let all7 := fun f : Fin 7 → Bool => (List.finRange 7).all f
  have all6_spec (f : Fin 6 → Bool) : all6 f = true ↔ ∀ i, f i = true := by
    simp [all6, List.all_eq_true]
  have any6_spec (f : Fin 6 → Bool) : any6 f = true ↔ ∃ i, f i = true := by
    simp [any6, List.any_eq_true]
  have all7_spec (f : Fin 7 → Bool) : all7 f = true ↔ ∀ i, f i = true := by
    simp [all7, List.all_eq_true]
  have guard (P : Prop) [Decidable P] (b : Bool) :
      (if P then b else true) = true ↔ (P → b = true) := by
    by_cases h : P <;> simp [h]
  have neg_spec (b : Bool) : (!b) = true ↔ b = false := by
    cases b <;> decide
  let triangleB := fun (s : Bool) (A : Finset (Fin 6)) =>
    any6 (fun i => any6 (fun j => (decide (i ∈ A) && decide (j ∈ A)) &&
      pentagonBase s i j))
  let matchB := fun (s : Bool) (A : Finset (Fin 6)) =>
    all6 (fun i => all6 (fun j =>
      if i ∈ A ∧ j ∈ A ∧ pentagonBase s i j = true then
        pentagonMatchable s i j else true))
  let independentB := fun (s : Bool) (A : Finset (Fin 6)) (X : Finset (Fin 7)) =>
    all7 (fun i => all7 (fun j =>
      if i ∈ X ∧ j ∈ X then !(pentagonWithRoot s A i j) else true))
  let goodB := fun (s : Bool) (A : Finset (Fin 6)) (r : Fin 7)
      (X Y : Finset (Fin 7)) =>
    all6 (fun i => all6 (fun j =>
      if i ∈ A ∧ j ∈ A ∧ pentagonBase s i j = true then
        decide (r = 6 ∨ r = i.castSucc ∨ r = j.castSucc) else true)) &&
      (independentB s A X && independentB s A Y)
  have ht : triangleB two N = true := by
    obtain ⟨i, hi, j, hj, hij⟩ := htriangle
    simp only [triangleB, any6_spec, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨i, j, ⟨hi, hj⟩, hij⟩
  have hm : matchB two N = true := by
    simp only [matchB, all6_spec, guard]
    exact fun i j h => hmatch i h.1 j h.2.1 h.2.2
  have hc : decide (two = true → ¬ (0 ∈ N ∧ 1 ∈ N ∧ 2 ∈ N ∧ 5 ∈ N)) = true :=
    decide_eq_true hcycle
  have table : ∀ (s : Bool) (A : Finset (Fin 6)),
      (if (triangleB s A && matchB s A) &&
          decide (s = true → ¬ (0 ∈ A ∧ 1 ∈ A ∧ 2 ∈ A ∧ 5 ∈ A)) then
        goodB s A 0 {1,3,6} {2,4,5} ||
        (goodB s A 0 {2,4,6} {1,3,5} ||
        (goodB s A 2 {0,3,6} {1,4,5} ||
        (goodB s A 3 {0,2,6} {1,4,5} ||
          decide (s = true ∧ (A = {0,1,2} ∨ A = {0,2,5})))))
      else true) = true := by
    dsimp only [triangleB, matchB, goodB, independentB, all6, any6, all7]
    decide +kernel
  have split (r : Fin 7) (X Y : Finset (Fin 7)) (h : goodB two N r X Y = true)
      (hx : X.card = 3) (hy : Y.card = 3) (hd : Disjoint X Y)
      (hu : X ∪ Y = Finset.univ.erase r) : ∃ r X Y, pentagonSplit two N r X Y := by
    simp only [goodB, independentB, Bool.and_eq_true, all6_spec, all7_spec, guard,
      decide_eq_true_eq, neg_spec] at h
    exact ⟨r, X, Y, (fun i hi j hj hij => h.1 i j ⟨hi, hj, hij⟩), hx, hy, hd, hu,
      (fun i hi j hj => h.2.1 i j ⟨hi, hj⟩), (fun i hi j hj => h.2.2 i j ⟨hi, hj⟩)⟩
  have hh := table two N
  simp only [ht, hm, hc, Bool.and_self, if_true, Bool.or_eq_true, decide_eq_true_eq] at hh
  rcases hh with h | h | h | h | ⟨hs, hA | hA⟩
  · exact Or.inl (split 0 {1,3,6} {2,4,5} h (by decide) (by decide)
      (by decide) (by decide))
  · exact Or.inl (split 0 {2,4,6} {1,3,5} h (by decide) (by decide)
      (by decide) (by decide))
  · exact Or.inl (split 2 {0,3,6} {1,4,5} h (by decide) (by decide)
      (by decide) (by decide))
  · exact Or.inl (split 3 {0,2,6} {1,4,5} h (by decide) (by decide)
      (by decide) (by decide))
  · subst two
    subst N
    exact Or.inr ⟨false, by decide⟩
  · subst two
    subst N
    exact Or.inr ⟨true, by decide⟩
private def rootRemainder (G : Graph) (T : Finset (Fin G.n)) (r : Fin G.n) :
    SimpleGraph ↥(T.erase r) :=
  { Adj := fun a b => a ≠ b ∧ ¬ G.graph.Adj a.val b.val
    symm := by
      constructor
      intro a b h
      exact ⟨h.1.symm, fun e => h.2 e.symm⟩
    loopless := by
      constructor
      intro a h
      exact h.1 rfl }

private abbrev rootTriangleEdge (G : Graph) (T : Finset (Fin G.n)) (r : Fin G.n)
    (a b : ↥(T.erase r)) : Prop :=
  ¬ G.graph.Adj r a.val ∧ ¬ G.graph.Adj r b.val ∧ (rootRemainder G T r).Adj a b

private theorem stable_triple_mem (G : Graph) (T : Finset (Fin G.n))
    {a b c : Fin G.n} (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (eab : ¬ G.graph.Adj a b) (eac : ¬ G.graph.Adj a c) (ebc : ¬ G.graph.Adj b c) :
    ({a,b,c} : Finset (Fin G.n)) ∈
      (T.powersetCard 3).filter
        (fun (U : Finset (Fin G.n)) => G.graph.IsIndepSet (↑U : Set (Fin G.n))) := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with e | e | e
    · exact e.symm ▸ ha
    · exact e.symm ▸ hb
    · exact e.symm ▸ hc
  · simp [Finset.card_insert_of_notMem, hab, hac, hbc]
  · intro x hx y hy hxy
    change x ∈ ({a,b,c} : Finset _) at hx
    change y ∈ ({a,b,c} : Finset _) at hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with ex | ex | ex <;> rcases hy with ey | ey | ey <;>
      rw [ex, ey] at hxy ⊢ <;>
      first
      | exact False.elim (hxy rfl)
      | assumption
      | intro e; exact eab e.symm
      | intro e; exact eac e.symm
      | intro e; exact ebc e.symm
private theorem common_root_matching_data (G : Graph) (T : Finset (Fin G.n))
    (r : Fin G.n) :
    let stable := fun (X : Finset (Fin G.n)) =>
      G.graph.IsIndepSet (↑X : Set (Fin G.n))
    let S := (T.powersetCard 3).filter stable
    let R := ↥(T.erase r)
    let H := rootRemainder G T r
    let E := rootTriangleEdge G T r
    T.card = 7 → r ∈ T → S.Nonempty → (∀ U ∈ S, r ∈ U) →
    (∀ U ∈ S, ∃ X Y : Finset (Fin G.n),
      X.card = 2 ∧ Y.card = 2 ∧ stable X ∧ stable Y ∧ X ∪ Y = T \ U) →
    Fintype.card R = 6 ∧
    (∀ a b c : R, H.Adj a b → H.Adj b c → ¬ H.Adj c a) ∧
    (∀ U ∈ S, ∃ a b : R, E a b ∧ U = {r,a.val,b.val}) ∧
    (∃ a b : R, E a b) ∧
    ∀ a b : R, E a b → ∃ c d e f : R, [a,b,c,d,e,f].Nodup ∧
      H.Adj c d ∧ H.Adj e f ∧ ∀ w : R, w ∈ [a,b,c,d,e,f] := by
  classical
  intro stable S R H E hT hr hS hroot hpairs
  have hdata {U : Finset (Fin G.n)} (hU : U ∈ S) :
      U ⊆ T ∧ U.card = 3 ∧ stable U := by
    simpa only [S, Finset.mem_filter, Finset.mem_powersetCard, and_assoc] using hU
  have rne (a : R) : a.val ≠ r := (Finset.mem_erase.mp a.property).1
  have inT (a : R) : a.val ∈ T := (Finset.mem_erase.mp a.property).2
  have val_ne {a b : R} (h : a ≠ b) : a.val ≠ b.val :=
    fun e => h (Subtype.ext e)
  have htri (a b c : R) (hab : H.Adj a b) (hbc : H.Adj b c) (hca : H.Adj c a) :
      False := by
    have hm := stable_triple_mem G T (inT a) (inT b) (inT c)
      (val_ne hab.1) (val_ne hca.1.symm) (val_ne hbc.1)
      hab.2 (fun e => hca.2 e.symm) hbc.2
    have hh := hroot _ hm
    simpa [Finset.mem_insert, Finset.mem_singleton, (rne a).symm, (rne b).symm,
      (rne c).symm] using hh
  have represent (U : Finset (Fin G.n)) (hU : U ∈ S) :
      ∃ a b : R, E a b ∧ U = {r,a.val,b.val} := by
    have hrU := hroot U hU
    have hcard : (U.erase r).card = 2 := by
      rw [Finset.card_erase_of_mem hrU, (hdata hU).2.1]
    obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp hcard
    have ha : a ∈ U.erase r := by rw [he]; simp
    have hb : b ∈ U.erase r := by rw [he]; simp
    have haU := (Finset.mem_erase.mp ha).2
    have hbU := (Finset.mem_erase.mp hb).2
    let a' : R := ⟨a, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ha).1, (hdata hU).1 haU⟩⟩
    let b' : R := ⟨b, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hb).1, (hdata hU).1 hbU⟩⟩
    have hs := (hdata hU).2.2
    refine ⟨a', b', ⟨hs hrU haU (rne a').symm, hs hrU hbU (rne b').symm,
      ⟨fun h => hab (congrArg Subtype.val h), hs haU hbU hab⟩⟩, ?_⟩
    change U = insert r {a,b}
    rw [← he, Finset.insert_erase hrU]
  refine ⟨?_, htri, represent, ?_, ?_⟩
  · change Fintype.card ↥(T.erase r) = 6
    rw [Fintype.card_coe, Finset.card_erase_of_mem hr, hT]
  · obtain ⟨U, hU⟩ := hS
    obtain ⟨a, b, hab, _⟩ := represent U hU
    exact ⟨a, b, hab⟩
  · intro a b hab
    let U : Finset (Fin G.n) := {r,a.val,b.val}
    have hU : U ∈ S := stable_triple_mem G T hr (inT a) (inT b)
      (rne a).symm (rne b).symm (val_ne hab.2.2.1) hab.1 hab.2.1 hab.2.2.2
    have hrU : r ∈ U := by simp [U]
    obtain ⟨X, Y, hX, hY, hsX, hsY, hXY⟩ := hpairs U hU
    have hIt : U ∩ T = U := by
      ext z
      exact ⟨fun h => (Finset.mem_inter.mp h).1,
        fun h => Finset.mem_inter.mpr ⟨h, (hdata hU).1 h⟩⟩
    have hcXY : (X ∪ Y).card = 4 := by
      rw [hXY, Finset.card_sdiff, hIt, hT, (hdata hU).2.1]
    have hdisj : Disjoint X Y := by
      have hsum := Finset.card_union_add_card_inter X Y
      have hz : (X ∩ Y).card = 0 := by omega
      apply Finset.disjoint_left.mpr
      intro z hzX hzY
      have hz' := Finset.mem_inter.mpr ⟨hzX, hzY⟩
      rw [Finset.card_eq_zero.mp hz] at hz'
      simp at hz'
    obtain ⟨c, d, hcd, heX⟩ := Finset.card_eq_two.mp hX
    obtain ⟨e, f, hef, heY⟩ := Finset.card_eq_two.mp hY
    have hc : c ∈ X := by rw [heX]; simp
    have hd : d ∈ X := by rw [heX]; simp
    have he : e ∈ Y := by rw [heY]; simp
    have hf : f ∈ Y := by rw [heY]; simp
    have out {z} (hz : z ∈ X ∪ Y) : z ∈ T ∧ z ∉ U := by
      rw [hXY] at hz
      exact Finset.mem_sdiff.mp hz
    let lift (z : Fin G.n) (hz : z ∈ X ∪ Y) : R :=
      ⟨z, Finset.mem_erase.mpr ⟨fun h => (out hz).2 (h.symm ▸ hrU), (out hz).1⟩⟩
    let c' := lift c (Finset.mem_union.mpr (Or.inl hc))
    let d' := lift d (Finset.mem_union.mpr (Or.inl hd))
    let e' := lift e (Finset.mem_union.mpr (Or.inr he))
    let f' := lift f (Finset.mem_union.mpr (Or.inr hf))
    have sep {z w : R} (hz : z.val ∈ U) (hw : w.val ∈ X ∪ Y) : z ≠ w := by
      intro h
      exact (out hw).2 (h ▸ hz)
    have sepXY {z w : R} (hz : z.val ∈ X) (hw : w.val ∈ Y) : z ≠ w := by
      intro h
      exact Finset.disjoint_left.mp hdisj hz (h.symm ▸ hw)
    have haU : a.val ∈ U := by simp [U]
    have hbU : b.val ∈ U := by simp [U]
    have hcU : c'.val ∈ X ∪ Y := Finset.mem_union.mpr (Or.inl hc)
    have hdU : d'.val ∈ X ∪ Y := Finset.mem_union.mpr (Or.inl hd)
    have heU : e'.val ∈ X ∪ Y := Finset.mem_union.mpr (Or.inr he)
    have hfU : f'.val ∈ X ∪ Y := Finset.mem_union.mpr (Or.inr hf)
    have hcd' : c' ≠ d' := fun h => hcd (congrArg Subtype.val h)
    have hef' : e' ≠ f' := fun h => hef (congrArg Subtype.val h)
    refine ⟨c', d', e', f', ?_, ⟨hcd', hsX hc hd hcd⟩, ⟨hef', hsY he hf hef⟩, ?_⟩
    · simp [List.nodup_cons, hab.2.2.1, sep haU hcU, sep haU hdU, sep haU heU,
        sep haU hfU, sep hbU hcU, sep hbU hdU, sep hbU heU, sep hbU hfU,
        hcd', hef', sepXY (z := c') (w := e') hc he, sepXY (z := c') (w := f') hc hf,
        sepXY (z := d') (w := e') hd he, sepXY (z := d') (w := f') hd hf]
    · intro w
      have hall : w.val ∈ U ∨ w.val ∈ X ∪ Y := by
        by_cases hw : w.val ∈ U
        · exact Or.inl hw
        · exact Or.inr (hXY.symm ▸ Finset.mem_sdiff.mpr ⟨inT w, hw⟩)
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rcases hall with hw | hw
      · simp only [U, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with h | h | h
        · exact False.elim (rne w h)
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr (Or.inl (Subtype.ext h))
      · rw [heX, heY] at hw
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with (h | h) | (h | h)
        · exact Or.inr (Or.inr (Or.inl (Subtype.ext h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext h)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Subtype.ext h)))))
private theorem common_root_pentagon_shape (G : Graph) (T : Finset (Fin G.n))
    (r : Fin G.n) :
    let R := ↥(T.erase r)
    let H := rootRemainder G T r
    let E := rootTriangleEdge G T r
    let S := (T.powersetCard 3).filter
      (fun (U : Finset (Fin G.n)) => G.graph.IsIndepSet (↑U : Set (Fin G.n)))
    let clique := fun (X : Finset (Fin G.n)) =>
      ∀ a ∈ X, ∀ b ∈ X, a ≠ b → G.graph.Adj a b
    r ∈ T → (∀ U ∈ S, r ∈ U) →
    (∀ U ∈ S, ∃ a b : R, E a b ∧ U = {r,a.val,b.val}) →
    (∃ a b : R, E a b) →
    (∀ a b : R, E a b → ∃ c d e f : R,
      [a,b,c,d,e,f].Nodup ∧ H.Adj c d ∧ H.Adj e f) →
    (∀ a b c d : Fin G.n, [r,a,b,c,d].Nodup →
      ({r,a,b,c,d} : Finset (Fin G.n)) ⊆ T →
      (∀ x ∈ ({a,b,c,d} : Finset (Fin G.n)), ¬ G.graph.Adj r x) →
      ¬ (¬ G.graph.Adj a b ∧ ¬ G.graph.Adj b c ∧
        ¬ G.graph.Adj c d ∧ ¬ G.graph.Adj d a)) →
    ∀ (two : Bool) (q : Fin 6 → R), Function.Injective q → Function.Surjective q →
      (∀ i j, H.Adj (q i) (q j) ↔ pentagonBase two i j = true) →
    ∃ v ∈ T, (∀ U ∈ S, v ∈ U) ∧
      ((∃ X Y : Finset (Fin G.n), X.card = 3 ∧ Y.card = 3 ∧ clique X ∧ clique Y ∧
        Disjoint X Y ∧ X ∪ Y = T.erase v) ∨
       ∃ e : Fin 7 → Fin G.n, Function.Injective e ∧ Finset.univ.image e = T ∧ e 6 = v ∧
        ∀ i j : Fin 7, i < j →
          (¬ G.graph.Adj (e i) (e j) ↔
            (i,j) ∈ ([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(2,5),(0,6),(1,6),(2,6)] :
              List (Fin 7 × Fin 7)))) := by
  classical
  intro R H E S clique hr hroot hrep hnonempty hext hcycle two q hqi hqs hbase
  let f : Fin 7 → Fin G.n := Fin.lastCases r (fun i => (q i).val)
  have hlast : f (Fin.last 6) = r := by simp only [f, Fin.lastCases_last]
  have hf6 : f 6 = r := hlast
  have hcast (i : Fin 6) : f i.castSucc = (q i).val := by
    simp only [f, Fin.lastCases_castSucc]
  have hneR (i : Fin 6) : (q i).val ≠ r := (Finset.mem_erase.mp (q i).property).1
  have hf : Function.Injective f := by
    intro i j
    induction i using Fin.lastCases <;> induction j using Fin.lastCases
    · intro _; rfl
    · intro h
      rw [hlast, hcast] at h
      exact False.elim (hneR _ h.symm)
    · intro h
      rw [hcast, hlast] at h
      exact False.elim (hneR _ h)
    · intro h
      rw [hcast, hcast] at h
      exact congrArg Fin.castSucc (hqi (Subtype.ext h))
  have hfT (i : Fin 7) : f i ∈ T := by
    induction i using Fin.lastCases
    · simpa only [hlast] using hr
    · rw [hcast]
      exact (Finset.mem_erase.mp (q _).property).2
  have hfspan : Finset.univ.image f = T := by
    ext z
    constructor
    · intro hz
      obtain ⟨i, _, e⟩ := Finset.mem_image.mp hz
      exact e ▸ hfT i
    · intro hz
      by_cases e : z = r
      · exact Finset.mem_image.mpr ⟨Fin.last 6, Finset.mem_univ _, hlast.trans e.symm⟩
      · obtain ⟨i, hi⟩ := hqs ⟨z, Finset.mem_erase.mpr ⟨e, hz⟩⟩
        exact Finset.mem_image.mpr
          ⟨i.castSucc, Finset.mem_univ _, (hcast i).trans (congrArg Subtype.val hi)⟩
  let N := Finset.univ.filter (fun i : Fin 6 => ¬ G.graph.Adj r (q i).val)
  have nmem (i : Fin 6) : i ∈ N ↔ ¬ G.graph.Adj r (q i).val := by simp [N]
  have label (i j : Fin 7) (hij : i ≠ j) :
      ¬ G.graph.Adj (f i) (f j) ↔ pentagonWithRoot two N i j = true := by
    induction i using Fin.lastCases <;> induction j using Fin.lastCases
    · exact False.elim (hij rfl)
    · simp only [hlast, hcast, pentagonWithRoot, Fin.lastCases_last,
        Fin.lastCases_castSucc, decide_eq_true_eq, nmem]
    · simp only [hlast, hcast, pentagonWithRoot, Fin.lastCases_castSucc,
        Fin.lastCases_last, decide_eq_true_eq, nmem]
      exact ⟨fun h e => h e.symm, fun h e => h e.symm⟩
    · rename_i i j
      rw [hcast, hcast]
      simp only [pentagonWithRoot, Fin.lastCases_castSucc]
      exact ⟨fun h => (hbase i j).1
        ⟨hqi.ne (fun e => hij (congrArg Fin.castSucc e)), h⟩,
        fun h => ((hbase i j).2 h).2⟩
  have nodup_back (l : List (Fin 6)) (hd : (l.map q).Nodup) : l.Nodup := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons, List.nodup_cons] at hd
      exact List.nodup_cons.mpr
        ⟨fun hm => hd.1 (List.mem_map.mpr ⟨i, hm, rfl⟩), ih hd.2⟩
  have ht : ∃ i ∈ N, ∃ j ∈ N, pentagonBase two i j = true := by
    obtain ⟨a, b, h⟩ := hnonempty
    obtain ⟨i, hi⟩ := hqs a
    obtain ⟨j, hj⟩ := hqs b
    rw [← hi, ← hj] at h
    exact ⟨i, (nmem i).2 h.1, j, (nmem j).2 h.2.1, (hbase i j).1 h.2.2⟩
  have hm : ∀ i ∈ N, ∀ j ∈ N, pentagonBase two i j = true →
      pentagonMatchable two i j = true := by
    intro i hi j hj hij
    have edge : E (q i) (q j) := ⟨(nmem i).1 hi, (nmem j).1 hj, (hbase i j).2 hij⟩
    obtain ⟨a, b, c, d, hd, hab, hcd⟩ := hext _ _ edge
    obtain ⟨k, hk⟩ := hqs a
    obtain ⟨l, hl⟩ := hqs b
    obtain ⟨m, hm⟩ := hqs c
    obtain ⟨n, hn⟩ := hqs d
    rw [← hk, ← hl] at hab
    rw [← hm, ← hn] at hcd
    apply pentagon_matching_edge two i j k l m n hij ((hbase k l).1 hab) ((hbase m n).1 hcd)
    apply nodup_back
    simpa only [List.map_cons, List.map_nil, hk, hl, hm, hn] using hd
  have hc : two = true → ¬ (0 ∈ N ∧ 1 ∈ N ∧ 2 ∈ N ∧ 5 ∈ N) := by
    intro htwo hN
    subst two
    have hnd₀ : ([6,0,1,2,5] : List (Fin 7)).Nodup := by decide
    have hnd : [f 6,f 0,f 1,f 2,f 5].Nodup := by
      first
      | exact hnd₀.map hf
      | exact List.Nodup.map hf hnd₀
      | simp [List.nodup_cons, hf.eq_iff]
    have hsub : ({f 6,f 0,f 1,f 2,f 5} : Finset _) ⊆ T := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with e | e | e | e | e <;> exact e.symm ▸ hfT _
    have h0 : f 0 = (q 0).val := hcast 0
    have h1 : f 1 = (q 1).val := hcast 1
    have h2 : f 2 = (q 2).val := hcast 2
    have h5 : f 5 = (q 5).val := hcast 5
    have hnbr : ∀ a ∈ ({f 0,f 1,f 2,f 5} : Finset _), ¬ G.graph.Adj r a := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with e | e | e | e
      · rw [e, h0]; exact (nmem 0).1 hN.1
      · rw [e, h1]; exact (nmem 1).1 hN.2.1
      · rw [e, h2]; exact (nmem 2).1 hN.2.2.1
      · rw [e, h5]; exact (nmem 5).1 hN.2.2.2
    have hdge (i j : Fin 6) (h : pentagonBase true i j = true) :
        ¬ G.graph.Adj (q i).val (q j).val := ((hbase i j).2 h).2
    rw [hf6, h0, h1, h2, h5] at hnd hsub
    rw [h0, h1, h2, h5] at hnbr
    exact hcycle (q 0).val (q 1).val (q 2).val (q 5).val hnd hsub hnbr
      ⟨hdge 0 1 (by decide), hdge 1 2 (by decide), hdge 2 5 (by decide),
        hdge 5 0 (by decide)⟩
  rcases pentagon_root_shapes two N ht hm hc with ⟨v, X, Y, hs⟩ | ⟨swap, hs⟩
  · obtain ⟨hcommon, hX, hY, hdisj, hXY, hx, hy⟩ := hs
    have hcl (P : Finset (Fin 7))
        (hp : ∀ i ∈ P, ∀ j ∈ P, pentagonWithRoot two N i j = false) :
        clique (P.image f) := by
      intro a ha b hb hab
      obtain ⟨i, hi, ei⟩ := Finset.mem_image.mp ha
      obtain ⟨j, hj, ej⟩ := Finset.mem_image.mp hb
      have hij : i ≠ j := fun e => hab (ei.symm.trans ((congrArg f e).trans ej))
      by_contra hn
      rw [← ei, ← ej] at hn
      have hh := (label i j hij).1 hn
      rw [hp i hi j hj] at hh
      contradiction
    refine ⟨f v, hfT v, ?_, Or.inl ⟨X.image f, Y.image f, ?_, ?_,
      hcl X hx, hcl Y hy, ?_, ?_⟩⟩
    · intro U hU
      obtain ⟨a, b, hab, hUeq⟩ := hrep U hU
      obtain ⟨i, hi⟩ := hqs a
      obtain ⟨j, hj⟩ := hqs b
      rw [← hi, ← hj] at hab hUeq
      rw [hUeq]
      rcases hcommon i ((nmem i).2 hab.1) j ((nmem j).2 hab.2.1)
          ((hbase i j).1 hab.2.2) with e | e | e
      · exact Finset.mem_insert.mpr (Or.inl ((congrArg f e).trans hf6))
      · rw [e, hcast]
        simp
      · rw [e, hcast]
        simp
    · rwa [Finset.card_image_of_injective _ hf]
    · rwa [Finset.card_image_of_injective _ hf]
    · apply Finset.disjoint_left.mpr
      intro a ha hb
      obtain ⟨i, hi, ei⟩ := Finset.mem_image.mp ha
      obtain ⟨j, hj, ej⟩ := Finset.mem_image.mp hb
      have e : i = j := hf (ei.trans ej.symm)
      exact Finset.disjoint_left.mp hdisj hi (e.symm ▸ hj)
    · rw [← Finset.image_union, hXY, ← hfspan]
      ext z
      constructor
      · intro hz
        obtain ⟨i, hi, e⟩ := Finset.mem_image.mp hz
        exact Finset.mem_erase.mpr
          ⟨e ▸ hf.ne (Finset.mem_erase.mp hi).1, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, e⟩⟩
      · intro hz
        obtain ⟨hne, hz⟩ := Finset.mem_erase.mp hz
        obtain ⟨i, hi, e⟩ := Finset.mem_image.mp hz
        exact Finset.mem_image.mpr
          ⟨i, Finset.mem_erase.mpr ⟨fun h => hne (e.symm.trans (congrArg f h)), hi⟩, e⟩
  · let e : Fin 7 → Fin G.n := fun i => f (pentagonRelabel swap i)
    have hs' : Function.Surjective (pentagonRelabel swap) := by
      cases swap
      · exact fun i => ⟨i, rfl⟩
      · exact (Equiv.swap (1 : Fin 7) 5).surjective
    refine ⟨r, hr, hroot, Or.inr ⟨e, hf.comp (pentagon_relabel_injective swap), ?_, ?_, ?_⟩⟩
    · rw [← hfspan]
      ext z
      constructor
      · intro hz
        obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hz
        exact Finset.mem_image.mpr ⟨pentagonRelabel swap i, Finset.mem_univ _, he⟩
      · intro hz
        obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hz
        obtain ⟨j, hj⟩ := hs' i
        exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, (congrArg f hj).trans he⟩
    · exact (congrArg f (pentagon_relabel_root swap)).trans hf6
    · intro i j hij
      exact (label _ _ ((pentagon_relabel_injective swap).ne hij.ne)).trans (hs i j hij)
theorem intersecting_common_label_shape : ∀ (G : Graph) (T : Finset (Fin G.n)), let stable := fun (X : Finset (Fin G.n)) => G.graph.IsIndepSet (↑X : Set (Fin G.n)); let clique := fun (X : Finset (Fin G.n)) => ∀ x ∈ X, ∀ y ∈ X, x ≠ y → G.graph.Adj x y; let S := (T.powersetCard 3).filter stable; T.card = 7 → S.Nonempty → (∀ U ∈ S, ∀ V ∈ S, ¬ Disjoint U V) → (∀ X ⊆ T, X.card = 4 → ¬ stable X) → (∀ r a b c d : Fin G.n, [r,a,b,c,d].Nodup → ({r,a,b,c,d} : Finset (Fin G.n)) ⊆ T → (∀ x ∈ ({a,b,c,d} : Finset (Fin G.n)), ¬ G.graph.Adj r x) → ¬ (¬ G.graph.Adj a b ∧ ¬ G.graph.Adj b c ∧ ¬ G.graph.Adj c d ∧ ¬ G.graph.Adj d a)) → (∀ U ∈ S, ¬ ∃ X ⊆ T \ U, X.card = 3 ∧ clique X) → (∀ U ∈ S, ∃ X Y : Finset (Fin G.n), X.card = 2 ∧ Y.card = 2 ∧ stable X ∧ stable Y ∧ X ∪ Y = T \ U) → ∃ r ∈ T, (∀ U ∈ S, r ∈ U) ∧ ((∃ X Y : Finset (Fin G.n), X.card = 3 ∧ Y.card = 3 ∧ clique X ∧ clique Y ∧ Disjoint X Y ∧ X ∪ Y = T.erase r) ∨ ∃ e : Fin 7 → Fin G.n, Function.Injective e ∧ univ.image e = T ∧ e 6 = r ∧ ∀ i j : Fin 7, i < j → (¬ G.graph.Adj (e i) (e j) ↔ (i,j) ∈ ([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(2,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)))) := by
  classical
  intro G T stable clique S hT hS hinter hfour hcycle hexclude hpairs
  obtain ⟨r, hr, hroot⟩ :=
    common_root_of_intersecting_stable_triples G T hT hinter hfour hcycle hpairs
  obtain ⟨hcard, htri, hrep, hnonempty, hext⟩ :=
    common_root_matching_data G T r hT hr hS hroot hpairs
  let R := ↥(T.erase r)
  let H := rootRemainder G T r
  have hincident (w : R) : ∃ v : R, H.Adj w v := by
    obtain ⟨a, b, hab⟩ := hnonempty
    obtain ⟨d, e, f, g, _, hde, hfg, hspan⟩ := hext a b hab
    have hw := hspan w
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with hw | hw | hw | hw | hw | hw
    · exact ⟨b, hw.symm ▸ hab.2.2⟩
    · exact ⟨a, hw.symm ▸ hab.2.2.symm⟩
    · exact ⟨e, hw.symm ▸ hde⟩
    · exact ⟨d, hw.symm ▸ hde.symm⟩
    · exact ⟨g, hw.symm ▸ hfg⟩
    · exact ⟨f, hw.symm ▸ hfg.symm⟩
  rcases triangle_free_six_colouring_or_pentagon R H hcard htri hincident with
    ⟨c, hc⟩ | ⟨p, x, hp, hpx, hspan, hpadj, hxadj⟩
  · let P (k : Fin 2) : Finset (Fin G.n) :=
      (Finset.univ.filter (fun a : R => c a = k)).image Subtype.val
    have pmem (k : Fin 2) (z : Fin G.n) :
        z ∈ P k ↔ ∃ a : R, a.val = z ∧ c a = k := by
      constructor
      · intro h
        obtain ⟨a, ha, e⟩ := Finset.mem_image.mp h
        exact ⟨a, e, (Finset.mem_filter.mp ha).2⟩
      · rintro ⟨a, e, ha⟩
        exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, e⟩
    have psub (k : Fin 2) : P k ⊆ T.erase r := by
      intro z hz
      obtain ⟨a, e, _⟩ := (pmem k z).1 hz
      exact e ▸ a.property
    have pcl (k : Fin 2) : clique (P k) := by
      intro z hz w hw hzw
      obtain ⟨a, ea, ha⟩ := (pmem k z).1 hz
      obtain ⟨b, eb, hb⟩ := (pmem k w).1 hw
      by_contra hn
      rw [← ea, ← eb] at hn
      exact hc a b ⟨fun h => hzw (ea.symm.trans ((congrArg Subtype.val h).trans eb)), hn⟩
        (ha.trans hb.symm)
    have bound (k : Fin 2) : (P k).card ≤ 3 := by
      obtain ⟨U, hU⟩ := hS
      obtain ⟨a, b, hab, hUeq⟩ := hrep U hU
      have hne := hc a b hab.2.2
      have member {z : Fin G.n} (hz : z ∈ U ∩ P k) :
          (z = a.val ∧ c a = k) ∨ (z = b.val ∧ c b = k) := by
        obtain ⟨hzU, hzP⟩ := Finset.mem_inter.mp hz
        obtain ⟨w, ew, hw⟩ := (pmem k z).1 hzP
        rw [hUeq] at hzU
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzU
        rcases hzU with er | ea | eb
        · exact False.elim ((Finset.mem_erase.mp w.property).1 (ew.trans er))
        · have e : w = a := Subtype.ext (ew.trans ea)
          exact Or.inl ⟨ea, e ▸ hw⟩
        · have e : w = b := Subtype.ext (ew.trans eb)
          exact Or.inr ⟨eb, e ▸ hw⟩
      have hcap : (U ∩ P k).card ≤ 1 := by
        by_cases ha : c a = k
        · have hsub : U ∩ P k ⊆ {a.val} := by
            intro z hz
            rcases member hz with ⟨ez, _⟩ | ⟨_, hb⟩
            · exact Finset.mem_singleton.mpr ez
            · exact False.elim (hne (ha.trans hb.symm))
          simpa using Finset.card_le_card hsub
        · have hsub : U ∩ P k ⊆ {b.val} := by
            intro z hz
            rcases member hz with ⟨_, ha'⟩ | ⟨ez, _⟩
            · exact False.elim (ha ha')
            · exact Finset.mem_singleton.mpr ez
          simpa using Finset.card_le_card hsub
      by_contra hn
      have hthree : 3 ≤ (P k \ U).card := by
        rw [Finset.card_sdiff]
        omega
      obtain ⟨Z, hZ, hZcard⟩ := Finset.exists_subset_card_eq hthree
      refine hexclude U hU ⟨Z, ?_, hZcard, ?_⟩
      · intro z hz
        obtain ⟨hzP, hzU⟩ := Finset.mem_sdiff.mp (hZ hz)
        exact Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp (psub k hzP)).2, hzU⟩
      · intro z hz w hw hzw
        exact pcl k z (Finset.mem_sdiff.mp (hZ hz)).1 w (Finset.mem_sdiff.mp (hZ hw)).1 hzw
    have hd : Disjoint (P 0) (P 1) := by
      apply Finset.disjoint_left.mpr
      intro z hz hw
      obtain ⟨a, ea, ha⟩ := (pmem 0 z).1 hz
      obtain ⟨b, eb, hb⟩ := (pmem 1 z).1 hw
      have e : a = b := Subtype.ext (ea.trans eb.symm)
      have hn : (0 : Fin 2) ≠ 1 := by decide
      exact hn (ha.symm.trans (e.symm ▸ hb))
    have hu : P 0 ∪ P 1 = T.erase r := by
      ext z
      constructor
      · intro hz
        rcases Finset.mem_union.mp hz with h | h
        · exact psub 0 h
        · exact psub 1 h
      · intro hz
        let a : R := ⟨z, hz⟩
        have hcases : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
        apply Finset.mem_union.mpr
        rcases hcases (c a) with h | h
        · exact Or.inl ((pmem 0 z).2 ⟨a, rfl, h⟩)
        · exact Or.inr ((pmem 1 z).2 ⟨a, rfl, h⟩)
    have hsum : (P 0).card + (P 1).card = 6 := by
      rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_erase_of_mem hr, hT]
    have h0 := bound 0
    have h1 := bound 1
    exact ⟨r, hr, hroot, Or.inl ⟨P 0, P 1, by omega, by omega, pcl 0, pcl 1, hd, hu⟩⟩
  · obtain ⟨two, htwo⟩ : ∃ two : Bool, ∀ i : Fin 5,
        H.Adj x (p i) ↔ i = 0 ∨ two = true ∧ i = 2 := by
      rcases hxadj with h | h
      · exact ⟨false, fun i => by simpa using h i⟩
      · exact ⟨true, fun i => by simpa using h i⟩
    let q : Fin 6 → R := Fin.lastCases x p
    have qlast : q (Fin.last 5) = x := by simp only [q, Fin.lastCases_last]
    have qcast (i : Fin 5) : q i.castSucc = p i := by simp only [q, Fin.lastCases_castSucc]
    have hqi : Function.Injective q := by
      intro i j
      induction i using Fin.lastCases <;> induction j using Fin.lastCases
      · intro _; rfl
      · intro h
        rw [qlast, qcast] at h
        exact False.elim (hpx _ h.symm)
      · intro h
        rw [qcast, qlast] at h
        exact False.elim (hpx _ h)
      · intro h
        rw [qcast, qcast] at h
        exact congrArg Fin.castSucc (hp h)
    have hqs : Function.Surjective q := by
      intro a
      rcases hspan a with h | ⟨i, h⟩
      · exact ⟨Fin.last 5, qlast.trans h.symm⟩
      · exact ⟨i.castSucc, (qcast i).trans h⟩
    have hbase (i j : Fin 6) : H.Adj (q i) (q j) ↔ pentagonBase two i j = true := by
      induction i using Fin.lastCases <;> induction j using Fin.lastCases
      · simp only [qlast, pentagonBase, Fin.lastCases_last]
        exact ⟨fun h => False.elim (h.1 rfl), fun h => by cases h⟩
      · rename_i j
        simpa only [qlast, qcast, pentagonBase, Fin.lastCases_last,
          Fin.lastCases_castSucc, decide_eq_true_eq] using htwo j
      · rename_i i
        have hs : H.Adj (p i) x ↔ H.Adj x (p i) := ⟨fun h => h.symm, fun h => h.symm⟩
        simpa only [qlast, qcast, pentagonBase, Fin.lastCases_last,
          Fin.lastCases_castSucc, decide_eq_true_eq] using hs.trans (htwo i)
      · rename_i i j
        simpa only [qcast, pentagonBase, Fin.lastCases_castSucc, decide_eq_true_eq] using hpadj i j
    refine common_root_pentagon_shape G T r hr hroot hrep hnonempty ?_
      (hcycle r) two q hqi hqs hbase
    intro a b hab
    obtain ⟨d, e, f, g, hnd, hde, hfg, _⟩ := hext a b hab
    exact ⟨d, e, f, g, hnd, hde, hfg⟩

end PaperFour.IntersectingCommonLabelShape

#print axioms PaperFour.IntersectingCommonLabelShape.intersecting_common_label_shape
