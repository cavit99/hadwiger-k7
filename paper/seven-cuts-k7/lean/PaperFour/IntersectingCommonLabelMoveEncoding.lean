import PaperFour.IntersectingMatchingShapeRealization

namespace PaperFour.IntersectingCommonLabelMoveEncoding
open C21 C21.Graph Finset
open scoped Classical
theorem intersecting_common_label_move_encoding : ∀ (G : Graph) (T A B : Finset (Fin G.n)) (r : Fin G.n) (e : Fin 6 → Fin G.n) (F : SimpleGraph (Fin 6)), let S := (univ : Finset (Fin 6)).filter (fun a => ¬ G.graph.Adj r (e a)); let D := fun (a b : Fin 6) => a ∈ S ∧ b ∈ S ∧ F.Adj a b; let trip := fun (X : Finset (Fin 6)) => insert r (X.image e); let own := fun (i : Fin 2) (M : Finset (Finset (Fin G.n))) => ∃ f : Fin G.n → Fin 6, (∀ x ∈ (if i = 0 then A else B) ∪ T, ∀ y ∈ (if i = 0 then A else B) ∪ T, G.graph.Adj x y → f x ≠ f y) ∧ (∀ x ∈ T, ∀ y ∈ T, x ≠ y → (f x = f y ↔ ∃ W ∈ M, x ∈ W ∧ y ∈ W)); let mark := fun (i : Fin 2) (X : Finset (Fin 6)) => ¬ own i {trip X}; let uses := fun (i : Fin 2) (X P : Finset (Fin 6)) => own i {trip X,P.image e}; r ∈ T → Function.Injective e → univ.image e = T.erase r → (∀ a b, F.Adj a b ↔ a ≠ b ∧ ¬ G.graph.Adj (e a) (e b)) → (∀ X ⊆ T, X.card = 3 → G.graph.IsIndepSet (↑X : Set (Fin G.n)) → r ∈ X) → (∀ (i : Fin 2) (X P : Finset (Fin G.n)), X ⊆ T → X.card = 3 → G.graph.IsIndepSet (↑X : Set (Fin G.n)) → ¬ own i {X} → P ⊆ T \ X → P.card = 2 → own i {X,P} → ∃ u t z h : Fin G.n, u ∈ X ∧ h ∈ X ∧ t ≠ z ∧ T \ (X ∪ P) = {t,z} ∧ ¬ G.graph.Adj t z ∧ (∀ w ∈ X, ¬ G.graph.Adj z w ↔ w = h) ∧ let Y := insert t (X.erase u); G.graph.IsIndepSet (↑Y : Set (Fin G.n)) ∧ ¬ own i {Y} ∧ ¬ own i {Y,P} ∧ (h = u → own i {X,{t,z}} ∨ own i {Y,{u,z}})) → ∀ (i : Fin 2) (a b : Fin 6) (P : Finset (Fin 6)), D a b → mark i {a,b} → P.card = 2 → Disjoint P {a,b} → uses i {a,b} P → (∃ p q : Fin 6, P = {p,q} ∧ F.Adj p q) ∧ ∃ u k t z : Fin 6, ({u,k} : Finset (Fin 6)) = {a,b} ∧ u ≠ k ∧ (univ \ ({a,b} ∪ P) : Finset (Fin 6)) = {t,z} ∧ F.Adj t z ∧ (z ∈ S ∨ F.Adj z u ∨ F.Adj z k) ∧ D k t ∧ mark i {k,t} ∧ ¬ uses i {k,t} P ∧ (F.Adj z u → uses i {u,k} {t,z} ∨ uses i {k,t} {u,z}) := by
  classical
  intro G T A B r e F S D trip own mark uses hr he hrange hF hcommon hmove
  intro i a b P hD hmark hPcard hdisj huses
  have heT (j : Fin 6) : e j ∈ T ∧ e j ≠ r := by
    have hj : e j ∈ T.erase r := by
      rw [← hrange]
      exact mem_image.mpr ⟨j, mem_univ _, rfl⟩
    exact ⟨(mem_erase.mp hj).2, (mem_erase.mp hj).1⟩
  have decode {x : Fin G.n} (hx : x ∈ T) (hn : x ≠ r) : ∃ j, e j = x := by
    have hm : x ∈ T.erase r := mem_erase.mpr ⟨hn, hx⟩
    rw [← hrange] at hm
    obtain ⟨j, _, hj⟩ := mem_image.mp hm
    exact ⟨j, hj⟩
  have him (Q : Finset (Fin 6)) (j : Fin 6) : e j ∈ Q.image e ↔ j ∈ Q := by
    constructor
    · intro hj
      obtain ⟨l, hl, hlj⟩ := mem_image.mp hj
      rwa [he hlj] at hl
    · intro hj
      exact mem_image.mpr ⟨j, hj, rfl⟩
  have htm (Q : Finset (Fin 6)) (j : Fin 6) : e j ∈ trip Q ↔ j ∈ Q := by
    change e j ∈ insert r (Q.image e) ↔ j ∈ Q
    simp only [mem_insert, (heT j).2, false_or, him]
  have htp (c d : Fin 6) : trip {c, d} = {r, e c, e d} := by
    simp only [trip, Finset.image_insert, Finset.image_singleton]
  have hrX : r ∈ trip {a, b} := by
    rw [htp]
    exact mem_insert_self _ _
  have hXsub : trip {a, b} ⊆ T := by
    intro x hx
    change x ∈ insert r (({a, b} : Finset (Fin 6)).image e) at hx
    rcases mem_insert.mp hx with hx | hx
    · rwa [hx]
    · obtain ⟨j, _, hj⟩ := mem_image.mp hx
      rw [← hj]
      exact (heT j).1
  have hSa : a ∈ S := hD.1
  have hSb : b ∈ S := hD.2.1
  have habF : F.Adj a b := hD.2.2
  obtain ⟨hab, hnab⟩ := (hF a b).mp habF
  have hnrA : ¬ G.graph.Adj r (e a) := by
    simpa only [S, mem_filter, mem_univ, true_and] using hSa
  have hnrB : ¬ G.graph.Adj r (e b) := by
    simpa only [S, mem_filter, mem_univ, true_and] using hSb
  have hXcard : (trip {a, b}).card = 3 := by
    have hn : r ∉ ({a, b} : Finset (Fin 6)).image e := by
      intro hx
      obtain ⟨j, _, hj⟩ := mem_image.mp hx
      exact (heT j).2 hj
    have ha : a ∉ ({b} : Finset (Fin 6)) := by simpa using hab
    change (insert r (({a, b} : Finset (Fin 6)).image e)).card = 3
    rw [Finset.card_insert_of_notMem hn, Finset.card_image_of_injective _ he,
      Finset.card_insert_of_notMem ha, Finset.card_singleton]
  have hXind : G.graph.IsIndepSet (↑(trip {a, b}) : Set (Fin G.n)) := by
    rw [htp]
    intro x hx y hy hxy
    change x ∈ ({r, e a, e b} : Finset (Fin G.n)) at hx
    change y ∈ ({r, e a, e b} : Finset (Fin G.n)) at hy
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
      subst x <;> subst y <;>
      first
      | exact (hxy rfl).elim
      | exact hnrA
      | exact hnrB
      | exact hnab
      | exact fun h => hnrA h.symm
      | exact fun h => hnrB h.symm
      | exact fun h => hnab h.symm
  have hPsub : P.image e ⊆ T \ trip {a, b} := by
    intro x hx
    obtain ⟨j, hj, hjx⟩ := mem_image.mp hx
    rw [← hjx]
    exact mem_sdiff.mpr ⟨(heT j).1, fun hm =>
      (Finset.disjoint_left.mp hdisj) hj ((htm {a, b} j).mp hm)⟩
  have hPimageCard : (P.image e).card = 2 := by
    rwa [Finset.card_image_of_injective _ he]
  have hown : own i {trip {a, b}, P.image e} := huses
  constructor
  · obtain ⟨p, q, hpq, hP⟩ := Finset.card_eq_two.mp hPcard
    have hp : p ∈ P := by rw [hP]; simp
    have hq : q ∈ P := by rw [hP]; simp
    obtain ⟨f, hf, hclasses⟩ := hown
    have heq : f (e p) = f (e q) :=
      (hclasses (e p) (heT p).1 (e q) (heT q).1 (fun h => hpq (he h))).mpr
        ⟨P.image e, by simp, (him P p).mpr hp, (him P q).mpr hq⟩
    refine ⟨p, q, hP, (hF p q).mpr ⟨hpq, ?_⟩⟩
    intro hadj
    exact hf (e p) (mem_union_right _ (heT p).1)
      (e q) (mem_union_right _ (heT q).1) hadj heq
  obtain ⟨u', t', z', h', hu', hh', htz', hrest, hnon, hmiss, htail⟩ :=
    hmove i (trip {a, b}) (P.image e) hXsub hXcard hXind hmark hPsub hPimageCard hown
  let Y := insert t' ((trip {a, b}).erase u')
  change G.graph.IsIndepSet (↑Y : Set (Fin G.n)) ∧ ¬ own i {Y} ∧
    ¬ own i {Y, P.image e} ∧
    (h' = u' → own i {trip {a, b}, {t', z'}} ∨ own i {Y, {u', z'}}) at htail
  obtain ⟨hYind, hYmark, hYprohibit, hlast⟩ := htail
  have htR : t' ∈ T \ (trip {a, b} ∪ P.image e) := by rw [hrest]; simp
  have hzR : z' ∈ T \ (trip {a, b} ∪ P.image e) := by rw [hrest]; simp
  have htX : t' ∉ trip {a, b} := fun h => (mem_sdiff.mp htR).2 (mem_union_left _ h)
  have hzX : z' ∉ trip {a, b} := fun h => (mem_sdiff.mp hzR).2 (mem_union_left _ h)
  have hYsub : Y ⊆ T := by
    intro x hx
    change x ∈ insert t' ((trip {a, b}).erase u') at hx
    rcases mem_insert.mp hx with hx | hx
    · rw [hx]
      exact (mem_sdiff.mp htR).1
    · exact hXsub (mem_erase.mp hx).2
  have hYcard : Y.card = 3 := by
    have hn : t' ∉ (trip {a, b}).erase u' := fun h => htX (mem_erase.mp h).2
    change (insert t' ((trip {a, b}).erase u')).card = 3
    rw [Finset.card_insert_of_notMem hn, Finset.card_erase_of_mem hu', hXcard]
  have hrY : r ∈ Y := hcommon Y hYsub hYcard hYind
  have hunr : u' ≠ r := by
    intro hur
    change r ∈ insert t' ((trip {a, b}).erase u') at hrY
    rcases mem_insert.mp hrY with hrt | hrE
    · exact htX (hrt ▸ hrX)
    · exact (mem_erase.mp hrE).1 hur.symm
  obtain ⟨u, heu⟩ := decode (hXsub hu') hunr
  obtain ⟨t, het⟩ := decode (mem_sdiff.mp htR).1 (fun h => htX (h.symm ▸ hrX))
  obtain ⟨z, hez⟩ := decode (mem_sdiff.mp hzR).1 (fun h => hzX (h.symm ▸ hrX))
  have huX : e u ∈ trip {a, b} := by rwa [heu]
  have huab : u ∈ ({a, b} : Finset (Fin 6)) := (htm {a, b} u).mp huX
  have hkex : ∃ k, ({u, k} : Finset (Fin 6)) = {a, b} ∧ u ≠ k := by
    rcases mem_insert.mp huab with hua | hub
    · exact ⟨b, by rw [hua], by simpa only [hua] using hab⟩
    · have hub' : u = b := mem_singleton.mp hub
      refine ⟨a, ?_, by simpa only [hub'] using hab.symm⟩
      rw [hub']
      ext j
      simp only [mem_insert, mem_singleton]
      exact or_comm
  obtain ⟨k, hukset, huk⟩ := hkex
  have hkX : e k ∈ trip {a, b} := by
    rw [← hukset, htp]
    simp
  have hYeq : Y = trip {k, t} := by
    have hrne : r ≠ e u := (heT u).2.symm
    have hkne : e k ≠ e u := fun h => huk (he h).symm
    change insert t' ((trip {a, b}).erase u') = trip {k, t}
    rw [← heu, ← het, ← hukset, htp u k, htp k t]
    ext x
    simp only [mem_insert, mem_erase, mem_singleton]
    constructor
    · rintro (hx | ⟨hne, hx | hx | hx⟩)
      · exact Or.inr (Or.inr hx)
      · exact Or.inl hx
      · exact (hne hx).elim
      · exact Or.inr (Or.inl hx)
    · rintro (hx | hx | hx)
      · exact Or.inr ⟨fun h => hrne (hx.symm.trans h), Or.inl hx⟩
      · exact Or.inr ⟨fun h => hkne (hx.symm.trans h), Or.inr (Or.inr hx)⟩
      · exact Or.inl hx
  have hfinrest : (univ \ ({a, b} ∪ P) : Finset (Fin 6)) = {t, z} := by
    have hm (j : Fin 6) :
        e j ∈ T \ (trip {a, b} ∪ P.image e) ↔
          j ∈ (univ \ ({a, b} ∪ P) : Finset (Fin 6)) := by
      simp only [mem_sdiff, mem_union, htm, him, (heT j).1, mem_univ, true_and]
    have heq (j l : Fin 6) : e j = e l ↔ j = l :=
      ⟨fun h => he h, congrArg e⟩
    ext j
    rw [← hm j, hrest, ← het, ← hez]
    simp only [mem_insert, mem_singleton, heq]
  have hFtz : F.Adj t z := (hF t z).mpr ⟨by
    intro h
    exact htz' (het.symm.trans ((congrArg e h).trans hez)),
    by simpa only [het, hez] using hnon⟩
  have hkY : e k ∈ Y := by rw [hYeq, htp]; simp
  have htY : e t ∈ Y := by rw [hYeq, htp]; simp
  have hkt : e k ≠ e t := by
    intro h
    apply htX
    rw [← het, ← h]
    exact hkX
  have hDkt : D k t := by
    have hnK : ¬ G.graph.Adj r (e k) := hYind hrY hkY (heT k).2.symm
    have hnT : ¬ G.graph.Adj r (e t) := hYind hrY htY (heT t).2.symm
    exact ⟨by simpa only [S, mem_filter, mem_univ, true_and] using hnK,
      by simpa only [S, mem_filter, mem_univ, true_and] using hnT,
      (hF k t).mpr ⟨fun h => hkt (congrArg e h), hYind hkY htY hkt⟩⟩
  refine ⟨u, k, t, z, hukset, huk, hfinrest, hFtz, ?_, hDkt, ?_, ?_, ?_⟩
  · have hzmiss : ¬ G.graph.Adj (e z) h' := by
      rw [hez]
      exact (hmiss h' hh').mpr rfl
    have hzNe (j : Fin 6) (hj : e j ∈ trip {a, b}) : z ≠ j := by
      intro h
      apply hzX
      rw [← hez, h]
      exact hj
    have hhX := hh'
    rw [← hukset, htp] at hhX
    simp only [mem_insert, mem_singleton] at hhX
    rcases hhX with h | h | h
    · left
      have hn : ¬ G.graph.Adj r (e z) := by
        rw [h] at hzmiss
        exact fun ha => hzmiss ha.symm
      simpa only [S, mem_filter, mem_univ, true_and] using hn
    · exact Or.inr (Or.inl ((hF z u).mpr ⟨hzNe u huX, by rwa [h] at hzmiss⟩))
    · exact Or.inr (Or.inr ((hF z k).mpr ⟨hzNe k hkX, by rwa [h] at hzmiss⟩))
  · change ¬ own i {trip {k, t}}
    rwa [← hYeq]
  · change ¬ own i {trip {k, t}, P.image e}
    rwa [← hYeq]
  · intro hzu
    have hhu : h' = u' :=
      ((hmiss u' hu').mp (by simpa only [hez, heu] using ((hF z u).mp hzu).2)).symm
    have hitz : ({t, z} : Finset (Fin 6)).image e = {t', z'} := by
      simp only [Finset.image_insert, Finset.image_singleton, het, hez]
    have hiuz : ({u, z} : Finset (Fin 6)).image e = {u', z'} := by
      simp only [Finset.image_insert, Finset.image_singleton, heu, hez]
    change own i {trip {u, k}, ({t, z} : Finset (Fin 6)).image e} ∨
      own i {trip {k, t}, ({u, z} : Finset (Fin 6)).image e}
    rw [hukset, ← hYeq, hitz, hiuz]
    exact hlast hhu

end PaperFour.IntersectingCommonLabelMoveEncoding

#print axioms PaperFour.IntersectingCommonLabelMoveEncoding.intersecting_common_label_move_encoding
