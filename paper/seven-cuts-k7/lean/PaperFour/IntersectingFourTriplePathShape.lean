import PaperFour.IsolatedTriplePerfectRemainder

namespace PaperFour.IntersectingFourTriplePathShape
open C21 C21.Graph Finset
open scoped Classical
private theorem pair_order {V : Type*} [DecidableEq V] {p q x y : V}
    (h : ({p,q} : Finset V) = {x,y}) (hne : p ≠ q) :
    (p = x ∧ q = y) ∨ (p = y ∧ q = x) := by
  have hp : p ∈ ({x,y} : Finset V) := by rw [← h]; simp
  have hq : q ∈ ({x,y} : Finset V) := by rw [← h]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
  rcases hp with e | e <;> rcases hq with f | f
  · exact (hne (e.trans f.symm)).elim
  · exact Or.inl ⟨e, f⟩
  · exact Or.inr ⟨e, f⟩
  · exact (hne (e.trans f.symm)).elim

private theorem pair_eq_iff_members {V : Type*} [DecidableEq V] {x y l m : V}
    (hne : x ≠ y) :
    ({x,y} : Finset V) = {l,m} ↔ x ∈ ({l,m} : Finset V) ∧ y ∈ ({l,m} : Finset V) := by
  constructor
  · intro h
    rw [← h]
    simp
  · rintro ⟨hx, hy⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with e | e <;> rcases hy with f | f
    · exact (hne (e.trans f.symm)).elim
    · rw [e, f]
    · rw [e, f]
      ext w
      simp [or_comm]
    · exact (hne (e.trans f.symm)).elim

private theorem bool_no_triangle (x y z : Bool) (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) : False := by
  cases x <;> cases y <;> cases z <;> simp_all

theorem intersecting_four_triple_path_shape : ∀ (G : Graph) (T : Finset (Fin G.n)) (r a b : Fin G.n) (u v : Fin 2 → Fin G.n), let C : Finset (Fin G.n) := {r,u 0,u 1,v 0,v 1}; let U := fun i j : Fin 2 => ({r,u i,v j} : Finset (Fin G.n)); [r,u 0,u 1,v 0,v 1,a,b].Nodup → T = insert a (insert b C) → (∀ x ∈ C, ∀ y ∈ C, G.graph.Adj x y ↔ ({x,y} : Finset (Fin G.n)) = {u 0,u 1} ∨ ({x,y} : Finset (Fin G.n)) = {v 0,v 1}) → G.graph.Adj r a → G.graph.Adj r b → G.graph.Adj a b → (∀ i j, ∃ f : Fin G.n → Bool, ∀ x ∈ T \ U i j, ∀ y ∈ T \ U i j, G.graph.Adj x y → f x ≠ f y) → (∀ i j, ∀ I ⊆ T \ U i j, I.card = 3 → ¬ G.graph.IsIndepSet (↑I : Set (Fin G.n))) → ∃ a' b' : Fin G.n, (a' = a ∧ b' = b ∨ a' = b ∧ b' = a) ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (G.graph.Adj x y ↔ (x ∈ ({r,a',b'} : Finset (Fin G.n)) ∧ y ∈ ({r,a',b'} : Finset (Fin G.n))) ∨ (x ∈ ({a',u 0,u 1} : Finset (Fin G.n)) ∧ y ∈ ({a',u 0,u 1} : Finset (Fin G.n))) ∨ (x ∈ ({b',v 0,v 1} : Finset (Fin G.n)) ∧ y ∈ ({b',v 0,v 1} : Finset (Fin G.n)))) := by
  classical
  intro G T r a b u v C U hn hT hC hra hrb eab hcolor hno
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hn
  rcases hn with ⟨⟨hru0, hru1, hrv0, hrv1, hraN, hrbN⟩,
    ⟨hu01, hu0v0, hu0v1, hu0a, hu0b⟩, ⟨hu1v0, hu1v1, hu1a, hu1b⟩,
    ⟨hv01, hv0a, hv0b⟩, ⟨hv1a, hv1b⟩, hab⟩
  have fin2 (i : Fin 2) : i = 0 ∨ i = 1 := by
    fin_cases i <;> decide
  have h0 : (0 : Fin 2) + 1 = 1 := by decide
  have h1 : (1 : Fin 2) + 1 = 0 := by decide
  have huC (i : Fin 2) : u i ∈ C := by
    rcases fin2 i with e | e <;> rw [e] <;> simp [C]
  have hvC (i : Fin 2) : v i ∈ C := by
    rcases fin2 i with e | e <;> rw [e] <;> simp [C]
  have haC : a ∉ C := by
    simp [C, Ne.symm hraN, Ne.symm hu0a, Ne.symm hu1a, Ne.symm hv0a, Ne.symm hv1a]
  have hbC : b ∉ C := by
    simp [C, Ne.symm hrbN, Ne.symm hu0b, Ne.symm hu1b, Ne.symm hv0b, Ne.symm hv1b]
  have outside {w x : Fin G.n} (hw : w ∉ C) (hx : x ∈ C) : w ≠ x :=
    fun e => hw (e.symm ▸ hx)
  have hTc : T.card = 7 := by
    have ha' : a ∉ insert b C := by simp [hab, haC]
    rw [hT, Finset.card_insert_of_notMem ha', Finset.card_insert_of_notMem hbC]
    simp [C, Finset.card_insert_of_notMem, hru0, hru1, hrv0, hrv1,
      hu01, hu0v0, hu0v1, hu1v0, hu1v1, hv01]
  have hUT (i j : Fin 2) : U i j ⊆ T := by
    intro w hw
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hw
    rw [hT]
    rcases hw with e | e | e <;> subst w
    · simp [C]
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (huC i))
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hvC j))
  have hru (i : Fin 2) : r ≠ u i := by
    rcases fin2 i with e | e <;> rw [e] <;> assumption
  have hrv (i : Fin 2) : r ≠ v i := by
    rcases fin2 i with e | e <;> rw [e] <;> assumption
  have huVs (i j : Fin 2) : u i ≠ v j := by
    rcases fin2 i with ei | ei <;> rcases fin2 j with ej | ej <;>
      rw [ei, ej] <;> assumption
  have hUc (i j : Fin 2) : (U i j).card = 3 := by
    have hr' : r ∉ ({u i,v j} : Finset (Fin G.n)) := by simp [hru i, hrv j]
    have hu' : u i ∉ ({v j} : Finset (Fin G.n)) := by simp [huVs i j]
    change ({r,u i,v j} : Finset (Fin G.n)).card = 3
    rw [Finset.card_insert_of_notMem hr', Finset.card_insert_of_notMem hu',
      Finset.card_singleton]
  have hnext (f : Fin 2 → Fin G.n) (hf : f 0 ≠ f 1) (i : Fin 2) :
      f i ≠ f (i + 1) := by
    rcases fin2 i with e | e
    · rw [e, h0]
      exact hf
    · rw [e, h1]
      exact Ne.symm hf
  have cycle (f : Fin 2 → Fin G.n) (i : Fin 2) :
      ({f i,f (i + 1)} : Finset (Fin G.n)) = {f 0,f 1} := by
    rcases fin2 i with e | e
    · rw [e, h0]
    · rw [e, h1]
      ext w
      simp only [Finset.mem_insert, Finset.mem_singleton, or_comm]
  have hframe (i j : Fin 2) :
      T \ U (i + 1) (j + 1) = ({u i,v j,a,b} : Finset (Fin G.n)) := by
    have hmem (w : Fin G.n) : w ∈ C ↔
        w = r ∨ w = u i ∨ w = u (i + 1) ∨ w = v j ∨ w = v (j + 1) := by
      calc
        w ∈ C ↔ w = r ∨ w ∈ ({u 0,u 1} : Finset (Fin G.n)) ∨
            w ∈ ({v 0,v 1} : Finset (Fin G.n)) := by
          simp only [C, Finset.mem_insert, Finset.mem_singleton, or_assoc]
        _ ↔ _ := by
          rw [← cycle u i, ← cycle v j]
          simp only [Finset.mem_insert, Finset.mem_singleton, or_assoc]
    ext w
    simp only [hT, U, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, hmem w]
    constructor
    · rintro ⟨ha | hb | hr | hu | hu' | hv | hv', hex⟩
      · exact Or.inr (Or.inr (Or.inl ha))
      · exact Or.inr (Or.inr (Or.inr hb))
      · exact (hex (Or.inl hr)).elim
      · exact Or.inl hu
      · exact (hex (Or.inr (Or.inl hu'))).elim
      · exact Or.inr (Or.inl hv)
      · exact (hex (Or.inr (Or.inr hv'))).elim
    · intro hw
      constructor
      · rcases hw with hu | hv | ha | hb
        · exact Or.inr (Or.inr (Or.inr (Or.inl hu)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hv)))))
        · exact Or.inl ha
        · exact Or.inr (Or.inl hb)
      · simp only [not_or]
        rcases hw with e | e | e | e <;> subst w
        · exact ⟨Ne.symm (hru i), hnext u hu01 i, huVs i (j + 1)⟩
        · exact ⟨Ne.symm (hrv j), Ne.symm (huVs (i + 1) j), hnext v hv01 j⟩
        · exact ⟨Ne.symm hraN, outside haC (huC (i + 1)), outside haC (hvC (j + 1))⟩
        · exact ⟨Ne.symm hrbN, outside hbC (huC (i + 1)), outside hbC (hvC (j + 1))⟩
  have hUV (i j : Fin 2) : ¬ G.graph.Adj (u i) (v j) := by
    intro e
    rcases (hC (u i) (huC i) (v j) (hvC j)).mp e with h | h
    · have hm : v j ∈ ({u 0,u 1} : Finset (Fin G.n)) := by rw [← h]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hm | hm
      · exact huVs 0 j hm.symm
      · exact huVs 1 j hm.symm
    · have hm : u i ∈ ({v 0,v 1} : Finset (Fin G.n)) := by rw [← h]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hm | hm
      · exact huVs i 0 hm
      · exact huVs i 1 hm
  have contacts (i j : Fin 2) :
      (G.graph.Adj (u i) a ∧ ¬ G.graph.Adj (u i) b ∧
        G.graph.Adj (v j) b ∧ ¬ G.graph.Adj (v j) a) ∨
      (G.graph.Adj (u i) b ∧ ¬ G.graph.Adj (u i) a ∧
        G.graph.Adj (v j) a ∧ ¬ G.graph.Adj (v j) b) := by
    let K := U (i + 1) (j + 1)
    let P : Finset (Fin G.n) := {u i,v j}
    have hW : T \ K = ({u i,v j,a,b} : Finset (Fin G.n)) := hframe i j
    have hPW : P ⊆ T \ K := by
      rw [hW]
      intro w hw
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
      exact hw.imp id Or.inl
    have hui : u i ∉ ({v j} : Finset (Fin G.n)) := by simpa using huVs i j
    have hPc : P.card = 2 := by
      change ({u i,v j} : Finset (Fin G.n)).card = 2
      rw [Finset.card_insert_of_notMem hui, Finset.card_singleton]
    have hPi : G.graph.IsIndepSet (↑P : Set (Fin G.n)) := by
      intro x hx y hy hne hxy
      change x ∈ P at hx
      change y ∈ P at hy
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with ex | ex <;> rcases hy with ey | ey
      · exact hne (ex.trans ey.symm)
      · rw [ex, ey] at hxy
        exact hUV i j hxy
      · rw [ex, ey] at hxy
        exact hUV i j hxy.symm
      · exact hne (ex.trans ey.symm)
    obtain ⟨p, q, z, t, hnd, hpq, hzt, epz, eqt⟩ :=
      IsolatedTriplePerfectRemainder.isolated_triple_perfect_remainder G T K hTc
        (hUT (i + 1) (j + 1)) (hUc (i + 1) (j + 1))
        (hcolor (i + 1) (j + 1)) (hno (i + 1) (j + 1)) P hPW hPc hPi
    have hrest : (T \ K) \ P = ({a,b} : Finset (Fin G.n)) := by
      rw [hW]
      ext w
      simp only [P, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨e | e | e, hn'⟩
        · exact (hn' (Or.inl e)).elim
        · exact (hn' (Or.inr e)).elim
        · exact e
      · rintro (e | e) <;> subst w
        · simp [outside haC (huC i), outside haC (hvC j)]
        · simp [outside hbC (huC i), outside hbC (hvC j)]
    have hpqN : p ≠ q := by
      intro e
      subst q
      simp [List.nodup_cons] at hnd
    have hztN : z ≠ t := by
      intro e
      subst t
      simp [List.nodup_cons] at hnd
    have hpq' : ({p,q} : Finset (Fin G.n)) = {u i,v j} := hpq.symm
    have hzt' : ({z,t} : Finset (Fin G.n)) = {a,b} := hzt.symm.trans hrest
    have hmatch :
        (G.graph.Adj (u i) a ∧ G.graph.Adj (v j) b) ∨
        (G.graph.Adj (u i) b ∧ G.graph.Adj (v j) a) := by
      rcases pair_order hpq' hpqN with ⟨ep, eq⟩ | ⟨ep, eq⟩ <;>
        rcases pair_order hzt' hztN with ⟨ez, et⟩ | ⟨ez, et⟩ <;>
        rw [ep, ez] at epz <;> rw [eq, et] at eqt
      · exact Or.inl ⟨epz, eqt⟩
      · exact Or.inr ⟨epz, eqt⟩
      · exact Or.inr ⟨eqt, epz⟩
      · exact Or.inl ⟨eqt, epz⟩
    obtain ⟨f, hf⟩ := hcolor (i + 1) (j + 1)
    have haW : a ∈ T \ K := by rw [hW]; simp
    have hbW : b ∈ T \ K := by rw [hW]; simp
    have unique (w : Fin G.n) (hw : w ∈ T \ K)
        (ea : G.graph.Adj w a) (eb : G.graph.Adj w b) : False :=
      bool_no_triangle (f w) (f a) (f b)
        (hf w hw a haW ea) (hf w hw b hbW eb) (hf a haW b hbW eab)
    have huW : u i ∈ T \ K := by rw [hW]; simp
    have hvW : v j ∈ T \ K := by rw [hW]; simp
    rcases hmatch with ⟨ea, eb⟩ | ⟨eb, ea⟩
    · exact Or.inl ⟨ea, fun h => unique (u i) huW ea h,
        eb, fun h => unique (v j) hvW h eb⟩
    · exact Or.inr ⟨eb, fun h => unique (u i) huW h eb,
        ea, fun h => unique (v j) hvW ea h⟩
  have oriented : ∃ s t : Fin G.n, (s = a ∧ t = b ∨ s = b ∧ t = a) ∧
      (∀ i, G.graph.Adj (u i) s ∧ ¬ G.graph.Adj (u i) t) ∧
      (∀ j, G.graph.Adj (v j) t ∧ ¬ G.graph.Adj (v j) s) := by
    rcases contacts 0 0 with h | h
    · refine ⟨a, b, Or.inl ⟨rfl, rfl⟩, ?_, ?_⟩
      · intro i
        rcases contacts i 0 with hi | hi
        · exact ⟨hi.1, hi.2.1⟩
        · exact (h.2.2.2 hi.2.2.1).elim
      · intro j
        rcases contacts 0 j with hj | hj
        · exact hj.2.2
        · exact (h.2.1 hj.1).elim
    · refine ⟨b, a, Or.inr ⟨rfl, rfl⟩, ?_, ?_⟩
      · intro i
        rcases contacts i 0 with hi | hi
        · exact (h.2.2.2 hi.2.2.1).elim
        · exact ⟨hi.1, hi.2.1⟩
      · intro j
        rcases contacts 0 j with hj | hj
        · exact (h.2.1 hj.1).elim
        · exact hj.2.2
  obtain ⟨s, t, hor, hsu, htv⟩ := oriented
  have hside : s ∉ C ∧ t ∉ C ∧ s ≠ t ∧ G.graph.Adj r s ∧ G.graph.Adj r t ∧
      G.graph.Adj s t ∧ T = insert s (insert t C) := by
    rcases hor with ⟨es, et⟩ | ⟨es, et⟩ <;> rw [es, et]
    · exact ⟨haC, hbC, hab, hra, hrb, eab, hT⟩
    · refine ⟨hbC, haC, Ne.symm hab, hrb, hra, eab.symm, ?_⟩
      rw [hT]
      ext w
      simp only [Finset.mem_insert, or_left_comm]
  obtain ⟨hsC, htC, hst, ers, ert, est, hTs⟩ := hside
  let D : Finset (Fin G.n) := {r,s,t}
  let E : Finset (Fin G.n) := {s,u 0,u 1}
  let F : Finset (Fin G.n) := {t,v 0,v 1}
  have hsD : s ∈ D := by simp [D]
  have htD : t ∈ D := by simp [D]
  have hsE : s ∈ E := by simp [E]
  have htF : t ∈ F := by simp [F]
  have hsF : s ∉ F := by
    simp [F, hst, outside hsC (hvC 0), outside hsC (hvC 1)]
  have htE : t ∉ E := by
    simp [E, Ne.symm hst, outside htC (huC 0), outside htC (huC 1)]
  have hD (w : Fin G.n) (hw : w ∈ C) : w ∈ D ↔ w = r := by
    simp [D, Ne.symm (outside hsC hw), Ne.symm (outside htC hw)]
  have hE (w : Fin G.n) (hw : w ∈ C) : w ∈ E ↔ w ∈ ({u 0,u 1} : Finset (Fin G.n)) := by
    simp [E, Ne.symm (outside hsC hw)]
  have hF (w : Fin G.n) (hw : w ∈ C) : w ∈ F ↔ w ∈ ({v 0,v 1} : Finset (Fin G.n)) := by
    simp [F, Ne.symm (outside htC hw)]
  have hsAdj (w : Fin G.n) (hw : w ∈ C) :
      G.graph.Adj s w ↔ w = r ∨ w ∈ ({u 0,u 1} : Finset (Fin G.n)) := by
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with e | e | e | e | e <;> subst w
    · simp [ers.symm]
    · simp [(hsu 0).1.symm]
    · simp [(hsu 1).1.symm]
    · have hn' : ¬ G.graph.Adj s (v 0) := fun h => (htv 0).2 h.symm
      simp [hn', Ne.symm hrv0, Ne.symm hu0v0, Ne.symm hu1v0]
    · have hn' : ¬ G.graph.Adj s (v 1) := fun h => (htv 1).2 h.symm
      simp [hn', Ne.symm hrv1, Ne.symm hu0v1, Ne.symm hu1v1]
  have htAdj (w : Fin G.n) (hw : w ∈ C) :
      G.graph.Adj t w ↔ w = r ∨ w ∈ ({v 0,v 1} : Finset (Fin G.n)) := by
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with e | e | e | e | e <;> subst w
    · simp [ert.symm]
    · have hn' : ¬ G.graph.Adj t (u 0) := fun h => (hsu 0).2 h.symm
      simp [hn', Ne.symm hru0, hu0v0, hu0v1]
    · have hn' : ¬ G.graph.Adj t (u 1) := fun h => (hsu 1).2 h.symm
      simp [hn', Ne.symm hru1, hu1v0, hu1v1]
    · simp [(htv 0).1.symm]
    · simp [(htv 1).1.symm]
  refine ⟨s, t, hor, ?_⟩
  intro x hx y hy hxy
  change G.graph.Adj x y ↔
    (x ∈ D ∧ y ∈ D) ∨ (x ∈ E ∧ y ∈ E) ∨ (x ∈ F ∧ y ∈ F)
  rw [hTs] at hx hy
  simp only [Finset.mem_insert] at hx hy
  rcases hx with ex | ex | hx <;> rcases hy with ey | ey | hy
  · rw [ex, ey] at hxy
    exact (hxy rfl).elim
  · rw [ex, ey]
    simp [est, hsD, htD]
  · rw [ex]
    simp [hsD, hsE, hsF, hD y hy, hE y hy, hsAdj y hy]
  · rw [ex, ey]
    simp [est.symm, hsD, htD]
  · rw [ex, ey] at hxy
    exact (hxy rfl).elim
  · rw [ex]
    simp [htD, htE, htF, hD y hy, hF y hy, htAdj y hy]
  · rw [ey]
    have hsym : G.graph.Adj x s ↔ G.graph.Adj s x := ⟨fun h => h.symm, fun h => h.symm⟩
    simp [hsym, hsD, hsE, hsF, hD x hx, hE x hx, hsAdj x hx]
  · rw [ey]
    have hsym : G.graph.Adj x t ↔ G.graph.Adj t x := ⟨fun h => h.symm, fun h => h.symm⟩
    simp [hsym, htD, htE, htF, hD x hx, hF x hx, htAdj x hx]
  · have hrr : ¬ (x = r ∧ y = r) := fun h => hxy (h.1.trans h.2.symm)
    simp only [hC x hx y hy, pair_eq_iff_members hxy, hD x hx, hD y hy,
      hE x hx, hE y hy, hF x hx, hF y hy, hrr, false_or]

end PaperFour.IntersectingFourTriplePathShape

#print axioms PaperFour.IntersectingFourTriplePathShape.intersecting_four_triple_path_shape
