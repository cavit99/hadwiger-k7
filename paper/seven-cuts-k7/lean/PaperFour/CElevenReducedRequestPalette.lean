import PaperFour.FixedSingleMatePath
import PaperFour.CompletionFivePaletteInput

namespace PaperFour.CElevenReducedRequestPalette
open C21 C21.Graph Finset
open scoped Classical
private def ceEdges : Finset (Fin 7 × Fin 7) :=
  {(0,1),(0,4),(1,3),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)}

private def ceRoots (q : Fin 7 × Fin 7) (a : Fin 5) : Fin 7 :=
  if q = (1,3) then ([2,6,4,5,0] : List (Fin 7)).get a
  else if q = (3,6) then ([0,4,2,5,1] : List (Fin 7)).get a
  else ([4,5,6,2,3] : List (Fin 7)).get a

private def ceRequests (q : Fin 7 × Fin 7) : Finset (Fin 5 × Fin 5) :=
  if q = (3,6) then {(0,1),(1,2),(2,3),(3,4)}
  else {(0,2),(0,3),(1,2),(1,3),(2,4)}

private def cePartner (q : Fin 7 × Fin 7) (e : Fin 5 × Fin 5) : Fin 7 × Fin 7 :=
  if q = (1,3) then
    if e = (0,2) then (5,6) else if e = (0,3) then (4,6)
    else if e = (1,3) then (2,4) else (2,5)
  else if q = (3,6) then
    if e = (0,1) then (2,5) else if e = (3,4) then (0,4) else (0,1)
  else
    if e = (0,2) then (2,5) else if e = (0,3) then (5,6)
    else if e = (1,3) then (4,6) else (2,4)

private theorem ceTable (q : Fin 7 × Fin 7)
    (hq : q ∈ ({(1,3),(3,6),(0,1)} : Finset (Fin 7 × Fin 7))) :
    Function.Injective (ceRoots q) ∧
    (∀ i : Fin 7, i ∉ ({q.1,q.2} : Finset (Fin 7)) ↔
      ∃ a : Fin 5, ceRoots q a = i) ∧
    q.1 < q.2 ∧
    (∀ a b : Fin 5, (a,b) ∈ ceRequests q →
      (min (ceRoots q a) (ceRoots q b), max (ceRoots q a) (ceRoots q b)) ∈ ceEdges ∧
      cePartner q (a,b) ∈ ceEdges ∧
      [q.1,q.2,min (ceRoots q a) (ceRoots q b),max (ceRoots q a) (ceRoots q b),
        (cePartner q (a,b)).1,(cePartner q (a,b)).2].Nodup) ∧
    (∀ a b : Fin 5, ((a,b) ∈ ceRequests q ∨ (b,a) ∈ ceRequests q) ↔
      a ≠ b ∧
        (min (ceRoots q a) (ceRoots q b), max (ceRoots q a) (ceRoots q b)) ∈ ceEdges ∧
        (q ≠ (3,6) ∨ ({ceRoots q a,ceRoots q b} : Finset (Fin 7)) ≠ {0,1})) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  unfold Function.Injective
  rcases hq with h | h | h <;> subst q <;>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide
private theorem ceOrderedPair {V : Type*} [DecidableEq V]
    (t : Fin 7 → V) (ht : Function.Injective t)
    {i j u v : Fin 7} (hij : i < j) (huv : u < v) :
    ({t i,t j} : Finset V) = {t u,t v} ↔ (i,j) = (u,v) := by
  constructor
  · intro h
    have hi : t i ∈ ({t u,t v} : Finset V) := by rw [← h]; simp
    have hj : t j ∈ ({t u,t v} : Finset V) := by rw [← h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · exact ((ne_of_lt hij) ((ht hi).trans (ht hj).symm)).elim
    · exact Prod.ext (ht hi) (ht hj)
    · have h₁ := ht hi
      have h₂ := ht hj
      exact (not_lt_of_ge huv.le (by simpa only [h₁,h₂] using hij)).elim
    · exact ((ne_of_lt hij) ((ht hi).trans (ht hj).symm)).elim
  · intro h
    have h₁ : i = u := congrArg Prod.fst h
    have h₂ : j = v := congrArg Prod.snd h
    rw [h₁, h₂]

theorem celeven_reduced_request_palette : ∀ (G : Graph) (A T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n) (q : Fin 7 × Fin 7) (g : Fin G.n → Fin 6), Function.Injective t → (∀ x : Fin G.n, x ∈ T ↔ ∃ i : Fin 7, t i = x) → let E : Finset (Fin 7 × Fin 7) := {(0,1),(0,4),(1,3),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)}; (∀ i j : Fin 7, (i,j) ∈ E ↔ i < j ∧ ¬ G.graph.Adj (t i) (t j)) → q ∈ ({(1,3),(3,6),(0,1)} : Finset (Fin 7 × Fin 7)) → let proper := fun f : Fin G.n → Fin 6 => ∀ x ∈ A ∪ T, ∀ y ∈ A ∪ T, G.graph.Adj x y → f x ≠ f y; proper g → (∀ i j : Fin 7, i < j → (g (t i) = g (t j) ↔ (i,j) = q)) → (∀ e p : Fin 7 × Fin 7, e ∈ E → p ∈ E → [q.1,q.2,e.1,e.2,p.1,p.2].Nodup → ¬ ∃ f : Fin G.n → Fin 6, proper f ∧ (∀ i j : Fin 7, i < j → (f (t i) = f (t j) ↔ (i,j) = q ∨ (i,j) = e))) → let r : Fin 5 → Fin 7 := fun a => if q = (1,3) then ([2,6,4,5,0] : List (Fin 7)).get a else if q = (3,6) then ([0,4,2,5,1] : List (Fin 7)).get a else ([4,5,6,2,3] : List (Fin 7)).get a; let F : Finset (Fin 5 × Fin 5) := if q = (3,6) then {(0,1),(1,2),(2,3),(3,4)} else {(0,2),(0,3),(1,2),(1,3),(2,4)}; let U := (A ∪ T).filter (fun x => g x ≠ g (t q.1)); Function.Injective r ∧ (∀ i : Fin 7, i ∉ ({q.1,q.2} : Finset (Fin 7)) ↔ ∃ a : Fin 5, r a = i) ∧ (∀ a b : Fin 5, ((a,b) ∈ F ∨ (b,a) ∈ F) ↔ a ≠ b ∧ ¬ G.graph.Adj (t (r a)) (t (r b)) ∧ (q ≠ (3,6) ∨ ({r a,r b} : Finset (Fin 7)) ≠ {0,1})) ∧ t q.1 ∉ U ∧ t q.2 ∉ U ∧ ∃ c : Fin G.n → Fin 5, (∀ a : Fin 5, t (r a) ∈ U ∧ c (t (r a)) = a) ∧ (∀ x ∈ U, ∀ y ∈ U, G.graph.Adj x y → c x ≠ c y) ∧ (∀ e ∈ F, Within G.graph (fun z => z ∈ U ∧ (c z = e.1 ∨ c z = e.2)) (t (r e.1)) (t (r e.2))) := by
  classical
  intro G A T t q g ht hT E hE hq proper hg hsingle hno r F U
  obtain ⟨hr, hrange, hqord, hpartners, hrequests⟩ := ceTable q hq
  change Function.Injective r at hr
  change (∀ i : Fin 7, i ∉ ({q.1,q.2} : Finset (Fin 7)) ↔
    ∃ a : Fin 5, r a = i) at hrange
  change (∀ a b : Fin 5, (a,b) ∈ F →
    (min (r a) (r b), max (r a) (r b)) ∈ E ∧
    cePartner q (a,b) ∈ E ∧
    [q.1,q.2,min (r a) (r b),max (r a) (r b),
      (cePartner q (a,b)).1,(cePartner q (a,b)).2].Nodup) at hpartners
  change (∀ a b : Fin 5, ((a,b) ∈ F ∨ (b,a) ∈ F) ↔
    a ≠ b ∧ (min (r a) (r b), max (r a) (r b)) ∈ E ∧
    (q ≠ (3,6) ∨ ({r a,r b} : Finset (Fin 7)) ≠ {0,1})) at hrequests
  have hall (i : Fin 7) : t i ∈ T := (hT _).2 ⟨i, rfl⟩
  have hqq : g (t q.1) = g (t q.2) := (hsingle _ _ hqord).2 rfl
  have hroot (a : Fin 5) (i : Fin 7) (h : g (t (r a)) = g (t i)) : r a = i := by
    have hout := (hrange (r a)).2 ⟨a, rfl⟩
    rcases lt_trichotomy (r a) i with hlt | heq | hgt
    · have h₁ : r a = q.1 := congrArg Prod.fst ((hsingle _ _ hlt).1 h)
      exact (hout (by simp [h₁])).elim
    · exact heq
    · have h₂ : r a = q.2 := congrArg Prod.snd ((hsingle _ _ hgt).1 h.symm)
      exact (hout (by simp [h₂])).elim
  have hrootInj : Function.Injective (fun a : Fin 5 => g (t (r a))) :=
    fun _ _ h => hr (hroot _ _ h)
  have hrootNe (a : Fin 5) : g (t (r a)) ≠ g (t q.1) := by
    intro h
    have hout := (hrange (r a)).2 ⟨a, rfl⟩
    exact hout (by simp [hroot a q.1 h])
  have hU (x : Fin G.n) : x ∈ U ↔ x ∈ A ∪ T ∧ g x ≠ g (t q.1) := by
    simp only [U, Finset.mem_filter]
  let k : Fin 6 → Fin 6 := Fin.cases (g (t q.1)) (fun a : Fin 5 => g (t (r a)))
  have hk0 : k 0 = g (t q.1) := by simp [k]
  have hks (a : Fin 5) : k a.succ = g (t (r a)) := by simp [k]
  have hk : Function.Injective k := by
    intro x y
    induction x using Fin.cases with
    | zero =>
      induction y using Fin.cases with
      | zero => exact fun _ => rfl
      | succ b =>
        intro h
        rw [hk0, hks] at h
        exact (hrootNe b h.symm).elim
    | succ a =>
      induction y using Fin.cases with
      | zero =>
        intro h
        rw [hks, hk0] at h
        exact (hrootNe a h).elim
      | succ b =>
        intro h
        rw [hks a, hks b] at h
        exact congrArg Fin.succ (hrootInj h)
  have hsurj : Function.Surjective k := Finite.injective_iff_surjective.mp hk
  have hpalette (x : Fin G.n) (hx : x ∈ U) : ∃ a : Fin 5, g x = g (t (r a)) := by
    obtain ⟨i, hi⟩ := hsurj (g x)
    induction i using Fin.cases with
    | zero =>
      rw [hk0] at hi
      exact (((hU x).1 hx).2 hi.symm).elim
    | succ a =>
      rw [hks] at hi
      exact ⟨a, hi.symm⟩
  let c (x : Fin G.n) : Fin 5 :=
    if h : ∃ a : Fin 5, g x = g (t (r a)) then Classical.choose h else 0
  have hc (x : Fin G.n) (hx : x ∈ U) : g x = g (t (r (c x))) := by
    dsimp only [c]
    rw [dif_pos (hpalette x hx)]
    exact Classical.choose_spec (hpalette x hx)
  have hordered (f : Fin G.n → Fin 6) (m : Finset (Finset (Fin G.n))) :
      (∀ x ∈ T, ∀ y ∈ T, x ≠ y → (f x = f y ↔ {x,y} ∈ m)) ↔
      (∀ i j : Fin 7, i < j → (f (t i) = f (t j) ↔ {t i,t j} ∈ m)) := by
    constructor
    · intro h i j hij
      exact h _ (hall i) _ (hall j) (fun he => (ne_of_lt hij) (ht he))
    · intro h x hx y hy hxy
      obtain ⟨i, hi⟩ := (hT x).1 hx
      obtain ⟨j, hj⟩ := (hT y).1 hy
      have hn : i ≠ j := by
        intro he
        apply hxy
        rw [← hi, ← hj, he]
      rw [← hi, ← hj]
      rcases lt_or_gt_of_ne hn with hij | hji
      · exact h i j hij
      · have hp : ({t i,t j} : Finset (Fin G.n)) = {t j,t i} := by
          ext z
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact or_comm
        rw [hp, show (f (t i) = f (t j)) = (f (t j) = f (t i)) from propext eq_comm]
        exact h j i hji
  have hUnion : (A \ T) ∪ T = A ∪ T := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  have hDisj : Disjoint (A \ T) T := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (Finset.mem_sdiff.mp hx).2 hy
  have hpath (i j : Fin 7) (hij : i < j) (he : (i,j) ∈ E)
      (p : Fin 7 × Fin 7) (hp : p ∈ E)
      (hn : [q.1,q.2,i,j,p.1,p.2].Nodup) :
      Within G.graph (fun z => z ∈ A ∪ T ∧ (g z = g (t i) ∨ g z = g (t j)))
        (t i) (t j) := by
    have hfour : [q.1,q.2,i,j].Nodup := by
      simp [List.nodup_cons] at hn ⊢ <;> tauto
    have hn' : [t q.1,t q.2,t i,t j].Nodup := by
      first
      | exact List.Nodup.map ht hfour
      | exact hfour.map ht
      | simpa [List.nodup_cons, ht.eq_iff] using hfour
    have hsub : ({t q.1,t q.2,t i,t j} : Finset (Fin G.n)) ⊆ T := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with h | h | h | h <;> rw [h] <;> exact hall _
    have hsingle' :
        ∀ x ∈ T, ∀ y ∈ T, x ≠ y →
          (g x = g y ↔ {x,y} ∈ ({{t q.1,t q.2}} : Finset (Finset (Fin G.n)))) := by
      apply (hordered g _).2
      intro a b hab
      simpa only [Finset.mem_singleton, ceOrderedPair t ht hab hqord] using hsingle a b hab
    have hbad : ¬ ∃ f : Fin G.n → Fin 6,
        (∀ x ∈ (A \ T) ∪ T, ∀ y ∈ (A \ T) ∪ T, G.graph.Adj x y → f x ≠ f y) ∧
        (∀ x ∈ T, ∀ y ∈ T, x ≠ y →
          (f x = f y ↔ {x,y} ∈
            ({{t q.1,t q.2},{t i,t j}} : Finset (Finset (Fin G.n))))) := by
      rintro ⟨f, hf, hm⟩
      apply hno (i,j) p he hp hn
      refine ⟨f, ?_, ?_⟩
      · simpa only [hUnion] using hf
      · intro a b hab
        simpa only [Finset.mem_insert, Finset.mem_singleton,
          ceOrderedPair t ht hab hqord, ceOrderedPair t ht hab hij] using
          (hordered f _).1 hm a b hab
    have hproper :
        ∀ x ∈ (A \ T) ∪ T, ∀ y ∈ (A \ T) ∪ T, G.graph.Adj x y → g x ≠ g y := by
      simpa only [hUnion] using hg
    simpa only [hUnion] using
      PaperFour.FixedSingleMatePath.fixed_single_mate_path G T (A \ T)
        (t q.1) (t q.2) (t i) (t j) g hn' hsub hDisj ⟨hproper, hsingle'⟩ hbad
  have hlift (a b : Fin 5)
      (h : Within G.graph
        (fun z => z ∈ A ∪ T ∧ (g z = g (t (r a)) ∨ g z = g (t (r b))))
        (t (r a)) (t (r b))) :
      Within G.graph (fun z => z ∈ U ∧ (c z = a ∨ c z = b)) (t (r a)) (t (r b)) := by
    refine h.mono ?_
    intro z hz
    have hzU : z ∈ U := by
      apply (hU z).2
      refine ⟨hz.1, ?_⟩
      rcases hz.2 with he | he
      · rw [he]
        exact hrootNe a
      · rw [he]
        exact hrootNe b
    refine ⟨hzU, ?_⟩
    rcases hz.2 with he | he
    · exact Or.inl (hrootInj ((hc z hzU).symm.trans he))
    · exact Or.inr (hrootInj ((hc z hzU).symm.trans he))
  refine ⟨hr, hrange, ?_, ?_, ?_, c, ?_, ?_, ?_⟩
  · intro a b
    rw [hrequests a b]
    by_cases hab : a = b
    · simp [hab]
    · have he : (min (r a) (r b), max (r a) (r b)) ∈ E ↔
          ¬ G.graph.Adj (t (r a)) (t (r b)) := by
        rcases lt_or_gt_of_ne (fun h => hab (hr h)) with hlt | hgt
        · rw [min_eq_left hlt.le, max_eq_right hlt.le]
          exact (hE _ _).trans (and_iff_right hlt)
        · rw [min_eq_right hgt.le, max_eq_left hgt.le]
          exact ⟨fun h e => ((hE _ _).1 h).2 e.symm,
            fun h => (hE _ _).2 ⟨hgt, fun e => h e.symm⟩⟩
      rw [he]
  · intro h
    exact ((hU _).1 h).2 rfl
  · intro h
    exact ((hU _).1 h).2 hqq.symm
  · intro a
    have ha : t (r a) ∈ U :=
      (hU _).2 ⟨Finset.mem_union.mpr (Or.inr (hall _)), hrootNe a⟩
    exact ⟨ha, hrootInj (hc _ ha).symm⟩
  · intro x hx y hy hxy he
    apply hg x ((hU _).1 hx).1 y ((hU _).1 hy).1 hxy
    rw [hc x hx, hc y hy, he]
  · rintro ⟨a,b⟩ he
    have hab : a ≠ b := ((hrequests a b).1 (Or.inl he)).1
    obtain ⟨he', hp, hn⟩ := hpartners a b he
    rcases lt_or_gt_of_ne (fun h => hab (hr h)) with hlt | hgt
    · rw [min_eq_left hlt.le, max_eq_right hlt.le] at he' hn
      exact hlift a b (hpath _ _ hlt he' _ hp hn)
    · rw [min_eq_right hgt.le, max_eq_left hgt.le] at he' hn
      have h := (hlift b a (hpath _ _ hgt he' _ hp hn)).reverse
      exact h.mono (fun z hz => ⟨hz.1, hz.2.elim Or.inr Or.inl⟩)

end PaperFour.CElevenReducedRequestPalette

#print axioms PaperFour.CElevenReducedRequestPalette.celeven_reduced_request_palette
