import PaperFour.CompletionC7
import PaperFour.CompletionC8
import PaperFour.LinkedDoubleOwnedMatching
import PaperFour.RetainedColourFromOwnedCutPartition
import PaperFour.FixedSingleMatePath
import PaperFour.Glue

namespace PaperFour.DegreeOneCompletionSeedWithExceptionalPath
open C21 C21.Graph Finset
open scoped Classical
private theorem exceptional_edge_pair
    (E : List (Fin 7 × Fin 7)) (x y j : Fin 7)
    (hcase :
      (x = 1 ∧ y = 6 ∧
        E = [(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)]) ∨
      (x = 6 ∧ y = 1 ∧
        E = [(0,5),(2,6),(3,6),(4,6),(5,6),(1,3),(1,4),(1,5)]))
    (hj : j ∈ ({2,3,4} : Finset (Fin 7))) :
    let q : Fin 7 × Fin 7 := if x < j then (x,j) else (j,x)
    let r : Fin 7 × Fin 7 := if y < 5 then (y,5) else (5,y)
    q ∈ E ∧ r ∈ E ∧ [q.1,q.2,r.1,r.2].Nodup ∧
      ∀ e ∈ E, ¬ (Disjoint ({e.1,e.2} : Finset (Fin 7)) {q.1,q.2} ∧
        Disjoint ({e.1,e.2} : Finset (Fin 7)) {r.1,r.2}) := by
  rcases hcase with ⟨hx, hy, hE⟩ | ⟨hx, hy, hE⟩ <;>
    subst x <;> subst y <;> subst E <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj <;>
    rcases hj with hj | hj | hj <;> subst j
  all_goals
    dsimp
    refine ⟨by decide, by decide, by decide, ?_⟩
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    first
    | rcases he with he | he | he | he | he | he | he | he | he <;>
        subst e <;> decide
    | rcases he with he | he | he | he | he | he | he | he <;>
        subst e <;> decide
private theorem exceptional_double_on_right
    (G : Graph) (A B T U V : Finset (Fin G.n))
    (t : Fin 7 → Fin G.n) (E : List (Fin 7 × Fin 7)) (x y j : Fin 7)
    (hcrit : SevenColour.CriticalAt 6 G)
    (hA : Disjoint A (B ∪ T))
    (ht : Function.Injective t)
    (htT : ∀ z, z ∈ T ↔ ∃ i, t i = z)
    (hind : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 2)
    (hcase :
      (x = 1 ∧ y = 6 ∧
        E = [(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)]) ∨
      (x = 6 ∧ y = 1 ∧
        E = [(0,5),(2,6),(3,6),(4,6),(5,6),(1,3),(1,4),(1,5)]))
    (hj : j ∈ ({2,3,4} : Finset (Fin 7)))
    (hE : ∀ i k, (i,k) ∈ E ↔ i < k ∧ ¬ G.graph.Adj (t i) (t k))
    (hU : U ⊆ A ∪ T) (hV : V ⊆ A ∪ T) (hUV : Disjoint U V)
    (hUT : U ∩ T = {t x,t j}) (hVT : V ∩ T = {t y,t 5})
    (hconn : ∀ Z ∈ [U,V], ∀ u ∈ Z, ∀ v ∈ Z,
      Within G.graph (fun z => z ∈ Z) u v) :
    let q : Fin 7 × Fin 7 := if x < j then (x,j) else (j,x)
    let r : Fin 7 × Fin 7 := if y < 5 then (y,5) else (5,y)
    ∃ g : Fin G.n → Fin 6,
      (∀ u ∈ B ∪ T, ∀ v ∈ B ∪ T, G.graph.Adj u v → g u ≠ g v) ∧
      ∀ i k, i < k →
        (g (t i) = g (t k) ↔ (i,k) ∈ ({q,r} : Finset (Fin 7 × Fin 7))) := by
  intro q r
  obtain ⟨hq, hr, hnodup, hthird⟩ := exceptional_edge_pair E x y j hcase hj
  have hUq : U ∩ T = {t q.1,t q.2} := by
    rw [hUT]
    by_cases h : x < j
    · simp only [q, if_pos h]
    · simpa only [q, if_neg h] using (Finset.pair_comm (t x) (t j))
  have hVr : V ∩ T = {t r.1,t r.2} := by
    rw [hVT]
    by_cases h : y < 5
    · simp only [r, if_pos h]
    · simpa only [r, if_neg h] using (Finset.pair_comm (t y) (t 5))
  have hEf : ∀ i k, (i,k) ∈ E.toFinset ↔ i < k ∧ ¬ G.graph.Adj (t i) (t k) := by
    intro i k
    simpa only [List.mem_toFinset] using hE i k
  obtain ⟨g, hg, hsub, _, hdis, hmatch⟩ :=
    PaperFour.LinkedDoubleOwnedMatching.linked_double_owned_matching
      G T A B U V t E.toFinset q.1 q.2 r.1 r.2 hcrit ht htT hEf hind hnodup
      (by simpa only [List.mem_toFinset] using hq)
      (by simpa only [List.mem_toFinset] using hr)
      hA hU hV hUV hUq hVr hconn
  let m := E.toFinset.filter (fun e => g (t e.1) = g (t e.2))
  change {q,r} ⊆ m at hsub
  change ∀ e ∈ m, ∀ p ∈ m, e ≠ p →
    Disjoint ({e.1,e.2} : Finset (Fin 7)) {p.1,p.2} at hdis
  change ∀ i k, i ≠ k →
    (g (t i) = g (t k) ↔ (i,k) ∈ m ∨ (k,i) ∈ m) at hmatch
  have hmE : ∀ e ∈ m, e ∈ E := by
    intro e he
    exact List.mem_toFinset.mp (Finset.mem_filter.mp he).1
  have hm : m = {q,r} := by
    refine le_antisymm ?_ hsub
    intro e he
    by_contra h
    have heq : e ≠ q := fun heq => h (by simp [heq])
    have her : e ≠ r := fun her => h (by simp [her])
    exact hthird e (hmE e he)
      ⟨hdis e he q (hsub (by simp)) heq, hdis e he r (hsub (by simp)) her⟩
  refine ⟨g, hg, ?_⟩
  intro i k hik
  rw [hmatch i k (ne_of_lt hik)]
  constructor
  · rintro (h | h)
    · rwa [← hm]
    · exact (not_lt_of_ge hik.le ((hE k i).mp (hmE (k,i) h)).1).elim
  · intro h
    exact Or.inl (by rwa [hm])
private theorem exceptional_path_from_matching_colours
    (G : Graph) (A B T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n)
    (q r : Fin 7 × Fin 7) (f g : Fin G.n → Fin 6)
    (hn : ¬ G.graph.Colorable 6)
    (hsep : G.Separated A B)
    (hT : ∀ z, z ∈ T ↔ z ∉ A ∧ z ∉ B)
    (ht : Function.Injective t)
    (htT : ∀ z, z ∈ T ↔ ∃ i, t i = z)
    (hq : q.1 < q.2) (hr : r.1 < r.2)
    (hnd : [q.1,q.2,r.1,r.2].Nodup)
    (hf : (∀ u ∈ A ∪ T, ∀ v ∈ A ∪ T, G.graph.Adj u v → f u ≠ f v) ∧
      ∀ i k, i < k → (f (t i) = f (t k) ↔ (i,k) ∈ ({q} : Finset (Fin 7 × Fin 7))))
    (hg : (∀ u ∈ B ∪ T, ∀ v ∈ B ∪ T, G.graph.Adj u v → g u ≠ g v) ∧
      ∀ i k, i < k → (g (t i) = g (t k) ↔ (i,k) ∈ ({q,r} : Finset (Fin 7 × Fin 7)))) :
    Within G.graph
      (fun z => z ∈ A ∪ T ∧ (f z = f (t r.1) ∨ f z = f (t r.2))) (t r.1) (t r.2) := by
  classical
  let vp (e : Fin 7 × Fin 7) : Finset (Fin G.n) := {t e.1,t e.2}
  let Q : Finset (Finset (Fin G.n)) := {vp q}
  let D : Finset (Finset (Fin G.n)) := {vp q,vp r}
  have hpair (i k : Fin 7) (e : Fin 7 × Fin 7) (hik : i < k) (he : e.1 < e.2) :
      vp (i,k) = vp e ↔ (i,k) = e := by
    constructor
    · intro h
      have hi : t i ∈ vp e := h ▸ (show t i ∈ vp (i,k) by simp [vp])
      have hk : t k ∈ vp e := h ▸ (show t k ∈ vp (i,k) by simp [vp])
      simp only [vp, Finset.mem_insert, Finset.mem_singleton, ht.eq_iff] at hi hk
      rcases hi with hi | hi <;> rcases hk with hk | hk
      · omega
      · exact Prod.ext hi hk
      · omega
      · omega
    · exact congrArg vp
  have hs (i k : Fin 7) (hik : i < k) :
      vp (i,k) ∈ Q ↔ (i,k) ∈ ({q} : Finset (Fin 7 × Fin 7)) := by
    simp only [Q, Finset.mem_singleton, hpair i k q hik hq]
  have hd (i k : Fin 7) (hik : i < k) :
      vp (i,k) ∈ D ↔ (i,k) ∈ ({q,r} : Finset (Fin 7 × Fin 7)) := by
    simp only [D, Finset.mem_insert, Finset.mem_singleton,
      hpair i k q hik hq, hpair i k r hik hr]
  have hall (m : Finset (Finset (Fin G.n))) (c : Fin G.n → Fin 6)
      (hc : ∀ i k, i < k → (c (t i) = c (t k) ↔ vp (i,k) ∈ m)) :
      ∀ a ∈ T, ∀ b ∈ T, a ≠ b → (c a = c b ↔ ({a,b} : Finset (Fin G.n)) ∈ m) := by
    intro a ha b hb hab
    obtain ⟨i, hi⟩ := (htT a).mp ha
    obtain ⟨k, hk⟩ := (htT b).mp hb
    rw [← hi, ← hk] at hab ⊢
    rcases lt_or_gt_of_ne (fun h : i = k => hab (congrArg t h)) with hik | hki
    · exact hc i k hik
    · rw [Finset.pair_comm (t i) (t k)]
      exact ⟨fun h => (hc k i hki).mp h.symm, fun h => ((hc k i hki).mpr h).symm⟩
  have hfQ := hall Q f (fun i k hik => (hf.2 i k hik).trans (hs i k hik).symm)
  have hgD := hall D g (fun i k hik => (hg.2 i k hik).trans (hd i k hik).symm)
  have hno : ¬ ∃ c : Fin G.n → Fin 6,
      (∀ u ∈ A ∪ T, ∀ v ∈ A ∪ T, G.graph.Adj u v → c u ≠ c v) ∧
        ∀ a ∈ T, ∀ b ∈ T, a ≠ b →
          (c a = c b ↔ ({a,b} : Finset (Fin G.n)) ∈ D) := by
    rintro ⟨c, hc, hcD⟩
    have hleft (z : Fin G.n) (hz : z ∉ B) : z ∈ A ∪ T := by
      by_cases ha : z ∈ A
      · exact Finset.mem_union.mpr (Or.inl ha)
      · exact Finset.mem_union.mpr (Or.inr ((hT z).mpr ⟨ha,hz⟩))
    have hright (z : Fin G.n) (hz : z ∉ A) : z ∈ B ∪ T := by
      by_cases hb : z ∈ B
      · exact Finset.mem_union.mpr (Or.inl hb)
      · exact Finset.mem_union.mpr (Or.inr ((hT z).mpr ⟨hz,hb⟩))
    apply hn
    refine PaperFour.Glue.partition_glue G 6 A B c g hsep ?_ ?_ ?_
    · exact fun u hu v hv => hc u (hleft u hu) v (hleft v hv)
    · exact fun u hu v hv => hg.1 u (hright u hu) v (hright v hv)
    · intro a haA haB b hbA hbB
      by_cases h : a = b
      · subst b
        simp
      · have ha := (hT a).mpr ⟨haA,haB⟩
        have hb := (hT b).mpr ⟨hbA,hbB⟩
        exact (hcD a ha b hb h).trans (hgD a ha b hb h).symm
  have hndt : [t q.1,t q.2,t r.1,t r.2].Nodup := by
    simpa [List.nodup_cons, ht.eq_iff] using hnd
  have hfour : ({t q.1,t q.2,t r.1,t r.2} : Finset (Fin G.n)) ⊆ T := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hz | hz | hz | hz <;> subst z <;> exact (htT _).mpr ⟨_,rfl⟩
  have hAT : Disjoint A T := Finset.disjoint_left.mpr
    (fun z hz hzT => ((hT z).mp hzT).1 hz)
  exact PaperFour.FixedSingleMatePath.fixed_single_mate_path
    G T A (t q.1) (t q.2) (t r.1) (t r.2) f hndt hfour hAT ⟨hf.1,hfQ⟩ hno
private theorem within_union_from_contact
    {W : Type*} [DecidableEq W] (F : SimpleGraph W) (X Y : Finset W)
    (hX : ∀ u ∈ X, ∀ v ∈ X, Within F (fun z => z ∈ X) u v)
    (hY : ∀ u ∈ Y, ∀ v ∈ Y, Within F (fun z => z ∈ Y) u v)
    (hXY : ∃ a ∈ X, ∃ b ∈ Y, F.Adj a b) :
    ∀ u ∈ X ∪ Y, ∀ v ∈ X ∪ Y, Within F (fun z => z ∈ X ∪ Y) u v := by
  obtain ⟨a, ha, b, hb, hab⟩ := hXY
  have hx (z : W) (hz : z ∈ X) : z ∈ X ∪ Y := Finset.mem_union.mpr (Or.inl hz)
  have hy (z : W) (hz : z ∈ Y) : z ∈ X ∪ Y := Finset.mem_union.mpr (Or.inr hz)
  have p : Within F (fun z => z ∈ X ∪ Y) a b :=
    .step (.refl (hx a ha)) hab (hy b hb)
  have reach (v : W) (hv : v ∈ X ∪ Y) : Within F (fun z => z ∈ X ∪ Y) a v := by
    rcases Finset.mem_union.mp hv with hv | hv
    · exact (hX a ha v hv).mono hx
    · exact p.trans ((hY b hb v hv).mono hy)
  exact fun u hu v hv => (reach u hu).reverse.trans (reach v hv)

private theorem seed_retained_colour
    (G : Graph) (A B T H L : Finset (Fin G.n))
    (t : Fin 7 → Fin G.n) (P : Fin 7 → Finset (Fin G.n)) (x j : Fin 7)
    (hcrit : SevenColour.CriticalAt 6 G)
    (hB : Disjoint B (A ∪ T)) (hAT : Disjoint A T)
    (ht : Function.Injective t)
    (htT : ∀ z, z ∈ T ↔ ∃ i, t i = z)
    (hjx : j ≠ x) (hx0 : x ≠ 0) (hx5 : x ≠ 5) (hj0 : j ≠ 0)
    (hxj : ¬ G.graph.Adj (t x) (t j))
    (hP : ∀ i, t i ∈ P i ∧ P i ⊆ insert (t i) B)
    (hPd : ∀ i k, i ≠ k → Disjoint (P i) (P k))
    (hPc : ∀ i, ∀ u ∈ P i, ∀ v ∈ P i, Within G.graph (fun z => z ∈ P i) u v)
    (hH : H ⊆ B) (hL : L ⊆ B) (hHL : Disjoint H L)
    (hPL : ∀ i, Disjoint (P i) H ∧ Disjoint (P i) L)
    (hHc : ∀ u ∈ H, ∀ v ∈ H, Within G.graph (fun z => z ∈ H) u v)
    (hLc : ∀ u ∈ L, ∀ v ∈ L, Within G.graph (fun z => z ∈ L) u v)
    (hHx : ∃ u ∈ H, ∃ v ∈ P x, G.graph.Adj u v)
    (hHj : ∃ u ∈ H, ∃ v ∈ P j, G.graph.Adj u v)
    (hL0 : ∃ u ∈ L, ∃ v ∈ P 0, G.graph.Adj u v)
    (hL5 : ∃ u ∈ L, ∃ v ∈ P 5, G.graph.Adj u v) :
    ∃ f : Fin G.n → Fin 6,
      (∀ u ∈ A ∪ T, ∀ v ∈ A ∪ T, G.graph.Adj u v → f u ≠ f v) ∧
      f (t x) = f (t j) ∧ f (t 0) ≠ f (t 5) := by
  classical
  let own (k : Fin 7) : Fin 7 := if k = x then j else k
  let D (i : Fin 7) : Finset (Fin G.n) := Finset.univ.filter fun z =>
    (∃ k, z ∈ P k ∧ own k = i) ∨ (z ∈ H ∧ j = i) ∨ (z ∈ L ∧ 0 = i)
  have htmem (k : Fin 7) : t k ∈ T := (htT _).mpr ⟨k,rfl⟩
  have hm (i : Fin 7) (z : Fin G.n) : z ∈ D i ↔
      (∃ k, z ∈ P k ∧ own k = i) ∨ (z ∈ H ∧ j = i) ∨ (z ∈ L ∧ 0 = i) := by
    simp [D]
  have hp (i : Fin 7) (hi : i ≠ x) (z : Fin G.n) :
      (∃ k, z ∈ P k ∧ own k = i) ↔ z ∈ P i ∨ (z ∈ P x ∧ j = i) := by
    constructor
    · rintro ⟨k, hz, hk⟩
      by_cases h : k = x
      · subst k
        exact Or.inr ⟨hz, by simpa [own] using hk⟩
      · have hki : k = i := by simpa [own, h] using hk
        exact Or.inl (hki ▸ hz)
    · rintro (hz | ⟨hz, hji⟩)
      · exact ⟨i, hz, by simp [own, hi]⟩
      · exact ⟨x, hz, by simpa [own] using hji⟩
  have hsub (i : Fin 7) : D i ⊆ B ∪ T := by
    intro z hz
    rcases (hm i z).mp hz with ⟨k,hk,_⟩ | ⟨hh,_⟩ | ⟨hl,_⟩
    · rcases Finset.mem_insert.mp ((hP k).2 hk) with he | hb
      · exact Finset.mem_union.mpr (Or.inr (he.symm ▸ htmem k))
      · exact Finset.mem_union.mpr (Or.inl hb)
    · exact Finset.mem_union.mpr (Or.inl (hH hh))
    · exact Finset.mem_union.mpr (Or.inl (hL hl))
  have hsame (k l : Fin 7) (z : Fin G.n) (hk : z ∈ P k) (hl : z ∈ P l) : k = l := by
    by_contra h
    exact Finset.disjoint_left.mp (hPd k l h) hk hl
  have hownT (k i : Fin 7) : t k ∈ D i ↔ own k = i := by
    rw [hm]
    constructor
    · rintro (⟨l,hl,he⟩ | ⟨hh,_⟩ | ⟨hl,_⟩)
      · rw [hsame k l (t k) (hP k).1 hl]
        exact he
      · exact (Finset.disjoint_left.mp hB (hH hh)
          (Finset.mem_union.mpr (Or.inr (htmem k)))).elim
      · exact (Finset.disjoint_left.mp hB (hL hl)
          (Finset.mem_union.mpr (Or.inr (htmem k)))).elim
    · exact fun he => Or.inl ⟨k,(hP k).1,he⟩
  have hdis (i k : Fin 7) (hik : i ≠ k) : Disjoint (D i) (D k) := by
    apply Finset.disjoint_left.mpr
    intro z hi hk
    rcases (hm i z).mp hi with ⟨a,ha,hai⟩ | ⟨ha,hai⟩ | ⟨ha,hai⟩ <;>
      rcases (hm k z).mp hk with ⟨b,hb,hbk⟩ | ⟨hb,hbk⟩ | ⟨hb,hbk⟩
    · rw [hsame a b z ha hb] at hai
      exact hik (hai.symm.trans hbk)
    · exact Finset.disjoint_left.mp (hPL a).1 ha hb
    · exact Finset.disjoint_left.mp (hPL a).2 ha hb
    · exact Finset.disjoint_left.mp (hPL b).1 hb ha
    · exact hik (hai.symm.trans hbk)
    · exact Finset.disjoint_left.mp hHL ha hb
    · exact Finset.disjoint_left.mp (hPL b).2 hb ha
    · exact Finset.disjoint_left.mp hHL hb ha
    · exact hik (hai.symm.trans hbk)
  have hconn (i : Fin 7) (hi : i ≠ x) :
      ∀ u ∈ D i, ∀ v ∈ D i, Within G.graph (fun z => z ∈ D i) u v := by
    by_cases hij : i = j
    · subst i
      have he : D j = P x ∪ (H ∪ P j) := by
        ext z
        rw [hm, hp j hjx]
        simp [Finset.mem_union, Ne.symm hj0, or_left_comm, or_comm]
      rw [he]
      apply within_union_from_contact G.graph _ _ (hPc x)
        (within_union_from_contact G.graph H (P j) hHc (hPc j) hHj)
      obtain ⟨a,ha,b,hb,hab⟩ := hHx
      exact ⟨b,hb,a,Finset.mem_union.mpr (Or.inl ha),hab.symm⟩
    · by_cases hi0 : i = 0
      · subst i
        have he : D 0 = L ∪ P 0 := by
          ext z
          rw [hm, hp 0 (Ne.symm hx0)]
          simp [Finset.mem_union, hj0, or_comm]
        rw [he]
        exact within_union_from_contact G.graph _ _ hLc (hPc 0) hL0
      · have he : D i = P i := by
          ext z
          rw [hm, hp i hi]
          simp [Ne.symm hij, Ne.symm hi0]
        rw [he]
        exact hPc i
  have hind (i : Fin 7) : G.graph.IsIndepSet (↑(D i ∩ T) : Set (Fin G.n)) := by
    intro a ha b hb hab
    change a ∈ D i ∩ T at ha
    change b ∈ D i ∩ T at hb
    obtain ⟨k,hk⟩ := (htT a).mp (Finset.mem_inter.mp ha).2
    obtain ⟨l,hl⟩ := (htT b).mp (Finset.mem_inter.mp hb).2
    subst a
    subst b
    have he := ((hownT k i).mp (Finset.mem_inter.mp ha).1).trans
      ((hownT l i).mp (Finset.mem_inter.mp hb).1).symm
    have hkl : k ≠ l := fun h => hab (congrArg t h)
    by_cases hkx : k = x
    · subst k
      have hlx : l ≠ x := Ne.symm hkl
      have hlj : j = l := by simpa [own, hlx] using he
      rw [← hlj]
      exact hxj
    · by_cases hlx : l = x
      · subst l
        have hkj : k = j := by simpa [own, hkx] using he
        rw [hkj]
        exact fun e => hxj e.symm
      · exact (hkl (by simpa [own, hkx, hlx] using he)).elim
  let idx (z : Fin G.n) : Fin 7 :=
    if h : ∃ k, t k = z then Classical.choose h else 0
  have hidx (k : Fin 7) : idx (t k) = k := by
    have h : ∃ l, t l = t k := ⟨k,rfl⟩
    change (if h' : ∃ l, t l = t k then Classical.choose h' else 0) = k
    rw [dif_pos h]
    exact ht (Classical.choose_spec h)
  let R := T.erase (t x)
  let r (z : Fin G.n) := t (own (idx z))
  let M (z : Fin G.n) := D (idx z)
  have hR : R ⊆ T := fun _ hz => (Finset.mem_erase.mp hz).2
  have hRm (k : Fin 7) : t k ∈ R ↔ k ≠ x := by
    simp [R, ht.eq_iff, htmem]
  have hrt (k : Fin 7) : r (t k) = t (own k) := by simp only [r, hidx]
  have hMt (k : Fin 7) : M (t k) = D k := by simp only [M, hidx]
  have hrR : ∀ z ∈ T, r z ∈ R := by
    intro z hz
    obtain ⟨k,hk⟩ := (htT z).mp hz
    rw [← hk, hrt, hRm]
    by_cases h : k = x <;> simp [own, h, hjx]
  have hrfix : ∀ z ∈ R, r z = z := by
    intro z hz
    obtain ⟨k,hk⟩ := (htT z).mp (hR hz)
    have hkx := (hRm k).mp (hk ▸ hz)
    rw [← hk, hrt]
    simp [own, hkx]
  have hdata : ∀ i ∈ R, M i ⊆ B ∪ T ∧
      (∀ z ∈ T, z ∈ M i ↔ r z = i) ∧
      (∀ u ∈ M i, ∀ v ∈ M i, Within G.graph (fun z => z ∈ M i) u v) ∧
      G.graph.IsIndepSet (↑(M i ∩ T) : Set (Fin G.n)) := by
    intro i hi
    obtain ⟨k,hk⟩ := (htT i).mp (hR hi)
    have hkx := (hRm k).mp (hk ▸ hi)
    subst i
    rw [hMt]
    refine ⟨hsub k, ?_, hconn k hkx, hind k⟩
    intro z hz
    obtain ⟨l,hl⟩ := (htT z).mp hz
    rw [← hl, hrt, hownT, ht.eq_iff]
  have hMd : ∀ i ∈ R, ∀ k ∈ R, i ≠ k → Disjoint (M i) (M k) := by
    intro i hi k hk hik
    obtain ⟨a,ha⟩ := (htT i).mp (hR hi)
    obtain ⟨b,hb⟩ := (htT k).mp (hR hk)
    subst i
    subst k
    rw [hMt, hMt]
    exact hdis a b (fun h => hik (congrArg t h))
  have hBn : B.Nonempty := by
    obtain ⟨u,hu,_,_,_⟩ := hHx
    exact ⟨u,hH hu⟩
  obtain ⟨f,hf,hforce,hkeep⟩ :=
    PaperFour.RetainedColourFromOwnedCutPartition.retained_colour_from_owned_cut_partition
      G B A T R r M hcrit hB hAT hBn hR hrR hrfix hdata hMd
  have hr0 : r (t 0) = t 0 := by rw [hrt]; simp [own, Ne.symm hx0]
  have hr5 : r (t 5) = t 5 := by rw [hrt]; simp [own, Ne.symm hx5]
  refine ⟨f,hf,hforce _ (htmem x) _ (htmem j) ?_,hkeep _ (htmem 0) _ (htmem 5) ?_ ?_⟩
  · rw [hrt, hrt]
    simp [own]
  · rw [hr0, hr5]
    exact fun h => (by decide : (0 : Fin 7) ≠ 5) (ht h)
  · rw [hr0, hr5, hMt, hMt]
    obtain ⟨u,hu,v,hv,huv⟩ := hL5
    exact ⟨u,(hm 0 u).mpr (Or.inr (Or.inr ⟨hu,rfl⟩)),
      v,(hm 5 v).mpr (Or.inl ⟨5,hv,by simp [own, Ne.symm hx5]⟩),huv⟩
private theorem seed_completion_facts
    (E : List (Fin 7 × Fin 7)) (x y j : Fin 7)
    (hcase :
      (x = 1 ∧ y = 6 ∧
        E = [(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)]) ∨
      (x = 6 ∧ y = 1 ∧
        E = [(0,5),(2,6),(3,6),(4,6),(5,6),(1,3),(1,4),(1,5)]))
    (hj : j ∈ ({2,3,4} : Finset (Fin 7))) :
    let q : Fin 7 × Fin 7 := if x < j then (x,j) else (j,x)
    let r : Fin 7 × Fin 7 := if y < 5 then (y,5) else (5,y)
    (∀ e ∈ E, e ≠ (0,5) →
      Disjoint ({q.1,q.2} : Finset (Fin 7)) {e.1,e.2} →
      y ∈ ({e.1,e.2} : Finset (Fin 7))) ∧
    (∀ e ∈ E, e ≠ r →
      Disjoint ({q.1,q.2} : Finset (Fin 7)) {e.1,e.2} →
      ∃ p ∈ E, [q.1,q.2,e.1,e.2,p.1,p.2].Nodup) := by
  rcases hcase with ⟨hx,hy,hE⟩ | ⟨hx,hy,hE⟩ <;>
    subst x <;> subst y <;> subst E <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj <;>
    rcases hj with hj | hj | hj <;> subst j
  all_goals
    dsimp
    constructor
    · intro e he he05 hqe
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      first
      | rcases he with he | he | he | he | he | he | he | he | he <;> subst e
      | rcases he with he | he | he | he | he | he | he | he <;> subst e
      all_goals
        revert he05 hqe
        decide
    · intro e he her hqe
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      first
      | rcases he with he | he | he | he | he | he | he | he | he <;> subst e
      | rcases he with he | he | he | he | he | he | he | he <;> subst e
      all_goals
        first
        | exfalso
          revert her hqe
          decide
        | exact ⟨(0,5), by decide, by decide⟩
        | exact ⟨(2,6), by decide, by decide⟩
        | exact ⟨(3,6), by decide, by decide⟩
        | exact ⟨(1,3), by decide, by decide⟩
        | exact ⟨(1,4), by decide, by decide⟩
theorem degree_one_completion_seed_with_exceptional_path : ∀ (G : Graph) (A B T H L U V : Finset (Fin G.n)) (t : Fin 7 → Fin G.n) (P : Fin 7 → Finset (Fin G.n)) (E : List (Fin 7 × Fin 7)) (x y j : Fin 7), SevenColour.CriticalAt 6 G → G.Separated A B → (∀ z, z ∈ T ↔ z ∉ A ∧ z ∉ B) → Function.Injective t → (∀ z, z ∈ T ↔ ∃ i, t i = z) → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 2) → ((x = 1 ∧ y = 6 ∧ E = [(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)]) ∨ (x = 6 ∧ y = 1 ∧ E = [(0,5),(2,6),(3,6),(4,6),(5,6),(1,3),(1,4),(1,5)])) → j ∈ ({2,3,4} : Finset (Fin 7)) → (∀ i k, (i,k) ∈ E ↔ i < k ∧ ¬ G.graph.Adj (t i) (t k)) → U ⊆ A ∪ T → V ⊆ A ∪ T → Disjoint U V → U ∩ T = {t x,t j} → V ∩ T = {t y,t 5} → (∀ Z ∈ [U,V], ∀ u ∈ Z, ∀ v ∈ Z, Within G.graph (fun z => z ∈ Z) u v) → (∀ i, t i ∈ P i ∧ P i ⊆ insert (t i) B) → (∀ i k, i ≠ k → Disjoint (P i) (P k)) → (∀ i, ∀ u ∈ P i, ∀ v ∈ P i, Within G.graph (fun z => z ∈ P i) u v) → H ⊆ B → L ⊆ B → Disjoint H L → (∀ i, Disjoint (P i) H ∧ Disjoint (P i) L) → (∀ Z ∈ [H,L], ∀ u ∈ Z, ∀ v ∈ Z, Within G.graph (fun z => z ∈ Z) u v) → let touch := fun (R S : Finset (Fin G.n)) => ∃ u ∈ R, ∃ v ∈ S, G.graph.Adj u v; touch H (P x) → touch H (P j) → touch L (P 0) → touch L (P 5) → let q : Fin 7 × Fin 7 := if x < j then (x,j) else (j,x); let owns := fun (m : Finset (Fin 7 × Fin 7)) (f : Fin G.n → Fin 6) => (∀ u ∈ A ∪ T, ∀ v ∈ A ∪ T, G.graph.Adj u v → f u ≠ f v) ∧ (∀ i k, i < k → (f (t i) = f (t k) ↔ (i,k) ∈ m)); (∀ e ∈ E, ∀ p ∈ E, [q.1,q.2,e.1,e.2,p.1,p.2].Nodup → ¬ ∃ f, owns {q,e} f) → ∃ f, owns {q} f ∧ Within G.graph (fun z => z ∈ A ∪ T ∧ (f z = f (t y) ∨ f z = f (t 5))) (t y) (t 5) := by
  classical
  intro G A B T H L U V t P E x y j hcrit hsep hT ht htT hind hcase hj hE
    hU hV hUV hUT hVT hUVc hP hPd hPc hH hL hHL hPL hHLc touch hHx hHj hL0 hL5
    q owns hdeny
  let r : Fin 7 × Fin 7 := if y < 5 then (y,5) else (5,y)
  have hn : ¬ G.graph.Colorable 6 := by
    first
    | exact hcrit.1
    | exact hcrit.2
    | exact hcrit.notColorable
    | exact hcrit.not_colorable
    | unfold SevenColour.CriticalAt at hcrit
      tauto
  have hAT : Disjoint A T := Finset.disjoint_left.mpr
    (fun z hz hzT => ((hT z).mp hzT).1 hz)
  have hA : Disjoint A (B ∪ T) := by
    apply Finset.disjoint_left.mpr
    intro z hz hw
    rcases Finset.mem_union.mp hw with hb | ht'
    · exact Finset.disjoint_left.mp hsep.1 hz hb
    · exact ((hT z).mp ht').1 hz
  have hB : Disjoint B (A ∪ T) := by
    apply Finset.disjoint_left.mpr
    intro z hz hw
    rcases Finset.mem_union.mp hw with ha | ht'
    · exact Finset.disjoint_left.mp hsep.1 ha hz
    · exact ((hT z).mp ht').2 hz
  obtain ⟨hq,hr,hnd,_⟩ := exceptional_edge_pair E x y j hcase hj
  have hqLT : q.1 < q.2 := ((hE q.1 q.2).mp hq).1
  have hrLT : r.1 < r.2 := ((hE r.1 r.2).mp hr).1
  obtain ⟨g,hg⟩ := exceptional_double_on_right G A B T U V t E x y j
    hcrit hA ht htT hind hcase hj hE hU hV hUV hUT hVT hUVc
  have hjx0 : j ≠ x ∧ x ≠ 0 ∧ x ≠ 5 ∧ j ≠ 0 := by
    rcases hcase with ⟨hx,_,_⟩ | ⟨hx,_,_⟩ <;> subst x <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj <;>
      rcases hj with hj | hj | hj <;> subst j <;> decide
  obtain ⟨hjx,hx0,hx5,hj0⟩ := hjx0
  have hxj : ¬ G.graph.Adj (t x) (t j) := by
    have he := ((hE q.1 q.2).mp hq).2
    by_cases h : x < j
    · simpa only [q, if_pos h] using he
    · intro hAdj
      exact he (by simpa only [q, if_neg h] using hAdj.symm)
  obtain ⟨f,hf,hxjeq,h05⟩ := seed_retained_colour G A B T H L t P x j
    hcrit hB hAT ht htT hjx hx0 hx5 hj0 hxj hP hPd hPc hH hL hHL hPL
    (hHLc H (by simp)) (hHLc L (by simp)) hHx hHj hL0 hL5
  have htmem (i : Fin 7) : t i ∈ T := (htT _).mpr ⟨i,rfl⟩
  have hEf : ∀ i k, (i,k) ∈ E.toFinset ↔ i < k ∧ ¬ G.graph.Adj (t i) (t k) := by
    intro i k
    simpa only [List.mem_toFinset] using hE i k
  let m := E.toFinset.filter (fun e => f (t e.1) = f (t e.2))
  obtain ⟨_,_,hdis,_⟩ := PaperFour.CutColourMatching.cut_colour_matching G T t E.toFinset f
    ht htT hEf hind (fun u hu v hv => hf u (Finset.mem_union.mpr (Or.inr hu))
      v (Finset.mem_union.mpr (Or.inr hv)))
  change ∀ e ∈ m, ∀ p ∈ m, e ≠ p →
    Disjoint ({e.1,e.2} : Finset (Fin 7)) {p.1,p.2} at hdis
  have hqm : q ∈ m := by
    apply Finset.mem_filter.mpr
    refine ⟨List.mem_toFinset.mpr hq, ?_⟩
    by_cases h : x < j
    · simpa only [q, if_pos h] using hxjeq
    · simpa only [q, if_neg h] using hxjeq.symm
  have hmE (e : Fin 7 × Fin 7) (he : e ∈ m) : e ∈ E :=
    List.mem_toFinset.mp (Finset.mem_filter.mp he).1
  have hm05 (e : Fin 7 × Fin 7) (he : e ∈ m) : e ≠ (0,5) := by
    intro heq
    subst e
    exact h05 (Finset.mem_filter.mp he).2
  have howns (S : Finset (Fin 7 × Fin 7)) (hS : m = S) : owns S f := by
    refine ⟨hf, ?_⟩
    intro i k hik
    rw [← hS]
    constructor
    · intro he
      have hnAdj : ¬ G.graph.Adj (t i) (t k) := fun hAdj =>
        hf _ (Finset.mem_union.mpr (Or.inr (htmem i)))
          _ (Finset.mem_union.mpr (Or.inr (htmem k))) hAdj he
      exact Finset.mem_filter.mpr ⟨(hEf i k).mpr ⟨hik,hnAdj⟩,he⟩
    · exact fun he => (Finset.mem_filter.mp he).2
  have hnoDouble : ¬ owns {q,r} f := by
    intro hd
    have hleft (z : Fin G.n) (hz : z ∉ B) : z ∈ A ∪ T := by
      by_cases ha : z ∈ A
      · exact Finset.mem_union.mpr (Or.inl ha)
      · exact Finset.mem_union.mpr (Or.inr ((hT z).mpr ⟨ha,hz⟩))
    have hright (z : Fin G.n) (hz : z ∉ A) : z ∈ B ∪ T := by
      by_cases hb : z ∈ B
      · exact Finset.mem_union.mpr (Or.inl hb)
      · exact Finset.mem_union.mpr (Or.inr ((hT z).mpr ⟨hz,hb⟩))
    have horder (i k : Fin 7) (hik : i < k) :
        f (t i) = f (t k) ↔ g (t i) = g (t k) :=
      (hd.2 i k hik).trans (hg.2 i k hik).symm
    apply hn
    refine PaperFour.Glue.partition_glue G 6 A B f g hsep ?_ ?_ ?_
    · exact fun u hu v hv => hf u (hleft u hu) v (hleft v hv)
    · exact fun u hu v hv => hg.1 u (hright u hu) v (hright v hv)
    · intro u huA huB v hvA hvB
      obtain ⟨i,hi⟩ := (htT u).mp ((hT u).mpr ⟨huA,huB⟩)
      obtain ⟨k,hk⟩ := (htT v).mp ((hT v).mpr ⟨hvA,hvB⟩)
      rw [← hi, ← hk]
      by_cases hik : i = k
      · subst k
        simp
      · rcases lt_or_gt_of_ne hik with h | h
        · exact horder i k h
        · exact ⟨fun he => ((horder k i h).mp he.symm).symm,
            fun he => ((horder k i h).mpr he.symm).symm⟩
  obtain ⟨htouchY,hcomplete⟩ := seed_completion_facts E x y j hcase hj
  have hsingle : m = {q} := by
    apply le_antisymm
    · intro e he
      apply Finset.mem_singleton.mpr
      by_contra heq
      have hqe := hdis q hqm e he (Ne.symm heq)
      have hey := htouchY e (hmE e he) (hm05 e he) hqe
      have hdouble : m = {q,e} := by
        apply le_antisymm
        · intro p hp
          by_contra hnot
          have hpq : p ≠ q := fun h => hnot (by simp [h])
          have hpe : p ≠ e := fun h => hnot (by simp [h])
          have hpy := htouchY p (hmE p hp) (hm05 p hp)
            (hdis q hqm p hp (Ne.symm hpq))
          exact Finset.disjoint_left.mp (hdis e he p hp (Ne.symm hpe)) hey hpy
        · intro p hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with hp | hp
          · exact hp.symm ▸ hqm
          · exact hp.symm ▸ he
      by_cases her : e = r
      · exact hnoDouble (howns {q,r} (her ▸ hdouble))
      · obtain ⟨p,hp,hnodup⟩ := hcomplete e (hmE e he) her hqe
        exact hdeny e (hmE e he) p hp hnodup ⟨f,howns {q,e} hdouble⟩
    · intro e he
      rw [Finset.mem_singleton.mp he]
      exact hqm
  have hfq := howns {q} hsingle
  have hpath := exceptional_path_from_matching_colours G A B T t q r f g
    hn hsep hT ht htT hqLT hrLT hnd hfq hg
  refine ⟨f,hfq,?_⟩
  by_cases h : y < 5
  · simpa only [r, if_pos h] using hpath
  · have hp := hpath.reverse
    simp only [r, if_neg h] at hp
    exact hp.mono (fun _ hz => ⟨hz.1,or_comm.mp hz.2⟩)

end PaperFour.DegreeOneCompletionSeedWithExceptionalPath

#print axioms PaperFour.DegreeOneCompletionSeedWithExceptionalPath.degree_one_completion_seed_with_exceptional_path
