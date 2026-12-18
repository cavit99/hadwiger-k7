import PaperFour.SinglePalette
import PaperFour.SwitchOne
import PaperFour.PreservedPath

namespace PaperFour.CompletionSinglePropagation
open C21 C21.Graph Finset
open scoped Classical
private theorem pair_eq_iff_of_ne {V : Type*} [DecidableEq V] {u v p q : V}
    (huv : u ≠ v) :
    ({u, v} : Finset V) = {p, q} ↔ (u = p ∧ v = q) ∨ (u = q ∧ v = p) := by
  constructor
  · intro e
    have hu : u ∈ ({u, v} : Finset V) := by simp
    have hv : v ∈ ({u, v} : Finset V) := by simp
    rw [e] at hu hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · exact (huv (hu.trans hv.symm)).elim
    · exact Or.inl ⟨hu, hv⟩
    · exact Or.inr ⟨hu, hv⟩
    · exact (huv (hu.trans hv.symm)).elim
  · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
    · rw [hu, hv]
    · ext t
      simp only [Finset.mem_insert, Finset.mem_singleton, hu, hv, or_comm]

private theorem changed_kernel {V K : Type*} [DecidableEq V] {T : Finset V}
    {f g : V → K} {p q u v : V} (hu : u ∈ T) (hv : v ∈ T)
    (huv : u ≠ v) (hpq : p ≠ q)
    (hq : ∀ t ∈ T, f t = f q → t = q)
    (hgp : g p = f q) (hg : ∀ t ∈ T, t ≠ p → g t = f t) :
    g u = g v ↔ (u ≠ p ∧ v ≠ p ∧ f u = f v) ∨
      (u = p ∧ v = q) ∨ (u = q ∧ v = p) := by
  have hq' (t : V) (ht : t ∈ T) : f t = f q ↔ t = q :=
    ⟨hq t ht, fun e => congrArg f e⟩
  by_cases hup : u = p
  · subst u
    rw [hgp, hg v hv huv.symm, eq_comm (a := f q), hq' v hv]
    simp [hpq]
  · by_cases hvp : v = p
    · subst v
      rw [hg u hu hup, hgp, hq' u hu]
      simp [hup]
    · rw [hg u hu hup, hg v hv hvp]
      simp [hup, hvp]

private theorem connected_insert {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {S : Finset V} {y z : V} (hy : y ∈ S) (e : H.Adj y z)
    (hc : ∀ u ∈ S, ∀ v ∈ S, Within H (fun t => t ∈ S) u v) :
    ∀ u ∈ insert z S, ∀ v ∈ insert z S, Within H (fun t => t ∈ insert z S) u v := by
  have reach (u : V) (hu : u ∈ insert z S) :
      Within H (fun t => t ∈ insert z S) u y := by
    rcases Finset.mem_insert.mp hu with he | hm
    · rw [he]
      exact .step (.refl (Finset.mem_insert_self _ _)) e.symm
        (Finset.mem_insert.mpr (Or.inr hy))
    · exact (hc u hm y hy).mono (fun _ ht => Finset.mem_insert.mpr (Or.inr ht))
  exact fun u hu v hv => (reach u hu).trans (reach v hv).reverse

private theorem within_support {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {B : V → Prop} {u v : V} (p : Within H B u v) :
    ∃ S : Finset V, u ∈ S ∧ v ∈ S ∧ (∀ t ∈ S, B t) ∧
      (∀ r ∈ S, ∀ s ∈ S, Within H (fun t => t ∈ S) r s) := by
  induction p with
  | refl h =>
    refine ⟨{_}, Finset.mem_singleton_self _, Finset.mem_singleton_self _, ?_, ?_⟩
    · intro t ht
      rw [Finset.mem_singleton.mp ht]
      exact h
    · intro r hr s hs
      rw [Finset.mem_singleton.mp hr, Finset.mem_singleton.mp hs]
      exact .refl (Finset.mem_singleton_self _)
  | step q adj hz ih =>
    obtain ⟨S, hs, ht, hB, hc⟩ := ih
    refine ⟨insert _ S, Finset.mem_insert.mpr (Or.inr hs), Finset.mem_insert_self _ _,
      ?_, connected_insert ht adj hc⟩
    intro t h
    rcases Finset.mem_insert.mp h with e | h
    · rw [e]
      exact hz
    · exact hB t h

private theorem within_first_hit {V : Type*} {H : SimpleGraph V} {B P : V → Prop}
    {u v : V} (p : Within H B u v) :
    Within H (fun t => B t ∧ ¬ P t) u v ∨
      ∃ w, P w ∧ Within H (fun t => B t ∧ (¬ P t ∨ t = w)) u w := by
  classical
  let R (s t : V) :=
    Within H (fun r => B r ∧ ¬ P r) s t ∨
      ∃ w, P w ∧ Within H (fun r => B r ∧ (¬ P r ∨ r = w)) s w
  have base (s : V) (hs : B s) : R s s := by
    by_cases hp : P s
    · exact Or.inr ⟨s, hp, .refl ⟨hs, Or.inr rfl⟩⟩
    · exact Or.inl (.refl ⟨hs, hp⟩)
  have next (s t r : V) (e : H.Adj t r) (hr : B r) (ih : R s t) : R s r := by
    rcases ih with h | h
    · by_cases hp : P r
      · exact Or.inr ⟨r, hp,
          .step (h.mono (fun _ hk => ⟨hk.1, Or.inl hk.2⟩)) e ⟨hr, Or.inr rfl⟩⟩
      · exact Or.inl (.step h e ⟨hr, hp⟩)
    · exact Or.inr h
  change R u v
  induction p with
  | refl h => exact base _ h
  | step q adj hz ih => exact next _ _ _ adj hz ih

private theorem support_inter_pair {V : Type*} [DecidableEq V] {S T : Finset V}
    {p q : V} (hp : p ∈ S) (hq : q ∈ S) (hpT : p ∈ T) (hqT : q ∈ T)
    (h : ∀ t ∈ S, t ∈ T → t = p ∨ t = q) :
    S ∩ T = {p, q} := by
  ext t
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · exact fun ht => h t ht.1 ht.2
  · rintro (e | e)
    · rw [e]
      exact ⟨hp, hpT⟩
    · rw [e]
      exact ⟨hq, hqT⟩

private theorem disjoint_of_two_palettes {V K : Type*} [DecidableEq V]
    {X Y : Finset V} {f : V → K} {p q r s : V}
    (hX : ∀ t ∈ X, f t = f p ∨ f t = f q)
    (hY : ∀ t ∈ Y, f t = f r ∨ f t = f s)
    (hpr : f p ≠ f r) (hps : f p ≠ f s) (hqr : f q ≠ f r) (hqs : f q ≠ f s) :
    Disjoint X Y := by
  refine Finset.disjoint_left.mpr ?_
  intro t htX htY
  rcases hX t htX with e | e <;> rcases hY t htY with h | h
  · exact hpr (e.symm.trans h)
  · exact hps (e.symm.trans h)
  · exact hqr (e.symm.trans h)
  · exact hqs (e.symm.trans h)

theorem completion_single_propagation : ∀ (G : Graph) (A T : Finset (Fin G.n)) (a b c d x y z : Fin G.n) (f : Fin G.n → Fin 6), Disjoint A T → [a,b,c,d,x,y,z].Nodup → ({a,b,c,d,x,y,z} : Finset (Fin G.n)) = T → ¬ G.graph.Adj a b → ¬ G.graph.Adj c d → ¬ G.graph.Adj x y → ¬ G.graph.Adj x z → let exactOn := fun (m : Finset (Finset (Fin G.n))) (g : Fin G.n → Fin 6) => (∀ u ∈ A ∪ T, ∀ v ∈ A ∪ T, G.graph.Adj u v → g u ≠ g v) ∧ ∀ u ∈ T, ∀ v ∈ T, u ≠ v → (g u = g v ↔ ({u,v} : Finset (Fin G.n)) ∈ m); let linked := fun w : Fin G.n => ∃ X Y Z : Finset (Fin G.n), X ⊆ A ∪ T ∧ Y ⊆ A ∪ T ∧ Z ⊆ A ∪ T ∧ Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z ∧ X ∩ T = {a,b} ∧ Y ∩ T = {c,d} ∧ Z ∩ T = {x,w} ∧ (∀ S : Finset (Fin G.n), S = X ∨ S = Y ∨ S = Z → ∀ u ∈ S, ∀ v ∈ S, Within G.graph (fun t => t ∈ S) u v); exactOn {{x,y}} f → (¬ ∃ g : Fin G.n → Fin 6, exactOn {{x,y},{a,b}} g) → (¬ ∃ g : Fin G.n → Fin 6, exactOn {{x,y},{c,d}} g) → ¬ linked y → ¬ linked z → ∃ g : Fin G.n → Fin 6, exactOn {{x,z}} g ∧ (∀ v, f v ≠ f x → f v ≠ f z → g v = f v) := by
  classical
  intro G A T a b c d x y z f hdis hnod hT hab hcd hxy hxz
  dsimp only
  let D := A ∪ T
  let exactOn (m : Finset (Finset (Fin G.n))) (g : Fin G.n → Fin 6) :=
    (∀ u ∈ D, ∀ v ∈ D, G.graph.Adj u v → g u ≠ g v) ∧
      ∀ u ∈ T, ∀ v ∈ T, u ≠ v → (g u = g v ↔ ({u,v} : Finset (Fin G.n)) ∈ m)
  let linked (w : Fin G.n) :=
    ∃ X Y Z : Finset (Fin G.n), X ⊆ D ∧ Y ⊆ D ∧ Z ⊆ D ∧
      Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z ∧
      X ∩ T = {a,b} ∧ Y ∩ T = {c,d} ∧ Z ∩ T = {x,w} ∧
      (∀ S : Finset (Fin G.n), S = X ∨ S = Y ∨ S = Z →
        ∀ u ∈ S, ∀ v ∈ S, Within G.graph (fun t => t ∈ S) u v)
  change exactOn {{x,y}} f → (¬ ∃ g, exactOn {{x,y},{a,b}} g) →
    (¬ ∃ g, exactOn {{x,y},{c,d}} g) → ¬ linked y → ¬ linked z →
    ∃ g, exactOn {{x,z}} g ∧ (∀ v, f v ≠ f x → f v ≠ f z → g v = f v)
  intro hf hforAB hforCD hnly hnlz
  simp [List.nodup_cons, List.mem_cons, not_or] at hnod
  obtain ⟨haN, hbN, hcN, hdN, hxN, hyz'⟩ := hnod
  obtain ⟨hab', hac, had, hax, hay, haz⟩ := haN
  obtain ⟨hbc, hbd, hbx, hby, hbz⟩ := hbN
  obtain ⟨hcd', hcx, hcy, hcz⟩ := hcN
  obtain ⟨hdx, hdy, hdz⟩ := hdN
  obtain ⟨hxy', hxz'⟩ := hxN
  have hzx : z ≠ x := fun e => hxz' e.symm
  have hzy : z ≠ y := fun e => hyz' e.symm
  have ha : a ∈ T := by rw [← hT]; simp
  have hb : b ∈ T := by rw [← hT]; simp
  have hc : c ∈ T := by rw [← hT]; simp
  have hd : d ∈ T := by rw [← hT]; simp
  have hx : x ∈ T := by rw [← hT]; simp
  have hy : y ∈ T := by rw [← hT]; simp
  have hz : z ∈ T := by rw [← hT]; simp
  have hTD : T ⊆ D := fun _ ht => Finset.mem_union.mpr (Or.inr ht)
  have hfEq (u v : Fin G.n) (hu : u ∈ T) (hv : v ∈ T) (hne : u ≠ v) :
      f u = f v ↔ (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by
    simpa only [Finset.mem_singleton, pair_eq_iff_of_ne hne] using hf.2 u hu v hv hne
  have unique (p : Fin G.n) (hp : p ∈ T) (hpx : p ≠ x) (hpy : p ≠ y) :
      ∀ t ∈ T, f t = f p → t = p := by
    intro t ht h
    by_cases e : t = p
    · exact e
    · rcases (hfEq t p ht hp e).mp h with h' | h'
      · exact (hpy h'.2).elim
      · exact (hpx h'.2).elim
  have colour_ne (p q : Fin G.n) (hp : p ∈ T) (hq : q ∈ T)
      (hpx : p ≠ x) (hpy : p ≠ y) (hpq : p ≠ q) : f p ≠ f q :=
    fun e => hpq (unique p hp hpx hpy q hq e.symm).symm
  let B (p q : Fin G.n) (t : Fin G.n) := t ∈ D ∧ (f t = f p ∨ f t = f q)
  have switch (p q : Fin G.n) (hp : p ∈ T) (hq : q ∈ T) (hne : f p ≠ f q)
      (hmiss : ∀ t ∈ T, t ≠ p → ¬ Within G.graph (B p q) p t) :
      ∃ g : Fin G.n → Fin 6,
        (∀ u ∈ D, ∀ v ∈ D, G.graph.Adj u v → g u ≠ g v) ∧
        g p = f q ∧ (∀ t ∈ T, t ≠ p → g t = f t) ∧
        (∀ t, f t ≠ f p → f t ≠ f q → g t = f t) := by
    obtain ⟨k, hk, hsw, hfix⟩ :=
      PaperFour.SwitchOne.switch_one G D f p q (hTD hp) (hTD hq) hne hf.1
    let g (t : Fin G.n) := if t ∈ D then k t else f t
    refine ⟨g, ?_, ?_, ?_, ?_⟩
    · intro u hu v hv e
      simpa [g, hu, hv] using hk u hu v hv e
    · have hr : Within G.graph (B p q) p p := .refl ⟨hTD hp, Or.inl rfl⟩
      simpa [g, hTD hp] using hsw p (hTD hp) hr
    · intro t ht htp
      simpa [g, hTD ht] using hfix t (hTD ht) (hmiss t ht htp)
    · intro t htp htq
      by_cases ht : t ∈ D
      · have hm : ¬ Within G.graph (B p q) p t := by
          intro path
          have he : B p q t := by
            first | exact path.finish | (cases path <;> assumption)
          exact he.2.elim htp htq
        simpa [g, ht] using hfix t ht hm
      · simp [g, ht]
  have mate (p q : Fin G.n) (hp : p ∈ T) (hq : q ∈ T) (hpq : p ≠ q)
      (hpx : p ≠ x) (hpy : p ≠ y) (hqx : q ≠ x) (hqy : q ≠ y)
      (hfor : ¬ ∃ g, exactOn {{x,y},{p,q}} g) :
      Within G.graph (B p q) p q := by
    by_contra hn
    have hmiss (t : Fin G.n) (ht : t ∈ T) (htp : t ≠ p) :
        ¬ Within G.graph (B p q) p t := by
      intro path
      have he : B p q t := by
        first | exact path.finish | (cases path <;> assumption)
      rcases he.2 with he | he
      · exact htp (unique p hp hpx hpy t ht he)
      · have e := unique q hq hqx hqy t ht he
        rw [e] at path
        exact hn path
    obtain ⟨g, hg, hgp, hfix, _⟩ :=
      switch p q hp hq (colour_ne p q hp hq hpx hpy hpq) hmiss
    apply hfor
    refine ⟨g, hg, ?_⟩
    intro u hu v hv huv
    rw [changed_kernel hu hv huv hpq (unique q hq hqx hqy) hgp hfix, hfEq u v hu hv huv]
    simp only [Finset.mem_insert, Finset.mem_singleton, pair_eq_iff_of_ne huv]
    constructor
    · rintro (⟨_, _, h⟩ | h)
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h)
      · rcases h with ⟨r, s⟩ | ⟨r, s⟩
        · exact Or.inl ⟨fun e => hpx (e.symm.trans r), fun e => hpy (e.symm.trans s),
            Or.inl ⟨r, s⟩⟩
        · exact Or.inl ⟨fun e => hpy (e.symm.trans r), fun e => hpx (e.symm.trans s),
            Or.inr ⟨r, s⟩⟩
      · exact Or.inr h
  obtain ⟨X, hXa, hXb, hX, hXcon⟩ :=
    within_support (mate a b ha hb hab' hax hay hbx hby hforAB)
  obtain ⟨Y, hYc, hYd, hY, hYcon⟩ :=
    within_support (mate c d hc hd hcd' hcx hcy hdx hdy hforCD)
  have hXI : X ∩ T = {a,b} := by
    apply support_inter_pair hXa hXb ha hb
    intro t ht htT
    exact (hX t ht).2.imp (unique a ha hax hay t htT) (unique b hb hbx hby t htT)
  have hYI : Y ∩ T = {c,d} := by
    apply support_inter_pair hYc hYd hc hd
    intro t ht htT
    exact (hY t ht).2.imp (unique c hc hcx hcy t htT) (unique d hd hdx hdy t htT)
  have hXY : Disjoint X Y := by
    apply disjoint_of_two_palettes (fun t ht => (hX t ht).2) (fun t ht => (hY t ht).2)
    all_goals apply colour_ne <;> assumption
  have hmiss (t : Fin G.n) (ht : t ∈ T) (htx : t ≠ x) :
      ¬ Within G.graph (B x z) x t := by
    intro path
    have htcol : B x z t := by
      first | exact path.finish | (cases path <;> assumption)
    have classXZ (r : Fin G.n) (hr : r ∈ T) (h : B x z r) :
        r = x ∨ r = y ∨ r = z := by
      rcases h.2 with h | h
      · by_cases e : r = x
        · exact Or.inl e
        · rcases (hfEq r x hr hx e).mp h with h' | h'
          · exact (hxy' h'.2).elim
          · exact Or.inr (Or.inl h'.1)
      · exact Or.inr (Or.inr (unique z hz hzx hzy r hr h))
    have htHit : t = y ∨ t = z := (classXZ t ht htcol).resolve_left htx
    rcases within_first_hit (P := fun r => r = y ∨ r = z) path with h | ⟨w, hw, hwpath⟩
    · have he : B x z t ∧ ¬ (t = y ∨ t = z) := by
        first | exact h.finish | (cases h <;> assumption)
      exact he.2 htHit
    · obtain ⟨Z, hZx, hZw, hZ, hZcon⟩ := within_support hwpath
      have hwT : w ∈ T := by
        rcases hw with e | e
        · simpa only [e] using hy
        · simpa only [e] using hz
      have hZI : Z ∩ T = {x,w} := by
        apply support_inter_pair hZx hZw hx hwT
        intro r hr hrT
        rcases classXZ r hrT (hZ r hr).1 with e | e
        · exact Or.inl e
        · exact Or.inr ((hZ r hr).2.resolve_left (fun hn => hn e))
      have hXZ : Disjoint X Z := by
        apply disjoint_of_two_palettes (fun r hr => (hX r hr).2)
          (fun r hr => (hZ r hr).1.2)
        all_goals apply colour_ne <;> assumption
      have hYZ : Disjoint Y Z := by
        apply disjoint_of_two_palettes (fun r hr => (hY r hr).2)
          (fun r hr => (hZ r hr).1.2)
        all_goals apply colour_ne <;> assumption
      have hnL : ¬ linked w := by
        rcases hw with e | e
        · simpa only [e] using hnly
        · simpa only [e] using hnlz
      apply hnL
      refine ⟨X, Y, Z, fun r hr => (hX r hr).1, fun r hr => (hY r hr).1,
        fun r hr => (hZ r hr).1.1, hXY, hXZ, hYZ, hXI, hYI, hZI, ?_⟩
      intro S hS
      rcases hS with e | e | e
      · rw [e]
        exact hXcon
      · rw [e]
        exact hYcon
      · rw [e]
        exact hZcon
  have hne : f x ≠ f z := (colour_ne z x hz hx hzx hzy hzx).symm
  obtain ⟨g, hg, hgx, hfix, hkeep⟩ := switch x z hx hz hne hmiss
  refine ⟨g, ⟨hg, ?_⟩, hkeep⟩
  intro u hu v hv huv
  rw [changed_kernel hu hv huv hxz' (unique z hz hzx hzy) hgx hfix, hfEq u v hu hv huv]
  simp only [Finset.mem_singleton, pair_eq_iff_of_ne huv]
  constructor
  · rintro (⟨hux, hvx, h⟩ | h)
    · rcases h with h | h
      · exact (hux h.1).elim
      · exact (hvx h.2).elim
    · exact h
  · exact Or.inr

end PaperFour.CompletionSinglePropagation

#print axioms PaperFour.CompletionSinglePropagation.completion_single_propagation
