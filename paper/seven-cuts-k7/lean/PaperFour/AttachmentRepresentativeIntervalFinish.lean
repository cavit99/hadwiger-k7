import PaperFour.IntervalRecolouringFromStartSet
import PaperFour.IntervalAvoid
import PaperFour.Glue

namespace PaperFour.AttachmentRepresentativeIntervalFinish
open C21 C21.Graph Finset
open scoped Classical
private theorem first_contact_prefix {W : Type} {L : SimpleGraph W}
    {R : W → Prop} {P : Finset W} {x t : W}
    (hx : x ∉ P) (ht : t ∈ P) (p : Within L R x t) :
    ∃ s, (∃ v ∈ P, L.Adj v s) ∧
      Within L (fun w => R w ∧ w ∉ P) x s := by
  classical
  have haux {z : W} (q : Within L R x z) :
      Within L (fun w => R w ∧ w ∉ P) x z ∨
        ∃ s, (∃ v ∈ P, L.Adj v s) ∧
          Within L (fun w => R w ∧ w ∉ P) x s := by
    induction q with
    | refl h => exact Or.inl (.refl ⟨h, hx⟩)
    | step q adj hz ih =>
      rcases ih with hp | hp
      · rename_i v z
        by_cases hzP : z ∈ P
        · exact Or.inr ⟨v, ⟨z, hzP, adj.symm⟩, hp⟩
        · exact Or.inl (.step hp adj ⟨hz, hzP⟩)
      · exact Or.inr hp
  exact (haux p).resolve_left (fun q => q.finish.2 ht)

private theorem within_walk_support {W : Type} {L : SimpleGraph W}
    {R : W → Prop} {s t : W} (l : L.Walk s t)
    (h : ∀ z ∈ l.support, R z) :
    ∀ z ∈ l.support, Within L R s z := by
  induction l with
  | nil =>
    intro z hz
    simp only [SimpleGraph.Walk.support, List.mem_singleton] at hz
    subst z
    exact .refl (h _ (by simp [SimpleGraph.Walk.support]))
  | @cons s v t e l ih =>
    have hs : R s := h s (by simp [SimpleGraph.Walk.support])
    have hv : ∀ z ∈ l.support, R z := by
      intro z hz
      exact h z (by simp [SimpleGraph.Walk.support, hz])
    intro z hz
    change z ∈ s :: l.support at hz
    rcases List.mem_cons.mp hz with he | hz
    · rw [he]
      exact .refl hs
    · exact ((Within.refl hs).step e (hv v (by
        first
        | exact SimpleGraph.Walk.start_mem_support l
        | cases l <;> simp [SimpleGraph.Walk.support]))).trans (ih hv z hz)
private theorem recolour_represented_roots (G : Graph)
    (D Q Q₀ U Z : Finset (Fin G.n)) (S C : Fin G.n → Finset (Fin G.n))
    (x : Fin G.n) (f : Fin G.n → Fin 6) :
    let J : Finset (Fin 6) := {4, 5, 0}
    let H := D \ (Q ∪ U.biUnion S)
    U.card = 3 →
    Q ∪ Q₀ ⊆ D →
    (∀ w ∈ Q, f w ∉ J) →
    (∀ w ∈ Q₀, f w ≠ 5 ∧ f w ≠ 0) →
    (∀ v ∈ D, ∀ w ∈ D, G.graph.Adj v w → f v ≠ f w) →
    (∀ u ∈ U, u ∈ S u ∧ f u = 0 ∧ S u ⊆ C u ∧ C u ⊆ D \ Q₀ ∧
      S u ⊆ D \ Q ∧
        (∀ w ∈ S u, Within G.graph (fun z => z ∈ S u) u w ∧
          (f w ∈ J → f w = 0)) ∧
        ∀ w ∈ C u, ∀ z ∈ D \ Q₀, G.graph.Adj w z → z ∈ C u) →
    (∀ u ∈ U, ∀ v ∈ U, u ≠ v → Disjoint (C u) (C v)) →
    Z ⊆ H →
    (∃ s ∈ Z, Within G.graph
      (fun w => w ∈ H ∧ (f w = 1 ∨ f w = 3 ∨ f w = 4)) s x) →
    (∃ s ∈ Z, Within G.graph
      (fun w => w ∈ H ∧ (f w = 1 ∨ f w = 3 ∨ f w = 5)) s x) →
    (∀ X ⊆ H, x ∈ X → (X ∩ Z).Nonempty →
      (∀ a ∈ X, ∀ b ∈ X, Within G.graph (fun w => w ∈ X) a b) →
      ∀ u ∈ U, ∀ v ∈ U, u ≠ v →
        ¬ Within G.graph (fun w => w ∈ D \ (Q ∪ X)) u v) →
    ∃ d : Fin G.n → Fin 6,
      (∀ v ∈ D, ∀ w ∈ D, G.graph.Adj v w → d v ≠ d w) ∧
      (∀ w ∈ D, ∀ j ∉ J, d w = j ↔ f w = j) ∧
      Set.InjOn d (↑U : Set (Fin G.n)) ∧ ∀ w ∈ U, d w ∈ J := by
  classical
  intro J H hU hQD hQ hQ₀ hf hroot hdisj hZH h₄ h₅ hroute
  obtain ⟨s₄, hs₄, p₄⟩ := h₄
  obtain ⟨s₅, hs₅, p₅⟩ := h₅
  let e : (↥U) ≃ Fin 3 :=
    (Fintype.equivFin (↥U)).trans (finCongr (by simpa using hU))
  let u : Fin 3 → Fin G.n := fun i => (e.symm i).val
  have hu (i : Fin 3) : u i ∈ U := (e.symm i).property
  have huinj : Function.Injective u := fun _ _ h => e.symm.injective (Subtype.ext h)
  have huall (v : Fin G.n) (hv : v ∈ U) : ∃ i, u i = v :=
    ⟨e ⟨v, hv⟩, by simp [u]⟩
  have hUnion : (univ.biUnion fun i : Fin 3 => S (u i)) = U.biUnion S := by
    ext w
    simp only [mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨u i, hu i, hi⟩
    · rintro ⟨v, hv, hw⟩
      obtain ⟨i, hi⟩ := huall v hv
      exact ⟨i, by simpa only [hi] using hw⟩
  have hpath (s : Fin G.n) (hs : s ∈ Z) (l : G.graph.Walk s x)
      (_ : l.IsPath) (hl : l.support.toFinset ⊆ H) (i j : Fin 3) (hij : i ≠ j) :
      ¬ Within G.graph (fun w => w ∈ D \ (Q ∪ l.support.toFinset)) (u i) (u j) := by
    have hs' : s ∈ l.support := by
      first
      | exact SimpleGraph.Walk.start_mem_support l
      | cases l <;> simp [SimpleGraph.Walk.support]
    have hx' : x ∈ l.support := by
      first
      | exact SimpleGraph.Walk.end_mem_support l
      | induction l with
        | nil => simp [SimpleGraph.Walk.support]
        | cons _ _ ih => simp [SimpleGraph.Walk.support, ih]
    refine hroute l.support.toFinset hl (List.mem_toFinset.mpr hx')
      ⟨s, mem_inter.mpr ⟨List.mem_toFinset.mpr hs', hs⟩⟩ ?_
      (u i) (hu i) (u j) (hu j) (fun he => hij (huinj he))
    intro a ha b hb
    have p := within_walk_support (R := fun w => w ∈ l.support.toFinset) l
      (fun _ hw => List.mem_toFinset.mpr hw)
    exact (p a (List.mem_toFinset.mp ha)).reverse.trans (p b (List.mem_toFinset.mp hb))
  have hfixed (v : Fin G.n)
      (hv : v ∈ H.filter (fun w => ¬ ∃ s ∈ Z,
        Within G.graph (fun z => z ∈ H.erase w) s x)) : f v ∉ J := by
    have hno := (mem_filter.mp hv).2
    have hcol (k : Fin 6) (s : Fin G.n) (hs : s ∈ Z)
        (p : Within G.graph
          (fun w => w ∈ H ∧ (f w = 1 ∨ f w = 3 ∨ f w = k)) s x) :
        f v = 1 ∨ f v = 3 ∨ f v = k := by
      by_contra hn
      apply hno
      refine ⟨s, hs, p.mono (fun w hw => mem_erase.mpr ⟨?_, hw.1⟩)⟩
      intro he
      have hc := hw.2
      rw [he] at hc
      exact hn hc
    have hcommon : ∀ j : Fin 6, (j = 1 ∨ j = 3 ∨ j = 4) →
        (j = 1 ∨ j = 3 ∨ j = 5) → j ∉ ({4, 5, 0} : Finset (Fin 6)) := by
      decide
    exact hcommon (f v) (hcol 4 s₄ hs₄ p₄) (hcol 5 s₅ hs₅ p₅)
  let ξ : Fin 3 → Fin 6 := ![0, 4, 5]
  have hξ : Function.Injective ξ := by
    change ∀ i j : Fin 3, (![0, 4, 5] : Fin 3 → Fin 6) i =
      (![0, 4, 5] : Fin 3 → Fin 6) j → i = j
    decide
  have hξJ : ∀ i, ξ i ∈ J := by
    change ∀ i : Fin 3, (![0, 4, 5] : Fin 3 → Fin 6) i ∈
      ({4, 5, 0} : Finset (Fin 6))
    decide
  have hinterval :=
    PaperFour.IntervalRecolouringFromStartSet.interval_recolouring_from_start_set
      G D Q Q₀ Z x (fun i => S (u i)) (fun i => C (u i)) u f 4 5 0
  dsimp only at hinterval
  rw [hUnion] at hinterval
  obtain ⟨d, hd, hkeep, hcol⟩ := hinterval (by decide) hQD hQ hQ₀ hf
    (fun i => hroot (u i) (hu i))
    (fun i j hij => hdisj (u i) (hu i) (u j) (hu j) (fun h => hij (huinj h)))
    hZH p₄.finish.1 ⟨s₄, hs₄, p₄.mono (fun _ hw => hw.1)⟩ hpath hfixed ξ hξ hξJ
  refine ⟨d, hd, hkeep, ?_, ?_⟩
  · intro v hv w hw he
    obtain ⟨i, hi⟩ := huall v hv
    obtain ⟨j, hj⟩ := huall w hw
    have he' : ξ i = ξ j := by rw [← hcol i, ← hcol j, hi, hj, he]
    exact hi.symm.trans ((congrArg u (hξ he')).trans hj)
  · intro w hw
    obtain ⟨i, hi⟩ := huall w hw
    rw [← hi, hcol i]
    exact hξJ i
theorem attachment_representative_interval_finish : ∀ (G : Graph) (A B T U V P M : Finset (Fin G.n)) (x y : Fin G.n) (f g : Fin G.n → Fin 6), let D := A ∪ T; let Q := insert y P; let Q₀ := insert y M; let S := fun u => (D.erase y).filter (fun w => Within G.graph (fun v => v ∈ D.erase y ∧ (f v = 0 ∨ f v = 2)) u w); let C := fun u => (D \ Q₀).filter (fun w => Within G.graph (fun v => v ∈ D \ Q₀) u w); let H := D \ (Q ∪ U.biUnion S); let Z := H.filter (fun w => ∃ p ∈ P, G.graph.Adj p w); let proper := fun (E : Finset (Fin G.n)) (d : Fin G.n → Fin 6) => ∀ a ∈ E ∪ T, ∀ b ∈ E ∪ T, G.graph.Adj a b → d a ≠ d b; SevenColour.CriticalAt 6 G → G.Separated A B → (∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B) → T = U ∪ V ∪ {y} → U.card = 3 → V.card = 3 → Disjoint U V → y ∉ U ∪ V → x ∈ V → proper A f → (∀ u ∈ U, f u = 0) → (∀ v ∈ V, f v = 1) → f y = 2 → P ⊆ M → M ⊆ D → P ∩ T = V.erase x → M ∩ T = V → (∀ w ∈ P, f w = 1 ∨ f w = 3) → (∀ w ∈ M, f w = 1 ∨ f w = 3 ∨ f w = 4) → (U.image C).card = 3 → (∃ p ∈ P, Within G.graph (fun w => w ∈ D ∧ (f w = 1 ∨ f w = 3 ∨ f w = 4)) x p) → (∃ p ∈ P, Within G.graph (fun w => w ∈ D ∧ (f w = 1 ∨ f w = 3 ∨ f w = 5)) x p) → (∀ X ⊆ H, x ∈ X → (X ∩ Z).Nonempty → (∀ a ∈ X, ∀ b ∈ X, Within G.graph (fun w => w ∈ X) a b) → ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ¬ Within G.graph (fun w => w ∈ D \ (Q ∪ X)) u v) → proper B g → (∀ v ∈ V, g v = g x) → g x ≠ g y → Set.InjOn g (↑U : Set (Fin G.n)) → Disjoint (U.image g) ((V ∪ {y}).image g) → False := by
  classical
  intro G A B T U V P M x y f g D Q Q₀ S C H Z proper
  intro hcrit hsep hT hsplit hU _ _ hy hx hf hfU hfV hfy hPM hMD hPT _
  intro hfP hfM hcard hp₄ hp₅ hroute hg hgV hgY hgU hgdisj
  let J : Finset (Fin 6) := {4, 5, 0}
  have hUT : U ⊆ T := by
    intro v hv
    rw [hsplit]
    exact mem_union_left _ (mem_union_left _ hv)
  have hVT : V ⊆ T := by
    intro v hv
    rw [hsplit]
    exact mem_union_left _ (mem_union_right _ hv)
  have hyT : y ∈ T := by simp [hsplit]
  have hTD : T ⊆ D := fun _ hw => mem_union_right _ hw
  have hxP : x ∉ P := by
    intro hp
    have hh : x ∈ V.erase x := by
      rw [← hPT]
      exact mem_inter.mpr ⟨hp, hVT hx⟩
    simp at hh
  have hQQ₀ : Q ⊆ Q₀ := by
    intro w hw
    rcases mem_insert.mp hw with he | hp
    · exact mem_insert.mpr (Or.inl he)
    · exact mem_insert.mpr (Or.inr (hPM hp))
  have hQD : Q ∪ Q₀ ⊆ D := by
    intro w hw
    have hm : w ∈ Q₀ := (mem_union.mp hw).elim (fun hp => hQQ₀ hp) id
    rcases mem_insert.mp hm with he | hm
    · rw [he]
      exact hTD hyT
    · exact hMD hm
  have hQ (w : Fin G.n) (hw : w ∈ Q) : f w ∉ J := by
    rcases mem_insert.mp hw with he | hp
    · rw [he, hfy]
      decide
    · rcases hfP w hp with he | he <;> rw [he] <;> decide
  have hQ₀ (w : Fin G.n) (hw : w ∈ Q₀) : f w ≠ 5 ∧ f w ≠ 0 := by
    rcases mem_insert.mp hw with he | hm
    · rw [he, hfy]
      decide
    · rcases hfM w hm with he | he | he <;> rw [he] <;> decide
  have h02M : ∀ j : Fin 6, (j = 0 ∨ j = 2) →
      (j = 1 ∨ j = 3 ∨ j = 4) → False := by decide
  have h02J : ∀ j : Fin 6, (j = 0 ∨ j = 2) →
      j ∈ ({4, 5, 0} : Finset (Fin 6)) → j = 0 := by decide
  have hS {v w : Fin G.n} (hw : w ∈ S v) :
      w ∈ D.erase y ∧ Within G.graph
        (fun z => z ∈ D.erase y ∧ (f z = 0 ∨ f z = 2)) v w := by
    simpa only [S, mem_filter] using hw
  have hres {w : Fin G.n}
      (hw : w ∈ D.erase y ∧ (f w = 0 ∨ f w = 2)) : w ∈ D \ Q₀ := by
    obtain ⟨hne, hd⟩ := mem_erase.mp hw.1
    exact mem_sdiff.mpr ⟨hd, fun h =>
      (mem_insert.mp h).elim hne (fun hm => h02M (f w) hw.2 (hfM w hm))⟩
  have hC {v w : Fin G.n} (hw : w ∈ C v) :
      w ∈ D \ Q₀ ∧ Within G.graph (fun z => z ∈ D \ Q₀) v w := by
    simpa only [C, mem_filter] using hw
  have hroot (v : Fin G.n) (hv : v ∈ U) :
      v ∈ S v ∧ f v = 0 ∧ S v ⊆ C v ∧ C v ⊆ D \ Q₀ ∧ S v ⊆ D \ Q ∧
        (∀ w ∈ S v, Within G.graph (fun z => z ∈ S v) v w ∧
          (f w ∈ J → f w = 0)) ∧
        ∀ w ∈ C v, ∀ z ∈ D \ Q₀, G.graph.Adj w z → z ∈ C v := by
    have hve : v ∈ D.erase y := by
      refine mem_erase.mpr ⟨?_, hTD (hUT hv)⟩
      intro he
      apply hy
      rw [← he]
      exact mem_union_left _ hv
    have hc := hfU v hv
    refine ⟨mem_filter.mpr ⟨hve, .refl ⟨hve, Or.inl hc⟩⟩, hc, ?_, ?_, ?_, ?_, ?_⟩
    · intro w hw
      have p := (hS hw).2
      exact mem_filter.mpr ⟨hres p.finish, p.mono (fun _ hz => hres hz)⟩
    · exact fun _ hw => (hC hw).1
    · intro w hw
      have hh := mem_sdiff.mp (hres (hS hw).2.finish)
      exact mem_sdiff.mpr ⟨hh.1, fun h => hh.2 (hQQ₀ h)⟩
    · intro w hw
      have p := (hS hw).2
      refine ⟨?_, h02J (f w) p.finish.2⟩
      induction p with
      | refl hr => exact .refl (mem_filter.mpr ⟨hr.1, .refl hr⟩)
      | step q adj hz ih =>
        exact .step (ih (mem_filter.mpr ⟨q.finish.1, q⟩)) adj
          (mem_filter.mpr ⟨hz.1, .step q adj hz⟩)
    · intro w hw z hz hadj
      exact mem_filter.mpr ⟨hz, .step (hC hw).2 hadj hz⟩
  have hCinj : Set.InjOn C (↑U : Set (Fin G.n)) := by
    have he : (U.image C).card = U.card := hcard.trans hU.symm
    first
    | exact Finset.card_image_iff.mp he
    | exact?
  have hCdisj (v : Fin G.n) (hv : v ∈ U) (w : Fin G.n) (hw : w ∈ U)
      (hne : v ≠ w) : Disjoint (C v) (C w) := by
    apply Finset.disjoint_left.mpr
    intro z hzv hzw
    have p := (hC hzv).2.trans (hC hzw).2.reverse
    apply hne
    apply hCinj hv hw
    ext a
    constructor
    · intro ha
      exact mem_filter.mpr ⟨(hC ha).1, p.reverse.trans (hC ha).2⟩
    · intro ha
      exact mem_filter.mpr ⟨(hC ha).1, p.trans (hC ha).2⟩
  have hattach (k : Fin 6)
      (hk : ∀ j : Fin 6, (j = 1 ∨ j = 3 ∨ j = k) → j ≠ 0 ∧ j ≠ 2)
      (hp : ∃ p ∈ P, Within G.graph
        (fun w => w ∈ D ∧ (f w = 1 ∨ f w = 3 ∨ f w = k)) x p) :
      ∃ s ∈ Z, Within G.graph
        (fun w => w ∈ H ∧ (f w = 1 ∨ f w = 3 ∨ f w = k)) s x := by
    obtain ⟨p, hpP, lp⟩ := hp
    obtain ⟨s, hs, r⟩ := first_contact_prefix hxP hpP lp
    have r' : Within G.graph (fun w => w ∈ H ∧ (f w = 1 ∨ f w = 3 ∨ f w = k)) s x :=
      r.reverse.mono (by
        intro w hw
        obtain ⟨⟨hwD, hcol⟩, hwP⟩ := hw
        obtain ⟨hn₀, hn₂⟩ := hk (f w) hcol
        refine ⟨mem_sdiff.mpr ⟨hwD, ?_⟩, hcol⟩
        intro h
        rcases mem_union.mp h with h | h
        · rcases mem_insert.mp h with he | hp
          · apply hn₂
            rw [he, hfy]
          · exact hwP hp
        · obtain ⟨v, _, hv⟩ := mem_biUnion.mp h
          exact (hS hv).2.finish.2.elim hn₀ hn₂)
    exact ⟨s, mem_filter.mpr ⟨r'.start.1, hs⟩, r'⟩
  obtain ⟨d, hd, hkeep, hdU, hdJ⟩ :=
    recolour_represented_roots G D Q Q₀ U Z S C x f hU hQD hQ hQ₀ hf hroot hCdisj
      (fun _ hw => (mem_filter.mp hw).1) (hattach 4 (by decide) hp₄)
      (hattach 5 (by decide) hp₅) hroute
  have hdV (v : Fin G.n) (hv : v ∈ V) : d v = 1 :=
    (hkeep v (hTD (hVT hv)) 1 (by decide)).2 (hfV v hv)
  have hdY : d y = 2 := (hkeep y (hTD hyT) 2 (by decide)).2 hfy
  have hpattern (c : Fin G.n → Fin 6) (hcU : Set.InjOn c (↑U : Set (Fin G.n)))
      (hcV : ∀ v ∈ V, c v = c x) (hcY : c x ≠ c y)
      (hcsep : ∀ v ∈ U, ∀ w ∈ V ∪ {y}, c v ≠ c w)
      (v w : Fin G.n) (hv : v ∈ T) (hw : w ∈ T) :
      (c v = c w ↔ v = w ∨ v ∈ V ∧ w ∈ V) := by
    have rest (z : Fin G.n) (hz : z ∈ T) (hzU : z ∉ U) : z ∈ V ∪ {y} := by
      rw [hsplit, mem_union, mem_union] at hz
      rcases hz with (h | h) | h
      · exact (hzU h).elim
      · exact mem_union_left _ h
      · exact mem_union_right _ h
    constructor
    · intro he
      by_cases hvU : v ∈ U
      · by_cases hwU : w ∈ U
        · exact Or.inl (hcU hvU hwU he)
        · exact (hcsep v hvU w (rest w hw hwU) he).elim
      · by_cases hwU : w ∈ U
        · exact (hcsep w hwU v (rest v hv hvU) he.symm).elim
        · rcases mem_union.mp (rest v hv hvU) with hvV | hvY
          · rcases mem_union.mp (rest w hw hwU) with hwV | hwY
            · exact Or.inr ⟨hvV, hwV⟩
            · rw [mem_singleton.mp hwY] at he
              exact (hcY ((hcV v hvV).symm.trans he)).elim
          · rcases mem_union.mp (rest w hw hwU) with hwV | hwY
            · rw [mem_singleton.mp hvY] at he
              exact (hcY ((hcV w hwV).symm.trans he.symm)).elim
            · exact Or.inl ((mem_singleton.mp hvY).trans (mem_singleton.mp hwY).symm)
    · rintro (he | ⟨hvV, hwV⟩)
      · exact congrArg c he
      · exact (hcV v hvV).trans (hcV w hwV).symm
  have hdpat := hpattern d hdU (fun v hv => (hdV v hv).trans (hdV x hx).symm)
    (by rw [hdV x hx, hdY]; decide) (by
      intro v hv w hw he
      have hm : d v ∈ J := hdJ v hv
      rw [he] at hm
      rcases mem_union.mp hw with hwV | hwY
      · rw [hdV w hwV] at hm
        exact (by decide : (1 : Fin 6) ∉ J) hm
      · rw [mem_singleton.mp hwY, hdY] at hm
        exact (by decide : (2 : Fin 6) ∉ J) hm)
  have hgpat := hpattern g hgU hgV hgY (by
    intro v hv w hw he
    exact Finset.disjoint_left.mp hgdisj
      (mem_image.mpr ⟨v, hv, rfl⟩) (mem_image.mpr ⟨w, hw, he.symm⟩))
  have hdcover (w : Fin G.n) (hw : w ∉ B) : w ∈ D := by
    by_cases ha : w ∈ A
    · exact mem_union_left _ ha
    · exact mem_union_right _ ((hT w).2 ⟨ha, hw⟩)
  have hgcover (w : Fin G.n) (hw : w ∉ A) : w ∈ B ∪ T := by
    by_cases hb : w ∈ B
    · exact mem_union_left _ hb
    · exact mem_union_right _ ((hT w).2 ⟨hw, hb⟩)
  have hcolor : G.graph.Colorable 6 :=
    PaperFour.Glue.partition_glue G 6 A B d g hsep
      (fun v hv w hw => hd v (hdcover v hv) w (hdcover w hw))
      (fun v hv w hw => hg v (hgcover v hv) w (hgcover w hw))
      (fun v hva hvb w hwa hwb =>
        (hdpat v w ((hT v).2 ⟨hva, hvb⟩) ((hT w).2 ⟨hwa, hwb⟩)).trans
          (hgpat v w ((hT v).2 ⟨hva, hvb⟩) ((hT w).2 ⟨hwa, hwb⟩)).symm)
  first
  | exact hcrit.1 hcolor
  | exact hcrit.2 hcolor
  | exact hcrit.not_colorable hcolor
  | exact hcrit.notColorable hcolor
  | exact ((critical_iff_paper2 G).mp (show G.Critical from hcrit)).1 hcolor
  | unfold SevenColour.CriticalAt at hcrit
    first
    | exact hcrit.1 hcolor
    | exact hcrit.2 hcolor
    | obtain ⟨hc⟩ := hcolor
      exact hcrit.1 ⟨hc⟩
    | aesop

end PaperFour.AttachmentRepresentativeIntervalFinish

#print axioms PaperFour.AttachmentRepresentativeIntervalFinish.attachment_representative_interval_finish
