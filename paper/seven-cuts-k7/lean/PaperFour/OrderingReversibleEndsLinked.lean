import PaperFour.PairRuleColourableFromSameColourInterchanges
import PaperFour.SwitchOne
import PaperFour.SideBoundary

namespace PaperFour.OrderingReversibleEndsLinked
open C21 C21.Graph Finset
open scoped Classical
private theorem ordering_ends_path_or_switch
    (G : Graph) (A T U : Finset (Fin G.n)) (p q y t : Fin G.n)
    (g : Fin G.n → Fin 6)
    (hT : T = U ∪ {p, q, y, t})
    (hU : ∀ u ∈ U, g u = 0)
    (hp : g p = 1) (hq : g q = 1) (hy : g y = 2) (ht : g t = 3)
    (hg : ∀ a ∈ A ∪ T, ∀ b ∈ A ∪ T, G.graph.Adj a b → g a ≠ g b) :
    (∃ l : G.graph.Walk y t, l.IsPath ∧ l.support.toFinset ⊆ A ∪ T ∧
      l.support.toFinset ∩ T = {y, t} ∧
      (∀ a ∈ l.support.toFinset, g a = 2 ∨ g a = 3)) ∨
    ∃ d : Fin G.n → Fin 6,
      (∀ a ∈ A ∪ T, ∀ b ∈ A ∪ T, G.graph.Adj a b → d a ≠ d b) ∧
      d y = 2 ∧ d t = 2 ∧
      (∀ a ∈ A ∪ T, d a = g a ∨ d a = Equiv.swap (2 : Fin 6) 3 (g a)) ∧
      (∀ a ∈ A ∪ T, g a ≠ 2 → g a ≠ 3 → d a = g a) := by
  classical
  have hyT : y ∈ T := by simp [hT]
  have htT : t ∈ T := by simp [hT]
  have hyD : y ∈ A ∪ T := Finset.mem_union.mpr (Or.inr hyT)
  have htD : t ∈ A ∪ T := Finset.mem_union.mpr (Or.inr htT)
  by_cases hlink :
    C21.Within G.graph (fun a => a ∈ A ∪ T ∧ (g a = 2 ∨ g a = 3)) y t
  · left
    obtain ⟨w, hw⟩ := C21.Within.asWalk
      (S := {a | a ∈ A ∪ T ∧ (g a = 2 ∨ g a = 3)}) hlink.reverse
    let l : G.graph.Walk y t := w.bypass
    have hl : l.IsPath := by
      dsimp [l]
      first
      | exact w.bypass_isPath
      | exact w.isPath_bypass
      | exact?
    have hsub : l.support ⊆ w.support := by
      dsimp [l]
      first
      | exact w.support_bypass_subset_support
      | exact w.support_bypass_subset
      | exact w.support_bypass_sublist_support.subset
      | exact w.support_bypass_sublist.subset
      | exact?
    have hm : ∀ a ∈ l.support.toFinset, a ∈ A ∪ T ∧ (g a = 2 ∨ g a = 3) :=
      fun a ha => hw a (hsub (List.mem_toFinset.mp ha))
    have hend : ∀ a ∈ T, (g a = 2 ∨ g a = 3) → a = y ∨ a = t := by
      intro a ha hc
      rw [hT, Finset.mem_union] at ha
      rcases ha with ha | ha
      · rw [hU a ha] at hc
        exact False.elim
          ((by decide : ¬ ((0 : Fin 6) = 2 ∨ (0 : Fin 6) = 3)) hc)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with h | h | h | h
        · rw [h, hp] at hc
          exact False.elim
            ((by decide : ¬ ((1 : Fin 6) = 2 ∨ (1 : Fin 6) = 3)) hc)
        · rw [h, hq] at hc
          exact False.elim
            ((by decide : ¬ ((1 : Fin 6) = 2 ∨ (1 : Fin 6) = 3)) hc)
        · exact Or.inl h
        · exact Or.inr h
    have hly : y ∈ l.support := by
      first
      | exact l.start_mem_support
      | exact?
    have hlt : t ∈ l.support := by
      first
      | exact l.end_mem_support
      | exact?
    refine ⟨l, hl, (fun a ha => (hm a ha).1), ?_, fun a ha => (hm a ha).2⟩
    ext a
    constructor
    · intro ha
      obtain ⟨hal, haT⟩ := Finset.mem_inter.mp ha
      simpa only [Finset.mem_insert, Finset.mem_singleton] using
        hend a haT (hm a hal).2
    · intro ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with ha | ha
      · subst a
        exact Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hly, hyT⟩
      · subst a
        exact Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hlt, htT⟩
  · right
    have hne : g t ≠ g y := by rw [ht, hy] <;> decide
    obtain ⟨d, hd, hsw, hfix⟩ :=
      PaperFour.SwitchOne.switch_one G (A ∪ T) g t y htD hyD hne hg
    have hty :
        ¬ C21.Within G.graph
          (fun a => a ∈ A ∪ T ∧ (g a = g t ∨ g a = g y)) t y := by
      intro h
      have h' :
          C21.Within G.graph (fun a => a ∈ A ∪ T ∧ (g a = 2 ∨ g a = 3)) t y :=
        C21.Within.mono (fun a ha => ⟨ha.1,
          ha.2.elim (fun he => Or.inr (he.trans ht))
            (fun he => Or.inl (he.trans hy))⟩) h
      exact hlink h'.reverse
    have hdt : d t = 2 := by
      calc
        d t = Equiv.swap (g t) (g y) (g t) :=
          hsw t htD (.refl ⟨htD, Or.inl rfl⟩)
        _ = 2 := by rw [Equiv.swap_apply_left, hy]
    refine ⟨d, hd, (hfix y hyD hty).trans hy, hdt, ?_, ?_⟩
    · intro a ha
      by_cases hc :
        C21.Within G.graph
          (fun z => z ∈ A ∪ T ∧ (g z = g t ∨ g z = g y)) t a
      · right
        rw [Equiv.swap_comm (2 : Fin 6) 3]
        simpa only [ht, hy] using hsw a ha hc
      · exact Or.inl (hfix a ha hc)
    · intro a ha h2 h3
      apply hfix a ha
      intro hc
      rcases hc.finish.2 with he | he
      · exact h3 (he.trans ht)
      · exact h2 (he.trans hy)
private theorem ordering_ends_component_boundary
    (G : Graph) (A B T : Finset (Fin G.n)) (x : Fin G.n)
    (hx : x ∈ A) (hB : B.Nonempty) (hc : KConnected 7 G)
    (hsep : G.Separated A B)
    (hpart : ∀ v, v ∈ T ↔ v ∉ A ∧ v ∉ B) (hcard : T.card = 7) :
    ∃ C : Finset (Fin G.n), x ∈ C ∧ C ⊆ A ∧ G.boundary C = T ∧
      (∀ a ∈ C, ∀ b ∈ C, C21.Within G.graph (fun v => v ∈ C) a b) ∧
      (∀ t ∈ T, ∃ a ∈ C, G.graph.Adj a t) := by
  classical
  let C := A.filter (fun v => C21.Within G.graph (fun w => w ∈ A) x v)
  have hmem (v : Fin G.n) :
      v ∈ C ↔ v ∈ A ∧ C21.Within G.graph (fun w => w ∈ A) x v := by
    simp [C]
  have hxC : x ∈ C := (hmem x).mpr ⟨hx, .refl hx⟩
  have hCA : C ⊆ A := fun v hv => ((hmem v).mp hv).1
  have hCB : G.Separated C B := by
    refine ⟨Finset.disjoint_left.mpr ?_, ?_⟩
    · intro v hvC hvB
      exact Finset.disjoint_left.mp hsep.1 (hCA hvC) hvB
    · intro u hu v hv
      exact hsep.2 u (hCA hu) v hv
  have hbmem (v : Fin G.n) :
      v ∈ G.boundary C ↔ v ∉ C ∧ ∃ u ∈ C, G.graph.Adj u v := by
    first
    | exact mem_vertexBoundary G.graph C v
    | exact C21.Graph.mem_boundary G C v
    | exact?
    | simp [C21.Graph.boundary, mem_vertexBoundary] <;>
        aesop (add safe forward SimpleGraph.Adj.symm)
    | simp [C21.Graph.boundary, C21.Graph.graph, mem_vertexBoundary] <;>
        aesop (add safe forward SimpleGraph.Adj.symm)
  have hsub : G.boundary C ⊆ T := by
    intro v hv
    obtain ⟨hvC, u, huC, huv⟩ := (hbmem v).mp hv
    have hvA : v ∉ A := by
      intro hvA
      exact hvC ((hmem v).mpr ⟨hvA, .step ((hmem u).mp huC).2 huv hvA⟩)
    have hvB : v ∉ B := fun hvB => hsep.2 u (hCA huC) v hvB huv
    exact (hpart v).mpr ⟨hvA, hvB⟩
  obtain ⟨_, hlower⟩ := hc
  have heq : G.boundary C = T := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [hcard]
    exact hlower C B ⟨x, hxC⟩ hB hCB
  have hwithin (v : Fin G.n) (h : C21.Within G.graph (fun w => w ∈ A) x v) :
      C21.Within G.graph (fun w => w ∈ C) x v := by
    induction h with
    | refl => exact .refl hxC
    | step q adj hz ih =>
        exact .step ih adj ((hmem _).mpr ⟨hz, .step q adj hz⟩)
  refine ⟨C, hxC, hCA, heq, ?_, ?_⟩
  · intro a ha b hb
    exact (hwithin a ((hmem a).mp ha).2).reverse.trans
      (hwithin b ((hmem b).mp hb).2)
  · intro t ht
    have ht' : t ∈ G.boundary C := by rwa [heq]
    exact ((hbmem t).mp ht').2
private theorem ordering_ends_pair_requests
    (G : Graph) (D : Finset (Fin G.n)) (p q y t : Fin G.n)
    (g f d : Fin G.n → Fin 6)
    (hp : g p = 1) (hq : g q = 1) (hy : g y = 2) (ht : g t = 3)
    (hcontact : G.graph.Adj y p ∨ G.graph.Adj y q)
    (hf : ∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → f a ≠ f b)
    (hfp : f p = 1) (hfq : f q = 1) (hft : f t = 1)
    (hfg : ∀ a ∈ D, f a = g a ∨ f a = Equiv.swap (1 : Fin 6) 3 (g a))
    (hd : ∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → d a ≠ d b)
    (hdy : d y = 2) (hdt : d t = 2)
    (hdg : ∀ a ∈ D, d a = g a ∨ d a = Equiv.swap (2 : Fin 6) 3 (g a)) :
    let W : Finset (Fin G.n) := {p, q, y, t}
    ∀ i j : Fin 6, i ≠ j →
      (∃ a ∈ W, g a = i) → (∃ b ∈ W, g b = j) →
      (∀ a ∈ W, ∀ b ∈ W, g a = i → g b = j → ¬ G.graph.Adj a b) →
      ∃ c : Fin G.n → Fin 6,
        (∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → c a ≠ c b) ∧
        (∀ a ∈ D, c a = g a ∨ c a = Equiv.swap i j (g a)) ∧
        (∀ a ∈ W, g a = i ∨ g a = j → c a = i) := by
  classical
  intro W
  have hcolors : ∀ a ∈ W, g a = 1 ∨ g a = 2 ∨ g a = 3 := by
    intro a ha
    simp only [W, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with ha | ha | ha | ha <;> subst a <;> simp [hp, hq, hy, ht]
  have hordered (i j : Fin 6) (hij : i < j)
      (hi : ∃ a ∈ W, g a = i) (hj : ∃ b ∈ W, g b = j)
      (ha : ∀ a ∈ W, ∀ b ∈ W, g a = i → g b = j → ¬ G.graph.Adj a b) :
      ∃ c : Fin G.n → Fin 6,
        (∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → c a ≠ c b) ∧
        (∀ a ∈ D, c a = g a ∨ c a = Equiv.swap i j (g a)) ∧
        (∀ a ∈ W, g a = i ∨ g a = j → c a = i) := by
    have hi' : i = 1 ∨ i = 2 ∨ i = 3 := by
      obtain ⟨a, haW, hga⟩ := hi
      rw [← hga]
      exact hcolors a haW
    have hj' : j = 1 ∨ j = 2 ∨ j = 3 := by
      obtain ⟨b, hbW, hgb⟩ := hj
      rw [← hgb]
      exact hcolors b hbW
    have hcases : (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by
      rcases hi' with hi' | hi' | hi' <;>
        rcases hj' with hj' | hj' | hj' <;>
        subst i <;> subst j <;>
        first
        | exact Or.inl ⟨rfl, rfl⟩
        | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        | exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        | (exfalso; revert hij; decide)
    rcases hcases with ⟨hi', hj'⟩ | ⟨hi', hj'⟩ | ⟨hi', hj'⟩
    · subst i
      subst j
      exfalso
      rcases hcontact with h | h
      · exact ha p (by simp [W]) y (by simp [W]) hp hy h.symm
      · exact ha q (by simp [W]) y (by simp [W]) hq hy h.symm
    · subst i
      subst j
      refine ⟨f, hf, hfg, ?_⟩
      intro v hv hcolor
      simp only [W, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with hv | hv | hv | hv
      · simpa only [hv] using hfp
      · simpa only [hv] using hfq
      · rw [hv, hy] at hcolor
        exact False.elim ((by decide : ¬ ((2 : Fin 6) = 1 ∨ (2 : Fin 6) = 3)) hcolor)
      · simpa only [hv] using hft
    · subst i
      subst j
      refine ⟨d, hd, hdg, ?_⟩
      intro v hv hcolor
      simp only [W, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with hv | hv | hv | hv
      · rw [hv, hp] at hcolor
        exact False.elim ((by decide : ¬ ((1 : Fin 6) = 2 ∨ (1 : Fin 6) = 3)) hcolor)
      · rw [hv, hq] at hcolor
        exact False.elim ((by decide : ¬ ((1 : Fin 6) = 2 ∨ (1 : Fin 6) = 3)) hcolor)
      · simpa only [hv] using hdy
      · simpa only [hv] using hdt
  intro i j hij hi hj ha
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact hordered i j hlt hi hj ha
  · obtain ⟨c, hc, hcg, hmerge⟩ := hordered j i hlt hj hi
      (fun a haW b hbW haj hbi hab => ha b hbW a haW hbi haj hab.symm)
    refine ⟨fun a => Equiv.swap i j (c a), ?_, ?_, ?_⟩
    · intro a haD b hbD hab he
      exact hc a haD b hbD hab ((Equiv.swap i j).injective he)
    · intro a haD
      rcases hcg a haD with h | h
      · exact Or.inr (congrArg (Equiv.swap i j) h)
      · left
        change Equiv.swap i j (c a) = g a
        rw [h, Equiv.swap_comm j i] <;> simp
    · intro a haW hac
      change Equiv.swap i j (c a) = i
      rw [hmerge a haW (hac.elim Or.inr Or.inl), Equiv.swap_apply_right]
theorem ordering_reversible_ends_linked : ∀ (G : Graph) (T A B U R S : Finset (Fin G.n)) (p q y t : Fin G.n) (f g : Fin G.n → Fin 6), let D := A ∪ T; let W : Finset (Fin G.n) := {p,q,y,t}; let proper := fun (c : Fin G.n → Fin 6) => ∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → c a ≠ c b; SevenColour.CriticalAt 6 G → KConnected 7 G → G.Separated A B → (∀ a, a ∈ T ↔ a ∉ A ∧ a ∉ B) → A.Nonempty → B.Nonempty → [p,q,y,t].Nodup → T = U ∪ W → Disjoint U W → U.card = 3 → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3) → proper f → proper g → (∀ u ∈ U, g u = 0) → g p = 1 → g q = 1 → g y = 2 → g t = 3 → f p = 1 → f q = 1 → f t = 1 → (∀ a ∈ D, f a = g a ∨ f a = Equiv.swap (1 : Fin 6) 3 (g a)) → (G.graph.Adj y p ∨ G.graph.Adj y q) → R ∪ S ⊆ D → R ∩ T = {p,q} → (∀ a ∈ R, ∀ b ∈ R, Within G.graph (fun w => w ∈ R) a b) → Within G.graph (fun w => w ∈ S) p q → (∀ w ∈ R, g w = 1 ∨ g w = 4) → (∀ w ∈ S, g w = 1 ∨ g w = 5) → ∃ l : G.graph.Walk y t, l.IsPath ∧ l.support.toFinset ⊆ D ∧ l.support.toFinset ∩ T = {y,t} ∧ (∀ a ∈ l.support.toFinset, g a = 2 ∨ g a = 3) := by
  classical
  intro G T A B U R S p q y t f g D W proper hcrit hconn hsep hpart hA hB
    hnodup hT hdisj hUcard hind hf hg hU hgp hgq hgy hgt hfp hfq hft
    hfg hcontact hRS hRT hRconn hSconn hRcol hScol
  rcases ordering_ends_path_or_switch G A T U p q y t g hT hU hgp hgq hgy hgt hg with
    hpath | ⟨d, hd, hdy, hdt, hdg, _⟩
  · exact hpath
  · exfalso
    have hWcard : W.card = 4 := by
      have hw : W = [p, q, y, t].toFinset := by
        ext v
        simp [W]
      rw [hw]
      first
      | exact List.toFinset_card_of_nodup hnodup
      | simpa using (List.toFinset_card_of_nodup hnodup)
      | exact?
    have hTcard : T.card = 7 := by
      rw [hT, Finset.card_union_of_disjoint hdisj, hUcard, hWcard]
    have hA' := hA
    obtain ⟨x, hx⟩ := hA'
    obtain ⟨C, _, hCA, _, hCconn, hneigh⟩ :=
      ordering_ends_component_boundary G A B T x hx hB hconn hsep hpart hTcard
    have hWsub : W ⊆ T := by
      intro v hv
      rw [hT]
      exact Finset.mem_union.mpr (Or.inr hv)
    have hUsub : U ⊆ T := by
      intro v hv
      rw [hT]
      exact Finset.mem_union.mpr (Or.inl hv)
    have hends : ({y, t} : Finset (Fin G.n)) ⊆ W := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with hv | hv <;> simp [W, hv]
    have hCkeep : ∀ v ∈ C, v ∈ D \ {y, t} := by
      intro v hv
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (Or.inl (hCA hv)), ?_⟩
      intro he
      exact ((hpart v).mp (hWsub (hends he))).1 (hCA hv)
    have hpT : p ∈ T := hWsub (by simp [W])
    have hpkeep : p ∈ D \ {y, t} := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (Or.inr hpT), ?_⟩
      intro he
      apply (List.nodup_cons.mp hnodup).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with he | he <;> simp [he]
    obtain ⟨b, hb, hbp⟩ := hneigh p hpT
    have hpaths : ∀ u ∈ U, Within G.graph (fun v => v ∈ D \ {y, t}) u p := by
      intro u hu
      have huT := hUsub hu
      have hukeep : u ∈ D \ {y, t} :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (Or.inr huT),
          fun he => Finset.disjoint_left.mp hdisj hu (hends he)⟩
      obtain ⟨a, ha, hau⟩ := hneigh u huT
      have hua : Within G.graph (fun v => v ∈ D \ {y, t}) u a :=
        .step (.refl hukeep) hau.symm (hCkeep a ha)
      have hab : Within G.graph (fun v => v ∈ D \ {y, t}) a b :=
        (hCconn a ha b hb).mono hCkeep
      exact .step (hua.trans hab) hbp hpkeep
    have hreq := ordering_ends_pair_requests G D p q y t g f d
      hgp hgq hgy hgt hcontact hf hfp hfq hft hfg hd hdy hdt hdg
    have hex (i : Fin 6) (hi : i = 1 ∨ i = 2 ∨ i = 3) :
        ∃ a ∈ W, g a = i := by
      rcases hi with hi | hi | hi
      · exact ⟨p, by simp [W], hgp.trans hi.symm⟩
      · exact ⟨y, by simp [W], hgy.trans hi.symm⟩
      · exact ⟨t, by simp [W], hgt.trans hi.symm⟩
    have hcolor : G.graph.Colorable 6 := by
      refine PaperFour.PairRuleColourableFromSameColourInterchanges.pair_rule_colourable_from_same_colour_interchanges
        G T A B U R S p q y t g hcrit hsep hpart hA hnodup hT hdisj hUcard
        hind hg hU hgp hgq hgy hgt hRS hRT hRconn hSconn hRcol hScol hpaths ?_
      intro i hi j hj hij hanti
      exact hreq i j (ne_of_lt hij) (hex i (by simpa using hi))
        (hex j (by simpa using hj)) hanti
    first
    | exact hcrit.1 hcolor
    | exact hcrit.2 hcolor
    | exact hcrit.not_colorable hcolor
    | unfold SevenColour.CriticalAt at hcrit
      tauto
    | exact?

end PaperFour.OrderingReversibleEndsLinked

#print axioms PaperFour.OrderingReversibleEndsLinked.ordering_reversible_ends_linked
