import PaperFour.PairRuleColourableFromSameColourInterchanges
import PaperFour.SwitchOne
import PaperFour.SideBoundary

namespace PaperFour.PairRuleMarkedMatchingPathFrame
open C21 C21.Graph Finset
open scoped Classical
private theorem marked_matching_switch
    (G : Graph) (D : Finset (Fin G.n)) (f : Fin G.n → Fin 6)
    (i j : Fin 6) (a : Fin G.n)
    (hf : ∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → f x ≠ f y) :
    let P := fun x => Within G.graph (fun w => w ∈ D ∧ (f w = i ∨ f w = j)) a x
    ∃ g : Fin G.n → Fin 6,
      (∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → g x ≠ g y) ∧
      (∀ x, P x → g x = Equiv.swap i j (f x)) ∧
      (∀ x, ¬ P x → g x = f x) := by
  classical
  intro P
  let g : Fin G.n → Fin 6 := fun x => if P x then Equiv.swap i j (f x) else f x
  have hmove (x) (hx : P x) : g x = Equiv.swap i j (f x) := if_pos hx
  have hstay (x) (hx : ¬ P x) : g x = f x := if_neg hx
  have hcross (x y) (hx : x ∈ D) (hy : y ∈ D) (e : G.graph.Adj x y)
      (hpx : P x) (hpy : ¬ P y) : g x ≠ g y := by
    have hny : ¬ (f y = i ∨ f y = j) := by
      intro hc
      exact hpy (Within.step hpx e ⟨hy, hc⟩)
    have hyi : f y ≠ i := fun h => hny (Or.inl h)
    have hyj : f y ≠ j := fun h => hny (Or.inr h)
    have hfix : Equiv.swap i j (f y) = f y :=
      Equiv.swap_apply_of_ne_of_ne hyi hyj
    intro he
    apply hf x hx y hy e
    apply (Equiv.swap i j).injective
    exact (hmove x hpx).symm.trans (he.trans ((hstay y hpy).trans hfix.symm))
  refine ⟨g, ?_, hmove, hstay⟩
  intro x hx y hy e
  by_cases hpx : P x
  · by_cases hpy : P y
    · rw [hmove x hpx, hmove y hpy]
      exact fun h => hf x hx y hy e ((Equiv.swap i j).injective h)
    · exact hcross x y hx hy e hpx hpy
  · by_cases hpy : P y
    · exact (hcross y x hy hx e.symm hpy hpx).symm
    · rw [hstay x hpx, hstay y hpy]
      exact hf x hx y hy e

private theorem marked_matching_spare_links
    (G : Graph) (D U : Finset (Fin G.n)) (p q z t : Fin G.n)
    (f : Fin G.n → Fin 6) :
    let W : Finset (Fin G.n) := {p, q, z, t}
    let proper := fun (g : Fin G.n → Fin 6) =>
      ∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → g x ≠ g y
    let link := fun (i j : Fin 6) (a b : Fin G.n) =>
      Within G.graph (fun w => w ∈ D ∧ (f w = i ∨ f w = j)) a b
    W ⊆ D → proper f → (∀ u ∈ U, f u = 0) →
      f p = 1 → f q = 1 → f z = 2 → f t = 3 →
      (¬ ∃ g : Fin G.n → Fin 6, proper g ∧ (∀ u ∈ U, g u = 0) ∧
        Disjoint (U.image g) (W.image g) ∧ Set.InjOn g (↑W : Set (Fin G.n))) →
      link 1 4 p q ∧ link 1 5 p q := by
  classical
  intro W proper link hW hf hU hp hq hz ht hno
  have hwcases (x : Fin G.n) (hx : x ∈ W) :
      x = p ∨ x = q ∨ x = z ∨ x = t := by
    simpa [W] using hx
  have hspare (r : Fin 6) (hr0 : r ≠ 0) (hr1 : r ≠ 1)
      (hr2 : r ≠ 2) (hr3 : r ≠ 3) : link 1 r p q := by
    by_contra hmissing
    obtain ⟨g, hg, hmove, hstay⟩ := marked_matching_switch G D f 1 r p hf
    have hpD : p ∈ D := hW (by simp [W])
    have hpp : link 1 r p p := Within.refl ⟨hpD, Or.inl hp⟩
    have hgp : g p = r := by
      simpa only [hp, Equiv.swap_apply_left] using hmove p hpp
    have hgq : g q = 1 := (hstay q hmissing).trans hq
    have hunchanged (x : Fin G.n) (h1 : f x ≠ 1) (hr : f x ≠ r) : g x = f x :=
      hstay x (fun h => (Within.finish h).2.elim h1 hr)
    have hgz : g z = 2 := by
      refine (hunchanged z ?_ ?_).trans hz
      · rw [hz]
        decide
      · simpa only [hz] using hr2.symm
    have hgt : g t = 3 := by
      refine (hunchanged t ?_ ?_).trans ht
      · rw [ht]
        decide
      · simpa only [ht] using hr3.symm
    have hgu (u) (hu : u ∈ U) : g u = 0 := by
      refine (hunchanged u ?_ ?_).trans (hU u hu)
      · rw [hU u hu]
        decide
      · simpa only [hU u hu] using hr0.symm
    have hw0 (w) (hw : w ∈ W) : g w ≠ 0 := by
      rcases hwcases w hw with h | h | h | h
      · simpa only [h, hgp] using hr0
      · rw [h, hgq]
        decide
      · rw [h, hgz]
        decide
      · rw [h, hgt]
        decide
    apply hno
    refine ⟨g, hg, hgu, ?_, ?_⟩
    · apply Finset.disjoint_left.mpr
      intro c hcU hcW
      obtain ⟨u, hu, huc⟩ := Finset.mem_image.mp hcU
      obtain ⟨w, hw, hwc⟩ := Finset.mem_image.mp hcW
      exact hw0 w hw (hwc.trans (huc.symm.trans (hgu u hu)))
    · intro x hx y hy he
      rcases hwcases x hx with hx' | hx' | hx' | hx' <;>
        rcases hwcases y hy with hy' | hy' | hy' | hy' <;>
        first
        | exact hx'.trans hy'.symm
        | exfalso
          rw [hx', hy'] at he
          simp only [hgp, hgq, hgz, hgt] at he
          first
          | exact hr1 he
          | exact hr1 he.symm
          | exact hr2 he
          | exact hr2 he.symm
          | exact hr3 he
          | exact hr3 he.symm
          | omega
  exact ⟨hspare 4 (by decide) (by decide) (by decide) (by decide),
    hspare 5 (by decide) (by decide) (by decide) (by decide)⟩
private theorem marked_matching_replay_request
    (G : Graph) (D T U : Finset (Fin G.n)) (p q z t : Fin G.n)
    (f : Fin G.n → Fin 6) :
    let W : Finset (Fin G.n) := {p, q, z, t}
    let proper := fun (g : Fin G.n → Fin 6) =>
      ∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → g x ≠ g y
    let link := fun (i j : Fin 6) (a b : Fin G.n) =>
      Within G.graph (fun w => w ∈ D ∧ (f w = i ∨ f w = j)) a b
    T ⊆ D → T = U ∪ W → U.card = 3 →
    (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3) →
    proper f → (∀ u ∈ U, f u = 0) → f p = 1 → f q = 1 → f z = 2 → f t = 3 →
    (G.graph.Adj p z ∨ G.graph.Adj q z) →
    (G.graph.Adj p t ∨ G.graph.Adj q t) →
    (G.graph.Adj z t ∨ ¬ link 2 3 z t) →
    ∀ i j : Fin 6, i ∈ T.image f → j ∈ T.image f → i ≠ j →
      (∀ x ∈ T, ∀ y ∈ T, f x = i → f y = j → ¬ G.graph.Adj x y) →
      ((i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)) ∧
        ∃ g : Fin G.n → Fin 6, proper g ∧
          ∀ x ∈ T, g x = if f x = 3 then 2 else f x := by
  classical
  intro W proper link hTD hT hcard hind hf hU hp hq hz ht hcz hct hbad
  have hUT : U ⊆ T := by
    intro x hx
    rw [hT]
    exact Finset.mem_union.mpr (Or.inl hx)
  have hWT : W ⊆ T := by
    intro x hx
    rw [hT]
    exact Finset.mem_union.mpr (Or.inr hx)
  have hpT : p ∈ T := hWT (by simp [W])
  have hqT : q ∈ T := hWT (by simp [W])
  have hzT : z ∈ T := hWT (by simp [W])
  have htT : t ∈ T := hWT (by simp [W])
  have hcases (x : Fin G.n) (hx : x ∈ T) :
      x ∈ U ∨ x = p ∨ x = q ∨ x = z ∨ x = t := by
    rw [hT] at hx
    rcases Finset.mem_union.mp hx with hu | hw
    · exact Or.inl hu
    · exact Or.inr (by simpa [W] using hw)
  have hcolors (c : Fin 6) (hc : c ∈ T.image f) :
      c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by
    obtain ⟨x, hx, hxc⟩ := Finset.mem_image.mp hc
    rcases hcases x hx with hu | hxp | hxq | hxz | hxt
    · exact Or.inl (hxc.symm.trans (hU x hu))
    · exact Or.inr (Or.inl (hxc.symm.trans ((congrArg f hxp).trans hp)))
    · exact Or.inr (Or.inl (hxc.symm.trans ((congrArg f hxq).trans hq)))
    · exact Or.inr (Or.inr (Or.inl (hxc.symm.trans ((congrArg f hxz).trans hz))))
    · exact Or.inr (Or.inr (Or.inr (hxc.symm.trans ((congrArg f hxt).trans ht))))
  have hnonzero (i j : Fin 6) (hj : j ∈ T.image f) (hne : i ≠ j)
      (hreq : ∀ x ∈ T, ∀ y ∈ T, f x = i → f y = j → ¬ G.graph.Adj x y) :
      i ≠ 0 := by
    intro hi
    obtain ⟨v, hvT, hvj⟩ := Finset.mem_image.mp hj
    have hvU : v ∉ U := by
      intro hv
      exact hne (hi.trans ((hU v hv).symm.trans hvj))
    have huv (u : Fin G.n) (hu : u ∈ U) : ¬ G.graph.Adj u v :=
      hreq u (hUT hu) v hvT ((hU u hu).trans hi.symm) hvj
    have hs : insert v U ⊆ T := by
      intro x hx
      rcases Finset.mem_insert.mp hx with hxv | hxU
      · simpa only [hxv] using hvT
      · exact hUT hxU
    have hI : G.graph.IsIndepSet (↑(insert v U) : Set (Fin G.n)) := by
      intro x hx y hy hxy e
      change x ∈ insert v U at hx
      change y ∈ insert v U at hy
      rcases Finset.mem_insert.mp hx with hxv | hxU
      · rcases Finset.mem_insert.mp hy with hyv | hyU
        · exact hxy (hxv.trans hyv.symm)
        · exact huv y hyU (by simpa only [hxv] using e.symm)
      · rcases Finset.mem_insert.mp hy with hyv | hyU
        · exact huv x hxU (by simpa only [hyv] using e)
        · exact hf x (hTD (hUT hxU)) y (hTD (hUT hyU)) e
            ((hU x hxU).trans (hU y hyU).symm)
    have hle := hind (insert v U) hs hI
    rw [Finset.card_insert_of_notMem hvU, hcard] at hle
    omega
  have horient (i j : Fin 6) (hi : i ∈ T.image f) (hj : j ∈ T.image f)
      (hne : i ≠ j)
      (hreq : ∀ x ∈ T, ∀ y ∈ T, f x = i → f y = j → ¬ G.graph.Adj x y) :
      i = 2 ∨ i = 3 := by
    have hi0 := hnonzero i j hj hne hreq
    have hj0 := hnonzero j i hi hne.symm
      (fun x hx y hy hxj hyi e => hreq y hy x hx hyi hxj e.symm)
    rcases hcolors i hi with h | h | h | h
    · exact (hi0 h).elim
    · have hcontact (v : Fin G.n) (hv : v ∈ T) (hvj : f v = j)
          (he : G.graph.Adj p v ∨ G.graph.Adj q v) : False := by
        rcases he with e | e
        · exact hreq p hpT v hv (hp.trans h.symm) hvj e
        · exact hreq q hqT v hv (hq.trans h.symm) hvj e
      rcases hcolors j hj with hj' | hj' | hj' | hj'
      · exact (hj0 hj').elim
      · exact (hne (h.trans hj'.symm)).elim
      · exact (hcontact z hzT (hz.trans hj'.symm) hcz).elim
      · exact (hcontact t htT (ht.trans hj'.symm) hct).elim
    · exact Or.inl h
    · exact Or.inr h
  intro i j hi hj hne hreq
  have hpair : (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) := by
    have hji := horient j i hj hi hne.symm
      (fun x hx y hy hxj hyi e => hreq y hy x hx hyi hxj e.symm)
    rcases horient i j hi hj hne hreq with hi' | hi'
    · rcases hji with hj' | hj'
      · exact (hne (hi'.trans hj'.symm)).elim
      · exact Or.inl ⟨hi', hj'⟩
    · rcases hji with hj' | hj'
      · exact Or.inr ⟨hi', hj'⟩
      · exact (hne (hi'.trans hj'.symm)).elim
  have hnzt : ¬ G.graph.Adj z t := by
    intro e
    rcases hpair with ⟨hi', hj'⟩ | ⟨hi', hj'⟩
    · exact hreq z hzT t htT (hz.trans hi'.symm) (ht.trans hj'.symm) e
    · exact hreq t htT z hzT (ht.trans hi'.symm) (hz.trans hj'.symm) e.symm
  have hnlink := hbad.resolve_left hnzt
  obtain ⟨g, hg, hmove, hstay⟩ := marked_matching_switch G D f 2 3 t hf
  have htt : link 2 3 t t := Within.refl ⟨hTD htT, Or.inr ht⟩
  have hgt : g t = 2 := by
    simpa only [ht, Equiv.swap_apply_right] using hmove t htt
  have hgz : g z = 2 :=
    (hstay z (fun h => hnlink (Within.reverse h))).trans hz
  have hfix (x : Fin G.n) (h2 : f x ≠ 2) (h3 : f x ≠ 3) :
      g x = if f x = 3 then 2 else f x := by
    rw [if_neg h3]
    exact hstay x (fun h => (Within.finish h).2.elim h2 h3)
  refine ⟨hpair, g, hg, ?_⟩
  intro x hx
  rcases hcases x hx with hu | hxp | hxq | hxz | hxt
  · apply hfix <;> rw [hU x hu] <;> decide
  · apply hfix <;> rw [hxp, hp] <;> decide
  · apply hfix <;> rw [hxq, hq] <;> decide
  · simp only [hxz, hgz, hz, if_neg (by decide : (2 : Fin 6) ≠ 3)]
  · rw [hxt, hgt, if_pos ht]
private theorem marked_matching_mem_boundary
    (G : Graph) (S : Finset (Fin G.n)) (v : Fin G.n) :
    v ∈ G.boundary S ↔ v ∉ S ∧ ∃ a ∈ S, G.graph.Adj a v := by
  classical
  first
  | exact mem_vertexBoundary G.graph S v
  | exact?
  | simp [C21.Graph.boundary, C21.Graph.neighbours, Finset.Nonempty,
      SimpleGraph.adj_comm, and_comm, and_left_comm, and_assoc] <;> done
  | simp [C21.Graph.boundary, C21.Graph.neighbours, C21.Graph.graph,
      Finset.Nonempty, SimpleGraph.adj_comm, and_comm, and_left_comm, and_assoc] <;> aesop

private theorem marked_matching_terminal_paths
    (G : Graph) (T A B : Finset (Fin G.n))
    (hconn : KConnected 7 G) (hsep : G.Separated A B)
    (hpart : ∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B)
    (hA : A.Nonempty) (hB : B.Nonempty) (hT : T.card = 7) :
    ∀ s ∈ T, ∀ t ∈ T, ∃ x ∈ A, ∃ y ∈ A,
      G.graph.Adj s x ∧ Within G.graph (fun w => w ∈ A) x y ∧ G.graph.Adj y t := by
  classical
  obtain ⟨a, ha⟩ := hA
  let C := A.filter (fun v => Within G.graph (fun w => w ∈ A) a v)
  have hc (v : Fin G.n) :
      v ∈ C ↔ v ∈ A ∧ Within G.graph (fun w => w ∈ A) a v := by
    simp only [C, Finset.mem_filter]
  have hCA : C ⊆ A := fun v hv => ((hc v).mp hv).1
  have hC : C.Nonempty := ⟨a, (hc a).mpr ⟨ha, Within.refl ha⟩⟩
  have hCB : G.Separated C B := by
    refine ⟨Finset.disjoint_left.mpr ?_, ?_⟩
    · intro v hvC hvB
      exact Finset.disjoint_left.mp hsep.1 (hCA hvC) hvB
    · intro x hx y hy
      exact hsep.2 x (hCA hx) y hy
  have hsub : G.boundary C ⊆ T := by
    intro v hv
    obtain ⟨hvC, x, hxC, e⟩ := (marked_matching_mem_boundary G C v).mp hv
    apply (hpart v).mpr
    refine ⟨?_, ?_⟩
    · intro hvA
      exact hvC ((hc v).mpr ⟨hvA, Within.step ((hc x).mp hxC).2 e hvA⟩)
    · intro hvB
      exact hCB.2 x hxC v hvB e
  have hlarge : 7 ≤ (G.boundary C).card := hconn.2 C B hC hB hCB
  have hbd : G.boundary C = T :=
    Finset.eq_of_subset_of_card_le hsub (hT.symm ▸ hlarge)
  intro s hs t ht
  have hsbd : s ∈ G.boundary C := hbd.symm ▸ hs
  have htbd : t ∈ G.boundary C := hbd.symm ▸ ht
  obtain ⟨_, x, hx, ex⟩ := (marked_matching_mem_boundary G C s).mp hsbd
  obtain ⟨_, y, hy, ey⟩ := (marked_matching_mem_boundary G C t).mp htbd
  exact ⟨x, hCA hx, y, hCA hy, ex.symm,
    (((hc x).mp hx).2.reverse).trans ((hc y).mp hy).2, ey⟩
private theorem marked_matching_replay_partition
    (G : Graph) (D T U : Finset (Fin G.n)) (p q z t : Fin G.n)
    (f : Fin G.n → Fin 6) :
    let W : Finset (Fin G.n) := {p, q, z, t}
    let proper := fun (g : Fin G.n → Fin 6) =>
      ∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → g x ≠ g y
    let link := fun (i j : Fin 6) (a b : Fin G.n) =>
      Within G.graph (fun w => w ∈ D ∧ (f w = i ∨ f w = j)) a b
    T ⊆ D → T = U ∪ W → U.card = 3 →
    (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3) →
    proper f → (∀ u ∈ U, f u = 0) → f p = 1 → f q = 1 → f z = 2 → f t = 3 →
    (G.graph.Adj p z ∨ G.graph.Adj q z) →
    (G.graph.Adj p t ∨ G.graph.Adj q t) →
    (G.graph.Adj z t ∨ ¬ link 2 3 z t) →
    ∀ a ∈ T, ∀ b ∈ T, f a ≠ f b →
      (∀ x ∈ T, ∀ y ∈ T, f x = f a → f y = f b → ¬ G.graph.Adj x y) →
      ∃ g : Fin G.n → Fin 6, proper g ∧ (∀ u ∈ U, g u = 0) ∧
        ∀ x ∈ T, ∀ y ∈ T,
          g x = g y ↔ f x = f y ∨
            (f x = f a ∧ f y = f b) ∨ (f x = f b ∧ f y = f a) := by
  classical
  intro W proper link hTD hT hcard hind hf hU hp hq hz ht hcz hct hbad
  intro a ha b hb hne hreq
  have ha' : f a ∈ T.image f := Finset.mem_image.mpr ⟨a, ha, rfl⟩
  have hb' : f b ∈ T.image f := Finset.mem_image.mpr ⟨b, hb, rfl⟩
  obtain ⟨hpair, g, hg, hgT⟩ :=
    marked_matching_replay_request G D T U p q z t f
      hTD hT hcard hind hf hU hp hq hz ht hcz hct hbad (f a) (f b) ha' hb' hne hreq
  have hcollapse (i j : Fin 6) :
      (if i = 3 then 2 else i) = (if j = 3 then 2 else j) ↔
        i = j ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) := by
    have h32 : (3 : Fin 6) ≠ 2 := by decide
    by_cases hi : i = 3
    · by_cases hj : j = 3
      · rw [ite_eq_left hi, ite_eq_left hj]
        simp [hi, hj]
      · rw [ite_eq_left hi, ite_eq_right hj]
        simpa only [hi, Ne.symm hj, h32, eq_self, false_and, false_or, true_and] using
          (eq_comm : (2 : Fin 6) = j ↔ j = 2)
    · by_cases hj : j = 3
      · rw [ite_eq_right hi, ite_eq_left hj]
        simp only [hj, hi, h32, eq_self, and_true, false_and, false_or, or_false]
      · rw [ite_eq_right hi, ite_eq_right hj]
        simp only [hi, hj, and_false, false_and, or_false]
  refine ⟨g, hg, ?_, ?_⟩
  · intro u hu
    have huT : u ∈ T := by
      rw [hT]
      exact Finset.mem_union.mpr (Or.inl hu)
    rw [hgT u huT, hU u hu, ite_eq_right (by decide : (0 : Fin 6) ≠ 3)]
  · intro x hx y hy
    rw [hgT x hx, hgT y hy, hcollapse]
    rcases hpair with ⟨ha2, hb3⟩ | ⟨ha3, hb2⟩
    · rw [ha2, hb3]
    · rw [ha3, hb2]
      exact or_congr Iff.rfl or_comm
theorem pair_rule_marked_matching_path_frame : ∀ (G : Graph) (T A B U : Finset (Fin G.n)) (p q z t : Fin G.n) (f : Fin G.n → Fin 6), let D := A ∪ T; let W : Finset (Fin G.n) := {p,q,z,t}; let proper := fun (g : Fin G.n → Fin 6) => ∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → g a ≠ g b; let link := fun (i j : Fin 6) (a b : Fin G.n) => Within G.graph (fun w => w ∈ D ∧ (f w = i ∨ f w = j)) a b; SevenColour.CriticalAt 6 G → KConnected 7 G → G.Separated A B → (∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B) → A.Nonempty → B.Nonempty → [p,q,z,t].Nodup → T = U ∪ W → Disjoint U W → U.card = 3 → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3) → proper f → (∀ u ∈ U, f u = 0) → f p = 1 → f q = 1 → f z = 2 → f t = 3 → (G.graph.Adj p z ∨ G.graph.Adj q z) → (G.graph.Adj p t ∨ G.graph.Adj q t) → (¬ ∃ g : Fin G.n → Fin 6, proper g ∧ (∀ u ∈ U, g u = 0) ∧ Disjoint (U.image g) (W.image g) ∧ Set.InjOn g (↑W : Set (Fin G.n))) → link 1 4 p q ∧ link 1 5 p q ∧ ¬ G.graph.Adj z t ∧ link 2 3 z t := by
  classical
  intro G T A B U p q z t f D W proper link
  intro hcrit hconn hsep hpart hA hB hnodup hTW hdisj hcard hind
  intro hf hU hp hq hz ht hcz hct hno
  have hTD : T ⊆ D := fun _ hx => Finset.mem_union.mpr (Or.inr hx)
  have hUT : U ⊆ T := by
    intro x hx
    rw [hTW]
    exact Finset.mem_union.mpr (Or.inl hx)
  have hWT : W ⊆ T := by
    intro x hx
    rw [hTW]
    exact Finset.mem_union.mpr (Or.inr hx)
  have hpW : p ∈ W := by simp [W]
  have hqW : q ∈ W := by simp [W]
  have hzW : z ∈ W := by simp [W]
  have htW : t ∈ W := by simp [W]
  have hwcases (x : Fin G.n) (hx : x ∈ W) :
      x = p ∨ x = q ∨ x = z ∨ x = t := by
    simpa [W] using hx
  obtain ⟨h14, h15⟩ :=
    marked_matching_spare_links G D U p q z t f
      (fun _ hx => hTD (hWT hx)) hf hU hp hq hz ht hno
  refine ⟨h14, h15, ?_⟩
  have hdist : p ≠ q ∧ p ≠ z ∧ p ≠ t ∧ q ≠ z ∧ q ≠ t ∧ z ≠ t := by
    simpa [List.nodup_cons, List.mem_cons, and_assoc] using hnodup
  have hWcard : W.card = 4 := by
    first
    | simpa [W] using (List.toFinset_card_of_nodup hnodup)
    | obtain ⟨hpq, hpz, hpt, hqz, hqt, hzt⟩ := hdist
      simp [W, Finset.card_insert_of_notMem, hpq, hpz, hpt, hqz, hqt, hzt]
  have hTcard : T.card = 7 := by
    rw [hTW, Finset.card_union_of_disjoint hdisj, hcard, hWcard]
  let R := D.filter (fun x => link 1 4 p x)
  let S := D.filter (fun x => link 1 5 p x)
  have hlift (k : Fin 6) (x : Fin G.n) (hx : link 1 k p x) :
      Within G.graph (fun w => w ∈ D.filter (fun v => link 1 k p v)) p x := by
    induction hx with
    | refl hv =>
        exact Within.refl (Finset.mem_filter.mpr ⟨hv.1, Within.refl hv⟩)
    | step path adj hv ih =>
        exact Within.step ih adj
          (Finset.mem_filter.mpr ⟨hv.1, Within.step path adj hv⟩)
  have hpR : p ∈ R :=
    Finset.mem_filter.mpr ⟨hTD (hWT hpW), Within.refl ⟨hTD (hWT hpW), Or.inl hp⟩⟩
  have hqR : q ∈ R := Finset.mem_filter.mpr ⟨hTD (hWT hqW), h14⟩
  have hRpath (x : Fin G.n) (hx : x ∈ R) : link 1 4 p x :=
    (Finset.mem_filter.mp hx).2
  have hSpath (x : Fin G.n) (hx : x ∈ S) : link 1 5 p x :=
    (Finset.mem_filter.mp hx).2
  have hRS : R ∪ S ⊆ D := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact (Finset.mem_filter.mp hx).1
    · exact (Finset.mem_filter.mp hx).1
  have hRT : R ∩ T = {p, q} := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hxR, hxT⟩
      have hcol := (Within.finish (hRpath x hxR)).2
      rw [hTW] at hxT
      rcases Finset.mem_union.mp hxT with hu | hw
      · rw [hU x hu] at hcol
        omega
      · rcases hwcases x hw with h | h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · rw [h, hz] at hcol
          omega
        · rw [h, ht] at hcol
          omega
    · rintro (h | h)
      · rw [h]
        exact ⟨hpR, hWT hpW⟩
      · rw [h]
        exact ⟨hqR, hWT hqW⟩
  have hRR : ∀ x ∈ R, ∀ y ∈ R, Within G.graph (fun w => w ∈ R) x y := by
    intro x hx y hy
    exact (hlift 4 x (hRpath x hx)).reverse.trans (hlift 4 y (hRpath y hy))
  have hSS : Within G.graph (fun w => w ∈ S) p q := hlift 5 q h15
  have hRcol : ∀ x ∈ R, f x = 1 ∨ f x = 4 :=
    fun x hx => (Within.finish (hRpath x hx)).2
  have hScol : ∀ x ∈ S, f x = 1 ∨ f x = 5 :=
    fun x hx => (Within.finish (hSpath x hx)).2
  have hskip (x : Fin G.n) (hx : x ∈ D) (hxz : x ≠ z) (hxt : x ≠ t) :
      x ∈ D \ ({z, t} : Finset (Fin G.n)) :=
    Finset.mem_sdiff.mpr ⟨hx, by simp [hxz, hxt]⟩
  have hAsk (x : Fin G.n) (hx : x ∈ A) :
      x ∈ D \ ({z, t} : Finset (Fin G.n)) := by
    apply hskip x (Finset.mem_union.mpr (Or.inl hx))
    · intro h
      exact ((hpart z).mp (hWT hzW)).1 (h ▸ hx)
    · intro h
      exact ((hpart t).mp (hWT htW)).1 (h ▸ hx)
  have hUP : ∀ u ∈ U, Within G.graph (fun w => w ∈ D \ {z, t}) u p := by
    intro u hu
    have huW : u ∉ W := fun hw => Finset.disjoint_left.mp hdisj hu hw
    have hu' := hskip u (hTD (hUT hu))
      (fun h => huW (h.symm ▸ hzW)) (fun h => huW (h.symm ▸ htW))
    have hp' := hskip p (hTD (hWT hpW)) hdist.2.1 hdist.2.2.1
    obtain ⟨x, hx, y, hy, eux, hxy, eyp⟩ :=
      marked_matching_terminal_paths G T A B hconn hsep hpart hA hB hTcard
        u (hUT hu) p (hWT hpW)
    exact (((Within.refl hu').step eux (hAsk x hx)).trans
      (Within.mono hAsk hxy)).step eyp hp'
  have hgood : ¬ (G.graph.Adj z t ∨ ¬ link 2 3 z t) := by
    intro hbad
    let K : Finset (Fin 6) := {1, 2, 3}
    have hreplay : ∀ i ∈ K, ∀ j ∈ K, i < j →
        (∀ a ∈ W, ∀ b ∈ W, f a = i → f b = j → ¬ G.graph.Adj a b) →
        ∃ e : Fin G.n → Fin 6, proper e ∧
          (∀ w ∈ D, e w = f w ∨ e w = Equiv.swap i j (f w)) ∧
          ∀ w ∈ W, f w = i ∨ f w = j → e w = i := by
      intro i hi j hj hij hreq
      have hi' : i = 1 ∨ i = 2 ∨ i = 3 := by simpa [K] using hi
      have hj' : j = 1 ∨ j = 2 ∨ j = 3 := by simpa [K] using hj
      have hpair : (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by
        rcases hi' with h | h | h <;> rcases hj' with h' | h' | h' <;>
          first
          | exact Or.inl ⟨h, h'⟩
          | exact Or.inr (Or.inl ⟨h, h'⟩)
          | exact Or.inr (Or.inr ⟨h, h'⟩)
          | omega
      rcases hpair with ⟨hi₁, hj₂⟩ | ⟨hi₁, hj₃⟩ | ⟨hi₂, hj₃⟩
      · exfalso
        rcases hcz with e | e
        · exact hreq p hpW z hzW (hp.trans hi₁.symm) (hz.trans hj₂.symm) e
        · exact hreq q hqW z hzW (hq.trans hi₁.symm) (hz.trans hj₂.symm) e
      · exfalso
        rcases hct with e | e
        · exact hreq p hpW t htW (hp.trans hi₁.symm) (ht.trans hj₃.symm) e
        · exact hreq q hqW t htW (hq.trans hi₁.symm) (ht.trans hj₃.symm) e
      · subst i
        subst j
        have hnlink := hbad.resolve_left (hreq z hzW t htW hz ht)
        obtain ⟨e, he, hmove, hstay⟩ := marked_matching_switch G D f 2 3 t hf
        have htt : link 2 3 t t := Within.refl ⟨hTD (hWT htW), Or.inr ht⟩
        have het : e t = 2 := by
          simpa only [ht, Equiv.swap_apply_right] using hmove t htt
        have hez : e z = 2 :=
          (hstay z (fun h => hnlink (Within.reverse h))).trans hz
        refine ⟨e, he, ?_, ?_⟩
        · intro w hw
          by_cases h : link 2 3 t w
          · exact Or.inr (hmove w h)
          · exact Or.inl (hstay w h)
        · intro w hw hcol
          rcases hwcases w hw with h | h | h | h
          · rw [h, hp] at hcol
            omega
          · rw [h, hq] at hcol
            omega
          · simpa only [h] using hez
          · simpa only [h] using het
    have hcolor : G.graph.Colorable 6 :=
      PaperFour.PairRuleColourableFromSameColourInterchanges.pair_rule_colourable_from_same_colour_interchanges
        G T A B U R S p q z t f hcrit hsep hpart hA hnodup hTW hdisj hcard hind
        hf hU hp hq hz ht hRS hRT hRR hSS hRcol hScol hUP hreplay
    first
    | exact hcrit.1 hcolor
    | exact hcrit.2 hcolor
    | exact hcrit.not_colorable hcolor
    | exact hcrit.notColorable hcolor
    | unfold SevenColour.CriticalAt at hcrit
      aesop
  refine ⟨fun e => hgood (Or.inl e), ?_⟩
  by_contra h
  exact hgood (Or.inr h)

end PaperFour.PairRuleMarkedMatchingPathFrame

#print axioms PaperFour.PairRuleMarkedMatchingPathFrame.pair_rule_marked_matching_path_frame
