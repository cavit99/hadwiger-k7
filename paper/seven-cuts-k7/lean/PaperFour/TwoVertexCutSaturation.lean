import PaperFour.Cuts
import PaperFour.TwoBlockRetainedColour
import PaperFour.TwoCutComponentSides

namespace PaperFour.TwoVertexCutSaturation
open C21 C21.Graph Finset
open scoped Classical
private theorem saturation_no_loop (G : Graph) (x : Fin G.n) :
    ¬ G.graph.Adj x x := by
  first
  | exact G.graph.loopless x
  | exact G.graph.irrefl
  | exact fun h => (G.graph.ne_of_adj h) rfl
  | exact fun h => h.ne rfl

private theorem saturation_label_colouring (G : Graph)
    (hc : SevenColour.CriticalAt 6 G) (m : Fin G.n → Fin G.n)
    (a b : Fin G.n) (hab : G.graph.Adj a b) (hne : a ≠ b)
    (hm : m a = m b) :
    ∃ f : Fin G.n → Fin 6,
      (∀ x y, G.graph.Adj x y → m x = m y → f x = f y) ∧
      (∀ x y, G.graph.Adj x y → m x ≠ m y → f x ≠ f y) := by
  let J : SimpleGraph (Fin G.n) :=
    { Adj := fun x y => G.graph.Adj x y ∧ m x = m y
      symm := by
        constructor
        intro x y h
        exact ⟨h.1.symm, h.2.symm⟩
      loopless := by
        first
        | intro x h
          exact saturation_no_loop G x h.1
        | constructor
          intro x h
          exact saturation_no_loop G x h.1 }
  have hle : J ≤ G.graph := by
    intro x y h
    exact h.1
  have hstep {x y : Fin G.n} (e : J.Adj x y) : m x = m y := e.2
  have hwalk {x y : Fin G.n} (w : J.Walk x y) : m x = m y := by
    induction w with
    | nil => rfl
    | cons e w ih => exact (hstep e).trans ih
  have hedge (x y : Fin G.n) (e : G.graph.Adj x y) (h : m x = m y) :
      J.Reachable x y :=
    ⟨SimpleGraph.Walk.cons (show J.Adj x y from ⟨e, h⟩) SimpleGraph.Walk.nil⟩
  obtain ⟨f, heq, hdiff⟩ :=
    PaperFour.Quotient.colour_components G 6 hc J hle a b (hedge a b hab hm) hne
  refine ⟨f, ?_, ?_⟩
  · intro x y e h
    exact heq x y (hedge x y e h)
  · intro x y e h
    exact hdiff x y e (fun ⟨w⟩ => h (hwalk w))
private theorem saturation_restore (G : Graph) (a b : Fin G.n)
    (hab : a ≠ b) (f : Fin G.n → Fin 6) (ca cb : Fin 6) (hc : ca ≠ cb)
    (ha : ∀ y, y ≠ b → G.graph.Adj a y → ca ≠ f y)
    (hb : ∀ y, y ≠ a → G.graph.Adj b y → cb ≠ f y)
    (hf : ∀ x y, x ≠ a → x ≠ b → y ≠ a → y ≠ b →
      G.graph.Adj x y → f x ≠ f y) :
    G.graph.Colorable 6 := by
  classical
  let F : Fin G.n → Fin 6 := fun x =>
    if x = a then ca else if x = b then cb else f x
  have hFa (y : Fin G.n) (e : G.graph.Adj a y) : F a ≠ F y := by
    by_cases hy : y = b
    · subst y
      simpa [F, hab.symm] using hc
    · have hya : y ≠ a := by
        intro h
        subst y
        exact saturation_no_loop G a e
      simpa [F, hya, hy] using ha y hy e
  have hFb (y : Fin G.n) (e : G.graph.Adj b y) : F b ≠ F y := by
    by_cases hy : y = a
    · subst y
      simpa [F, hab.symm] using hc.symm
    · have hyb : y ≠ b := by
        intro h
        subst y
        exact saturation_no_loop G b e
      simpa [F, hab.symm, hy, hyb] using hb y hy e
  have hF (x y : Fin G.n) (e : G.graph.Adj x y) : F x ≠ F y := by
    by_cases hxa : x = a
    · subst x
      exact hFa y e
    by_cases hxb : x = b
    · subst x
      exact hFb y e
    by_cases hya : y = a
    · subst y
      exact (hFa x e.symm).symm
    by_cases hyb : y = b
    · subst y
      exact (hFb x e.symm).symm
    simpa [F, hxa, hxb, hya, hyb] using hf x y hxa hxb hya hyb e
  exact ⟨⟨F, fun e => hF _ _ e⟩⟩
private theorem saturation_no_miss (G : Graph) (T : Finset (Fin G.n))
    (hc : SevenColour.CriticalAt 6 G) (hnocol : ¬ G.graph.Colorable 6)
    (a b : Fin G.n) (hab : a ≠ b) (eab : G.graph.Adj a b)
    (ha : a ∉ T) (hb : b ∉ T)
    (hao : ∀ x, G.graph.Adj a x → x ∉ T → x = b)
    (hbo : ∀ x, G.graph.Adj b x → x ∉ T → x = a)
    (hroot : ∀ t ∈ T, G.graph.Adj a t ∨ G.graph.Adj b t)
    (haa : ∀ p ∈ T, ¬ G.graph.Adj a p → ∀ t ∈ T, t ≠ p → G.graph.Adj a t)
    (hbb : ∀ p ∈ T, ¬ G.graph.Adj b p → ∀ t ∈ T, t ≠ p → G.graph.Adj b t) :
    ∀ p ∈ T, G.graph.Adj a p := by
  classical
  intro p hp
  by_contra hmp
  have ebp : G.graph.Adj b p := (hroot p hp).resolve_left hmp
  obtain ⟨r, hrb, hrp, hra, hrmiss, hbrest⟩ :
      ∃ r : Fin G.n, r ≠ b ∧ r ≠ p ∧
        (r = a ∨ G.graph.Adj a r) ∧
        (∀ t ∈ T, G.graph.Adj b t → t ≠ r) ∧
        (∀ t ∈ T, t ≠ r → G.graph.Adj b t) := by
    by_cases hex : ∃ q ∈ T, ¬ G.graph.Adj b q
    · obtain ⟨q, hq, hmq⟩ := hex
      have hqb : q ≠ b := by
        intro e
        subst q
        exact hb hq
      have hqp : q ≠ p := by
        intro e
        subst q
        exact hmq ebp
      refine ⟨q, hqb, hqp, Or.inr ((hroot q hq).resolve_right hmq), ?_, hbb q hq hmq⟩
      intro t ht e h
      subst t
      exact hmq e
    · refine ⟨a, hab, ?_, Or.inl rfl, ?_, ?_⟩
      · intro e
        exact ha (e.symm ▸ hp)
      · intro t ht _ e
        exact ha (e ▸ ht)
      · intro t ht _
        by_contra h
        exact hex ⟨t, ht, h⟩
  let m : Fin G.n → Fin G.n := fun x => if x = b then p else if x = a then r else x
  have hma : m a = r := by simp [m, hab]
  have hmb : m b = p := by simp [m]
  have hmid (x : Fin G.n) (hxa : x ≠ a) (hxb : x ≠ b) : m x = x := by
    simp [m, hxa, hxb]
  have hmT (x : Fin G.n) (hx : x ∈ T) : m x = x :=
    hmid x (fun e => ha (e ▸ hx)) (fun e => hb (e ▸ hx))
  have hmbp : m b = m p := hmb.trans (hmT p hp).symm
  obtain ⟨f, hfEq, hfNe⟩ :=
    saturation_label_colouring G hc m b p ebp (fun e => hb (e.symm ▸ hp)) hmbp
  have hfp : f b = f p := hfEq b p ebp hmbp
  have hfr : f a = f r := by
    by_cases h : r = a
    · rw [h]
    · exact hfEq a r (hra.resolve_left h) (hma.trans (hmid r h hrb).symm)
  have hfab : f a ≠ f b := hfNe a b eab (by rwa [hma, hmb])
  apply hnocol
  refine saturation_restore G a b hab f (f p) (f a)
    (by rw [← hfp]; exact hfab.symm) ?_ ?_ ?_
  · intro t htb et
    have ht : t ∈ T := by
      by_contra hn
      exact htb (hao t et hn)
    have htp : t ≠ p := fun e => hmp (e ▸ et)
    by_cases htr : t = r
    · rw [htr, ← hfr, ← hfp]
      exact hfab.symm
    · rw [← hfp]
      exact hfNe b t (hbrest t ht htr) (by rw [hmb, hmT t ht]; exact htp.symm)
  · intro t hta et
    have ht : t ∈ T := by
      by_contra hn
      exact hta (hbo t et hn)
    by_cases htp : t = p
    · rw [htp, ← hfp]
      exact hfab
    · exact hfNe a t (haa p hp hmp t ht htp)
        (by rw [hma, hmT t ht]; exact (hrmiss t ht et).symm)
  · intro x y hxa hxb hya hyb exy
    apply hfNe x y exy
    rw [hmid x hxa hxb, hmid y hya hyb]
    intro h
    subst y
    exact saturation_no_loop G x exy
theorem two_vertex_cut_saturation : ∀ (G : Graph) (T : Finset (Fin G.n)) (u v : Fin G.n), SevenColour.CriticalAt 6 G → KConnected 7 G → T.card = 7 → PaperFour.Cut G T → u ≠ v → u ∉ T → v ∉ T → (∀ x, Within G.graph (fun z => z ∉ T) u x ↔ x = u ∨ x = v) → ∀ t ∈ T, G.graph.Adj u t ∧ G.graph.Adj v t := by
  classical
  intro G T u v hcrit hk hT hcut huv hu hv hcomponent
  have hnocol : ¬ G.graph.Colorable 6 := by
    first
    | exact hcrit.1
    | exact hcrit.2
    | exact hcrit.not_colorable
    | exact hcrit.not_colourable
    | exact hcrit.notColorable
    | unfold SevenColour.CriticalAt at hcrit
      solve_by_elim
    | exact?
  have hboundary (A : Finset (Fin G.n)) (x : Fin G.n) :
      x ∈ G.boundary A ↔ x ∉ A ∧ ∃ a ∈ A, G.graph.Adj a x := by
    first
    | exact mem_vertexBoundary G.graph A x
    | exact G.mem_boundary A x
    | simpa [C21.Graph.boundary] using (mem_vertexBoundary G.graph A x)
    | simp [C21.Graph.boundary, mem_neighbours, SimpleGraph.adj_comm]
      aesop
  have hminimal : ∀ S ⊂ T, ¬ PaperFour.Cut G S := by
    intro S hST hS
    obtain ⟨A, hA, _, hbd, b, hbA, hbS⟩ := hS
    have hs : G.Separated A ({b} : Finset (Fin G.n)) := by
      refine ⟨Finset.disjoint_left.mpr ?_, ?_⟩
      · intro x hx hxb
        have e : x = b := Finset.mem_singleton.mp hxb
        exact hbA (e ▸ hx)
      · intro a ha x hx e
        have hxb : x = b := Finset.mem_singleton.mp hx
        subst x
        exact hbS (hbd ((hboundary A b).mpr ⟨hbA, a, ha, e⟩))
    have hlo := hk.2 A {b} hA (by simp) hs
    have hhi := Finset.card_le_card hbd
    have hlt := Finset.card_lt_card hST
    omega
  obtain ⟨A, hA, hbd⟩ := PaperFour.Cuts.full_boundary G T hcut hminimal u hu
  have hroot (t : Fin G.n) (ht : t ∈ T) : G.graph.Adj u t ∨ G.graph.Adj v t := by
    have ht' : t ∈ G.boundary A := by rwa [hbd]
    obtain ⟨_, a, ha, e⟩ := (hboundary A t).mp ht'
    rcases (hcomponent a).mp ((hA a).mp ha) with h | h
    · exact Or.inl (h ▸ e)
    · exact Or.inr (h ▸ e)
  have hpu : Within G.graph (fun z => z ∉ T) u u := Within.refl hu
  have hpv : Within G.graph (fun z => z ∉ T) u v :=
    (hcomponent v).mpr (Or.inr rfl)
  have hpathEdge (x : Fin G.n) (h : Within G.graph (fun z => z ∉ T) u x) :
      x = u ∨ G.graph.Adj u x := by
    induction h with
    | refl _ => exact Or.inl rfl
    | step q e hz ih =>
        rcases (hcomponent _).mp q with hy | hy
        · exact Or.inr (hy ▸ e)
        · rcases (hcomponent _).mp (Within.step q e hz) with hx | hx
          · exact Or.inl hx
          · exact False.elim (saturation_no_loop G v (by simpa only [hy, hx] using e))
  have he : G.graph.Adj u v := (hpathEdge v hpv).resolve_left huv.symm
  have huout (x : Fin G.n) (e : G.graph.Adj u x) (hx : x ∉ T) : x = v := by
    refine ((hcomponent x).mp (hpu.step e hx)).resolve_left ?_
    intro h
    subst x
    exact saturation_no_loop G u e
  have hvout (x : Fin G.n) (e : G.graph.Adj v x) (hx : x ∉ T) : x = u := by
    refine ((hcomponent x).mp (hpv.step e hx)).resolve_right ?_
    intro h
    subst x
    exact saturation_no_loop G v e
  have almost (a b : Fin G.n) (hb : b ∉ T)
      (hout : ∀ x, G.graph.Adj a x → x ∉ T → x = b)
      (p : Fin G.n) (hp : p ∈ T) (hmiss : ¬ G.graph.Adj a p) :
      ∀ t ∈ T, t ≠ p → G.graph.Adj a t := by
    have hsub : G.neighbours a ⊆ insert b (T.erase p) := by
      intro x hx
      have ex := (G.mem_neighbours a x).mp hx
      by_cases ht : x ∈ T
      · have hxp : x ≠ p := fun h => hmiss (h ▸ ex)
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hxp, ht⟩))
      · exact Finset.mem_insert.mpr (Or.inl (hout x ex ht))
    have hb' : b ∉ T.erase p := fun h => hb (Finset.mem_erase.mp h).2
    have herase : (T.erase p).card = 6 := by
      rw [Finset.card_erase_of_mem hp, hT]
    have hins : (insert b (T.erase p)).card = 7 := by
      first
      | rw [Finset.card_insert_of_notMem hb', herase]
      | rw [Finset.card_insert_of_not_mem hb', herase]
    have hcard : (insert b (T.erase p)).card ≤ (G.neighbours a).card := by
      rw [hins, G.card_neighbours]
      exact C21.Graph.degree_of_connected hk a
    have heq := Finset.eq_of_subset_of_card_le hsub hcard
    intro t ht htp
    apply (G.mem_neighbours a t).mp
    rw [heq]
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨htp, ht⟩))
  intro t ht
  exact ⟨saturation_no_miss G T hcrit hnocol u v huv he hu hv huout hvout hroot
      (almost u v hv huout) (almost v u hu hvout) t ht,
    saturation_no_miss G T hcrit hnocol v u huv.symm he.symm hv hu hvout huout
      (fun x hx => (hroot x hx).symm) (almost v u hu hvout) (almost u v hv huout) t ht⟩

end PaperFour.TwoVertexCutSaturation

#print axioms PaperFour.TwoVertexCutSaturation.two_vertex_cut_saturation
