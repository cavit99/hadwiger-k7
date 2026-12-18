import PaperFour.Cuts
import PaperFour.CutEquiv
import PaperFour.SmallCutOrder
import PaperFour.TwoBlockRetainedColour
import PaperFour.AllGlue

namespace PaperFour.FourComponentThreeClassGlue
open C21 C21.Graph Finset
open scoped Classical
private theorem donor_boundary_mem (G : Graph) (A : Finset (Fin G.n))
    (x : Fin G.n) :
    x ∈ G.boundary A ↔ x ∉ A ∧ ∃ y ∈ A, G.graph.Adj y x := by
  change x ∈ vertexBoundary G.graph A ↔ _
  exact mem_vertexBoundary G.graph A x
private theorem three_full_donors (G : Graph) (T : Finset (Fin G.n))
    (r : Fin 4 → Fin G.n) (hc : KConnected 7 G) (hT : T.card = 7)
    (hr : ∀ i, r i ∉ T)
    (hsep : ∀ i j, i ≠ j →
      ¬ Within G.graph (fun z => z ∉ T) (r i) (r j))
    (a : Fin G.n) :
    ∃ j : Fin 3 → Fin 4, Function.Injective j ∧
      ∃ C : Fin 3 → Finset (Fin G.n), ∀ i,
        (∀ x, x ∈ C i ↔ Within G.graph (fun z => z ∉ T) (r (j i)) x) ∧
        G.boundary (C i) = T ∧
        ¬ Within G.graph (fun z => z ∉ T) a (r (j i)) := by
  classical
  have hcut : Cut G T :=
    (PaperFour.CutEquiv.cut_equiv G T).2
      ⟨r 0, hr 0, r 1, hr 1, hsep 0 1 (by decide)⟩
  have hmin : ∀ S ⊂ T, ¬ Cut G S := by
    intro S hST hS
    obtain ⟨A, hA, _, hbd, b, hbA, hbS⟩ := hS
    have hs : G.Separated A ({b} : Finset (Fin G.n)) := by
      refine ⟨Finset.disjoint_left.mpr ?_, ?_⟩
      · intro x hx hxb
        have he : x = b := Finset.mem_singleton.mp hxb
        exact hbA (he ▸ hx)
      · intro x hx y hy e
        have he : y = b := Finset.mem_singleton.mp hy
        rw [he] at e
        exact hbS (hbd ((donor_boundary_mem G A b).2 ⟨hbA, x, hx, e⟩))
    have hlarge := hc.2 A {b} hA ⟨b, by simp⟩ hs
    have hle := Finset.card_le_card hbd
    have hlt := Finset.card_lt_card hST
    omega
  have hex : ∃ k : Fin 4, ∀ i : Fin 4, i ≠ k →
      ¬ Within G.graph (fun z => z ∉ T) a (r i) := by
    by_cases h : ∃ k : Fin 4, Within G.graph (fun z => z ∉ T) a (r k)
    · obtain ⟨k, hk⟩ := h
      exact ⟨k, fun i hi p => hsep i k hi (p.reverse.trans hk)⟩
    · exact ⟨0, fun i _ p => h ⟨i, p⟩⟩
  obtain ⟨k, hk⟩ := hex
  let j (i : Fin 3) : Fin 4 :=
    ⟨if i.val < k.val then i.val else i.val + 1, by
      have hi := i.isLt
      split <;> omega⟩
  have hj : Function.Injective j := by
    intro i l h
    have hv := congrArg Fin.val h
    change (if i.val < k.val then i.val else i.val + 1) =
      (if l.val < k.val then l.val else l.val + 1) at hv
    apply Fin.ext
    by_cases hi : i.val < k.val <;> by_cases hl : l.val < k.val <;>
      simp only [hi, hl, if_true, if_false] at hv <;> omega
  have hjk (i : Fin 3) : j i ≠ k := by
    intro h
    have hv := congrArg Fin.val h
    change (if i.val < k.val then i.val else i.val + 1) = k.val at hv
    split at hv <;> omega
  have hC (i : Fin 3) : ∃ A : Finset (Fin G.n),
      (∀ x, x ∈ A ↔ Within G.graph (fun z => z ∉ T) (r (j i)) x) ∧
      G.boundary A = T :=
    PaperFour.Cuts.full_boundary G T hcut hmin (r (j i)) (hr (j i))
  let C : Fin 3 → Finset (Fin G.n) := fun i => Classical.choose (hC i)
  refine ⟨j, hj, C, fun i => ?_⟩
  have hi := Classical.choose_spec (hC i)
  exact ⟨hi.1, hi.2, hk (j i) (hjk i)⟩
private theorem three_donor_bags (G : Graph) (T : Finset (Fin G.n))
    (D : Fin 3 → Finset (Fin G.n)) (r : Fin 4 → Fin G.n)
    (hc : KConnected 7 G) (hT : T.card = 7) (hr : ∀ i, r i ∉ T)
    (hsep : ∀ i j, i ≠ j →
      ¬ Within G.graph (fun z => z ∉ T) (r i) (r j))
    (hne : ∀ i, (D i).Nonempty)
    (hdisj : ∀ i j, i ≠ j → Disjoint (D i) (D j))
    (hcover : ∀ x, x ∈ T ↔ ∃ i, x ∈ D i) (a : Fin G.n) :
    ∃ B : Fin 3 → Finset (Fin G.n),
      (∀ i, (∃ x ∈ B i, x ∉ T) ∧
        (∀ x ∈ T, x ∈ B i ↔ x ∈ D i) ∧
        (∀ u ∈ B i, ∀ v ∈ B i, Within G.graph (fun z => z ∈ B i) u v) ∧
        (∀ x, Within G.graph (fun z => z ∉ T) a x → x ∉ B i)) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      (∀ i j, i ≠ j → ∃ x ∈ B i, ∃ y ∈ B j, G.graph.Adj x y) := by
  classical
  obtain ⟨j, hj, C, hC⟩ := three_full_donors G T r hc hT hr hsep a
  let B : Fin 3 → Finset (Fin G.n) := fun i => C i ∪ D i
  have hD {i : Fin 3} {x : Fin G.n} (hx : x ∈ D i) : x ∈ T :=
    (hcover x).2 ⟨i, hx⟩
  have hpath {i : Fin 3} {x : Fin G.n} (hx : x ∈ C i) :
      Within G.graph (fun z => z ∉ T) (r (j i)) x :=
    ((hC i).1 x).1 hx
  have hroot (i : Fin 3) :
      ∀ x ∈ C i, Within G.graph (fun z => z ∈ B i) (r (j i)) x := by
    have lift : ∀ {x}, Within G.graph (fun z => z ∉ T) (r (j i)) x →
        Within G.graph (fun z => z ∈ B i) (r (j i)) x := by
      intro x p
      induction p with
      | refl hx =>
          exact .refl (Finset.mem_union.mpr
            (Or.inl (((hC i).1 _).2 (.refl hx))))
      | step q e hz ih =>
          exact .step ih e (Finset.mem_union.mpr
            (Or.inl (((hC i).1 _).2 (.step q e hz))))
    exact fun _ hx => lift (hpath hx)
  have hadj (i : Fin 3) {y : Fin G.n} (hy : y ∈ T) :
      ∃ x ∈ C i, G.graph.Adj x y := by
    have hy' : y ∈ G.boundary (C i) := (hC i).2.1.symm ▸ hy
    exact ((donor_boundary_mem G (C i) y).1 hy').2
  have hreach (i : Fin 3) :
      ∀ x ∈ B i, Within G.graph (fun z => z ∈ B i) (r (j i)) x := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxC | hxD
    · exact hroot i x hxC
    · obtain ⟨y, hy, e⟩ := hadj i (hD hxD)
      exact .step (hroot i y hy) e hx
  refine ⟨B, ?_, ?_, ?_⟩
  · intro i
    have hri : r (j i) ∈ C i := ((hC i).1 _).2 (.refl (hr (j i)))
    refine ⟨⟨r (j i), Finset.mem_union.mpr (Or.inl hri), hr (j i)⟩, ?_, ?_, ?_⟩
    · intro x hxT
      constructor
      · intro hx
        rcases Finset.mem_union.mp hx with hxi | hxi
        · exact False.elim ((hpath hxi).finish hxT)
        · exact hxi
      · exact fun hxi => Finset.mem_union.mpr (Or.inr hxi)
    · intro u hu v hv
      exact (hreach i u hu).reverse.trans (hreach i v hv)
    · intro x p hx
      rcases Finset.mem_union.mp hx with hxi | hxi
      · exact (hC i).2.2 (p.trans (hpath hxi).reverse)
      · exact p.finish (hD hxi)
  · intro i l hil
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    rcases Finset.mem_union.mp hx with hxi | hxi <;>
      rcases Finset.mem_union.mp hx' with hxl | hxl
    · exact hsep (j i) (j l) (fun e => hil (hj e))
        ((hpath hxi).trans (hpath hxl).reverse)
    · exact (hpath hxi).finish (hD hxl)
    · exact (hpath hxl).finish (hD hxi)
    · exact Finset.disjoint_left.mp (hdisj i l hil) hxi hxl
  · intro i l _
    obtain ⟨y, hy⟩ := hne l
    obtain ⟨x, hx, e⟩ := hadj i (hD hy)
    exact ⟨x, Finset.mem_union.mpr (Or.inl hx), y, Finset.mem_union.mpr (Or.inr hy), e⟩
private theorem induce_connected_of_donor_paths {V : Type} (H : SimpleGraph V)
    (S : Set V) (hne : S.Nonempty)
    (hpath : ∀ x ∈ S, ∀ y ∈ S, Within H (fun z => z ∈ S) x y) :
    (H.induce S).Connected := by
  have lift : ∀ {x y : V}, Within H (fun z => z ∈ S) x y →
      ∀ (hx : x ∈ S) (hy : y ∈ S), (H.induce S).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y p
    induction p with
    | refl _ =>
        intro hx hy
        exact ⟨.nil⟩
    | step q e hz ih =>
        intro hx hy
        obtain ⟨w⟩ := ih hx q.finish
        have e' : (H.induce S).Adj ⟨_, q.finish⟩ ⟨_, hy⟩ := e
        exact ⟨w.append (.cons e' .nil)⟩
  have hp : (H.induce S).Preconnected := by
    intro x y
    exact lift (hpath _ x.property _ y.property) x.property y.property
  obtain ⟨x, hx⟩ := hne
  letI : Nonempty S := ⟨⟨x, hx⟩⟩
  first
  | exact ⟨hp⟩
  | exact hp
  | exact ⟨hp, inferInstance⟩
private theorem three_bag_quotient {V : Type} [Fintype V] (H : SimpleGraph V)
    (B : Fin 3 → Finset V)
    (hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hpath : ∀ i, ∀ x ∈ B i, ∀ y ∈ B i, Within H (fun z => z ∈ B i) x y)
    (hproper : ∃ x ∈ B 0, ∃ y ∈ B 0, x ≠ y) :
    ∃ (W : Type) (hW : Fintype W) (p : V → W),
      @Fintype.card W hW < Fintype.card V ∧
      (∀ x y, p x = p y ↔ x = y ∨ ∃ i, x ∈ B i ∧ y ∈ B i) ∧
      (∀ w : W, (H.induce (p ⁻¹' {w})).Connected) := by
  classical
  let R (x y : V) : Prop := x = y ∨ ∃ i, x ∈ B i ∧ y ∈ B i
  let s : Setoid V := {
    r := R
    iseqv := by
      refine ⟨fun x => Or.inl rfl, ?_, ?_⟩
      · intro x y h
        rcases h with h | ⟨i, hx, hy⟩
        · exact Or.inl h.symm
        · exact Or.inr ⟨i, hy, hx⟩
      · intro x y z hxy hyz
        rcases hxy with he | ⟨i, hx, hy⟩
        · subst y
          exact hyz
        rcases hyz with he | ⟨j, hy', hz⟩
        · subst z
          exact Or.inr ⟨i, hx, hy⟩
        have he : i = j := by
          by_contra h
          exact Finset.disjoint_left.mp (hdisj i j h) hy hy'
        rw [← he] at hz
        exact Or.inr ⟨i, hx, hz⟩ }
  let W := Quotient s
  let p : V → W := Quotient.mk s
  have hsurj : Function.Surjective p := by
    intro w
    refine Quotient.inductionOn w ?_
    intro v
    exact ⟨v, rfl⟩
  letI : Finite W := Finite.of_surjective p hsurj
  letI : Fintype W := Fintype.ofFinite W
  have heq (x y : V) : p x = p y ↔ x = y ∨ ∃ i, x ∈ B i ∧ y ∈ B i := by
    constructor
    · exact Quotient.exact
    · intro h
      exact @Quotient.sound V s x y h
  have hn : ¬ Function.Injective p := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hproper
    exact fun hi => hxy (hi ((heq x y).2 (Or.inr ⟨0, hx, hy⟩)))
  have hcard : Fintype.card W < Fintype.card V := by
    first
    | exact Fintype.card_lt_of_surjective_not_injective p hsurj hn
    | let q : W → V := fun w => Classical.choose (hsurj w)
      have hq (w : W) : p (q w) = w := Classical.choose_spec (hsurj w)
      apply Fintype.card_lt_of_injective_not_surjective q
      · intro u v huv
        exact (hq u).symm.trans ((congrArg p huv).trans (hq v))
      · intro hqs
        apply hn
        intro x y hxy
        obtain ⟨u, hu⟩ := hqs x
        obtain ⟨v, hv⟩ := hqs y
        have huv : u = v := (hq u).symm.trans
          ((congrArg p hu).trans (hxy.trans ((congrArg p hv).symm.trans (hq v))))
        exact hu.symm.trans ((congrArg q huv).trans hv)
  refine ⟨W, inferInstance, p, hcard, heq, ?_⟩
  intro w
  obtain ⟨v, hv⟩ := hsurj w
  refine induce_connected_of_donor_paths H (p ⁻¹' {w}) ⟨v, hv⟩ ?_
  intro x hx y hy
  have hx' : p x = w := hx
  have hy' : p y = w := hy
  rcases (heq x y).1 (hx'.trans hy'.symm) with hxy | ⟨i, hxi, hyi⟩
  · subst y
    exact .refl hx
  · apply (hpath i x hxi y hyi).mono
    intro z hz
    exact ((heq z x).2 (Or.inr ⟨i, hz, hxi⟩)).trans hx'
private theorem four_component_three_class_colour
    (G : Graph) (T : Finset (Fin G.n)) (D : Fin 3 → Finset (Fin G.n))
    (r : Fin 4 → Fin G.n) (hc : KConnected 7 G) (hT : T.card = 7)
    (hr : ∀ i, r i ∉ T)
    (hsep : ∀ i j, i ≠ j → ¬ Within G.graph (fun z => z ∉ T) (r i) (r j))
    (hD : ∀ i, (D i).Nonempty ∧ G.graph.IsIndepSet (↑(D i) : Set (Fin G.n)))
    (hdisj : ∀ i j, i ≠ j → Disjoint (D i) (D j))
    (hcover : ∀ x, x ∈ T ↔ ∃ i, x ∈ D i)
    (hminor : ∀ (W : Type) [Fintype W] (p : Fin G.n → W),
      Fintype.card W < Fintype.card (Fin G.n) →
      (∀ w : W, (G.graph.induce (p ⁻¹' {w})).Connected) →
      ∃ c : W → Fin 6, ∀ x y, G.graph.Adj x y → p x ≠ p y → c (p x) ≠ c (p y)) :
    G.graph.Colorable 6 := by
  classical
  let cls (x : Fin G.n) : Fin 3 :=
    if hx : x ∈ T then Classical.choose ((hcover x).1 hx) else 0
  have hcls (x : Fin G.n) (hx : x ∈ T) : x ∈ D (cls x) := by
    simpa only [cls, dif_pos hx] using Classical.choose_spec ((hcover x).1 hx)
  let b (x : Fin G.n) : Fin 6 := ⟨(cls x).val, (cls x).isLt.trans (by decide)⟩
  have hb (x y : Fin G.n) : b x = b y ↔ cls x = cls y := by
    constructor
    · intro h
      have hv : (b x).val = (b y).val := congrArg (fun t : Fin 6 => t.val) h
      exact Fin.ext hv
    · intro h
      have hv : (cls x).val = (cls y).val := congrArg (fun t : Fin 3 => t.val) h
      exact Fin.ext hv
  have hstable (i : Fin 3) {x y : Fin G.n} (hx : x ∈ D i) (hy : y ∈ D i) :
      ¬ G.graph.Adj x y := by
    intro e
    first
    | exact (hD i).2 hx hy e.ne e
    | exact (hD i).2 hx hy e
  apply PaperFour.AllGlue.component_glue G T b
  · intro x hx y hy e he
    have h := hcls y hy
    rw [← (hb x y).1 he] at h
    exact hstable (cls x) (hcls x hx) h e
  · intro a _
    obtain ⟨B, hB, hBdisj, hcross⟩ :=
      three_donor_bags G T D r hc hT hr hsep (fun i => (hD i).1) hdisj hcover a
    have hproper : ∃ x ∈ B 0, ∃ y ∈ B 0, x ≠ y := by
      obtain ⟨x, hx, hxT⟩ := (hB 0).1
      obtain ⟨y, hy⟩ := (hD 0).1
      have hyT := (hcover y).2 ⟨0, hy⟩
      exact ⟨x, hx, y, ((hB 0).2.1 y hyT).2 hy, fun e => hxT (e.symm ▸ hyT)⟩
    obtain ⟨W, hW, p, hcard, hp, hfib⟩ :=
      three_bag_quotient G.graph B hBdisj (fun i => (hB i).2.2.1) hproper
    obtain ⟨c, hcolor⟩ := @hminor W hW p hcard hfib
    have in_bag {x : Fin G.n} (hx : x ∈ T) : x ∈ B (cls x) :=
      ((hB (cls x)).2.1 x hx).2 (hcls x hx)
    have same_bag {i : Fin 3} {x y : Fin G.n} (hx : x ∈ B i) (hy : y ∈ B i) :
        p x = p y := (hp x y).2 (Or.inr ⟨i, hx, hy⟩)
    have unique_bag {i j : Fin 3} {x : Fin G.n} (hi : x ∈ B i) (hj : x ∈ B j) :
        i = j := by
      by_contra h
      exact Finset.disjoint_left.mp (hBdisj i j h) hi hj
    have diff_bag {i j : Fin 3} {x y : Fin G.n} (hij : i ≠ j)
        (hx : x ∈ B i) (hy : y ∈ B j) : p x ≠ p y := by
      intro h
      rcases (hp x y).1 h with e | ⟨l, hxl, hyl⟩
      · exact hij (unique_bag (e ▸ hx) hy)
      · exact hij ((unique_bag hx hxl).trans (unique_bag hyl hy))
    have retained_mem_T {x : Fin G.n} {i : Fin 3}
        (hx : x ∈ T ∨ Within G.graph (fun z => z ∉ T) a x) (hxi : x ∈ B i) :
        x ∈ T := by
      rcases hx with hxT | hxP
      · exact hxT
      · exact False.elim ((hB i).2.2.2 x hxP hxi)
    refine ⟨fun x => c (p x), ?_, ?_⟩
    · intro x hx y hy e
      apply hcolor x y e
      intro he
      rcases (hp x y).1 he with hxy | ⟨i, hxi, hyi⟩
      · exact e.ne hxy
      · have hxT := retained_mem_T hx hxi
        have hyT := retained_mem_T hy hyi
        exact hstable i (((hB i).2.1 x hxT).1 hxi) (((hB i).2.1 y hyT).1 hyi) e
    · intro x hx y hy
      change c (p x) = c (p y) ↔ b x = b y
      rw [hb x y]
      constructor
      · intro he
        by_contra hne
        obtain ⟨u, hu, v, hv, e⟩ := hcross (cls x) (cls y) hne
        apply hcolor u v e (diff_bag hne hu hv)
        rw [same_bag hu (in_bag hx), same_bag hv (in_bag hy)]
        exact he
      · intro he
        have hy' := in_bag hy
        rw [← he] at hy'
        exact congrArg c (same_bag (in_bag hx) hy')
private theorem donor_quotient_colour {V W : Type} [Fintype V] [Fintype W]
    (H : SimpleGraph V) (hcrit : Paper2.MinorMinimalNonSixColourable H)
    (p : V → W) (hcard : Fintype.card W < Fintype.card V)
    (hf : ∀ w : W, (H.induce (p ⁻¹' {w})).Connected) :
    ∃ c : W → Fin 6, ∀ x y, H.Adj x y → p x ≠ p y → c (p x) ≠ c (p y) := by
  classical
  let n := Fintype.card W
  let equiv : W ≃ Fin n := Fintype.equivFin W
  let q (x : V) : Fin n := equiv (p x)
  let Q : SimpleGraph (Fin n) :=
    { Adj := fun u v => u ≠ v ∧ ∃ x y, q x = u ∧ q y = v ∧ H.Adj x y
      symm := by
        constructor
        intro u v h
        obtain ⟨hne, x, y, hx, hy, e⟩ := h
        exact ⟨hne.symm, y, x, hy, hx, e.symm⟩
      loopless := by
        constructor
        intro u h
        exact h.1 rfl }
  let P (w : Fin n) : Set V := q ⁻¹' {w}
  have hconn (w : Fin n) : (H.induce (P w)).Connected := by
    have hP : P w = p ⁻¹' {equiv.symm w} := by
      ext x
      change equiv (p x) = w ↔ p x = equiv.symm w
      constructor
      · intro h
        exact equiv.injective (h.trans (equiv.apply_symm_apply w).symm)
      · intro h
        exact (congrArg equiv h).trans (equiv.apply_symm_apply w)
    rw [hP]
    exact hf (equiv.symm w)
  have hne (w : Fin n) : (P w).Nonempty := by
    obtain ⟨x⟩ := (hconn w).nonempty
    exact ⟨x, x.property⟩
  have hd : Pairwise (fun u v => Disjoint (P u) (P v)) := by
    intro u v huv
    rw [Set.disjoint_left]
    intro x hx hy
    have hx' : q x = u := hx
    have hy' : q x = v := hy
    exact huv (hx'.symm.trans hy')
  have he {u v : Fin n} (e : Q.Adj u v) :
      ∃ x ∈ P u, ∃ y ∈ P v, H.Adj x y := by
    obtain ⟨_, x, y, hx, hy, hxy⟩ := e
    exact ⟨x, hx, y, hy, hxy⟩
  have he' {u v : Fin n} (e : Q.Adj u v) :
      ∃ x y, x ∈ P u ∧ y ∈ P v ∧ H.Adj x y := by
    obtain ⟨x, hx, y, hy, hxy⟩ := he e
    exact ⟨x, y, hx, hy, hxy⟩
  have hno : IsEmpty (Q ≃g H) := by
    constructor
    intro e
    have heq : n = Fintype.card V := by
      simpa only [Fintype.card_fin] using Fintype.card_congr e.toEquiv
    have hlt : n < Fintype.card V := hcard
    exact (Nat.ne_of_lt hlt) heq
  have hcol : Q.Colorable 6 := by
    apply hcrit.2 Q
    all_goals
      repeat' first
      | assumption
      | exact P
      | exact hconn
      | exact hne
      | exact hd
      | exact @he
      | exact @he'
      | constructor
    all_goals
      first
      | solve_by_elim
      | intro u v e
        obtain ⟨x, hx, y, hy, hxy⟩ := he e
        aesop
      | exact?
  obtain ⟨c⟩ := hcol
  refine ⟨fun w => c (equiv w), ?_⟩
  intro x y e hxy
  have edge : Q.Adj (q x) (q y) := ⟨fun h => hxy (equiv.injective h), x, y, rfl, rfl, e⟩
  first
  | exact c.valid edge
  | exact c.map_rel edge
theorem four_component_three_class_glue : ∀ (G : Graph) (T : Finset (Fin G.n)) (D : Fin 3 → Finset (Fin G.n)) (r : Fin 4 → Fin G.n), SevenColour.CriticalAt 6 G → KConnected 7 G → T.card = 7 → (∀ i, r i ∉ T) → (∀ i j, i ≠ j → ¬ Within G.graph (fun z => z ∉ T) (r i) (r j)) → (∀ i, (D i).Nonempty ∧ G.graph.IsIndepSet (↑(D i) : Set (Fin G.n))) → (∀ i j, i ≠ j → Disjoint (D i) (D j)) → (∀ x, x ∈ T ↔ ∃ i, x ∈ D i) → False := by
  intro G T D r hcrit hc hT hr hsep hD hdisj hcover
  have hp : Paper2.MinorMinimalNonSixColourable G.graph := by
    first
    | exact hcrit
    | simpa only [SevenColour.CriticalAt, Paper2.MinorMinimalNonSixColourable] using hcrit
    | apply (C21.Graph.critical_iff_paper2 G).1
      first
      | exact hcrit
      | simpa only [SevenColour.CriticalAt, C21.Graph.Critical] using hcrit
      | exact?
    | exact?
  apply hp.1
  refine four_component_three_class_colour G T D r hc hT hr hsep hD hdisj hcover ?_
  intro W hW p hcard hf
  exact @donor_quotient_colour (Fin G.n) W inferInstance hW G.graph hp p hcard hf

end PaperFour.FourComponentThreeClassGlue

#print axioms PaperFour.FourComponentThreeClassGlue.four_component_three_class_glue
