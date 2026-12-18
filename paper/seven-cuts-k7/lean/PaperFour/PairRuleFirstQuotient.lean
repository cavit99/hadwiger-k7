import PaperFour.FixedContract
import PaperFour.Glue
import PaperFour.IntervalSwap
import PaperFour.TripleDominate

namespace PaperFour.PairRuleFirstQuotient
open C21 C21.Graph Finset
open scoped Classical
def firstQuotientSetoid (G : Graph) (R S : Finset (Fin G.n))
    (hRS : Disjoint R S) : Setoid (Fin G.n) where
  r x y := x = y ∨ (x ∈ R ∧ y ∈ R) ∨ Within G.graph (fun v => v ∈ S) x y
  iseqv := by
    refine ⟨fun _ => Or.inl rfl, ?_, ?_⟩
    · intro x y h
      rcases h with e | ⟨hx, hy⟩ | p
      · exact Or.inl e.symm
      · exact Or.inr (Or.inl ⟨hy, hx⟩)
      · exact Or.inr (Or.inr p.reverse)
    · intro x y z hxy hyz
      rcases hxy with e | ⟨hx, hy⟩ | p
      · subst y
        exact hyz
      · rcases hyz with e | ⟨_, hz⟩ | q
        · subst z
          exact Or.inr (Or.inl ⟨hx, hy⟩)
        · exact Or.inr (Or.inl ⟨hx, hz⟩)
        · exact (Finset.disjoint_left.mp hRS hy q.start).elim
      · rcases hyz with e | ⟨hy, _⟩ | q
        · subst z
          exact Or.inr (Or.inr p)
        · exact (Finset.disjoint_left.mp hRS hy p.finish).elim
        · exact Or.inr (Or.inr (p.trans q))

def firstQuotientMap (G : Graph) (R S : Finset (Fin G.n)) (hRS : Disjoint R S) :
    Fin G.n → Quotient (firstQuotientSetoid G R S hRS) :=
  Quotient.mk _

theorem firstQuotientMap_eq_iff (G : Graph) (R S : Finset (Fin G.n))
    (hRS : Disjoint R S) (x y : Fin G.n) :
    firstQuotientMap G R S hRS x = firstQuotientMap G R S hRS y ↔
      x = y ∨ (x ∈ R ∧ y ∈ R) ∨ Within G.graph (fun v => v ∈ S) x y := by
  constructor
  · intro h
    exact Quotient.exact h
  · intro h
    exact Quotient.sound h

theorem firstQuotientMap_surjective (G : Graph) (R S : Finset (Fin G.n))
    (hRS : Disjoint R S) : Function.Surjective (firstQuotientMap G R S hRS) := by
  intro w
  refine Quotient.inductionOn w ?_
  intro x
  exact ⟨x, rfl⟩

private theorem firstQuotient_reachable {V : Type} {H : SimpleGraph V}
    {P : V → Prop} {Q : Set V} {x y : V} (p : Within H P x y)
    (hQ : ∀ v, P v → v ∈ Q) :
    ∀ (hx : x ∈ Q) (hy : y ∈ Q),
      (SimpleGraph.induce Q H).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  induction p with
  | refl _ =>
      intro hx hy
      exact ⟨.nil⟩
  | step q adj hz ih =>
      intro hx hy
      have hm := hQ _ q.finish
      have he : (SimpleGraph.induce Q H).Adj ⟨_, hm⟩ ⟨_, hy⟩ := adj
      exact (ih hx hm).trans ⟨.cons he .nil⟩

private theorem firstQuotient_saturate {V : Type} {H : SimpleGraph V}
    {P : V → Prop} {x y : V} (p : Within H P x y) :
    Within H (fun v => P v ∧ Within H P x v) x y := by
  induction p with
  | refl hx => exact .refl ⟨hx, .refl hx⟩
  | step q adj hz ih => exact .step ih adj ⟨hz, .step q adj hz⟩

theorem firstQuotientMap_connected (G : Graph) (R S : Finset (Fin G.n))
    (hRS : Disjoint R S)
    (hR : ∀ x ∈ R, ∀ y ∈ R, Within G.graph (fun v => v ∈ R) x y)
    (w : Quotient (firstQuotientSetoid G R S hRS)) :
    (SimpleGraph.induce (firstQuotientMap G R S hRS ⁻¹' {w}) G.graph).Connected := by
  let Q : Set (Fin G.n) := firstQuotientMap G R S hRS ⁻¹' {w}
  obtain ⟨a, ha⟩ := firstQuotientMap_surjective G R S hRS w
  letI : Nonempty Q := ⟨⟨a, ha⟩⟩
  have hp : (SimpleGraph.induce Q G.graph).Preconnected := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    have hxw : firstQuotientMap G R S hRS x = w := hx
    have hyw : firstQuotientMap G R S hRS y = w := hy
    rcases (firstQuotientMap_eq_iff G R S hRS x y).mp
        (hxw.trans hyw.symm) with e | ⟨hxR, hyR⟩ | p
    · subst y
      exact ⟨.nil⟩
    · refine firstQuotient_reachable (hR x hxR y hyR) ?_ hx hy
      intro v hv
      change firstQuotientMap G R S hRS v = w
      exact ((firstQuotientMap_eq_iff G R S hRS v x).mpr
        (Or.inr (Or.inl ⟨hv, hxR⟩))).trans hxw
    · refine firstQuotient_reachable (firstQuotient_saturate p) ?_ hx hy
      intro v hv
      change firstQuotientMap G R S hRS v = w
      exact ((firstQuotientMap_eq_iff G R S hRS v x).mpr
        (Or.inr (Or.inr hv.2.reverse))).trans hxw
  change (SimpleGraph.induce Q G.graph).Connected
  exact ⟨hp⟩
theorem firstQuotientMap_card_lt (G : Graph) (R S : Finset (Fin G.n))
    (hRS : Disjoint R S) {p q : Fin G.n} (hp : p ∈ R) (hq : q ∈ R)
    (hpq : p ≠ q) :
    Nat.card (Quotient (firstQuotientSetoid G R S hRS)) < Nat.card (Fin G.n) := by
  classical
  let m := firstQuotientMap G R S hRS
  have hs : Function.Surjective m := firstQuotientMap_surjective G R S hRS
  have hi : ¬ Function.Injective m := by
    intro h
    exact hpq (h ((firstQuotientMap_eq_iff G R S hRS p q).mpr
      (Or.inr (Or.inl ⟨hp, hq⟩))))
  letI : Fintype (Quotient (firstQuotientSetoid G R S hRS)) :=
    Fintype.ofSurjective m hs
  have hlt : Fintype.card (Quotient (firstQuotientSetoid G R S hRS)) <
      Fintype.card (Fin G.n) := by
    first
    | exact Fintype.card_lt_of_surjective_not_injective m hs hi
    | exact?
  simpa only [Nat.card_eq_fintype_card] using hlt

theorem firstQuotientMap_adj (G : Graph) (R S : Finset (Fin G.n))
    (hRS : Disjoint R S) {x y : Fin G.n} (hxy : G.graph.Adj x y)
    (hR : ¬ (x ∈ R ∧ y ∈ R)) (hS : ¬ Within G.graph (fun v => v ∈ S) x y) :
    (Paper2.TreeContraction.quotientGraph G.graph (firstQuotientMap G R S hRS)).Adj
      (firstQuotientMap G R S hRS x) (firstQuotientMap G R S hRS y) := by
  apply Paper2.TreeContraction.quotientGraph_adj hxy
  intro he
  rcases (firstQuotientMap_eq_iff G R S hRS x y).mp he with e | hr | hs
  · subst y
    simpa using hxy
  · exact hR hr
  · exact hS hs

theorem firstQuotient_colour_pullback (G : Graph) (R S : Finset (Fin G.n))
    (hRS : Disjoint R S)
    (hcol : (Paper2.TreeContraction.quotientGraph G.graph
      (firstQuotientMap G R S hRS)).Colorable 6) :
    ∃ b : Fin G.n → Fin 6,
      (∀ x ∈ R, ∀ y ∈ R, b x = b y) ∧
      (∀ x y, Within G.graph (fun v => v ∈ S) x y → b x = b y) ∧
      (∀ x y, G.graph.Adj x y → ¬ (x ∈ R ∧ y ∈ R) →
        ¬ Within G.graph (fun v => v ∈ S) x y → b x ≠ b y) := by
  obtain ⟨c⟩ := hcol
  refine ⟨fun x => c (firstQuotientMap G R S hRS x), ?_, ?_, ?_⟩
  · intro x hx y hy
    exact congrArg (fun w => c w) ((firstQuotientMap_eq_iff G R S hRS x y).mpr
      (Or.inr (Or.inl ⟨hx, hy⟩)))
  · intro x y h
    exact congrArg (fun w => c w) ((firstQuotientMap_eq_iff G R S hRS x y).mpr
      (Or.inr (Or.inr h)))
  · intro x y hxy hR hS
    have he := firstQuotientMap_adj G R S hRS hxy hR hS
    first | exact c.valid he | exact c.map_rel he

theorem firstQuotient_contact (G : Graph) (D R L : Finset (Fin G.n))
    {u p : Fin G.n} (hu : u ∈ D \ (R ∪ L)) (hp : p ∈ R)
    (hpath : Within G.graph (fun v => v ∈ D \ L) u p) :
    ∃ x, Within G.graph (fun v => v ∈ D \ (R ∪ L)) u x ∧
      ∃ r ∈ R, G.graph.Adj x r := by
  let S := D \ (R ∪ L)
  let Hit := fun a : Fin G.n =>
    ∃ x, Within G.graph (fun v => v ∈ S) a x ∧ ∃ r ∈ R, G.graph.Adj x r
  have extend {a x y : Fin G.n}
      (h : Within G.graph (fun v => v ∈ S) a x ∨ Hit a)
      (e : G.graph.Adj x y) (hy : y ∈ D \ L) :
      Within G.graph (fun v => v ∈ S) a y ∨ Hit a := by
    rcases h with h | h
    · by_cases hyR : y ∈ R
      · exact Or.inr ⟨x, h, y, hyR, e⟩
      · have hy' := Finset.mem_sdiff.mp hy
        exact Or.inl (.step h e (Finset.mem_sdiff.mpr
          ⟨hy'.1, by simp [hyR, hy'.2]⟩))
    · exact Or.inr h
  have aux {a b : Fin G.n} (h : Within G.graph (fun v => v ∈ D \ L) a b) :
      a ∈ S → Within G.graph (fun v => v ∈ S) a b ∨ Hit a := by
    induction h with
    | refl _ => exact fun ha => Or.inl (.refl ha)
    | step q adj hv ih => exact fun ha => extend (ih ha) adj hv
  rcases aux hpath hu with h | h
  · exact ((Finset.mem_sdiff.mp h.finish).2 (Finset.mem_union.mpr (Or.inl hp))).elim
  · exact h
theorem firstQuotient_glue (G : Graph) (A B U W S : Finset (Fin G.n))
    (g b : Fin G.n → Fin 6)
    (hsep : G.Separated A B)
    (hg : ∀ x ∉ B, ∀ y ∉ B, G.graph.Adj x y → g x ≠ g y)
    (hb : ∀ x ∉ A, ∀ y ∉ A, G.graph.Adj x y → b x ≠ b y)
    (hcover : ∀ x, x ∉ A → x ∉ B → x ∈ U ∨ x ∈ W)
    (hUS : U ⊆ S) (hWS : Disjoint W S)
    (hgU : ∀ x ∈ U, g x = 0)
    (hgW : ∀ x ∈ W, g x ≠ 0 ∧ g x ≠ 5)
    (hpart : ∀ x ∈ W, ∀ y ∈ W, b x = b y ↔ g x = g y)
    (hflat : ∀ x y, Within G.graph (fun v => v ∈ S) x y → b x = b y)
    (hboundary : ∀ x ∈ S, ∀ y ∉ S, y ∉ B → G.graph.Adj x y →
      g y ≠ 0 ∧ g y ≠ 5 ∧ ∀ w ∈ W, b x = b w → g y ≠ g w)
    (hsmall : ((U.image b) \ (W.image b)).card ≤ 2) :
    G.graph.Colorable 6 := by
  classical
  let X := U.image b \ W.image b
  let a : Fin 6 := if h : X.Nonempty then h.choose else 0
  let Has := fun i : Fin 6 => ∃ w ∈ W, b w = i
  let rho (i : Fin 6) : Fin 6 :=
    if h : Has i then g h.choose else if i = a then 0 else 5
  have hrW (w) (hw : w ∈ W) : rho (b w) = g w := by
    have h : Has (b w) := ⟨w, hw, rfl⟩
    simp only [rho, dif_pos h]
    exact (hpart h.choose h.choose_spec.1 w hw).mp h.choose_spec.2
  have hrNo {i} (h : ¬ Has i) : rho i = if i = a then 0 else 5 := by
    exact dif_neg h
  have hrFresh {i} (h : ¬ Has i) : rho i = 0 ∨ rho i = 5 := by
    rw [hrNo h]
    by_cases e : i = a
    · exact Or.inl (if_pos e)
    · exact Or.inr (if_neg e)
  have hmix {i j} (hi : Has i) (hj : ¬ Has j) : rho i ≠ rho j := by
    obtain ⟨w, hw, ew⟩ := hi
    rw [← ew, hrW w hw]
    rcases hrFresh hj with e | e
    · rw [e]
      exact (hgW w hw).1
    · rw [e]
      exact (hgW w hw).2
  have hX {i} (hi : i ∈ (U ∪ W).image b) (hn : ¬ Has i) : i ∈ X := by
    obtain ⟨v, hv, ev⟩ := Finset.mem_image.mp hi
    refine Finset.mem_sdiff.mpr ⟨?_, fun h => hn (Finset.mem_image.mp h)⟩
    rcases Finset.mem_union.mp hv with h | h
    · exact Finset.mem_image.mpr ⟨v, h, ev⟩
    · exact (hn ⟨v, h, ev⟩).elim
  have h05 : (0 : Fin 6) ≠ 5 := by decide
  have hinj : ∀ i ∈ (U ∪ W).image b, ∀ j ∈ (U ∪ W).image b,
      rho i = rho j → i = j := by
    intro i hi j hj e
    by_cases hiw : Has i <;> by_cases hjw : Has j
    · obtain ⟨v, hv, ev⟩ := hiw
      obtain ⟨w, hw, ew⟩ := hjw
      rw [← ev, hrW v hv, ← ew, hrW w hw] at e
      exact ev.symm.trans (((hpart v hv w hw).mpr e).trans ew)
    · exact (hmix hiw hjw e).elim
    · exact (hmix hjw hiw e.symm).elim
    · have hiX := hX hi hiw
      have hjX := hX hj hjw
      have hn : X.Nonempty := ⟨i, hiX⟩
      have haX : a ∈ X := by
        simpa only [a, dif_pos hn] using hn.choose_spec
      rw [hrNo hiw, hrNo hjw] at e
      by_cases ei : i = a
      · by_cases ej : j = a
        · exact ei.trans ej.symm
        · exact (h05 (by simpa only [if_pos ei, if_neg ej] using e)).elim
      · have ej : j ≠ a := by
          intro ej
          apply h05
          simpa only [if_neg ei, if_pos ej] using e.symm
        by_contra en
        have hs : ({i, j, a} : Finset (Fin 6)) ⊆ X := by
          intro v hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl
          · exact hiX
          · exact hjX
          · exact haX
        have hc : ({i, j, a} : Finset (Fin 6)).card = 3 := by
          simp [Finset.card_insert_of_notMem, en, ei, ej]
        have hle := Finset.card_le_card hs
        change X.card ≤ 2 at hsmall
        omega
  let d (x : Fin G.n) : Fin 6 :=
    if x ∈ S then Equiv.swap 0 (rho (b x)) (g x) else g x
  have hcross : ∀ x ∈ S, x ∉ B → ∀ y ∉ S, y ∉ B →
      G.graph.Adj x y → d x ≠ d y := by
    intro x hx hxB y hy hyB hxy
    obtain ⟨h0, h5, hw⟩ := hboundary x hx y hy hyB hxy
    have hne : g y ≠ rho (b x) := by
      by_cases h : Has (b x)
      · simp only [rho, dif_pos h]
        exact hw h.choose h.choose_spec.1 h.choose_spec.2.symm
      · rcases hrFresh h with e | e
        · rw [e]
          exact h0
        · rw [e]
          exact h5
    have hfix := Equiv.swap_apply_of_ne_of_ne h0 hne
    intro e
    apply hg x hxB y hyB hxy
    apply (Equiv.swap 0 (rho (b x))).injective
    simpa only [d, if_pos hx, if_neg hy, hfix] using e
  have hd : ∀ x ∉ B, ∀ y ∉ B, G.graph.Adj x y → d x ≠ d y := by
    intro x hxB y hyB hxy
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · have he := hflat x y ((Within.refl hx).step hxy hy)
      intro e
      apply hg x hxB y hyB hxy
      apply (Equiv.swap 0 (rho (b x))).injective
      simpa only [d, if_pos hx, if_pos hy, he] using e
    · exact hcross x hx hxB y hy hyB hxy
    · exact (hcross y hy hyB x hx hxB hxy.symm).symm
    · simpa only [d, if_neg hx, if_neg hy] using hg x hxB y hyB hxy
  have hdT (x) (hx : x ∈ U ∨ x ∈ W) : d x = rho (b x) := by
    rcases hx with hx | hx
    · simp [d, hUS hx, hgU x hx]
    · simpa only [d, if_neg (Finset.disjoint_left.mp hWS hx)] using (hrW x hx).symm
  apply PaperFour.Glue.partition_glue G 6 A B d b hsep hd hb
  intro x hxA hxB y hyA hyB
  have hx := hcover x hxA hxB
  have hy := hcover y hyA hyB
  rw [hdT x hx, hdT y hy]
  exact ⟨hinj (b x) (Finset.mem_image.mpr ⟨x, Finset.mem_union.mpr hx, rfl⟩)
    (b y) (Finset.mem_image.mpr ⟨y, Finset.mem_union.mpr hy, rfl⟩), congrArg rho⟩
private theorem firstQuotient_palette (i j c v : Fin 6)
    (hi : i ∈ ({1, 2, 3} : Finset (Fin 6)))
    (hj : j ∈ ({1, 2, 3} : Finset (Fin 6))) (hij : i < j)
    (hc : c ∈ ({1, 2, 3} : Finset (Fin 6)))
    (hv : v = 1 ∨ v = 4 ∨ v = Equiv.swap i j 1 ∨ v = Equiv.swap i j 4) :
    let m := fun k : Fin 6 => if k = j then i else k
    m c ≠ 0 ∧ m c ≠ 5 ∧ v ≠ 0 ∧ v ≠ 5 ∧ (v = m c → m c = m 1) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj hc
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
  all_goals try (exfalso; revert hij; decide)
  all_goals
    rcases hc with rfl | rfl | rfl <;>
      rcases hv with e | e | e | e <;> rw [e] <;> decide

theorem firstQuotient_normalize
    (G : Graph) (D U R W : Finset (Fin G.n)) (p q z t : Fin G.n)
    (f b : Fin G.n → Fin 6)
    (hW : W = {p, q, z, t}) (hUD : U ⊆ D) (hRD : R ⊆ D) (hWD : W ⊆ D)
    (hf : ∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → f x ≠ f y)
    (hfU : ∀ x ∈ U, f x = 0) (hfR : ∀ x ∈ R, f x = 1 ∨ f x = 4)
    (hfp : f p = 1) (hfq : f q = 1) (hfz : f z = 2) (hft : f t = 3)
    (hbPQ : b p = b q)
    (hbW : ∀ x ∈ W, ∀ y ∈ W, G.graph.Adj x y → b x ≠ b y)
    (hedge : ∃ x ∈ W, ∃ y ∈ W, G.graph.Adj x y)
    (hrule : let K : Finset (Fin 6) := {1, 2, 3}
      ∀ i ∈ K, ∀ j ∈ K, i < j →
        (∀ x ∈ W, ∀ y ∈ W, f x = i → f y = j → ¬ G.graph.Adj x y) →
        ∃ g : Fin G.n → Fin 6,
          (∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → g x ≠ g y) ∧
          (∀ x ∈ D, g x = f x ∨ g x = Equiv.swap i j (f x)) ∧
          (∀ x ∈ W, f x = i ∨ f x = j → g x = i)) :
    ∃ g : Fin G.n → Fin 6,
      (∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → g x ≠ g y) ∧
      (∀ x ∈ U, g x = 0) ∧
      (∀ x ∈ W, g x ≠ 0 ∧ g x ≠ 5) ∧
      (∀ x ∈ W, ∀ y ∈ W, b x = b y ↔ g x = g y) ∧
      (∀ r ∈ R, g r ≠ 0 ∧ g r ≠ 5 ∧ ∀ w ∈ W, g r = g w → b w = b p) := by
  classical
  let K : Finset (Fin 6) := {1, 2, 3}
  let beta (c : Fin 6) := if c = 1 then b p else if c = 2 then b z else b t
  have n12 : (1 : Fin 6) ≠ 2 := by decide
  have n13 : (1 : Fin 6) ≠ 3 := by decide
  have n23 : (2 : Fin 6) ≠ 3 := by decide
  have hpW : p ∈ W := by simp [hW]
  have hcases (w) (hw : w ∈ W) : w = p ∨ w = q ∨ w = z ∨ w = t := by
    simpa only [hW, Finset.mem_insert, Finset.mem_singleton] using hw
  have hfW (w) (hw : w ∈ W) : f w ∈ K := by
    rcases hcases w hw with e | e | e | e <;> simp [e, hfp, hfq, hfz, hft, K]
  have hbeta (w) (hw : w ∈ W) : b w = beta (f w) := by
    rcases hcases w hw with e | e | e | e <;>
      simp [e, beta, hfp, hfq, hfz, hft, hbPQ, n12.symm, n13.symm, n23.symm]
  have hnot : ¬ (b p = b z ∧ b p = b t) := by
    rintro ⟨hz, ht⟩
    have heq (w) (hw : w ∈ W) : b w = b p := by
      rcases hcases w hw with e | e | e | e
      · exact congrArg b e
      · exact (congrArg b e).trans hbPQ.symm
      · exact (congrArg b e).trans hz.symm
      · exact (congrArg b e).trans ht.symm
    obtain ⟨x, hx, y, hy, hxy⟩ := hedge
    exact hbW x hx y hy hxy ((heq x hx).trans (heq y hy).symm)
  have parts (g : Fin G.n → Fin 6) (m : Fin 6 → Fin 6)
      (hm : ∀ w ∈ W, g w = m (f w))
      (hc : ∀ c ∈ K, ∀ d ∈ K, beta c = beta d ↔ m c = m d) :
      ∀ x ∈ W, ∀ y ∈ W, b x = b y ↔ g x = g y := by
    intro x hx y hy
    rw [hbeta x hx, hbeta y hy, hm x hx, hm y hy]
    exact hc _ (hfW x hx) _ (hfW y hy)
  let Good := fun g : Fin G.n → Fin 6 =>
    (∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → g x ≠ g y) ∧
    (∀ x ∈ U, g x = 0) ∧ (∀ x ∈ W, g x ≠ 0 ∧ g x ≠ 5) ∧
    (∀ x ∈ W, ∀ y ∈ W, b x = b y ↔ g x = g y) ∧
    (∀ r ∈ R, g r ≠ 0 ∧ g r ≠ 5 ∧ ∀ w ∈ W, g r = g w → b w = b p)
  change ∃ g, Good g
  have merge (i j : Fin 6) (hi : i ∈ K) (hj : j ∈ K) (hij : i < j)
      (hm : ∀ c ∈ K, ∀ d ∈ K, beta c = beta d ↔
        (if c = j then i else c) = (if d = j then i else d)) :
      ∃ g, Good g := by
    have hn := ne_of_lt hij
    have hijb : beta i = beta j := (hm i hi j hj).mpr (by simp [hn])
    obtain ⟨g, hg, hchange, hmerge⟩ := hrule i hi j hj hij (by
      intro x hx y hy ex ey hxy
      apply hbW x hx y hy hxy
      rw [hbeta x hx, hbeta y hy, ex, ey]
      exact hijb)
    let m := fun c : Fin 6 => if c = j then i else c
    have hmg (w) (hw : w ∈ W) : g w = m (f w) := by
      by_cases h : f w = i ∨ f w = j
      · rw [hmerge w hw h]
        rcases h with e | e <;> simp [m, e, hn]
      · have hni : f w ≠ i := fun e => h (Or.inl e)
        have hnj : f w ≠ j := fun e => h (Or.inr e)
        rcases hchange w (hWD hw) with e | e
        · simpa only [m, if_neg hnj] using e
        · simpa only [m, if_neg hnj, Equiv.swap_apply_of_ne_of_ne hni hnj] using e
    have hpart := parts g m hmg hm
    have h0K : (0 : Fin 6) ∉ K := by decide
    have h0i : (0 : Fin 6) ≠ i := fun e => h0K (e.symm ▸ hi)
    have h0j : (0 : Fin 6) ≠ j := fun e => h0K (e.symm ▸ hj)
    refine ⟨g, hg, ?_, ?_, hpart, ?_⟩
    · intro u hu
      rcases hchange u (hUD hu) with e | e
      · exact e.trans (hfU u hu)
      · simpa only [hfU u hu, Equiv.swap_apply_of_ne_of_ne h0i h0j] using e
    · intro w hw
      rw [hmg w hw]
      have h := firstQuotient_palette i j (f w) 1 hi hj hij (hfW w hw) (Or.inl rfl)
      exact ⟨h.1, h.2.1⟩
    · intro r hr
      have hv : g r = 1 ∨ g r = 4 ∨ g r = Equiv.swap i j 1 ∨
          g r = Equiv.swap i j 4 := by
        rcases hchange r (hRD hr) with e | e <;> rcases hfR r hr with h | h
        · exact Or.inl (e.trans h)
        · exact Or.inr (Or.inl (e.trans h))
        · exact Or.inr (Or.inr (Or.inl (e.trans (congrArg (Equiv.swap i j) h))))
        · exact Or.inr (Or.inr (Or.inr (e.trans (congrArg (Equiv.swap i j) h))))
      have hvp := firstQuotient_palette i j (f p) (g r) hi hj hij (hfW p hpW) hv
      refine ⟨hvp.2.2.1, hvp.2.2.2.1, ?_⟩
      intro w hw e
      have h := firstQuotient_palette i j (f w) (g r) hi hj hij (hfW w hw) hv
      apply (hpart w hw p hpW).mpr
      rw [hmg w hw, hmg p hpW, hfp]
      exact h.2.2.2.2 (e.trans (hmg w hw))
  by_cases epz : b p = b z
  · have npt : b p ≠ b t := fun e => hnot ⟨epz, e⟩
    have ntp : b t ≠ b p := fun e => npt e.symm
    apply merge 1 2 (by decide) (by decide) (by decide)
    intro c hc d hd
    simp only [K, Finset.mem_insert, Finset.mem_singleton] at hc hd
    rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;>
      simp [beta, ← epz, npt, ntp, n12, n12.symm, n13.symm, n23.symm]
  · have ezp : b z ≠ b p := fun e => epz e.symm
    by_cases ept : b p = b t
    · apply merge 1 3 (by decide) (by decide) (by decide)
      intro c hc d hd
      simp only [K, Finset.mem_insert, Finset.mem_singleton] at hc hd
      rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;>
        simp [beta, ← ept, epz, ezp, n12.symm, n13, n13.symm, n23, n23.symm]
    · have etp : b t ≠ b p := fun e => ept e.symm
      by_cases ezt : b z = b t
      · apply merge 2 3 (by decide) (by decide) (by decide)
        intro c hc d hd
        simp only [K, Finset.mem_insert, Finset.mem_singleton] at hc hd
        rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;>
          simp [beta, ← ezt, epz, ezp, n12.symm, n13, n13.symm, n23, n23.symm]
      · have etz : b t ≠ b z := fun e => ezt e.symm
        have hc : ∀ c ∈ K, ∀ d ∈ K, beta c = beta d ↔ c = d := by
          intro c hc d hd
          simp only [K, Finset.mem_insert, Finset.mem_singleton] at hc hd
          rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;>
            simp [beta, epz, ezp, ept, etp, ezt, etz,
              n12, n12.symm, n13, n13.symm, n23, n23.symm]
        have hp := parts f id (fun _ _ => rfl) hc
        have hav (c : Fin 6) (hc : c ∈ K) : c ≠ 0 ∧ c ≠ 5 ∧ c ≠ 4 := by
          simp only [K, Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with rfl | rfl | rfl <;> decide
        refine ⟨f, hf, hfU, fun w hw => ⟨(hav _ (hfW w hw)).1, (hav _ (hfW w hw)).2.1⟩,
          hp, ?_⟩
        intro r hr
        have hr' := hfR r hr
        have ha : f r ≠ 0 ∧ f r ≠ 5 := by
          rcases hr' with e | e <;> rw [e] <;> decide
        refine ⟨ha.1, ha.2, ?_⟩
        intro w hw e
        rcases hr' with h | h
        · exact (hp w hw p hpW).mpr (e.symm.trans (h.trans hfp.symm))
        · exact ((hav _ (hfW w hw)).2.2 (e.symm.trans h)).elim
theorem firstQuotient_critical_colours (G : Graph) (R S : Finset (Fin G.n))
    (hRS : Disjoint R S) (hcrit : SevenColour.CriticalAt 6 G)
    (hR : ∀ x ∈ R, ∀ y ∈ R, Within G.graph (fun v => v ∈ R) x y)
    {p q : Fin G.n} (hp : p ∈ R) (hq : q ∈ R) (hpq : p ≠ q) :
    ¬ G.graph.Colorable 6 ∧
      (Paper2.TreeContraction.quotientGraph G.graph
        (firstQuotientMap G R S hRS)).Colorable 6 := by
  classical
  let V := Quotient (firstQuotientSetoid G R S hRS)
  let m : Fin G.n → V := firstQuotientMap G R S hRS
  let H : SimpleGraph V := Paper2.TreeContraction.quotientGraph G.graph m
  let F (v : V) : Set (Fin G.n) := m ⁻¹' {v}
  have hs : Function.Surjective m := firstQuotientMap_surjective G R S hRS
  letI : Fintype V := Fintype.ofSurjective m hs
  have hn (v : V) : (F v).Nonempty := by
    obtain ⟨x, hx⟩ := hs v
    exact ⟨x, hx⟩
  have hpath {i : V} {x y : Fin G.n} (hx : x ∈ F i) (hy : y ∈ F i) :
      Within G.graph (fun v => v ∈ F i) x y := by
    have ex : m x = i := hx
    have ey : m y = i := hy
    rcases (firstQuotientMap_eq_iff G R S hRS x y).mp
        (ex.trans ey.symm) with e | ⟨hxR, hyR⟩ | h
    · subst y
      exact .refl hx
    · refine (hR x hxR y hyR).mono ?_
      intro v hv
      change m v = i
      exact ((firstQuotientMap_eq_iff G R S hRS v x).mpr
        (Or.inr (Or.inl ⟨hv, hxR⟩))).trans ex
    · refine (firstQuotient_saturate h).mono ?_
      intro v hv
      change m v = i
      exact ((firstQuotientMap_eq_iff G R S hRS v x).mpr
        (Or.inr (Or.inr hv.2.reverse))).trans ex
  have hpathC {P : Fin G.n → Prop} {x y : Fin G.n}
      (h : Within G.graph P x y) : C21.Within G.graph P x y := by
    induction h with
    | refl hx => exact .refl hx
    | step q adj hz ih => exact .step ih adj hz
  have ha : ∀ v w, H.Adj v w → ∃ x ∈ F v, ∃ y ∈ F w, G.graph.Adj x y := by
    intro v w h
    change (Paper2.TreeContraction.quotientGraph G.graph m).Adj v w at h
    change ∃ x, m x = v ∧ ∃ y, m y = w ∧ G.graph.Adj x y
    simp only [Paper2.TreeContraction.quotientGraph] at h
    aesop
  let e := Fintype.equivFin V
  let J : C21.Graph := ⟨Fintype.card V, SimpleGraph.comap e.symm H⟩
  have hm : IsMinor J.graph G.graph := by
    unfold IsMinor
    refine ⟨⟨fun i => F (e.symm i), ?_, ?_, ?_, ?_⟩⟩
    · intro i
      exact hn (e.symm i)
    · intro i j x hx hy
      apply e.symm.injective
      exact (show m x = e.symm i from hx).symm.trans
        (show m x = e.symm j from hy)
    · intro i x y hx hy
      first | exact hpath hx hy | exact hpathC (hpath hx hy)
    · intro i j hij
      obtain ⟨x, hx, y, hy, he⟩ := ha (e.symm i) (e.symm j) hij
      first
      | exact ⟨x, hx, y, hy, he⟩
      | exact ⟨x, y, hx, hy, he⟩
      | aesop
  have hlt : Nat.card V < Nat.card (Fin G.n) :=
    firstQuotientMap_card_lt G R S hRS hp hq hpq
  have hfin : J.n < G.n := by
    change Fintype.card V < G.n
    simpa [Nat.card_eq_fintype_card] using hlt
  have hproper : J.ProperMinor G := by
    first
    | exact?
    | unfold C21.Graph.ProperMinor
      first
      | exact ⟨hm, hfin⟩
      | exact ⟨hm, Or.inl hfin⟩
      | exact ⟨hfin, hm⟩
      | exact ⟨Or.inl hfin, hm⟩
      | exact ⟨hm, ne_of_lt hfin⟩
      | exact ⟨hm, Or.inl (ne_of_lt hfin)⟩
      | refine ⟨hm, ?_⟩
        intro h
        obtain ⟨a⟩ := h
        have he := Fintype.card_congr a.toEquiv
        simp only [Fintype.card_fin] at he
        omega
      | aesop
  obtain ⟨h0, hc⟩ := hcrit
  refine ⟨h0, ?_⟩
  obtain ⟨c⟩ := hc J hproper
  refine ⟨⟨fun x => c (e x), ?_⟩⟩
  intro x y hxy
  have h : J.graph.Adj (e x) (e y) := by
    change H.Adj (e.symm (e x)) (e.symm (e y))
    simpa only [Equiv.symm_apply_apply] using hxy
  first | exact c.valid h | exact c.map_rel h
theorem pair_rule_first_quotient : ∀ (G : Graph) (A B T U R : Finset (Fin G.n)) (p q z t : Fin G.n) (f : Fin G.n → Fin 6), let D := A ∪ T; let W : Finset (Fin G.n) := {p,q,z,t}; let K : Finset (Fin 6) := {1,2,3}; let proper := fun (E : Finset (Fin G.n)) (d : Fin G.n → Fin 6) => ∀ x ∈ E ∪ T, ∀ y ∈ E ∪ T, G.graph.Adj x y → d x ≠ d y; let C := fun u => (D \ (R ∪ {z,t})).filter (fun x => Within G.graph (fun w => w ∈ D \ (R ∪ {z,t})) u x); SevenColour.CriticalAt 6 G → G.Separated A B → (∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B) → [p,q,z,t].Nodup → T = U ∪ W → Disjoint U W → U.card = 3 → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3) → proper A f → (∀ u ∈ U, f u = 0) → f p = 1 → f q = 1 → f z = 2 → f t = 3 → R ⊆ D → R ∩ T = {p,q} → (∀ x ∈ R, ∀ y ∈ R, Within G.graph (fun w => w ∈ R) x y) → (∀ x ∈ R, f x = 1 ∨ f x = 4) → (∀ u ∈ U, Within G.graph (fun w => w ∈ D \ {z,t}) u p) → (∀ i ∈ K, ∀ j ∈ K, i < j → (∀ x ∈ W, ∀ y ∈ W, f x = i → f y = j → ¬ G.graph.Adj x y) → ∃ g : Fin G.n → Fin 6, proper A g ∧ (∀ x ∈ D, g x = f x ∨ g x = Equiv.swap i j (f x)) ∧ (∀ x ∈ W, f x = i ∨ f x = j → g x = i)) → (U.image C).card = 3 ∧ ∃ b : Fin G.n → Fin 6, proper B b ∧ b p = b q ∧ Set.InjOn b (↑U : Set (Fin G.n)) ∧ Disjoint (U.image b) (W.image b) := by
  classical
  intro G A B T U R p q z t f D W K proper C
  intro hcrit hsep hT hnod hsplit hUW hcard hα hf hfU hfp hfq hfz hft
    hRD hRT hR hfR hreach hrule
  let L : Finset (Fin G.n) := {z, t}
  let S := D \ (R ∪ L)
  have hpq : p ≠ q := by intro e; subst q; simp at hnod
  have hpz : p ≠ z := by intro e; subst z; simp at hnod
  have hpt : p ≠ t := by intro e; subst t; simp at hnod
  have hqz : q ≠ z := by intro e; subst z; simp at hnod
  have hqt : q ≠ t := by intro e; subst t; simp at hnod
  have hzt : z ≠ t := by intro e; subst t; simp at hnod
  have hUT : U ⊆ T := by
    rw [hsplit]
    exact Finset.subset_union_left
  have hWT : W ⊆ T := by
    rw [hsplit]
    exact Finset.subset_union_right
  have hTD : T ⊆ D := Finset.subset_union_right
  have hUD : U ⊆ D := fun _ h => hTD (hUT h)
  have hWD : W ⊆ D := fun _ h => hTD (hWT h)
  have hpR : p ∈ R := by
    have h : p ∈ R ∩ T := by rw [hRT]; simp
    exact (Finset.mem_inter.mp h).1
  have hqR : q ∈ R := by
    have h : q ∈ R ∩ T := by rw [hRT]; simp
    exact (Finset.mem_inter.mp h).1
  have hpair {x} (hxR : x ∈ R) (hxT : x ∈ T) : x = p ∨ x = q := by
    have h := Finset.mem_inter.mpr ⟨hxR, hxT⟩
    rw [hRT] at h
    simpa only [Finset.mem_insert, Finset.mem_singleton] using h
  have hLW : L ⊆ W := by
    intro x hx
    simp only [L, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with e | e <;> simp [e, W]
  have hUS : U ⊆ S := by
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨hUD hx, ?_⟩
    intro h
    apply Finset.disjoint_left.mp hUW hx
    rcases Finset.mem_union.mp h with h | h
    · rcases hpair h (hUT hx) with e | e <;> simp [e, W]
    · exact hLW h
  have hWS : Disjoint W S := by
    refine Finset.disjoint_left.mpr ?_
    intro w hw hs
    apply (Finset.mem_sdiff.mp hs).2
    simp only [W, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with e | e | e | e
    · rw [e]
      exact Finset.mem_union.mpr (Or.inl hpR)
    · rw [e]
      exact Finset.mem_union.mpr (Or.inl hqR)
    · rw [e]
      exact Finset.mem_union.mpr (Or.inr (by simp [L]))
    · rw [e]
      exact Finset.mem_union.mpr (Or.inr (by simp [L]))
  have hRS : Disjoint R S := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hs
    exact (Finset.mem_sdiff.mp hs).2 (Finset.mem_union.mpr (Or.inl hx))
  have hD (x) : x ∈ D ↔ x ∉ B := by
    constructor
    · intro hx hxB
      rcases Finset.mem_union.mp hx with hxA | hxT
      · exact Finset.disjoint_left.mp hsep.1 hxA hxB
      · exact ((hT x).mp hxT).2 hxB
    · intro hxB
      by_cases hxA : x ∈ A
      · exact Finset.mem_union.mpr (Or.inl hxA)
      · exact Finset.mem_union.mpr (Or.inr ((hT x).mpr ⟨hxA, hxB⟩))
  have hcover (x) (hxA : x ∉ A) (hxB : x ∉ B) : x ∈ U ∨ x ∈ W := by
    have hxT := (hT x).mpr ⟨hxA, hxB⟩
    rw [hsplit] at hxT
    exact Finset.mem_union.mp hxT
  have hxT_of_D {x} (hx : x ∈ D) (hxA : x ∉ A) : x ∈ T :=
    (Finset.mem_union.mp hx).resolve_left hxA
  have hxU_of_S {x} (hx : x ∈ S) (hxA : x ∉ A) : x ∈ U := by
    have hxT := hxT_of_D (Finset.mem_sdiff.mp hx).1 hxA
    rw [hsplit] at hxT
    exact (Finset.mem_union.mp hxT).resolve_right
      (fun hw => Finset.disjoint_left.mp hWS hw hx)
  have hedge : ∃ x ∈ W, ∃ y ∈ W, G.graph.Adj x y := by
    by_contra hn
    have hi : G.graph.IsIndepSet (↑W : Set (Fin G.n)) := by
      intro x hx y hy _ hxy
      exact hn ⟨x, hx, y, hy, hxy⟩
    have hc := hα W hWT hi
    have hwcard : W.card = 4 := by
      simp [W, Finset.card_insert_of_notMem, hpq, hpz, hpt, hqz, hqt, hzt]
    omega
  obtain ⟨hncol, hqcol⟩ := firstQuotient_critical_colours G R S hRS hcrit hR hpR hqR hpq
  obtain ⟨b, hbR, hflat, hbedge⟩ := firstQuotient_colour_pullback G R S hRS hqcol
  have hbPQ := hbR p hpR q hqR
  have hf_one {x} (hx : x ∈ R) (hxA : x ∉ A) : f x = 1 := by
    rcases hpair hx (hxT_of_D (hRD hx) hxA) with e | e
    · exact (congrArg f e).trans hfp
    · exact (congrArg f e).trans hfq
  have hb : ∀ x ∉ A, ∀ y ∉ A, G.graph.Adj x y → b x ≠ b y := by
    intro x hxA y hyA hxy
    apply hbedge x y hxy
    · rintro ⟨hxR, hyR⟩
      exact hf x (hRD hxR) y (hRD hyR) hxy
        ((hf_one hxR hxA).trans (hf_one hyR hyA).symm)
    · intro h
      exact hf x (Finset.mem_sdiff.mp h.start).1 y (Finset.mem_sdiff.mp h.finish).1 hxy
        ((hfU x (hxU_of_S h.start hxA)).trans (hfU y (hxU_of_S h.finish hyA)).symm)
  have hbW : ∀ x ∈ W, ∀ y ∈ W, G.graph.Adj x y → b x ≠ b y := by
    intro x hx y hy
    exact hb x ((hT x).mp (hWT hx)).1 y ((hT y).mp (hWT hy)).1
  obtain ⟨g, hg, hgU, hgW, hpart, hgR⟩ :=
    firstQuotient_normalize G D U R W p q z t f b rfl hUD hRD hWD
      hf hfU hfR hfp hfq hfz hft hbPQ hbW hedge hrule
  have hgA : ∀ x ∉ B, ∀ y ∉ B, G.graph.Adj x y → g x ≠ g y :=
    fun x hx y hy => hg x ((hD x).mpr hx) y ((hD y).mpr hy)
  have hboundary : ∀ x ∈ S, ∀ y ∉ S, y ∉ B → G.graph.Adj x y →
      g y ≠ 0 ∧ g y ≠ 5 ∧ ∀ w ∈ W, b x = b w → g y ≠ g w := by
    intro x hx y hy hyB hxy
    have hby : b x ≠ b y :=
      hbedge x y hxy (fun h => Finset.disjoint_left.mp hRS h.1 hx)
        (fun h => hy h.finish)
    have hyRL : y ∈ R ∪ L := by
      by_contra h
      exact hy (Finset.mem_sdiff.mpr ⟨(hD y).mpr hyB, h⟩)
    rcases Finset.mem_union.mp hyRL with hyR | hyL
    · obtain ⟨h0, h5, hr⟩ := hgR y hyR
      refine ⟨h0, h5, ?_⟩
      intro w hw e he
      exact hby (e.trans ((hr w hw he).trans (hbR y hyR p hpR).symm))
    · have hyW := hLW hyL
      obtain ⟨h0, h5⟩ := hgW y hyW
      refine ⟨h0, h5, ?_⟩
      intro w hw e he
      exact hby (e.trans ((hpart y hyW w hw).mpr he).symm)
  let X := U.image b \ W.image b
  have hlarge : 3 ≤ X.card := by
    by_contra hn
    have hsmall : X.card ≤ 2 := by omega
    exact hncol (firstQuotient_glue G A B U W S g b hsep hgA hb hcover
      hUS hWS hgU hgW hpart hflat hboundary hsmall)
  have hXsub : X ⊆ U.image b := fun _ hx => (Finset.mem_sdiff.mp hx).1
  have hXle := Finset.card_le_card hXsub
  have hble : (U.image b).card ≤ U.card := Finset.card_image_le
  have hbcard : (U.image b).card = U.card := by omega
  have hXeq : X = U.image b :=
    Finset.eq_of_subset_of_card_le hXsub (by omega)
  have hbinj : Set.InjOn b (↑U : Set (Fin G.n)) :=
    Finset.card_image_iff.mp hbcard
  have hbdis : Disjoint (U.image b) (W.image b) := by
    refine Finset.disjoint_left.mpr ?_
    intro c hc hw
    have hcX : c ∈ X := hXeq.symm ▸ hc
    exact (Finset.mem_sdiff.mp hcX).2 hw
  have hCinj : Set.InjOn C (↑U : Set (Fin G.n)) := by
    intro x hx y hy e
    apply hbinj hx hy
    have hyC : y ∈ C y :=
      Finset.mem_filter.mpr ⟨hUS hy, Within.refl (hUS hy)⟩
    have hyCx : y ∈ C x := by rw [e]; exact hyC
    exact hflat x y (Finset.mem_filter.mp hyCx).2
  refine ⟨(Finset.card_image_iff.mpr hCinj).trans hcard, b, ?_, hbPQ, hbinj, hbdis⟩
  intro x hx y hy
  have hside (v) (hv : v ∈ B ∪ T) : v ∉ A := by
    intro hvA
    rcases Finset.mem_union.mp hv with hvB | hvT
    · exact Finset.disjoint_left.mp hsep.1 hvA hvB
    · exact ((hT v).mp hvT).1 hvA
  exact hb x (hside x hx) y (hside y hy)

end PaperFour.PairRuleFirstQuotient

#print axioms PaperFour.PairRuleFirstQuotient.pair_rule_first_quotient
