import PaperFour.PairRuleFirstQuotient

/-! The stable-end quotient. The contraction and crossing-edge argument
specialise PairRuleFirstQuotient, retaining the quotient witness even
when P matches z, and requiring only the actual (1,3) reversal. -/
namespace Section6Pilot.StableEnd
open C21 C21.Graph Finset PaperFour.PairRuleFirstQuotient
open scoped Classical
variable {G : Graph} {A B T U R : Finset (Fin G.n)} {p q z t : Fin G.n}
  {f e : Fin G.n → Fin 6}

abbrev Good (G : Graph) (D : Finset (Fin G.n)) (g : Fin G.n → Fin 6) :=
  ∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → g x ≠ g y

structure Frame (G : Graph) (A B T U : Finset (Fin G.n)) (p q z t : Fin G.n)
    (f e : Fin G.n → Fin 6) : Prop where
  crit : SevenColour.CriticalAt 6 G
  sep : G.Separated A B
  cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B
  nd : [p,q,z,t].Nodup
  split : T = U ∪ {p,q,z,t}
  dis : Disjoint U {p,q,z,t}
  card : U.card = 3
  edge : G.graph.Adj z t
  orig : Good G (A ∪ T) f
  zero : ∀ u ∈ U, f u = 0
  fp : f p = 1
  fq : f q = 1
  fz : f z = 2
  ft : f t = 3
  back : Good G (A ∪ T) e
  ep : e p = 1
  eq' : e q = 1
  ez : e z = 2
  et : e t = 1
  rev : ∀ x ∈ A ∪ T, e x = f x ∨ e x = Equiv.swap (1 : Fin 6) 3 (f x)
  reach : ∀ u ∈ U, Within G.graph (fun w => w ∈ (A ∪ T) \ {z,t}) u p

abbrev Conn (G : Graph) (X : Finset (Fin G.n)) :=
  ∀ a ∈ X, ∀ b ∈ X, Within G.graph (fun w => w ∈ X) a b

def ExactEnd (G : Graph) (B T U : Finset (Fin G.n)) (p q z t : Fin G.n)
    (b : Fin G.n → Fin 6) :=
  Good G (B ∪ T) b ∧ b p = b q ∧ b p = b z ∧ b p ≠ b t ∧ ∀ u ∈ U, b u ≠ b p

set_option maxHeartbeats 1500000 in
theorem contract (h : Frame G A B T U p q z t f e)
    (hRD : R ⊆ A ∪ T) (hRT : R ∩ T = {p,q}) (hR : Conn G R) :
    let D := A ∪ T
    let W : Finset (Fin G.n) := {p,q,z,t}
    let S := D \ (R ∪ {z,t})
    ∃ b : Fin G.n → Fin 6, Good G (B ∪ T) b ∧ b p = b q ∧ b z ≠ b t ∧
      (∀ u ∈ U, b u ≠ b p) ∧
      (∀ x y, Within G.graph (fun w => w ∈ S) x y → b x = b y) ∧
      (∀ u ∈ U, ∀ a, Within G.graph (fun w => w ∈ S) u a →
        ∀ s ∈ ({z,t} : Finset (Fin G.n)), b u = b s → ¬ G.graph.Adj a s) ∧
      (b p ≠ b z → ∃ g, Good G D g ∧ g p = 1 ∧ g q = 1 ∧ g z = 2 ∧
        (g = f ∨ g = e) ∧ (∀ x ∈ W, ∀ y ∈ W, b x = b y ↔ g x = g y) ∧
        ((∀ r ∈ R, f r = 1 ∨ f r = 4) →
          Set.InjOn b (↑U : Set (Fin G.n)) ∧ Disjoint (U.image b) (W.image b))) := by
  classical
  intro D W S
  obtain ⟨hcrit,hsep,hT,hnod,hsplit,hUW,hcard,hedge,hf,hfU,hfp,hfq,hfz,hft,
    he,hep,heq,hez,het,hrev,hreach⟩ := h
  let L : Finset (Fin G.n) := {z, t}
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
    · rcases hpair h (hUT hx) with e | e <;> simp [e]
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
      exact Finset.mem_union.mpr (Or.inr (by simp))
    · rw [e]
      exact Finset.mem_union.mpr (Or.inr (by simp))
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
  have hztb := hbW z (by simp [W]) t (by simp [W]) hedge
  have hdiff : ∀ u ∈ U, b u ≠ b p := by
    intro u hu
    obtain ⟨x,hx,r,hr,hxr⟩ := firstQuotient_contact G D R L (hUS hu) hpR (hreach u hu)
    intro hu'
    exact hbedge x r hxr (fun h => disjoint_left.mp hRS h.1 hx.finish)
      (fun h => disjoint_left.mp hRS hr h.finish)
      ((hflat u x hx).symm.trans (hu'.trans (hbR p hpR r hr)))
  refine ⟨b, ?_, hbPQ, hztb, hdiff, hflat, ?_, ?_⟩
  · intro x hx y hy
    have side (a) (ha : a ∈ B ∪ T) : a ∉ A := by
      rcases mem_union.mp ha with h | h
      · exact fun ha => disjoint_left.mp hsep.1 ha h
      · exact ((hT a).mp h).1
    exact hb x (side x hx) y (side y hy)
  · intro u _ a ha s hs hmatch hadj
    exact hbedge a s hadj (fun h => disjoint_left.mp hRS h.1 ha.finish)
      (fun h => disjoint_left.mp hWS (hLW hs) h.finish) ((hflat u a ha).symm.trans hmatch)
  intro hpz'
  have mode : ∃ g, Good G D g ∧ g p = 1 ∧ g q = 1 ∧ g z = 2 ∧
      (g = f ∨ g = e) ∧ (∀ x ∈ W, ∀ y ∈ W, b x = b y ↔ g x = g y) := by
    by_cases hpt' : b p = b t
    · refine ⟨e, he, hep, heq, hez, Or.inr rfl, ?_⟩
      intro x hx y hy
      simp only [W, mem_insert, mem_singleton] at hx hy
      rcases hx with rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl <;>
        simp [← hbPQ, ← hpt', hep, heq, hez, het, hpz', Ne.symm hpz']
    · refine ⟨f, hf, hfp, hfq, hfz, Or.inl rfl, ?_⟩
      intro x hx y hy
      simp only [W, mem_insert, mem_singleton] at hx hy
      rcases hx with rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl <;>
        simp [← hbPQ, hfp, hfq, hfz, hft, hpz', Ne.symm hpz', hpt', Ne.symm hpt',
          hztb, Ne.symm hztb]
  obtain ⟨g,hg,hgp,hgq,hgz,hm,hpart⟩ := mode
  refine ⟨g,hg,hgp,hgq,hgz,hm,hpart,?_⟩
  intro hfR
  have hgU : ∀ u ∈ U, g u = 0 := by
    intro u hu
    rcases hm with rfl|rfl
    · exact hfU u hu
    rcases hrev u (hUD hu) with h|h <;> simp [h, hfU u hu, Equiv.swap_apply_def]
  have hgt : g t = 1 ∨ g t = 3 := by
    rcases hm with h|h
    · exact Or.inr (h ▸ hft)
    · exact Or.inl (h ▸ het)
  have hgW' : ∀ w ∈ W, g w = 1 ∨ g w = 2 ∨ (g w = 3 ∧ g t = 3) := by
    intro w hw
    simp only [W,mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl|rfl|rfl <;> simp [hgp,hgq,hgz] <;> exact hgt.imp_right Or.inr
  have hgW : ∀ w ∈ W, g w ≠ 0 ∧ g w ≠ 5 := by
    intro w hw
    rcases hgW' w hw with h|h|⟨h,_⟩ <;> simp [h]
  have hgR : ∀ r ∈ R, g r ≠ 0 ∧ g r ≠ 5 ∧ ∀ w ∈ W, g r = g w → b w = b p := by
    intro r hr
    have hr' : g r = 1 ∨ g r = 4 ∨ (g r = 3 ∧ g t = 1) := by
      rcases hm with h|h
      · rw [h]; exact (hfR r hr).imp_right Or.inl
      rw [h]
      rcases hrev r (hRD hr) with a|a <;> rcases hfR r hr with c|c <;>
        simp [a,c,het,Equiv.swap_apply_def]
    rcases hr' with h|h|⟨h,ht⟩
    · refine ⟨by simp [h],by simp [h],?_⟩
      intro w hw he'
      exact (hpart w hw p (by simp [W])).mpr (he'.symm.trans (h.trans hgp.symm))
    · refine ⟨by simp [h],by simp [h],?_⟩
      intro w hw he'
      rcases hgW' w hw with a|a|⟨a,_⟩ <;> simp [a,h] at he'
    · refine ⟨by simp [h],by simp [h],?_⟩
      intro w hw he'
      rcases hgW' w hw with a|a|⟨a,h3⟩
      · simp [h,a] at he'
      · simp [h,a] at he'
      · simp [ht] at h3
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
  exact ⟨hbinj,hbdis⟩

#print axioms contract
end Section6Pilot.StableEnd
