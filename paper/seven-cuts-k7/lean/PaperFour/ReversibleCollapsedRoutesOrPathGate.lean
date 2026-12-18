import PaperFour.TransportMenger
import PaperFour.WalkNodup

namespace PaperFour.ReversibleCollapsedRoutesOrPathGate
open C21 C21.Graph Finset
open scoped Classical
private def gateCollapse {V : Type*} [DecidableEq V] (X Y : Finset V)
    (v : V) : Bool ⊕ V :=
  if v ∈ X then Sum.inl true else if v ∈ Y then Sum.inl false else Sum.inr v

private theorem gateCollapse_eq_inr {V : Type*} [DecidableEq V]
    {X Y : Finset V} {v w : V} :
    gateCollapse X Y v = Sum.inr w ↔ v ∉ X ∧ v ∉ Y ∧ v = w := by
  by_cases hx : v ∈ X <;> by_cases hy : v ∈ Y <;> simp [gateCollapse, hx, hy]

private def gateCollapsedGraph {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (S X Y : Finset V) : SimpleGraph (Bool ⊕ V) where
  Adj a b :=
    a ≠ b ∧ ∃ u v, u ∈ S ∧ v ∈ S ∧
      gateCollapse X Y u = a ∧ gateCollapse X Y v = b ∧ G.Adj u v
  symm := by
    constructor
    intro a b h
    rcases h with ⟨hab, u, v, hu, hv, hua, hvb, huv⟩
    exact ⟨Ne.symm hab, v, u, hv, hu, hvb, hua, huv.symm⟩
  loopless := by
    constructor
    intro a h
    exact h.1 rfl
private theorem gateCollapse_project {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (S X Y : Finset V)
    {Q : V → Prop} {P : Bool ⊕ V → Prop}
    (hQ : ∀ v, Q v → v ∈ S ∧ P (gateCollapse X Y v))
    {a b : V} (h : Within G Q a b) :
    Within (gateCollapsedGraph G S X Y) P (gateCollapse X Y a)
      (gateCollapse X Y b) := by
  have advance {u v w : V}
      (p : Within (gateCollapsedGraph G S X Y) P (gateCollapse X Y u)
        (gateCollapse X Y v))
      (e : G.Adj v w) (hv : Q v) (hw : Q w) :
      Within (gateCollapsedGraph G S X Y) P (gateCollapse X Y u)
        (gateCollapse X Y w) := by
    by_cases he : gateCollapse X Y v = gateCollapse X Y w
    · simpa only [he] using p
    · exact .step p ⟨he, v, w, (hQ v hv).1, (hQ w hw).1, rfl, rfl, e⟩
        (hQ w hw).2
  induction h with
  | refl ha => exact .refl (hQ _ ha).2
  | step q adj hz ih => exact advance ih adj q.finish hz

private theorem gateCollapse_transfer_separator {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (S X Y L : Finset V) {y t : V}
    (hLS : L ⊆ S) (hLX : Disjoint L X) (hLY : Disjoint L Y)
    (hXY : Disjoint X Y) (p : Within G (fun v => v ∈ L) y t)
    {c : Bool ⊕ V}
    (hc : ∀ i ∈ (insert (Sum.inr y) {Sum.inl false} : Finset (Bool ⊕ V)),
      ∀ j ∈ (insert (Sum.inr t) {Sum.inl true} : Finset (Bool ⊕ V)),
        ¬ Within (gateCollapsedGraph G S X Y) (fun k => k ≠ c) i j) :
    ∃ w ∈ L, ∀ a ∈ insert y Y, ∀ b ∈ insert t X,
      ¬ Within G (fun v => v ∈ S ∧ v ≠ w) a b := by
  have hmap : ∀ v ∈ L, gateCollapse X Y v = Sum.inr v := by
    intro v hv
    exact gateCollapse_eq_inr.mpr
      ⟨Finset.disjoint_left.mp hLX hv, Finset.disjoint_left.mp hLY hv, rfl⟩
  have hcL : ∃ w ∈ L, c = Sum.inr w := by
    by_contra hn
    have hQ (v : V) (hv : v ∈ L) : v ∈ S ∧ gateCollapse X Y v ≠ c := by
      refine ⟨hLS hv, ?_⟩
      intro he
      exact hn ⟨v, hv, he.symm.trans (hmap v hv)⟩
    have hp := gateCollapse_project G S X Y (P := fun k => k ≠ c) hQ p
    exact hc (Sum.inr y) (by simp) (Sum.inr t) (by simp)
      (by simpa only [hmap y p.start, hmap t p.finish] using hp)
  obtain ⟨w, hw, hcw⟩ := hcL
  refine ⟨w, hw, ?_⟩
  intro a ha b hb hab
  have ha' : gateCollapse X Y a ∈
      (insert (Sum.inr y) {Sum.inl false} : Finset (Bool ⊕ V)) := by
    rcases Finset.mem_insert.mp ha with hay | haY
    · simp [hay, hmap y p.start]
    · have haX : a ∉ X := fun hx => Finset.disjoint_left.mp hXY hx haY
      simp [gateCollapse, haX, haY]
  have hb' : gateCollapse X Y b ∈
      (insert (Sum.inr t) {Sum.inl true} : Finset (Bool ⊕ V)) := by
    rcases Finset.mem_insert.mp hb with hbt | hbX
    · simp [hbt, hmap t p.finish]
    · simp [gateCollapse, hbX]
  apply hc (gateCollapse X Y a) ha' (gateCollapse X Y b) hb'
  refine gateCollapse_project G S X Y (P := fun k => k ≠ c) ?_ hab
  intro v hv
  refine ⟨hv.1, ?_⟩
  intro he
  exact hv.2 (gateCollapse_eq_inr.mp (he.trans hcw)).2.2
private theorem gateCollapse_eq_inl_true {V : Type*} [DecidableEq V]
    {X Y : Finset V} {v : V} :
    gateCollapse X Y v = Sum.inl true ↔ v ∈ X := by
  by_cases hx : v ∈ X <;> by_cases hy : v ∈ Y <;> simp [gateCollapse, hx, hy]

private theorem gateCollapse_eq_inl_false {V : Type*} [DecidableEq V]
    {X Y : Finset V} {v : V} :
    gateCollapse X Y v = Sum.inl false ↔ v ∉ X ∧ v ∈ Y := by
  by_cases hx : v ∈ X <;> by_cases hy : v ∈ Y <;> simp [gateCollapse, hx, hy]

private theorem gateCollapse_lift {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (S X Y : Finset V)
    (hXS : X ⊆ S) (hYS : Y ⊆ S) (hXY : Disjoint X Y)
    (connX : ∀ a ∈ X, ∀ b ∈ X, Within G (fun v => v ∈ X) a b)
    (connY : ∀ a ∈ Y, ∀ b ∈ Y, Within G (fun v => v ∈ Y) a b)
    {P : Bool ⊕ V → Prop} {i j : Bool ⊕ V}
    (p : Within (gateCollapsedGraph G S X Y) P i j) :
    ∀ {u v : V}, u ∈ S → v ∈ S →
      gateCollapse X Y u = i → gateCollapse X Y v = j →
      Within G (fun w => w ∈ S ∧ P (gateCollapse X Y w)) u v := by
  have fiber (k : Bool ⊕ V) (hk : P k) {u v : V}
      (huS : u ∈ S) (hu : gateCollapse X Y u = k)
      (hv : gateCollapse X Y v = k) :
      Within G (fun w => w ∈ S ∧ P (gateCollapse X Y w)) u v := by
    cases k with
    | inl b =>
      cases b with
      | false =>
        refine Within.mono ?_ (connY u (gateCollapse_eq_inl_false.mp hu).2
          v (gateCollapse_eq_inl_false.mp hv).2)
        intro w hw
        have hwX : w ∉ X := fun hx => Finset.disjoint_left.mp hXY hx hw
        exact ⟨hYS hw, by simpa only [gateCollapse_eq_inl_false.mpr ⟨hwX, hw⟩]⟩
      | true =>
        refine Within.mono ?_ (connX u (gateCollapse_eq_inl_true.mp hu)
          v (gateCollapse_eq_inl_true.mp hv))
        intro w hw
        exact ⟨hXS hw, by simpa only [gateCollapse_eq_inl_true.mpr hw]⟩
    | inr z =>
      have huv : u = v :=
        (gateCollapse_eq_inr.mp hu).2.2.trans (gateCollapse_eq_inr.mp hv).2.2.symm
      rw [← huv]
      exact .refl ⟨huS, by simpa only [hu]⟩
  induction p with
  | refl hi =>
    intro u v huS hvS hu hv
    exact fiber _ hi huS hu hv
  | step q adj hj ih =>
    intro u v huS hvS hu hv
    rcases adj with ⟨_, a, b, haS, hbS, ha, hb, hab⟩
    have hfirst := ih huS haS hu ha
    have hlast := fiber _ hj hbS hb hv
    have hbP : P (gateCollapse X Y b) := by simpa only [hb]
    exact (hfirst.step hab ⟨hbS, hbP⟩).trans hlast
private noncomputable def gateReach {V : Type*} [Fintype V]
    (G : SimpleGraph V) (P : V → Prop) (a : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => Within G P a v)

private theorem mem_gateReach {V : Type*} [Fintype V]
    {G : SimpleGraph V} {P : V → Prop} {a v : V} :
    v ∈ gateReach G P a ↔ Within G P a v := by
  classical
  simp [gateReach]

private theorem gateReach_connected {V : Type*} [Fintype V]
    (G : SimpleGraph V) (P : V → Prop) (a : V) :
    ∀ u ∈ gateReach G P a, ∀ v ∈ gateReach G P a,
      Within G (fun w => w ∈ gateReach G P a) u v := by
  have strengthen {v : V} (p : Within G P a v) :
      Within G (fun w => w ∈ gateReach G P a) a v := by
    induction p with
    | refl ha => exact .refl (mem_gateReach.mpr (.refl ha))
    | step q adj hz ih =>
      exact .step ih adj (mem_gateReach.mpr (.step q adj hz))
  intro u hu v hv
  exact (strengthen (mem_gateReach.mp hu)).reverse.trans
    (strengthen (mem_gateReach.mp hv))

private theorem gateWithin_before {V : Type*} {G : SimpleGraph V}
    {P : V → Prop} {a c : V} (ha : a ≠ c) (p : Within G P a c) :
    ∃ u, Within G (fun w => P w ∧ w ≠ c) a u ∧ G.Adj u c := by
  classical
  have advance {x z : V} (e : G.Adj x z) (hz : P z)
      (q : Within G (fun w => P w ∧ w ≠ c) a x) :
      Within G (fun w => P w ∧ w ≠ c) a z ∨
        ∃ u, Within G (fun w => P w ∧ w ≠ c) a u ∧ G.Adj u c := by
    by_cases hzc : z = c
    · exact Or.inr ⟨x, q, by simpa only [hzc] using e⟩
    · exact Or.inl (.step q e ⟨hz, hzc⟩)
  have split {b : V} (q : Within G P a b) :
      Within G (fun w => P w ∧ w ≠ c) a b ∨
        ∃ u, Within G (fun w => P w ∧ w ≠ c) a u ∧ G.Adj u c := by
    induction q with
    | refl h => exact Or.inl (.refl ⟨h, ha⟩)
    | step q adj hz ih =>
      rcases ih with h | h
      · exact advance adj hz h
      · exact Or.inr h
  rcases split p with h | h
  · exact (h.finish.2 rfl).elim
  · exact h
private theorem gateReach_region {V : Type*} [Fintype V]
    {G : SimpleGraph V} {P : V → Prop} {r v : V} (p : Within G P r v) :
    ∃ F : Finset V, r ∈ F ∧ v ∈ F ∧ (∀ w ∈ F, P w) ∧
      (∀ a ∈ F, ∀ b ∈ F, Within G (fun w => w ∈ F) a b) := by
  refine ⟨gateReach G P r, mem_gateReach.mpr (.refl p.start), mem_gateReach.mpr p,
    ?_, gateReach_connected G P r⟩
  intro w hw
  exact (mem_gateReach.mp hw).finish

private theorem gateCollapse_cross_region {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S X Y : Finset V)
    (hXS : X ⊆ S) (hYS : Y ⊆ S) (hXY : Disjoint X Y)
    (connX : ∀ a ∈ X, ∀ b ∈ X, Within G (fun w => w ∈ X) a b)
    (connY : ∀ a ∈ Y, ∀ b ∈ Y, Within G (fun w => w ∈ Y) a b)
    {P : Bool ⊕ V → Prop} {r : V} {b : Bool}
    (hrS : r ∈ S) (hr : gateCollapse X Y r = Sum.inr r)
    (hother : ¬ P (Sum.inl (!b)))
    (p : Within (gateCollapsedGraph G S X Y) P (Sum.inr r) (Sum.inl b)) :
    ∃ F : Finset V, r ∈ F ∧ F ⊆ S \ (X ∪ Y) ∧
      (∀ w ∈ F, P (gateCollapse X Y w)) ∧
      (∀ a ∈ F, ∀ d ∈ F, Within G (fun w => w ∈ F) a d) ∧
      ∃ a ∈ F, ∃ v, gateCollapse X Y v = Sum.inl b ∧ G.Adj a v := by
  obtain ⟨c, q, edge⟩ := gateWithin_before (by simp) p
  rcases edge with ⟨_, u, v, huS, _, hu, hv, huv⟩
  have lift : Within G
      (fun w => w ∈ S ∧ (P (gateCollapse X Y w) ∧ gateCollapse X Y w ≠ Sum.inl b))
      r u :=
    gateCollapse_lift G S X Y hXS hYS hXY connX connY q hrS huS hr hu
  obtain ⟨F, hrF, huF, hF, hcF⟩ := gateReach_region lift
  refine ⟨F, hrF, ?_, fun w hw => (hF w hw).2.1, hcF, u, huF, v, hv, huv⟩
  intro w hw
  obtain ⟨hwS, hwP, hwb⟩ := hF w hw
  refine Finset.mem_sdiff.mpr ⟨hwS, ?_⟩
  intro hmem
  rcases Finset.mem_union.mp hmem with hwX | hwY
  · have he : gateCollapse X Y w = Sum.inl true := gateCollapse_eq_inl_true.mpr hwX
    cases b with
    | false => exact hother (he ▸ hwP)
    | true => exact hwb he
  · have hwX : w ∉ X := fun hx => Finset.disjoint_left.mp hXY hx hwY
    have he : gateCollapse X Y w = Sum.inl false :=
      gateCollapse_eq_inl_false.mpr ⟨hwX, hwY⟩
    cases b with
    | false => exact hwb he
    | true => exact hother (he ▸ hwP)
private theorem gateCollapse_transfer_pair {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S X Y : Finset V) {y t : V}
    (hXS : X ⊆ S) (hYS : Y ⊆ S) (hXY : Disjoint X Y)
    (connX : ∀ a ∈ X, ∀ b ∈ X, Within G (fun w => w ∈ X) a b)
    (connY : ∀ a ∈ Y, ∀ b ∈ Y, Within G (fun w => w ∈ Y) a b)
    (hX : X.Nonempty) (hY : Y.Nonempty)
    (hyS : y ∈ S) (htS : t ∈ S)
    (hy : gateCollapse X Y y = Sum.inr y) (ht : gateCollapse X Y t = Sum.inr t)
    {P Q : Bool ⊕ V → Prop} (hPQ : ∀ v, P v → Q v → False)
    (hpair :
      (Within (gateCollapsedGraph G S X Y) P (Sum.inr y) (Sum.inr t) ∧
        Within (gateCollapsedGraph G S X Y) Q (Sum.inl false) (Sum.inl true)) ∨
      (Within (gateCollapsedGraph G S X Y) P (Sum.inr y) (Sum.inl true) ∧
        Within (gateCollapsedGraph G S X Y) Q (Sum.inl false) (Sum.inr t))) :
    ∃ F K : Finset V, Disjoint F K ∧
      (∀ a ∈ F, ∀ b ∈ F, Within G (fun w => w ∈ F) a b) ∧
      (∀ a ∈ K, ∀ b ∈ K, Within G (fun w => w ∈ K) a b) ∧
      ((F ⊆ S \ (X ∪ Y) ∧ y ∈ F ∧ t ∈ F ∧ K ⊆ S ∧
        (K ∩ X).Nonempty ∧ (K ∩ Y).Nonempty) ∨
      (F ⊆ S \ (X ∪ Y) ∧ K ⊆ S \ (X ∪ Y) ∧ y ∈ F ∧ t ∈ K ∧
        (∃ a ∈ F, ∃ b ∈ X, G.Adj a b) ∧ (∃ a ∈ K, ∃ b ∈ Y, G.Adj a b))) := by
  have distinct {F K : Finset V}
      (hF : ∀ w ∈ F, P (gateCollapse X Y w))
      (hK : ∀ w ∈ K, Q (gateCollapse X Y w)) : Disjoint F K :=
    Finset.disjoint_left.mpr (fun w hwF hwK => hPQ _ (hF w hwF) (hK w hwK))
  rcases hpair with ⟨p, q⟩ | ⟨p, q⟩
  · obtain ⟨x, hx⟩ := hX
    obtain ⟨z, hz⟩ := hY
    have hzX : z ∉ X := fun h => Finset.disjoint_left.mp hXY h hz
    have p' := gateCollapse_lift G S X Y hXS hYS hXY connX connY p hyS htS hy ht
    have q' := gateCollapse_lift G S X Y hXS hYS hXY connX connY q (hYS hz)
      (hXS hx) (gateCollapse_eq_inl_false.mpr ⟨hzX, hz⟩)
      (gateCollapse_eq_inl_true.mpr hx)
    obtain ⟨F, hyF, htF, hF, hcF⟩ := gateReach_region p'
    obtain ⟨K, hzK, hxK, hK, hcK⟩ := gateReach_region q'
    have hd := distinct (fun w hw => (hF w hw).2) (fun w hw => (hK w hw).2)
    have hFout : F ⊆ S \ (X ∪ Y) := by
      intro w hw
      obtain ⟨hwS, hwP⟩ := hF w hw
      refine Finset.mem_sdiff.mpr ⟨hwS, ?_⟩
      intro hw
      rcases Finset.mem_union.mp hw with hwX | hwY
      · rw [gateCollapse_eq_inl_true.mpr hwX] at hwP
        exact hPQ _ hwP q.finish
      · have hwX : w ∉ X := fun h => Finset.disjoint_left.mp hXY h hwY
        rw [gateCollapse_eq_inl_false.mpr ⟨hwX, hwY⟩] at hwP
        exact hPQ _ hwP q.start
    exact ⟨F, K, hd, hcF, hcK, Or.inl
      ⟨hFout, hyF, htF, fun w hw => (hK w hw).1,
        ⟨x, Finset.mem_inter.mpr ⟨hxK, hx⟩⟩,
        ⟨z, Finset.mem_inter.mpr ⟨hzK, hz⟩⟩⟩⟩
  · have hpOther : ¬ P (Sum.inl false) := fun h => hPQ _ h q.start
    have hqOther : ¬ Q (Sum.inl true) := fun h => hPQ _ p.finish h
    obtain ⟨F, hyF, hFout, hF, hcF, a, ha, x, hx, hax⟩ :=
      gateCollapse_cross_region G S X Y hXS hYS hXY connX connY hyS hy hpOther p
    obtain ⟨K, htK, hKout, hK, hcK, b, hb, z, hz, hbz⟩ :=
      gateCollapse_cross_region G S X Y hXS hYS hXY connX connY htS ht hqOther q.reverse
    exact ⟨F, K, distinct hF hK, hcF, hcK, Or.inr
      ⟨hFout, hKout, hyF, htK, ⟨a, ha, x, gateCollapse_eq_inl_true.mp hx, hax⟩,
        ⟨b, hb, z, (gateCollapse_eq_inl_false.mp hz).2, hbz⟩⟩⟩
private theorem gateWithin_exit {V : Type*} {G : SimpleGraph V}
    {P U : V → Prop} {a b : V} (p : Within G P a b) (ha : U a) (hb : ¬ U b) :
    ∃ x z, Within G (fun w => P w ∧ U w) a x ∧ G.Adj x z ∧ P z ∧ ¬ U z := by
  classical
  have advance {x z : V} (e : G.Adj x z) (hz : P z)
      (q : Within G (fun w => P w ∧ U w) a x) :
      Within G (fun w => P w ∧ U w) a z ∨
        ∃ x z, Within G (fun w => P w ∧ U w) a x ∧ G.Adj x z ∧ P z ∧ ¬ U z := by
    by_cases hzU : U z
    · exact Or.inl (.step q e ⟨hz, hzU⟩)
    · exact Or.inr ⟨x, z, q, e, hz, hzU⟩
  have split {v : V} (q : Within G P a v) :
      Within G (fun w => P w ∧ U w) a v ∨
        ∃ x z, Within G (fun w => P w ∧ U w) a x ∧ G.Adj x z ∧ P z ∧ ¬ U z := by
    induction q with
    | refl h => exact Or.inl (.refl ⟨h, ha⟩)
    | step q adj hz ih =>
      rcases ih with h | h
      · exact advance adj hz h
      · exact Or.inr h
  rcases split p with h | h
  · exact (hb h.finish.2).elim
  · exact h

private def gateRestrict {V : Type*} (G : SimpleGraph V) (U : V → Prop) : SimpleGraph V where
  Adj a b := U a ∧ U b ∧ G.Adj a b
  symm := by
    constructor
    intro a b h
    exact ⟨h.2.1, h.1, h.2.2.symm⟩
  loopless := by
    constructor
    intro a h
    exact G.loopless.irrefl a h.2.2

private theorem gateWithin_restrict {V : Type*} {G : SimpleGraph V}
    {P U : V → Prop} {a b : V} (p : Within G (fun w => P w ∧ U w) a b) :
    Within (gateRestrict G U) P a b := by
  induction p with
  | refl h => exact .refl h.1
  | step q adj hz ih => exact .step ih ⟨q.finish.2, hz.2, adj⟩ hz.1

private theorem gateWithin_of_restrict {V : Type*} {G : SimpleGraph V}
    {P U : V → Prop} {a b : V} (ha : U a) (p : Within (gateRestrict G U) P a b) :
    Within G (fun w => P w ∧ U w) a b := by
  induction p with
  | refl h => exact .refl ⟨h, ha⟩
  | step q adj hz ih =>
    rcases adj with ⟨_, hzU, e⟩
    exact .step ih e ⟨hz, hzU⟩

private theorem gateWithin_boundary {V : Type*} {G : SimpleGraph V}
    {A B U : V → Prop} {c x : V}
    (hAU : ∀ a, A a → U a ∨ a = c)
    (hBU : ∀ b, B b → ¬ U b)
    (hcross : ∀ a b, U a → ¬ U b → G.Adj a b → b = c ∨ a = x)
    (hroute : ∀ d, ∃ a b, A a ∧ B b ∧ Within G (fun w => w ≠ d) a b) :
    ∀ d, ∃ a z, A a ∧ (z = c ∨ z = x) ∧
      Within (gateRestrict G (fun v => U v ∨ v = c)) (fun v => v ≠ d) a z := by
  intro d
  obtain ⟨a, b, ha, hb, p⟩ := hroute d
  rcases hAU a ha with haU | hac
  · obtain ⟨u, v, q, e, hv, hvU⟩ := gateWithin_exit p haU (hBU b hb)
    have q' := Within.mono
      (fun w (hw : w ≠ d ∧ U w) => And.intro hw.1 (Or.inl hw.2 : U w ∨ w = c)) q
    rcases hcross u v q.finish.2 hvU e with hvc | hux
    · refine ⟨a, v, ha, Or.inl hvc, gateWithin_restrict ?_⟩
      exact .step q' e ⟨hv, Or.inr hvc⟩
    · exact ⟨a, u, ha, Or.inr hux, gateWithin_restrict q'⟩
  · exact ⟨a, a, ha, Or.inl hac, .refl p.start⟩
private def gatePair {V : Type*} (G : SimpleGraph V) (A B : V → Prop) : Prop :=
  ∃ (a₀ a₁ b₀ b₁ : V) (P Q : V → Prop),
    A a₀ ∧ A a₁ ∧ B b₀ ∧ B b₁ ∧ (∀ v, P v → Q v → False) ∧
      Within G P a₀ b₀ ∧ Within G Q a₁ b₁

private theorem gatePair_order_right {V : Type*} {G : SimpleGraph V}
    {A : V → Prop} {c x : V} (h : gatePair G A (fun v => v = c ∨ v = x)) :
    ∃ (a b : V) (P Q : V → Prop), A a ∧ A b ∧
      (∀ v, P v → Q v → False) ∧ Within G P a c ∧ Within G Q b x := by
  obtain ⟨a, b, u, v, P, Q, ha, hb, hu, hv, hd, p, q⟩ := h
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · rw [hu] at p
    rw [hv] at q
    exact (hd c p.finish q.finish).elim
  · rw [hu] at p
    rw [hv] at q
    exact ⟨a, b, P, Q, ha, hb, hd, p, q⟩
  · rw [hu] at p
    rw [hv] at q
    exact ⟨b, a, Q, P, hb, ha, fun w hwQ hwP => hd w hwP hwQ, q, p⟩
  · rw [hu] at p
    rw [hv] at q
    exact (hd x p.finish q.finish).elim

private theorem gatePair_join {V : Type*} {G : SimpleGraph V}
    {A B U : V → Prop} {c x y : V}
    (hx : U x) (hy : ¬ U y ∧ y ≠ c) (e : G.Adj x y)
    (hl : gatePair (gateRestrict G (fun v => U v ∨ v = c))
      A (fun v => v = c ∨ v = x))
    (hr : gatePair (gateRestrict G (fun v => (¬ U v ∧ v ≠ c) ∨ v = c))
      B (fun v => v = c ∨ v = y)) :
    gatePair G A B := by
  obtain ⟨a₀, a₁, P₀, P₁, ha₀, ha₁, hlD, lc, lx⟩ := gatePair_order_right hl
  obtain ⟨b₀, b₁, Q₀, Q₁, hb₀, hb₁, hrD, rc, ry⟩ := gatePair_order_right hr
  let L := fun v => U v ∨ v = c
  let R := fun v => (¬ U v ∧ v ≠ c) ∨ v = c
  let P := fun v => (P₀ v ∧ L v) ∨ (Q₀ v ∧ R v)
  let Q := fun v => (P₁ v ∧ L v) ∨ (Q₁ v ∧ R v)
  have hoverlap {v : V} (hvL : L v) (hvR : R v) : v = c := by
    rcases hvR with hvR | he
    · rcases hvL with hvL | he
      · exact (hvR.1 hvL).elim
      · exact he
    · exact he
  have hd : ∀ v, P v → Q v → False := by
    intro v hvP hvQ
    rcases hvP with ⟨hp, hl⟩ | ⟨hp, hr⟩
    · rcases hvQ with ⟨hq, _⟩ | ⟨hq, hr⟩
      · exact hlD v hp hq
      · have he := hoverlap hl hr
        exact hrD c rc.finish (he ▸ hq)
    · rcases hvQ with ⟨hq, hl⟩ | ⟨hq, _⟩
      · have he := hoverlap hl hr
        exact hlD c lc.finish (he ▸ hq)
      · exact hrD v hp hq
  have p₀ : Within G P a₀ c :=
    Within.mono (fun _ h => Or.inl h)
      (gateWithin_of_restrict (G := G) (U := L) (Or.inr rfl) lc.reverse).reverse
  have q₀ : Within G P c b₀ :=
    Within.mono (fun _ h => Or.inr h)
      (gateWithin_of_restrict (G := G) (U := R) (Or.inr rfl) rc.reverse)
  have p₁ : Within G Q a₁ x :=
    Within.mono (fun _ h => Or.inl h)
      (gateWithin_of_restrict (G := G) (U := L) (Or.inl hx) lx.reverse).reverse
  have q₁ : Within G Q y b₁ :=
    Within.mono (fun _ h => Or.inr h)
      (gateWithin_of_restrict (G := G) (U := R) (Or.inl hy) ry.reverse)
  exact ⟨a₀, a₁, b₀, b₁, P, Q, ha₀, ha₁, hb₀, hb₁, hd, p₀.trans q₀,
    (p₁.step e q₁.start).trans q₁⟩
private def gateDeleteEdge {V : Type*} (G : SimpleGraph V) (x y : V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ ¬ (a = x ∧ b = y) ∧ ¬ (a = y ∧ b = x)
  symm := by
    constructor
    intro a b h
    exact ⟨h.1.symm, fun he => h.2.2 ⟨he.2, he.1⟩, fun he => h.2.1 ⟨he.2, he.1⟩⟩
  loopless := by
    constructor
    intro a h
    exact G.loopless.irrefl a h.1

private theorem gateWithin_subgraph {V : Type*} {G H : SimpleGraph V}
    (hle : ∀ a b, H.Adj a b → G.Adj a b)
    {P : V → Prop} {a b : V} (p : Within H P a b) : Within G P a b := by
  induction p with
  | refl h => exact .refl h
  | step q adj hz ih => exact .step ih (hle _ _ adj) hz

private noncomputable def gateEdges {V : Type*} [Fintype V]
    (G : SimpleGraph V) : Finset (V × V) := by
  classical
  exact Finset.univ.filter (fun p => G.Adj p.1 p.2)

private theorem mem_gateEdges {V : Type*} [Fintype V]
    {G : SimpleGraph V} {a b : V} : (a, b) ∈ gateEdges G ↔ G.Adj a b := by
  classical
  simp [gateEdges]

private theorem gateEdges_lt {V : Type*} [Fintype V]
    {G H : SimpleGraph V} (hle : ∀ a b, H.Adj a b → G.Adj a b)
    {x y : V} (e : G.Adj x y) (he : ¬ H.Adj x y) :
    (gateEdges H).card < (gateEdges G).card := by
  classical
  have hm : (x, y) ∈ gateEdges G := mem_gateEdges.mpr e
  have hsub : gateEdges H ⊆ (gateEdges G).erase (x, y) := by
    rintro ⟨a, b⟩ hp
    refine Finset.mem_erase.mpr ⟨?_, mem_gateEdges.mpr (hle a b (mem_gateEdges.mp hp))⟩
    intro heq
    rw [heq] at hp
    exact he (mem_gateEdges.mp hp)
  have hc := Finset.card_le_card hsub
  have hpos := Finset.card_pos.mpr ⟨(x, y), hm⟩
  rw [Finset.card_erase_of_mem hm] at hc
  omega

private theorem gatePair_of_avoid_one {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (A B : V → Prop)
    (hroute : ∀ d, ∃ a b, A a ∧ B b ∧ Within G (fun w => w ≠ d) a b) :
    gatePair G A B := by
  classical
  suffices main : ∀ n : ℕ, ∀ (J : SimpleGraph V) (C D : V → Prop),
      (gateEdges J).card = n →
      (∀ d, ∃ a b, C a ∧ D b ∧ Within J (fun w => w ≠ d) a b) → gatePair J C D by
    exact main _ G A B rfl hroute
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro J C D hn hroute
    have smaller (H : SimpleGraph V) (hle : ∀ a b, H.Adj a b → J.Adj a b)
        {x y : V} (e : J.Adj x y) (he : ¬ H.Adj x y) (C' D' : V → Prop)
        (hp : ∀ d, ∃ a b, C' a ∧ D' b ∧ Within H (fun w => w ≠ d) a b) :
        gatePair H C' D' := by
      exact ih _ (hn ▸ gateEdges_lt hle e he) H C' D' rfl hp
    by_cases hover : ∃ a, C a ∧ D a
    · obtain ⟨s, hsC, hsD⟩ := hover
      obtain ⟨a, b, ha, hb, p⟩ := hroute s
      exact ⟨s, a, s, b, (fun v => v = s), (fun v => v ≠ s), hsC, ha, hsD, hb,
        (fun _ he hne => hne he), .refl rfl, p⟩
    have hedge : ∃ x y, J.Adj x y := by
      obtain ⟨a, b, ha, hb, p⟩ := hroute (Classical.choice (inferInstance : Nonempty V))
      cases p with
      | refl h => exact (hover ⟨a, ha, hb⟩).elim
      | step q e h => exact ⟨_, _, e⟩
    obtain ⟨x, y, e⟩ := hedge
    let H := gateDeleteEdge J x y
    have hle : ∀ a b, H.Adj a b → J.Adj a b := fun _ _ h => h.1
    have hmissing : ¬ H.Adj x y := fun h => h.2.1 ⟨rfl, rfl⟩
    by_cases hH : ∀ d, ∃ a b, C a ∧ D b ∧ Within H (fun w => w ≠ d) a b
    · obtain ⟨a₀, a₁, b₀, b₁, P, Q, ha₀, ha₁, hb₀, hb₁, hd, p, q⟩ :=
        smaller H hle e hmissing C D hH
      exact ⟨a₀, a₁, b₀, b₁, P, Q, ha₀, ha₁, hb₀, hb₁, hd,
        gateWithin_subgraph hle p, gateWithin_subgraph hle q⟩
    obtain ⟨c, hc⟩ := not_forall.mp hH
    let U : V → Prop := fun v => ∃ a, C a ∧ Within H (fun w => w ≠ c) a v
    let W : V → Prop := fun v => ¬ U v ∧ v ≠ c
    have hCU {a : V} (ha : C a) (hnc : a ≠ c) : U a := ⟨a, ha, .refl hnc⟩
    have hDU (b : V) (hb : D b) : ¬ U b := by
      rintro ⟨a, ha, p⟩
      exact hc ⟨a, b, ha, hb, p⟩
    have border (a b : V) (ha : U a) (hb : W b) (hab : J.Adj a b) :
        (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
      by_contra h
      have hab' : H.Adj a b := ⟨hab, fun h' => h (Or.inl h'), fun h' => h (Or.inr h')⟩
      obtain ⟨s, hs, p⟩ := ha
      exact hb.1 ⟨s, hs, .step p hab' hb.2⟩
    obtain ⟨a, b, ha, hb, p⟩ := hroute c
    obtain ⟨u, v, q, euv, hvc, hvU⟩ := gateWithin_exit p (hCU ha p.start) (hDU b hb)
    have huU : U u := q.finish.2
    have hvW : W v := ⟨hvU, hvc⟩
    have huc : u ≠ c := by
      obtain ⟨s, hs, p⟩ := huU
      exact p.finish
    have oriented (a b : V) (ha : U a) (hb : W b) (hab : J.Adj a b) :
        a = u ∧ b = v := by
      rcases border u v huU hvW euv with ⟨hux, hvy⟩ | ⟨huy, hvx⟩ <;>
        rcases border a b ha hb hab with ⟨hax, hby⟩ | ⟨hay, hbx⟩
      · exact ⟨hax.trans hux.symm, hby.trans hvy.symm⟩
      · exact (hvU ((hay.trans hvy.symm) ▸ ha)).elim
      · exact (hvU ((hax.trans hvx.symm) ▸ ha)).elim
      · exact ⟨hay.trans huy.symm, hbx.trans hvx.symm⟩
    have hCL (a : V) (ha : C a) : U a ∨ a = c := by
      by_cases he : a = c
      · exact Or.inr he
      · exact Or.inl (hCU ha he)
    have hDR (b : V) (hb : D b) : W b ∨ b = c := by
      by_cases he : b = c
      · exact Or.inr he
      · exact Or.inl ⟨hDU b hb, he⟩
    have hleft (a b : V) (ha : U a) (hb : ¬ U b) (e : J.Adj a b) : b = c ∨ a = u := by
      by_cases he : b = c
      · exact Or.inl he
      · exact Or.inr (oriented a b ha ⟨hb, he⟩ e).1
    have hright (a b : V) (ha : W a) (hb : ¬ W b) (e : J.Adj a b) : b = c ∨ a = v := by
      by_cases he : b = c
      · exact Or.inl he
      · have hbU : U b := by
          by_contra hn
          exact hb ⟨hn, he⟩
        exact Or.inr (oriented b a hbU ha e.symm).2
    have lroute := gateWithin_boundary hCL hDU hleft hroute
    have rroute := gateWithin_boundary hDR (fun a ha hw => hw.1 (hCU ha hw.2)) hright
      (fun d => by
        obtain ⟨a, b, ha, hb, p⟩ := hroute d
        exact ⟨b, a, hb, ha, p.reverse⟩)
    have hl :=
      smaller (gateRestrict J (fun w => U w ∨ w = c)) (fun _ _ h => h.2.2) euv
        (fun h => hvW.1 (h.2.1.resolve_right hvW.2)) C (fun w => w = c ∨ w = u) lroute
    have hr :=
      smaller (gateRestrict J (fun w => W w ∨ w = c)) (fun _ _ h => h.2.2) euv
        (fun h => huc (h.1.resolve_left (fun hw => hw.1 huU))) D
        (fun w => w = c ∨ w = v) rroute
    exact gatePair_join huU hvW euv hl hr
theorem reversible_collapsed_routes_or_path_gate : ∀ (G : Graph) (D R X Y : Finset (Fin G.n)) (y t : Fin G.n) (l : G.graph.Walk y t), let L := l.support.toFinset; let conn := fun S : Finset (Fin G.n) => ∀ a ∈ S, ∀ b ∈ S, Within G.graph (fun w => w ∈ S) a b; let touch := fun S S' : Finset (Fin G.n) => ∃ a ∈ S, ∃ b ∈ S', G.graph.Adj a b; y ≠ t → l.IsPath → L ⊆ D \ (R ∪ X ∪ Y) → X ⊆ D \ R → Y ⊆ D \ R → Disjoint X Y → X.Nonempty → Y.Nonempty → conn X → conn Y → (∃ w ∈ L, ∀ a ∈ insert y Y, ∀ b ∈ insert t X, ¬ Within G.graph (fun v => v ∈ D ∧ v ∉ R ∧ v ≠ w) a b) ∨ ∃ F K : Finset (Fin G.n), Disjoint F K ∧ conn F ∧ conn K ∧ ((F ⊆ D \ (R ∪ X ∪ Y) ∧ y ∈ F ∧ t ∈ F ∧ K ⊆ D \ R ∧ (K ∩ X).Nonempty ∧ (K ∩ Y).Nonempty) ∨ (F ⊆ D \ (R ∪ X ∪ Y) ∧ K ⊆ D \ (R ∪ X ∪ Y) ∧ y ∈ F ∧ t ∈ K ∧ touch F X ∧ touch K Y)) := by
  classical
  intro G D R X Y y t l
  dsimp only
  intro _ _ hL hXS hYS hXY hX hY connX connY
  let L := l.support.toFinset
  let S := D \ R
  have hExterior : S \ (X ∪ Y) = D \ (R ∪ X ∪ Y) := by
    ext v
    simp only [S, Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hLout : L ⊆ S \ (X ∪ Y) := by
    rw [hExterior]
    exact hL
  have hLS : L ⊆ S := fun _ hw => (Finset.mem_sdiff.mp (hLout hw)).1
  have hLX : Disjoint L X := Finset.disjoint_left.mpr (fun _ hw hx =>
    (Finset.mem_sdiff.mp (hLout hw)).2 (Finset.mem_union.mpr (Or.inl hx)))
  have hLY : Disjoint L Y := Finset.disjoint_left.mpr (fun _ hw hy =>
    (Finset.mem_sdiff.mp (hLout hw)).2 (Finset.mem_union.mpr (Or.inr hy)))
  have htSupport : t ∈ l.support := by simp
  have pL : Within G.graph (fun v => v ∈ L) y t :=
    Within.mono (fun v hv => by simpa only [L, List.mem_toFinset] using hv)
      (C21.Linkage.walkWithin l t htSupport)
  have hmap (v : Fin G.n) (hv : v ∈ L) : gateCollapse X Y v = Sum.inr v :=
    gateCollapse_eq_inr.mpr
      ⟨Finset.disjoint_left.mp hLX hv, Finset.disjoint_left.mp hLY hv, rfl⟩
  let H := gateCollapsedGraph G.graph S X Y
  let A : Finset (Bool ⊕ Fin G.n) := insert (Sum.inr y) {Sum.inl false}
  let B : Finset (Bool ⊕ Fin G.n) := insert (Sum.inr t) {Sum.inl true}
  by_cases hgate : ∃ c : Bool ⊕ Fin G.n, ∀ a ∈ A, ∀ b ∈ B,
      ¬ Within H (fun v => v ≠ c) a b
  · obtain ⟨c, hc⟩ := hgate
    obtain ⟨w, hw, h⟩ :=
      gateCollapse_transfer_separator G.graph S X Y L hLS hLX hLY hXY pL hc
    refine Or.inl ⟨w, hw, ?_⟩
    intro a ha b hb p
    exact h a ha b hb (Within.mono (fun _ hv =>
      ⟨Finset.mem_sdiff.mpr ⟨hv.1, hv.2.1⟩, hv.2.2⟩) p)
  have routes (d : Bool ⊕ Fin G.n) :
      ∃ a b, (a = Sum.inr y ∨ a = Sum.inl false) ∧
        (b = Sum.inr t ∨ b = Sum.inl true) ∧ Within H (fun v => v ≠ d) a b := by
    by_contra hn
    refine hgate ⟨d, ?_⟩
    intro a ha b hb p
    refine hn ⟨a, b, ?_, ?_, p⟩
    · simpa only [A, Finset.mem_insert, Finset.mem_singleton] using ha
    · simpa only [B, Finset.mem_insert, Finset.mem_singleton] using hb
  letI : Nonempty (Bool ⊕ Fin G.n) := ⟨Sum.inl false⟩
  have pair := gatePair_of_avoid_one H _ _ routes
  have paired : ∃ P Q : Bool ⊕ Fin G.n → Prop, (∀ v, P v → Q v → False) ∧
      ((Within H P (Sum.inr y) (Sum.inr t) ∧
        Within H Q (Sum.inl false) (Sum.inl true)) ∨
      (Within H P (Sum.inr y) (Sum.inl true) ∧
        Within H Q (Sum.inl false) (Sum.inr t))) := by
    obtain ⟨a, b, P, Q, ha, hb, hd, p, q⟩ := gatePair_order_right pair
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · rw [ha] at p
      rw [hb] at q
      exact (hd _ p.start q.start).elim
    · rw [ha] at p
      rw [hb] at q
      exact ⟨P, Q, hd, Or.inl ⟨p, q⟩⟩
    · rw [ha] at p
      rw [hb] at q
      exact ⟨Q, P, fun v hvQ hvP => hd v hvP hvQ, Or.inr ⟨q, p⟩⟩
    · rw [ha] at p
      rw [hb] at q
      exact (hd _ p.start q.start).elim
  obtain ⟨P, Q, hd, hp⟩ := paired
  obtain ⟨F, K, hFK, hcF, hcK, hcases⟩ :=
    gateCollapse_transfer_pair G.graph S X Y hXS hYS hXY connX connY hX hY
      (hLS pL.start) (hLS pL.finish) (hmap y pL.start) (hmap t pL.finish) hd hp
  rw [hExterior] at hcases
  exact Or.inr ⟨F, K, hFK, hcF, hcK, hcases⟩

end PaperFour.ReversibleCollapsedRoutesOrPathGate

#print axioms PaperFour.ReversibleCollapsedRoutesOrPathGate.reversible_collapsed_routes_or_path_gate
