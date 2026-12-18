import PaperFour.ArrowTradeForcedSplitWithContact
import PaperFour.OneEdgeTradeContactQuotientProfiles
import PaperFour.OneEdgeTradeFreshCarrierFromContactQuotient
import PaperFour.OneEdgeTradeStableTerminalComponentRetainsCollision
import PaperFour.MixedSpanWithFreshCarrierForcesExactOpposite

/-! Revised two-pair lemma (b). No exclusion of a rainbow on W.
Colour 0 denotes the manuscript's colour 6. -/
namespace Section6Pilot.Trade
open C21 C21.Graph Finset
open scoped Classical

def Proper (G : Graph) (D : Finset (Fin G.n)) (f : Fin G.n → Fin 6) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → f x ≠ f y

variable {G : Graph} {A B T U D K : Finset (Fin G.n)} {p q z t : Fin G.n}
  {f g : Fin G.n → Fin 6}

/-- Swap on the union of the residual components whose terminals request 5. -/
private theorem paint (hf : Proper G D f) (hU : ∀ u ∈ U, f u = 0)
    (sub : U ⊆ D \ K) (avoid : ∀ x ∈ K, f x ≠ 0 ∧ f x ≠ 5)
    (sep : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ¬ Within G.graph (fun w => w ∈ D \ K) u v)
    (S : Finset (Fin G.n)) :
    ∃ d, Proper G D d ∧ (∀ u ∈ U, d u = if u ∈ S then 5 else 0) ∧
      ∀ w ∈ K, d w = f w := by
  let X := (D \ K).filter fun x => ∃ u ∈ U, u ∈ S ∧ Within G.graph (fun w => w ∈ D \ K) u x
  have closed : ∀ x ∈ X, ∀ y ∈ D \ K, G.graph.Adj x y → y ∈ X := by
    intro x hx y hy e
    obtain ⟨_, u, hu, hs, path⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hy, u, hu, hs, path.step e hy⟩
  obtain ⟨d, hd, hin, hout, fix⟩ := PaperFour.IntervalSwap.interval_swap G D X K f 0 5
    (filter_subset _ _) closed avoid hf
  refine ⟨d, hd, ?_, fun w hw => fix w (avoid w hw).1 (avoid w hw).2⟩
  intro u hu
  split
  · rename_i hs
    have hx : u ∈ X := mem_filter.mpr ⟨sub hu, u, hu, hs, .refl (sub hu)⟩
    rw [hin u hx, hU u hu, Equiv.swap_apply_left]
  · rename_i hs
    have hx : u ∉ X := by
      intro h
      obtain ⟨_, v, hv, hvs, path⟩ := mem_filter.mp h
      exact sep v hv u hu (fun e => hs (e ▸ hvs)) path
    exact (hout u hx).trans (hU u hu)

private theorem connected {P : Fin G.n → Prop} {a : Fin G.n}
    (mem : ∀ x, x ∈ K ↔ Within G.graph P a x) :
    ∀ x ∈ K, ∀ y ∈ K, Within G.graph (fun w => w ∈ K) x y := by
  have lift : ∀ x, Within G.graph P a x → Within G.graph (fun w => w ∈ K) a x := by
    intro x h
    induction h with
    | refl h => exact .refl ((mem _).mpr (.refl h))
    | step h e hy ih => exact .step ih e ((mem _).mpr (.step h e hy))
  intro x hx y hy
  exact (lift x ((mem x).mp hx)).reverse.trans (lift y ((mem y).mp hy))

/-- Same d in both witnesses, not a separate existential for each side. -/
def Outcome (G : Graph) (A B T U : Finset (Fin G.n)) (p q z t : Fin G.n) : Prop :=
  (∃ b, Proper G (B ∪ T) b ∧ ∀ a ∈ T, ∀ c ∈ T,
    b a = b c ↔ a = c ∨ (a ∈ U ∧ c ∈ U) ∨
      (a ∈ ({p,q,t} : Finset _) ∧ c ∈ ({p,q,t} : Finset _))) ∨
  ∃ d ∈ ({p,q} : Finset (Fin G.n)),
    (∃ h, Proper G (A ∪ T) h ∧ (∀ u ∈ U, h u = 0) ∧ h z = 2 ∧ h d = 3 ∧
      ∀ v ∈ ({p,q,t} : Finset (Fin G.n)).erase d, h v = 1) ∧
    (∃ b, Proper G (B ∪ T) b ∧ (∀ u ∈ U, ∀ v ∈ T, b u = b v ↔ v ∈ U) ∧ b d = b t)

def NoMerge (G : Graph) (A T U : Finset (Fin G.n)) (p q z t : Fin G.n) : Prop :=
  ¬ ∃ h, Proper G (A ∪ T) h ∧ (∀ u ∈ U, h u = 0) ∧ h p = 1 ∧ h q = 1 ∧ h t = 1 ∧ h z = 2

set_option maxHeartbeats 500000 in
private theorem terminal (crit : SevenColour.CriticalAt 6 G) (sep : G.Separated A B)
    (cut : ∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B) (ha : A.Nonempty)
    (nd : [p,q,z,t].Nodup) (part : T = U ∪ {p,q,z,t}) (dis : Disjoint U {p,q,z,t})
    (card : U.card = 3)
    (alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3)
    (edge : ∀ a ∈ ({p,q,z,t} : Finset _), ∀ b ∈ ({p,q,z,t} : Finset _),
      G.graph.Adj a b → ({a,b} : Finset _) = {p,z})
    (hg : Proper G (A ∪ T) g) (gu : ∀ u ∈ U, g u = 0)
    (gp : g p = 1) (gq : g q = 1) (gz : g z = 2) (gt : g t = 3)
    (span : ∀ u ∈ U, ∀ v ∈ U, Within G.graph
      (fun w => w ∈ A ∪ T ∧ (g w = 0 ∨ g w = 4 ∨ g w = 5)) u v)
    (noMerge : NoMerge G A T U p q z t) : Outcome G A B T U p q z t := by
  let D := A ∪ T
  let V : Finset (Fin G.n) := {p,q,t}
  let L := fun a => Within G.graph (fun w => w ∈ D ∧ (g w = 1 ∨ g w = 3)) t a
  have sub : V ⊆ ({p,q,z,t} : Finset _) := by
    intro x hx
    simp only [V, mem_insert, mem_singleton] at hx ⊢
    exact hx.imp_right (Or.imp_right Or.inr)
  have vd : V ⊆ D := fun _ h => mem_union_right _ (by rw [part]; exact mem_union_right _ (sub h))
  have ht : t ∈ D := vd (by simp [V])
  by_cases all : ∀ a ∈ ({p,q} : Finset _), L a
  · left
    have stable : G.graph.IsIndepSet (↑V : Set (Fin G.n)) := by
      intro x hx y hy _ e
      have hz : z ∈ ({x,y} : Finset _) := by rw [edge x (sub hx) y (sub hy) e]; simp
      have out : z ∉ V := by
        simp [V]; exact ⟨fun h => by simp [h, gp] at gz, fun h => by simp [h, gq] at gz, fun h => by simp [h, gt] at gz⟩
      simp only [mem_insert, mem_singleton] at hz
      exact out (hz.elim (fun h => h.symm ▸ hx) (fun h => h.symm ▸ hy))
    have hab : Disjoint A (B ∪ T) := by
      apply disjoint_left.mpr
      intro x hx h
      exact (mem_union.mp h).elim (fun hb => disjoint_left.mp sep.1 hx hb)
        (fun hT => (cut x |>.mp hT).1 hx)
    have hbt : Disjoint B T := disjoint_left.mpr fun x hx h => ((cut x).mp h).2 hx
    exact PaperFour.MixedSpanWithFreshCarrierForcesExactOpposite.mixed_span_with_fresh_carrier_forces_exact_opposite
      G T A B U p q z t g crit ha hab hbt nd part dis card stable alpha hg gu gp gq gz gt span
      (all p (by simp)) (all q (by simp))
  right
  obtain ⟨b, hb, hbu, hbl⟩ :=
    PaperFour.OneEdgeTradeStableTerminalComponentRetainsCollision.one_edge_trade_stable_terminal_component_retains_collision
      G T A B U p q z t g crit sep cut ha nd part dis card alpha edge hg gu gp gq gz gt span
  have lt' : L t := .refl ⟨ht, .inr gt⟩
  obtain ⟨h, hh, hon, hoff⟩ := PaperFour.SwitchOne.switch_one G D g t p ht (vd (by simp [V]))
    (by rw [gt,gp]; decide) hg
  rw [gt, gp] at hon hoff
  have on : ∀ x ∈ D, L x → h x = Equiv.swap (3 : Fin 6) 1 (g x) := by
    intro x hx l
    exact hon x hx (by simpa only [or_comm] using l)
  have off : ∀ x ∈ D, ¬ L x → h x = g x := by
    intro x hx l
    exact hoff x hx (fun h' => l (by simpa only [or_comm] using h'))
  have hu : ∀ u ∈ U, h u = 0 := by
    intro u hU
    have ud : u ∈ D := mem_union_right _ (by rw [part]; exact mem_union_left _ hU)
    exact (off u ud (fun l => by simpa [gu u hU] using l.finish.2)).trans (gu u hU)
  have hz : h z = 2 := (off z (by simp [D,part]) (fun l => by simpa [gz] using l.finish.2)).trans gz
  have ht' : h t = 1 := by rw [on t ht lt', gt, Equiv.swap_apply_left]
  have hit : ∃ d ∈ ({p,q} : Finset _), L d := by
    by_contra hnot
    exact noMerge ⟨h, hh, hu,
      (off p (vd (by simp [V])) (fun l => hnot ⟨p, by simp, l⟩)).trans gp,
      (off q (vd (by simp [V])) (fun l => hnot ⟨q, by simp, l⟩)).trans gq, ht', hz⟩
  obtain ⟨d, hd, ld⟩ := hit
  have one : ∀ x ∈ ({p,q} : Finset _), g x = 1 := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have dv : d ∈ V := by
    simp only [V, mem_insert, mem_singleton] at hd ⊢
    exact hd.imp_right Or.inl
  refine ⟨d, hd, ⟨h, hh, hu, hz, ?_, ?_⟩, b, hb, hbu, hbl d (sub dv) ld⟩
  · rw [on d (vd dv) ld, one d hd, Equiv.swap_apply_right]
  intro v hv
  obtain ⟨hne, hv⟩ := mem_erase.mp hv
  by_cases eq : v = t
  · exact eq.symm ▸ ht'
  have pair : v ∈ ({p,q} : Finset _) := by simpa [V,eq] using hv
  have nl : ¬ L v := by
    intro lv
    apply all
    intro x hx
    simp only [mem_insert, mem_singleton] at hd pair hx
    rcases hd with rfl | rfl <;> rcases pair with rfl | rfl <;> rcases hx with rfl | rfl <;> first | assumption | exact (hne rfl).elim
  exact (off v (vd hv) nl).trans (one v pair)


/-- These are precisely the two rest patterns and all binary prescriptions
on U in supplement/rules.py. Only S ∩ U matters. -/
def Profiles (G : Graph) (A B T U : Finset (Fin G.n)) (p q z t : Fin G.n) : Prop :=
  (∃ b, Proper G (B ∪ T) b ∧ b p = 1 ∧ b q = 1 ∧ b z = 2 ∧ (b t = 2 ∨ b t = 3) ∧
    Set.InjOn b (↑U : Set (Fin G.n)) ∧ Disjoint (U.image b) (({p,q,z,t} : Finset _).image b)) ∧
  (∀ S : Finset (Fin G.n), ∀ i : Fin 6, i = 2 ∨ i = 3 →
    ∃ d, Proper G (A ∪ T) d ∧ (∀ u ∈ U, d u = if u ∈ S then 5 else 0) ∧
      d p = 1 ∧ d q = 1 ∧ d z = 2 ∧ d t = i)

def NoSplit (G : Graph) (A T U : Finset (Fin G.n)) (p q z t : Fin G.n) : Prop :=
  ¬ ∃ h, Proper G (A ∪ T) h ∧ (∀ u ∈ U, h u = 0) ∧ h p = 1 ∧
    h q ∈ ({3,4,5} : Finset (Fin 6)) ∧ h z = 2 ∧ h t = 2

set_option maxHeartbeats 600000 in
/-- Revised Section 4, two-pair lemma (b), in the colour names of the proof.
The edge p-z is oriented by choosing p to be the endpoint in P. -/
theorem oneEdgeTrade (crit : SevenColour.CriticalAt 6 G) (sep : G.Separated A B)
    (cut : ∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B) (ha : A.Nonempty)
    (nd : [p,q,z,t].Nodup) (part : T = U ∪ {p,q,z,t}) (dis : Disjoint U {p,q,z,t})
    (card : U.card = 3)
    (alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3)
    (edge : ∀ a ∈ ({p,q,z,t} : Finset _), ∀ b ∈ ({p,q,z,t} : Finset _),
      G.graph.Adj a b → ({a,b} : Finset _) = {p,z})
    (pz : G.graph.Adj p z)
    (hf : Proper G (A ∪ T) f) (fu : ∀ u ∈ U, f u = 0)
    (fp : f p = 1) (fq : f q = 1) (fz : f z = 2) (ft : f t = 2)
    (noSplit : NoSplit G A T U p q z t) (noMerge : NoMerge G A T U p q z t) :
    Profiles G A B T U p q z t ∧ Outcome G A B T U p q z t := by
  obtain ⟨g,hg,gu,gp,gq,gz,gt,rel,qC,contact⟩ :=
    PaperFour.ArrowTradeForcedSplitWithContact.arrow_trade_forced_split_with_contact
      G T A B U p q z t f crit sep cut ha nd part dis card alpha hf fu fp fq fz ft noSplit noMerge
  have span :=
    PaperFour.OneEdgeTradeFreshCarrierFromContactQuotient.one_edge_trade_fresh_carrier_from_contact_quotient
      G T A B U p q z t f g crit sep cut nd part dis card hf hg gu gp gq gz gt fz ft rel qC pz contact
  refine ⟨?_, terminal crit sep cut ha nd part dis card alpha edge hg gu gp gq gz gt span noMerge⟩
  let D := A ∪ T
  let C := D.filter fun a => Within G.graph (fun w => w ∈ D ∧ (g w = 1 ∨ g w = 4)) p a
  let R := (D \ C).filter fun a =>
    Within G.graph (fun w => w ∈ D \ C ∧ (g w = 3 ∨ g w = 4)) t a
  let K := C ∪ R ∪ {z}
  have cm : ∀ x, x ∈ C ↔ Within G.graph (fun w => w ∈ D ∧ (g w = 1 ∨ g w = 4)) p x :=
    fun _ => ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨h.finish.1,h⟩⟩
  have rm : ∀ x, x ∈ R ↔ Within G.graph (fun w => w ∈ D \ C ∧ (g w = 3 ∨ g w = 4)) t x :=
    fun _ => ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨h.finish.1,h⟩⟩
  have cc := fun x (h : x ∈ C) => ((cm x).mp h).finish.2
  have rc := fun x (h : x ∈ R) => ((rm x).mp h).finish.2
  have pC : p ∈ C := (cm p).mpr (.refl ⟨by simp [D,part], .inl gp⟩)
  have tR : t ∈ R := (rm t).mpr (.refl ⟨mem_sdiff.mpr ⟨by simp [D,part],
    fun h => by simpa [gt] using cc t h⟩, .inl gt⟩)
  have cT : C ∩ T = {p,q} := by
    ext x
    constructor
    · intro h
      obtain ⟨hc,hx⟩ := mem_inter.mp h
      have hx' := cc x hc
      simp only [part,mem_union,mem_insert,mem_singleton] at hx
      rcases hx with h | rfl | rfl | rfl | rfl
      · simp [gu x h] at hx'
      · simp
      · simp
      · simp [gz] at hx'
      · simp [gt] at hx'
    · simp only [mem_insert,mem_singleton]
      rintro (rfl | rfl)
      · exact mem_inter.mpr ⟨pC, by simp [part]⟩
      · exact mem_inter.mpr ⟨qC, by simp [part]⟩
  have rT : R ∩ T = {t} := by
    ext x
    constructor
    · intro h
      obtain ⟨hr,hx⟩ := mem_inter.mp h
      have hx' := rc x hr
      simp only [part,mem_union,mem_insert,mem_singleton] at hx
      rcases hx with h | rfl | rfl | rfl | rfl
      · simp [gu x h] at hx'
      · simp [gp] at hx'
      · simp [gq] at hx'
      · simp [gz] at hx'
      · simp
    · intro h
      rw [mem_singleton.mp h]
      exact mem_inter.mpr ⟨tR, by simp [part]⟩
  have sub : C ∪ R ⊆ D := by
    intro x hx
    exact (mem_union.mp hx).elim (fun h => ((cm x).mp h).finish.1)
      (fun h => (mem_sdiff.mp ((rm x).mp h).finish.1).1)
  have cr : Disjoint C R := disjoint_left.mpr fun x hc hr =>
    (mem_sdiff.mp ((rm x).mp hr).finish.1).2 hc
  obtain ⟨apart,opp⟩ :=
    PaperFour.OneEdgeTradeContactQuotientProfiles.one_edge_trade_contact_quotient_profiles
      G T A B U C R p q z t f g crit sep cut nd part dis card hf hg gu gp gq gz gt fz ft rel
      sub cT rT cr (connected cm) (connected rm) cc rc pz contact
  refine ⟨opp, ?_⟩
  have safe : ∀ x ∈ K, g x ≠ 0 ∧ g x ≠ 5 := by
    intro x hx
    simp only [K,mem_union,mem_singleton] at hx
    rcases hx with (hc | hr) | e
    · rcases cc x hc with h | h <;> rw [h] <;> decide
    · rcases rc x hr with h | h <;> rw [h] <;> decide
    · rw [e,gz]; decide
  have uD : U ⊆ D := fun _ h => mem_union_right _ (by rw [part]; exact mem_union_left _ h)
  have uS : U ⊆ D \ K := fun x hx =>
    mem_sdiff.mpr ⟨uD hx, fun hk => (safe x hk).1 (gu x hx)⟩
  have kd : K ⊆ D := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · exact sub h
    · rw [mem_singleton.mp h]; simp [D,part]
  have pk : p ∈ K := mem_union_left _ (mem_union_left _ pC)
  have qk : q ∈ K := mem_union_left _ (mem_union_left _ qC)
  have tk : t ∈ K := mem_union_left _ (mem_union_right _ tR)
  have zk : z ∈ K := by simp [K]
  intro S i hi
  rcases hi with rfl | rfl
  · have safe' : ∀ x ∈ K, f x ≠ 0 ∧ f x ≠ 5 := by
      intro x hx
      rcases rel x (kd hx) with h | h
      · rw [h]; exact safe x hx
      · rw [h]
        exact (by decide : ∀ a : Fin 6, a ≠ 0 ∧ a ≠ 5 →
          Equiv.swap (2 : Fin 6) 3 a ≠ 0 ∧ Equiv.swap (2 : Fin 6) 3 a ≠ 5) (g x) (safe x hx)
    obtain ⟨d,hd,du,dk⟩ := paint hf fu uS safe' apart S
    exact ⟨d,hd,du,(dk p pk).trans fp,(dk q qk).trans fq,(dk z zk).trans fz,(dk t tk).trans ft⟩
  · obtain ⟨d,hd,du,dk⟩ := paint (G := G) hg gu uS safe apart S
    exact ⟨d,hd,du,(dk p pk).trans gp,(dk q qk).trans gq,(dk z zk).trans gz,(dk t tk).trans gt⟩

#print axioms oneEdgeTrade
end Section6Pilot.Trade
