import Section6Pilot.RevBridgeFamily
import PaperFour.OrderingReversibleEndsLinked
import PaperFour.ReversibleSeparationOnActualRims
import PaperFour.CycleMarkedPresplitComponentObstruction
import PaperFour.ReversibleMarkRainbow

namespace Section6Pilot.RevBridge
open C21 C21.Graph Finset Section6Pilot.StableEnd
open scoped Classical
variable {G : Graph} {A B T U V R S : Finset (Fin G.n)} {p q z t : Fin G.n}
  {f g : Fin G.n → Fin 6} {e : Fin 7 ≃ ↥T}

-- A component of A sees every terminal by 7-connectivity.
-- Adapted from PairRuleMarkedMatchingPathFrame.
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
    obtain ⟨hvC, x, hxC, e⟩ := PaperFour.Bundle.boundary_mem_iff.mp hv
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
  obtain ⟨_, x, hx, ex⟩ := PaperFour.Bundle.boundary_mem_iff.mp hsbd
  obtain ⟨_, y, hy, ey⟩ := PaperFour.Bundle.boundary_mem_iff.mp htbd
  exact ⟨x, hCA hx, y, hCA hy, ex.symm,
    (((hc x).mp hx).2.reverse).trans ((hc y).mp hy).2, ey⟩

set_option maxHeartbeats 1600000 in
theorem contact
    (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : A.Nonempty) (hb : B.Nonempty)
    (part : T = U ∪ V ∪ {z}) (hu : U.card = 3) (hv : V.card = 3)
    (dis : Disjoint U V) (hz : z ∉ U ∪ V)
    (alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3)
    (ht : t ∈ V) (hpq : p ≠ q) (pair : V.erase t = {p,q}) (edge : G.graph.Adj z p)
    (hf : Good G (A ∪ T) f) (hg : Good G (A ∪ T) g)
    (zero : ∀ u ∈ U, f u = 0 ∧ g u = 0) (one : ∀ v ∈ V, f v = 1)
    (fz : f z = 2) (gz : g z = 2) (gt : g t = 3)
    (gp : ∀ v ∈ V.erase t, g v = 1)
    (rev : ∀ w ∈ A ∪ T, f w = g w ∨ f w = Equiv.swap (1 : Fin 6) 3 (g w))
    (sD : S ⊆ A ∪ T) (sT : S ∩ T = V.erase t) (sc : Conn G S)
    (scol : ∀ w ∈ S, f w = 1 ∨ f w = 3)
    (rD : R ⊆ A ∪ T) (rT : R ∩ T = V.erase t) (rc : Conn G R)
    (rcol : ∀ w ∈ R, g w = 1 ∨ g w = 4)
    (path : ∀ a ∈ V.erase t, ∀ b ∈ V.erase t,
      Within G.graph (fun w => w ∈ A ∪ T ∧ (g w = 1 ∨ g w = 5)) a b)
    (split : Own G e A {U,V.erase t}) :
    ¬ G.graph.Adj z t ∧ (∀ d ∈ U, Detach G e A U V t d) ∧
    (Own G e A {U,V.erase t,{z,t}} → Own G e A {V}) := by
  let D := A ∪ T
  let P := V.erase t
  have hp : p ∈ P := by simp [P,pair]
  have hq : q ∈ P := by simp [P,pair]
  have pv := (mem_erase.mp hp).2
  have qv := (mem_erase.mp hq).2
  have pt := (mem_erase.mp hp).1
  have qt := (mem_erase.mp hq).1
  have zv : z ∉ V := fun h => hz (mem_union_right _ h)
  have zu : z ∉ U := fun h => hz (mem_union_left _ h)
  have pz := edge.ne.symm
  have qz : q ≠ z := fun h => zv (h ▸ qv)
  have zt : z ≠ t := fun h => zv (h ▸ ht)
  have nd : [p,q,z,t].Nodup := by simp [hpq,pz,pt,qz,qt,zt]
  have pc : P.card = 2 := by rw [show P = V.erase t from rfl,card_erase_of_mem ht,hv]
  have vEq : insert t P = V := insert_erase ht
  have decomp : T = U ∪ P ∪ {z,t} := by
    calc T = U ∪ insert t P ∪ {z} := by rw [vEq,part]
         _ = _ := by ext; simp only [mem_union,mem_insert,mem_singleton]; tauto
  have dP : Disjoint P {z,t} := by
    simp [P,pair,pz.symm,pt.symm,qz.symm,qt.symm]
  have dU : Disjoint U (P ∪ {z,t}) := by
    apply disjoint_left.mpr
    intro x hx h
    rcases mem_union.mp h with h|h
    · exact disjoint_left.mp dis hx (mem_erase.mp h).2
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · exact zu hx
    · exact disjoint_left.mp dis hx ht
  have weq : P ∪ {z,t} = {p,q,z,t} := by ext; simp [P,pair]; tauto
  have part' : T = U ∪ {p,q,z,t} := by rw [decomp,union_assoc,weq]
  have dis' : Disjoint U {p,q,z,t} := weq ▸ dU
  have uT : U ⊆ T := by rw [part]; exact fun _ h => mem_union_left _ (mem_union_left _ h)
  have vT : V ⊆ T := by rw [part]; exact fun _ h => mem_union_left _ (mem_union_right _ h)
  have indU : G.graph.IsIndepSet (↑U : Set (Fin G.n)) :=
    fun x hx y hy _ a => hf x (mem_union_right _ (uT hx)) y (mem_union_right _ (uT hy))
      a ((zero x hx).1.trans (zero y hy).1.symm)
  have indV : G.graph.IsIndepSet (↑V : Set (Fin G.n)) :=
    fun x hx y hy _ a => hf x (mem_union_right _ (vT hx)) y (mem_union_right _ (vT hy))
      a ((one x hx).trans (one y hy).symm)
  let F := D.filter (fun x => g x = 1 ∨ g x = 5)
  have sub := union_subset rD (show F ⊆ A ∪ T from filter_subset _ _)
  have link : Within G.graph (fun w => w ∈ F) p q :=
    (path p hp q hq).mono (fun _ h => mem_filter.mpr h)
  have col : ∀ w ∈ F, g w = 1 ∨ g w = 5 := fun _ h => (mem_filter.mp h).2
  constructor
  · intro adj
    have card : T.card = 7 := by
      rw [part,union_singleton,card_insert_of_notMem hz,card_union_of_disjoint dis,hu,hv]
    have reach : ∀ u ∈ U, Within G.graph (fun w => w ∈ D \ {z,t}) u p := by
      have inside : A ⊆ D \ {z,t} := by
        intro x hx
        refine mem_sdiff.mpr ⟨mem_union_left _ hx,?_⟩
        intro h
        simp only [mem_insert,mem_singleton] at h
        rcases h with rfl|rfl
        · exact ((cut x).mp (by simp [part])).1 hx
        · exact ((cut x).mp (vT ht)).1 hx
      intro u h
      have un : u ∈ D \ {z,t} := mem_sdiff.mpr ⟨mem_union_right _ (uT h),
        fun he => disjoint_left.mp dU h (mem_union_right _ he)⟩
      have pn : p ∈ D \ {z,t} := mem_sdiff.mpr ⟨mem_union_right _ (vT pv),by simp [pz,pt]⟩
      obtain ⟨a,ha',b,hb',ua,ab,bp⟩ :=
        marked_matching_terminal_paths G T A B conn sep cut ha hb card u (uT h) p (vT pv)
      exact (((Within.refl un).step ua (inside ha')).trans
        (ab.mono (fun _ h => inside h))).step bp pn
    apply crit.1
    apply PaperFour.PairRuleColourableFromSameColourInterchanges.pair_rule_colourable_from_same_colour_interchanges
      G T A B U R F p q z t g crit sep cut ha nd part' dis' hu alpha hg
      (fun u h => (zero u h).2) (gp p hp) (gp q hq) gz gt sub (rT.trans pair) rc link rcol col reach
    intro i hi j hj lt anti
    have ij : i = 1 ∧ j = 3 := by
      have ne12 : ¬ (i = 1 ∧ j = 2) := fun h =>
        anti p (by simp) z (by simp) ((gp p hp).trans h.1.symm) (gz.trans h.2.symm) edge.symm
      have ne23 : ¬ (i = 2 ∧ j = 3) := fun h =>
        anti z (by simp) t (by simp) (gz.trans h.1.symm) (gt.trans h.2.symm) adj
      simp only [mem_insert,mem_singleton] at hi hj
      omega
    obtain ⟨rfl,rfl⟩ := ij
    refine ⟨f,hf,rev,?_⟩
    intro w hw h
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl|rfl|rfl
    · exact one _ pv
    · exact one _ qv
    · simp [gz] at h
    · exact one _ ht
  obtain ⟨l,lp,lD,lT,lc⟩ :=
    PaperFour.OrderingReversibleEndsLinked.ordering_reversible_ends_linked
      G T A B U R F p q z t f g crit conn sep cut ha hb nd part' dis' hu alpha hf hg
      (fun u h => (zero u h).2) (gp p hp) (gp q hq) gz gt (one p pv) (one q qv)
      (one t ht) rev (.inl edge) sub (rT.trans pair) rc link rcol col
  obtain ⟨off,all⟩ :=
    PaperFour.ReversibleSeparationOnActualRims.reversible_separation_on_actual_rims
      G T A B U P R z t l f g crit sep cut decomp dU dP zt hu pc indU (vEq.symm ▸ indV)
      alpha ⟨p,hp,edge⟩ hf hg (fun u h => (zero u h).2)
      (fun v h => ⟨gp v h,one v (mem_erase.mp h).2⟩) gz gt (one t ht) rev lp rD lD rT lT rc rcol lc
  refine ⟨fun d hd => ⟨own_iff.mpr (all d hd).1,own_iff.mpr ?_⟩,?_⟩
  · have h := (all d hd).2
    rw [vEq] at h
    exact h
  intro double
  have swapW : ({p,z,q,t} : Finset _) = {p,q,z,t} := by ext; simp; tauto
  rw [pair] at split double
  have no :=
    PaperFour.CycleMarkedPresplitComponentObstruction.cycle_marked_presplit_component_obstruction
      G T A B U S p z q t f crit sep cut (by simp [hpq,pz,pt,qz.symm,qt,zt])
      (by rw [swapW,part']) (by rw [swapW]; exact dis') hu alpha edge.symm hf
      (fun u h => (zero u h).1) (one p pv) (one q qv) (one t ht) fz sD (sT.trans pair) sc scol
      (own_iff.mp split) (own_iff.mp double)
  let L := l.support.toFinset
  have avoid : ∀ x ∈ R ∪ L, g x ≠ 0 ∧ g x ≠ 5 := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · rcases rcol x h with h|h <;> simp [h]
    · rcases lc x h with h|h <;> simp [h]
  have same : ∀ x ∈ D, (f x = 0 ↔ g x = 0) ∧ (f x = 5 ↔ g x = 5) := by
    intro x hx
    rcases rev x hx with h|h
    · simp [h]
    rw [h]
    exact (by decide : ∀ i : Fin 6, (Equiv.swap (1 : Fin 6) 3 i = 0 ↔ i = 0) ∧
      (Equiv.swap (1 : Fin 6) 3 i = 5 ↔ i = 5)) (g x)
  obtain ⟨w,hw,fix,inj⟩ :=
    PaperFour.ReversibleMarkRainbow.reversible_mark_rainbow G A T U V R L z f g
      part hu (fun u h => (zero u h).1) one fz hf same (union_subset rD lD) avoid
      (fun a ha b hb ne h => off a ha b hb ne (h.mono (fun _ h => mem_sdiff.mpr h)))
      (by
        intro a _
        by_contra! h
        apply no
        have eq := eq_of_subset_of_card_le (filter_subset _ _) (hu.symm ▸
          (show 3 ≤ _ from h))
        intro x hx y hy
        have inside := fun u (h : u ∈ U) => (mem_filter.mp (eq.symm ▸ h)).2
        exact (inside x hx).reverse.trans (inside y hy))
  have wv : ∀ x ∈ V, w x = 1 := by
    intro x hx
    exact (fix x (mem_union_right _ (vT hx)) (by simp [one x hx])
      (by simp [one x hx]) (by simp [one x hx])).trans (one x hx)
  have eqV (x) (hx : x ∈ T) : w x = 1 ↔ x ∈ V := by
    refine ⟨fun he => ?_,wv x⟩
    by_contra hn
    have card := alpha (insert x V) (insert_subset hx vT) (by
      have mono : ∀ y ∈ insert x V, w y = 1 := by
        intro y hy; rcases mem_insert.mp hy with rfl|h
        · exact he
        · exact wv y h
      intro a ha b hb _ adj
      exact hw a (mem_union_right _ (insert_subset hx vT ha))
        b (mem_union_right _ (insert_subset hx vT hb)) adj ((mono a ha).trans (mono b hb).symm))
    rw [card_insert_of_notMem hn,hv] at card
    omega
  refine ⟨w,⟨w,hw,rfl⟩,?_⟩
  intro x hx y hy ne
  simp only [mem_singleton,exists_eq_left,← eqV x hx,← eqV y hy]
  constructor
  · intro eq
    by_cases h : w x = 1
    · exact ⟨h,eq.symm.trans h⟩
    exact (ne (inj (mem_sdiff.mpr ⟨hx,mt (eqV x hx).mpr h⟩)
      (mem_sdiff.mpr ⟨hy,mt (eqV y hy).mpr (eq ▸ h)⟩) eq)).elim
  · exact fun h => h.1.trans h.2.symm
#print axioms contact
end Section6Pilot.RevBridge
