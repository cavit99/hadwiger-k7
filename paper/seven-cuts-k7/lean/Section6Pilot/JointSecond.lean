import Section6Pilot.JointContact
import Section6Pilot.IndexBasicInit
namespace Section6Pilot.JointCase
open C21 C21.Graph Finset Section6Pilot.Hub Section6Pilot.Route Section6Pilot.Joint Family
open scoped Classical
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
variable {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
def triplePair : Membership.Partition := {labels 1, labels 14, labels 112}

theorem determined (p : Membership.Partition) (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 241483 i j = true) (hp : p ∈ family G t A)
    (hs : Supports (labels 112 ∪ labels 1) (univ \ labels 1) (labels 112) (labels 14) p) :
    p = triplePair := by
  obtain ⟨u,hu,v,hv,_,_,l,r⟩ := hs
  have full (X Y : Labels) (hy : Y ∈ insert ∅ p) (sub : X ⊆ Y)
      (he : X = labels 112 ∨ X = labels 14) : X ∈ p := by
    have facts : X.Nonempty ∧ ∀ i ∉ X, ∃ j ∈ X, Census.bit 241483 i j = true := by
      rcases he with rfl|rfl <;> decide +kernel
    have hy' := (mem_insert.mp hy).resolve_left (facts.1.mono sub).ne_empty
    have rev : Y ⊆ X := by
      intro i hi
      by_contra hn
      obtain ⟨j,hj,e⟩ := facts.2 i hn
      exact (entry hp).2 Y hy' |>.2 i hi j (sub hj) ((adj i j).mpr e)
    exact (Subset.antisymm sub rev).symm ▸ hy'
  have left := full (labels 112) u hu (by rw [← l]; exact inter_subset_left) (.inl rfl)
  have right := full (labels 14) v hv (by rw [← r]; exact inter_subset_left) (.inr rfl)
  obtain ⟨f,hf,rfl⟩ := hp
  let w : Fin 7 → Fin 6 := fun i => f (t i)
  have meet (X Y : Labels) (hx : X ∈ blocks w) (hy : Y ∈ blocks w)
      (i : Fin 7) (h : i ∈ X) (k : i ∈ Y) : X = Y := by
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    rw [(mem_filter.mp h).2.symm.trans (mem_filter.mp k).2]
  have rem (X : Labels) (hx : X ∈ blocks w) (h : X ≠ labels 112) (k : X ≠ labels 14) :
      X = labels 1 := by
    have incl : X ⊆ ({0} : Labels) := by
      intro i hi
      have all : ∀ i : Fin 7, i ∈ labels 112 ∨ i ∈ labels 14 ∨ i ∈ ({0} : Labels) := by decide
      exact ((all i).resolve_left (fun e => h (meet _ _ hx left i hi e))).resolve_left
        (fun e => k (meet _ _ hx right i hi e))
    obtain ⟨i,hi⟩ := (entry (show blocks w ∈ family G t A from ⟨f,by assumption,rfl⟩)).2 X hx |>.1
    have : i = 0 := mem_singleton.mp (incl hi)
    rw [show labels 1 = {0} by decide]
    exact Subset.antisymm incl (singleton_subset_iff.mpr (this ▸ hi))
  obtain ⟨X,hx,h0,_⟩ := (same_block w 0 0).mpr rfl
  have one := rem X hx (fun eq => (by decide : (0 : Fin 7) ∉ labels 112) (eq ▸ h0))
    (fun eq => (by decide : (0 : Fin 7) ∉ labels 14) (eq ▸ h0))
  ext Y
  simp only [triplePair,mem_insert,mem_singleton]
  constructor
  · intro hy
    by_cases a : Y = labels 112
    · exact .inr (.inr a)
    by_cases b : Y = labels 14
    · exact .inr (.inl b)
    exact .inl (rem _ hy a b)
  · rintro (rfl|rfl|rfl)
    · exact one ▸ hx
    · exact right
    · exact left

theorem forced
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G) (hc : PaperFour.Cut G T)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 241483 i j = true) :
    triplePair ∈ family G t A := by
  have eligible (d split : Nat) (size : (labels d).card = 3)
      (test : ∀ i j : Fin 7, i ∉ labels d → j ∉ labels d → Census.bit 241483 i j = true →
        split.testBit i.val ≠ split.testBit j.val) : Eligible G t (labels d) :=
    ⟨size,fun i => split.testBit i.val,fun i hi j hj h => test i j hi hj ((adj i j).mp h)⟩
  obtain ⟨sel⟩ := both_sides t lit crit sep cut ha hb
  let r := (sel _ (eligible 14 1 (by decide) (by decide +kernel))).1
  let s := (sel _ (eligible 112 1 (by decide) (by decide +kernel))).2
  have opts (d : Nat) (L : List Nat) (h : (univ \ labels d).Nonempty)
      (check : ∀ J : Labels, J ⊆ univ \ labels d → (univ \ labels d).min' h ∈ J →
        ∃ i ∈ L, J = labels i)
      {X Y : Finset (Fin G.n)} (z : Selection G t X Y (labels d)) :
      ∃ i ∈ L, z.I = labels i := check _ z.sub (z.least h)
  obtain ⟨i,mi,hi⟩ := opts 14 [113,97,81,65,49,33,17,1] (by decide) (by decide +kernel) r
  obtain ⟨j,mj,hj⟩ := opts 112 [15,13,11,9,7,5,3,1] (by decide) (by decide +kernel) s
  have one : s.I = labels 1 := by
    simp at mi mj
    rcases mj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    case inr.inr.inr.inr.inr.inr.inr => exact hj
    · exfalso
      rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact incompatible crit hc sep cut adj r s hi hj cert241483_289_82
      · exact incompatible crit hc sep cut adj r s hi hj cert241483_291_82
      · exact incompatible crit hc sep cut adj r s hi hj cert241483_293_82
      · exact incompatible crit hc sep cut adj r s hi hj cert241483_295_82
      · exact incompatible crit hc sep cut adj r s hi hj cert241483_297_82
      · exact incompatible crit hc sep cut adj r s hi hj cert241483_299_82
      · exact incompatible crit hc sep cut adj r s hi hj cert241483_301_82
      · exact incompatible crit hc sep cut adj r s hi hj cert241483_303_82
    · exfalso
      rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact incompatible crit hc sep cut adj r s hi hj cert241483_289_84
      · exact incompatible crit hc sep cut adj r s hi hj cert241483_291_84
      · exact incompatible crit hc sep cut adj r s hi hj cert241483_293_84
      · exact incompatible crit hc sep cut adj r s hi hj cert241483_295_84
      · exact incompatible crit hc sep cut adj r s hi hj cert241483_297_84
      · exact incompatible crit hc sep cut adj r s hi hj cert241483_299_84
      · exact incompatible crit hc sep cut adj r s hi hj cert241483_301_84
      · exact incompatible crit hc sep cut adj r s hi hj cert241483_303_84
    · exfalso
      rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact incompatible crit hc sep cut adj r s hi hj cert241483_289_86
      · exact incompatible crit hc sep cut adj r s hi hj cert241483_291_86
      · exact incompatible crit hc sep cut adj r s hi hj cert241483_293_86
      · exact incompatible crit hc sep cut adj r s hi hj cert241483_295_86
      · exact incompatible crit hc sep cut adj r s hi hj cert241483_297_86
      · exact incompatible crit hc sep cut adj r s hi hj cert241483_299_86
      · exact incompatible crit hc sep cut adj r s hi hj cert241483_301_86
      · exact incompatible crit hc sep cut adj r s hi hj cert241483_303_86
    · exfalso
      rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact incompatible crit hc sep cut adj r s hi hj cert241483_289_88
      · exact incompatible crit hc sep cut adj r s hi hj cert241483_291_88
      · exact incompatible crit hc sep cut adj r s hi hj cert241483_293_88
      · exact incompatible crit hc sep cut adj r s hi hj cert241483_295_88
      · exact incompatible crit hc sep cut adj r s hi hj cert241483_297_88
      · exact incompatible crit hc sep cut adj r s hi hj cert241483_299_88
      · exact incompatible crit hc sep cut adj r s hi hj cert241483_301_88
      · exact incompatible crit hc sep cut adj r s hi hj cert241483_303_88
    · exfalso
      rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact incompatible crit hc sep cut adj r s hi hj cert241483_289_90
      · exact incompatible crit hc sep cut adj r s hi hj cert241483_291_90
      · exact incompatible crit hc sep cut adj r s hi hj cert241483_293_90
      · exact incompatible crit hc sep cut adj r s hi hj cert241483_295_90
      · exact incompatible crit hc sep cut adj r s hi hj cert241483_297_90
      · exact incompatible crit hc sep cut adj r s hi hj cert241483_299_90
      · exact incompatible crit hc sep cut adj r s hi hj cert241483_301_90
      · exact incompatible crit hc sep cut adj r s hi hj cert241483_303_90
    · exfalso
      rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact incompatible crit hc sep cut adj r s hi hj cert241483_289_92
      · exact incompatible crit hc sep cut adj r s hi hj cert241483_291_92
      · exact incompatible crit hc sep cut adj r s hi hj cert241483_293_92
      · exact incompatible crit hc sep cut adj r s hi hj cert241483_295_92
      · exact incompatible crit hc sep cut adj r s hi hj cert241483_297_92
      · exact incompatible crit hc sep cut adj r s hi hj cert241483_299_92
      · exact incompatible crit hc sep cut adj r s hi hj cert241483_301_92
      · exact incompatible crit hc sep cut adj r s hi hj cert241483_303_92
    · exfalso
      rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact incompatible crit hc sep cut adj r s hi hj cert241483_289_94
      · exact incompatible crit hc sep cut adj r s hi hj cert241483_291_94
      · exact incompatible crit hc sep cut adj r s hi hj cert241483_293_94
      · exact incompatible crit hc sep cut adj r s hi hj cert241483_295_94
      · exact incompatible crit hc sep cut adj r s hi hj cert241483_297_94
      · exact incompatible crit hc sep cut adj r s hi hj cert241483_299_94
      · exact incompatible crit hc sep cut adj r s hi hj cert241483_301_94
      · exact incompatible crit hc sep cut adj r s hi hj cert241483_303_94
  have req := s.requests
  rw [one] at req
  have st (u : Labels) (h : IndexBasic.stable 241483 u = true) : Stable G t u :=
    fun a ha b hb e => of_decide_eq_true h a ha b hb ((adj _ _).mp e)
  obtain ⟨p,hm,hs⟩ := req (labels 112) (labels 14) (by decide) (by decide) (by decide)
    (st _ (by decide)) (st _ (by decide))
  have eq := determined p adj hm hs
  exact eq ▸ hm

theorem exclude241483
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G) (hc : PaperFour.Cut G T)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 241483 i j = true) : False :=
  Set.disjoint_left.mp (family_disjoint t crit sep cut)
    (forced lit crit hc sep cut ha hb adj)
    (forced lit crit hc ⟨sep.1.symm,fun x hx y hy h => sep.2 y hy x hx h.symm⟩
      (fun x => (cut x).trans and_comm) hb ha adj)
#print axioms exclude241483
end Section6Pilot.JointCase
