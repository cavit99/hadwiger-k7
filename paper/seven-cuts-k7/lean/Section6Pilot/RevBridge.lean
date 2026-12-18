import Section6Pilot.RevBridgeContact
import PaperFour.ReversibleSplitWithPresplitAndProtectedCarriers

/-! Family-level form of rules.py:rev_enhanced. One invocation covers one
ordered pair of triples on one side; the conclusions share a single hand. -/
namespace Section6Pilot.RevBridge
open C21 C21.Graph Finset Section6Pilot.StableEnd
open scoped Classical
variable {G : Graph} {A B T U V R S : Finset (Fin G.n)} {p q z t : Fin G.n}
  {f g : Fin G.n → Fin 6} {e : Fin 7 ≃ ↥T}

theorem normalize (part : T = U ∪ V ∪ {z}) (dis : Disjoint U V) (hz : z ∉ U ∪ V)
    (start : Own G e A {U,V}) :
    ∃ f, Good G (A ∪ T) f ∧ (∀ x ∈ U, f x = 0) ∧ (∀ x ∈ V, f x = 1) ∧ f z = 2 := by
  obtain ⟨w,hw,h⟩ := own_iff.mp start
  let a := fun x => if x ∈ U then (0 : Fin 6) else if x ∈ V then 1 else 2
  have zU : z ∉ U := fun h => hz (mem_union_left _ h)
  have zV : z ∉ V := fun h => hz (mem_union_right _ h)
  have au : ∀ x ∈ U, a x = 0 := fun x hx => by simp [a,hx]
  have av : ∀ x ∈ V, a x = 1 := fun x hx => by
    simp [a,hx,show x ∉ U from fun hu => disjoint_left.mp dis hu hx]
  have az : a z = 2 := by simp [a,zU,zV]
  have eq : ∀ x ∈ T, ∀ y ∈ T, w x = w y ↔ a x = a y := by
    intro x hx y hy
    by_cases ne : x = y
    · simp [ne]
    rw [h x hx y hy ne]
    simp only [mem_insert,mem_singleton,exists_eq_or_imp,exists_eq_left]
    constructor
    · rintro (⟨u,v⟩|⟨u,v⟩)
      · exact (au x u).trans (au y v).symm
      · exact (av x u).trans (av y v).symm
    intro he
    simp only [part,mem_union,mem_singleton] at hx hy
    rcases hx with (u|v)|rfl <;> rcases hy with (u'|v')|rfl
    · exact .inl ⟨u,u'⟩
    · simp [au _ u,av _ v'] at he
    · simp [au _ u,az] at he
    · simp [av _ v,au _ u'] at he
    · exact .inr ⟨v,v'⟩
    · simp [av _ v,az] at he
    · simp [az,au _ u'] at he
    · simp [az,av _ v'] at he
    · exact (ne rfl).elim
  obtain ⟨σ,hσ⟩ := PaperFour.AllGlue.exists_equiv_carry w a T eq
  exact ⟨σ ∘ w,fun x hx y hy adj => σ.injective.ne (hw x hx y hy adj),
    fun x hx => (hσ x (by simp [part,hx])).trans (au x hx),
    fun x hx => (hσ x (by simp [part,hx])).trans (av x hx),
    (hσ z (by simp [part])).trans az⟩

theorem splitOwn (part : T = U ∪ V ∪ {z}) (ht : t ∈ V)
    (hg : Good G (A ∪ T) g) (zero : ∀ u ∈ U, g u = 0)
    (gp : ∀ x ∈ V.erase t, g x = 1) (gz : g z = 2)
    (gt : g t ∈ ({3,4,5} : Finset (Fin 6))) :
    Own G e A {U,V.erase t} := by
  let σ := Equiv.swap (g t) (3 : Fin 6)
  have fix : σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 2 :=
    (by decide : ∀ k ∈ ({3,4,5} : Finset (Fin 6)),
      Equiv.swap k 3 0 = 0 ∧ Equiv.swap k 3 1 = 1 ∧ Equiv.swap k 3 2 = 2) _ gt
  have hu : ∀ x ∈ U, (σ ∘ g) x = 0 := fun x hx => by simp [zero x hx,fix.1]
  have h := mode (e := e) (f := σ ∘ g) (X := U) (k := 3) (A := A) part ht
    (fun x hx y hy a => σ.injective.ne (hg x hx y hy a))
    (fun x hx => by simp [gp x hx,fix.2.1]) (by simp [gz,fix.2.2])
    (by simp [σ]) (.inr rfl)
    (fun x hx => by rw [hu x hx]; decide)
    (fun x hx y hy _ => by rw [hu x hx,hu y hy]; simp [hx,hy]) (Subset.refl _)
  simpa using h

/-- The stable test has priority. On the other branch zt must itself be
stable, and only the double ownership guard forces the extra rainbow. -/
def Hand (G : Graph) {T : Finset (Fin G.n)} (e : Fin 7 ≃ ↥T)
    (A B U V : Finset (Fin G.n)) (z t : Fin G.n) :=
  let stable := G.graph.IsIndepSet (↑(insert z (V.erase t)) : Set (Fin G.n))
  Own G e A {U,V.erase t} ∧
    ((stable ∧ G.graph.Adj z t ∧ EndOptions G e A B U V z t) ∨
     (¬ stable ∧ ¬ G.graph.Adj z t ∧ (∀ d ∈ U, Detach G e A U V t d) ∧
       (Own G e A {U,V.erase t,{z,t}} → Own G e A {V})))

set_option maxHeartbeats 1000000 in
/-- All three unconditional splits, or one shared reversible hand.
No split, path, auxiliary selector or opposite-side colouring is assumed. -/
theorem rev_enhanced
    (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : A.Nonempty) (hb : B.Nonempty)
    (part : T = U ∪ V ∪ {z}) (hu : U.card = 3) (hv : V.card = 3)
    (dis : Disjoint U V) (hz : z ∉ U ∪ V)
    (alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3)
    (start : Own G e A {U,V}) :
    (∀ a ∈ V, Own G e A {U,V.erase a}) ∨ ∃ t ∈ V, Hand G e A B U V z t := by
  by_cases all : ∀ a ∈ V, Own G e A {U,V.erase a}
  · exact .inl all
  right
  push Not at all
  obtain ⟨a,ha',miss⟩ := all
  obtain ⟨w,hw,wu,wv,wz⟩ := normalize part dis hz start
  obtain ⟨t,f,g,S,R,ht,hf,hg,zero,one,fz,gz,gt,gp,rev,sD,sT,sc,scol,rD,rT,rc,rcol,path⟩ :=
    PaperFour.ReversibleSplitWithPresplitAndProtectedCarriers.reversible_split_with_presplit_and_protected_carriers
      G T A B U V z w crit sep cut ha part hu hv dis hz alpha hw wu wv wz
      ⟨a,ha',by
        rintro ⟨c,hc,cu,cp,cz,ca⟩
        exact miss (splitOwn part ha' hc cu cp cz ca)⟩
  have split := splitOwn (e := e) (A := A) part ht hg (fun u h => (zero u h).2)
    gp gz (by simp [gt])
  refine ⟨t,ht,split,?_⟩
  by_cases stable : G.graph.IsIndepSet (↑(insert z (V.erase t)) : Set (Fin G.n))
  · obtain ⟨edge,p,q,_,pair,res⟩ := stable_end crit conn sep cut ha hb part hu hv dis hz
      alpha ht stable hg hf (fun u h => (zero u h).2) one fz gz gt gp rev rD rT rc rcol path
    exact .inl ⟨stable,edge,endOptions part ht pair res⟩
  refine .inr ⟨stable,?_⟩
  have seen : ∃ p ∈ V.erase t, G.graph.Adj z p := by
    by_contra! h
    apply stable
    intro x hx y hy ne adj
    change x ∈ insert z (V.erase t) at hx
    change y ∈ insert z (V.erase t) at hy
    rcases mem_insert.mp hx with rfl|ux <;> rcases mem_insert.mp hy with rfl|uy
    · exact ne rfl
    · exact h _ uy adj
    · exact h _ ux adj.symm
    have vT : V ⊆ T := by rw [part]; exact fun _ h => mem_union_left _ (mem_union_right _ h)
    exact hf x (mem_union_right _ (vT (mem_erase.mp ux).2))
      y (mem_union_right _ (vT (mem_erase.mp uy).2)) adj
      ((one x (mem_erase.mp ux).2).trans (one y (mem_erase.mp uy).2).symm)
  obtain ⟨p,hp,edge⟩ := seen
  obtain ⟨q,hq⟩ := card_eq_one.mp (show ((V.erase t).erase p).card = 1 by
    rw [card_erase_of_mem hp,card_erase_of_mem ht,hv])
  have pq : p ≠ q := fun he => notMem_erase p (V.erase t) (by rw [hq,he]; simp)
  have pair : V.erase t = {p,q} := by rw [← hq,insert_erase hp]
  exact contact crit conn sep cut ha hb part hu hv dis hz alpha ht pq pair edge
    hf hg zero one fz gz gt gp rev sD sT sc scol rD rT rc rcol path split

#check rev_enhanced
#print axioms rev_enhanced
end Section6Pilot.RevBridge
