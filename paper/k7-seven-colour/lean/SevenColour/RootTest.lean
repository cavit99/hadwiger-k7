import SevenColour.KempeTarget
import SevenColour.Labelled

namespace SevenColour.Kempe
open C21 C21.Graph Finset

/-- The owners of the six roots are fixed. The other three labels
are independent and see their owners. Every pair is accounted for. -/
def RootTest (m : ℕ) (r : Fin 6 → Label) (o : Label → Fin 6) (E : List (Fin 5 × Fin 5)) : Prop :=
  E.length ≤ 6 ∧
  (∀ i, o (r i) = i) ∧
  (∀ a, r (o a) ≠ a → Arc m a (r (o a))) ∧
  (∀ a b, r (o a) ≠ a → r (o b) ≠ b → ¬ Arc m a b) ∧
  ∀ i j, i ≠ j → (pendant (demand E)).Adj i j ∨
    ∃ a b, o a = i ∧ o b = j ∧ Arc m a b

set_option synthInstance.maxSize 2048 in
instance (m r o E) : Decidable (RootTest m r o E) := by
  unfold RootTest
  simp only [pendant,demand,Arc]
  infer_instance

variable {G : Graph} {u : Fin G.n} {m : ℕ}

theorem RootTest.reject (five : FiveTargets) (leaf : AddLeaf)
    (crit : CriticalAt 7 G) (free : ¬ IsMinor K7 G.graph) (L : Realises G u m)
    {r : Fin 6 → Label} {o : Label → Fin 6} {E : List (Fin 5 × Fin 5)}
    (test : RootTest m r o E) : False := by
  classical
  obtain ⟨short,fixed,assigned,indep,cover⟩ := test
  let roots : Fin 6 ↪ Fin G.n :=
    (⟨r,Function.LeftInverse.injective (show Function.LeftInverse o r from fixed)⟩ :
      Fin 6 ↪ Label).trans L.label
  let owner (x) := o (Function.invFun L.label x)
  have own (a) : owner (L.label a) = o a :=
    congrArg o (Function.leftInverse_invFun L.label.injective a)
  let T := (G.neighbours u).filter fun x => roots (owner x) ≠ x
  have mem (a) : L.label a ∈ T ↔ r (o a) ≠ a := by
    rw [mem_filter,own,mem_neighbours]
    change _ ∧ L.label (r (o a)) ≠ L.label a ↔ _
    simp only [L.at_root,true_and,L.label.injective.ne_iff]
  have nonempty : T.Nonempty := by
    by_contra empty
    have onto : Function.Surjective r := by
      intro a
      refine ⟨o a,?_⟩
      by_contra h
      exact empty ⟨_,(mem a).mpr h⟩
    have count := Fintype.card_le_of_surjective _ onto
    simp [Label] at count
  have inN (a) : L.label a ∈ G.neighbours u := (mem_neighbours _ _ _).mpr (L.at_root a)
  have pick (x) (m : x ∈ T) := (L.onto x).mp ((mem_neighbours _ _ _).mp (mem_filter.mp m).1)
  have self (i) : owner (roots i) = i := (own (r i)).trans (fixed i)
  refine exclude (T := T) (r := roots) crit free (filter_subset _ _) ?_ nonempty ?_ owner self ?_
    _ (demand_forces five leaf E short) ?_
  · intro x hx y hy e
    obtain ⟨a,rfl⟩ := pick x hx
    obtain ⟨b,rfl⟩ := pick y hy
    exact indep a b ((mem a).mp hx) ((mem b).mp hy) ((L.adj a b).mp e)
  · intro x
    constructor
    · intro h
      obtain ⟨n,t⟩ := mem_sdiff.mp h
      exact ⟨owner x,by_contra fun ne => t (mem_filter.mpr ⟨n,ne⟩)⟩
    rintro ⟨i,rfl⟩
    refine mem_sdiff.mpr ⟨inN (r i),?_⟩
    intro m
    exact (mem_filter.mp m).2 (congrArg roots (self i))
  · intro x hx
    obtain ⟨a,rfl⟩ := pick x hx
    rw [own]
    exact (L.adj _ _).mpr (assigned a ((mem a).mp hx))
  intro i j ne
  rcases cover i j ne with e | ⟨a,b,ai,bj,edge⟩
  · exact Or.inl e
  exact Or.inr ⟨_,inN a,_,inN b,(own a).trans ai,(own b).trans bj,(L.adj _ _).mpr edge⟩

#print axioms RootTest.reject

def Direct (m : ℕ) (a b c : Label) : Prop :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ (∀ i : Label, 2 ≤ (row m i).card) ∧ Test m a ∧ Test m b ∧ Test m c

instance (m a b c) : Decidable (Direct m a b c) := by unfold Direct; infer_instance

inductive Certified (m : ℕ) : Prop
  | direct (a b c : Label) : Direct m a b c → Certified m
  | reject (r : Fin 6 → Label) (o : Label → Fin 6) (E : List (Fin 5 × Fin 5)) :
      RootTest m r o E → Certified m

theorem Certified.apply (checked : Certified m) (five : FiveTargets) (leaf : AddLeaf)
    (crit : CriticalAt 7 G) (free : ¬ IsMinor K7 G.graph) (L : Realises G u m) :
    (∀ v, G.graph.Adj u v → 2 ≤ G.trianglesOn u v) ∧
    ∃ T : Finset (Fin G.n), T.card = 3 ∧ ∀ b ∈ T, Eligible G u b := by
  rcases checked with ⟨a,b,c,ab,ac,bc,deg,ta,tb,tc⟩ | ⟨r,o,E,test⟩
  · constructor
    · intro v hv
      obtain ⟨i,rfl⟩ := (L.onto _).mp hv
      rw [triangles,L.count]
      exact deg i
    refine ⟨({a,b,c} : Finset Label).image L.label,?_,?_⟩
    · rw [card_image_of_injective _ L.label.injective,card_insert_of_not_mem (by simp [ab,ac]),
        card_insert_of_not_mem (by simp [bc]),card_singleton]
    intro v m
    obtain ⟨i,hi,rfl⟩ := mem_image.mp m
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact L.eligible ta
    · exact L.eligible tb
    exact L.eligible tc
  exact (test.reject five leaf crit free L).elim

#print axioms Certified.apply
end SevenColour.Kempe
