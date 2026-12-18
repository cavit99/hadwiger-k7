import Section6Pilot.OrderFamilySplit
import PaperFour.OrderingAlternativesOnActualRims

/-! Family form of exactly the selected ordering rule types.
The same Selected disjunct is shared by every guarded conclusion.
The two unselected opposite-side option lists at rules.py:450 are not needed. -/
namespace Section6Pilot.OrderFamily
open C21 C21.Graph Finset Section6Pilot.Trade
open scoped Classical
variable {G : Graph} {A B T U I J : Finset (Fin G.n)} {p q z t : Fin G.n}
  (e : Fin 7 ≃ ↥T)

/-- The full-freedom branch yields all three singleton splits and the
rainbow on U. The label order on U is immaterial. -/
def Free (G : Graph) {T : Finset (Fin G.n)} (e : Fin 7 ≃ ↥T)
    (A U : Finset (Fin G.n)) (p q z t : Fin G.n) : Prop :=
  (∀ x ∈ U, Own G e A (pattern p q z t (fun v => if v = x then 5 else 0) 1 1 2 3)) ∧
  (∀ x y : Fin G.n, x ∈ U → y ∈ U → x ≠ y →
    Own G e A (pattern p q z t (fun v => if v = x then 5 else if v = y then 4 else 0) 1 1 2 3))

/-- Lines 425, 435, 440, 442, 444. No assumed colouring outputs.
The two endpoints need not have distinct neighbours in the marked pair. -/
theorem add_ordering
    (crit : SevenColour.CriticalAt 6 G) (hk : KConnected 7 G)
    (sep : G.Separated A B) (cut : ∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B)
    (ha : A.Nonempty) (hb : B.Nonempty)
    (nd : [p,q,z,t].Nodup) (part : T = U ∪ {p,q,z,t}) (dis : Disjoint U {p,q,z,t})
    (card : U.card = 3)
    (alpha : ∀ H ⊆ T, G.graph.IsIndepSet (↑H : Set (Fin G.n)) → H.card ≤ 3)
    (hz : G.graph.Adj z p ∨ G.graph.Adj z q) (ht : G.graph.Adj t p ∨ G.graph.Adj t q)
    (start : Own G e A (pattern p q z t (fun _ => 0) 1 1 2 3)) :
    Own G e A (pattern p q z t (fun _ => 0) 1 4 2 3) ∨
    (∃ u v, u ∈ U ∧ v ∈ U ∧ u ≠ v ∧ ¬ G.graph.Adj u z ∧ ¬ G.graph.Adj v t) ∧
    (Selected G e A B U p q z t ∨ Free G e A U p q z t) := by
  apply or_iff_not_imp_left.mpr
  intro blocked
  obtain ⟨nzt,f,R,S,l,hf,h0,fp,fq,fz,ft,hl,rs,ls,rt,lt,conn,link,rc,sc,lc⟩ :=
    actual e crit hk sep cut ha hb nd part dis card alpha hz ht start blocked
  obtain ⟨alt,risk⟩ :=
    PaperFour.OrderingAlternativesOnActualRims.ordering_alternatives_on_actual_rims
      G T A B U R S p q z t l f crit ha hb sep cut nd part dis card alpha
      (fun a b h₁ h₂ => hf a h₁ b h₂) ⟨fp,fq,fz,ft⟩ h0 hz nzt (.inl ht)
      hl rs ls rt lt conn link rc sc lc
  refine ⟨risk ht,?_⟩
  rcases alt with ⟨I,J,ni,nj,d,u,paint,b,c,pb,pc,mode,fixc,hi,hj,bj,ci⟩ | ⟨all,_⟩
  · left
    have sub : U ⊆ T := by rw [part]; exact subset_union_left
    have zT : z ∈ T := by simp [part]
    have tT : t ∈ T := by simp [part]
    have pT : p ∈ T := by simp [part]
    have qT : q ∈ T := by simp [part]
    have zU : z ∉ U := fun h => disjoint_left.mp dis h (by simp)
    have tU : t ∉ U := fun h => disjoint_left.mp dis h (by simp)
    have hb' : Proper G (B ∪ T) b := fun x hx y hy => pb x y hx hy
    have hc' : Proper G (B ∪ T) c := fun x hx y hy => pc x y hx hy
    have fixb : b p = 1 ∧ b q = 1 ∧ b z = 2 ∧ b t = 3 := by
      rcases mode with h | ⟨⟨bp,bq,_,bt⟩,_⟩
      · exact h
      exfalso
      rcases ht with h|h
      · exact pb t p (mem_union_right _ tT) (mem_union_right _ pT) h (bt.trans bp.symm)
      · exact pb t q (mem_union_right _ tT) (mem_union_right _ qT) h (bt.trans bq.symm)
    obtain ⟨bp,bq,bz,bt⟩ := fixb
    obtain ⟨cp,cq,cz,ct⟩ := fixc
    have bi : ∀ x ∈ I, b x = b z := fun x hx => (hi x hx).1.trans bz.symm
    have cj : ∀ x ∈ J, c x = c t := fun x hx => (hj x hx).1.trans ct.symm
    have ju := union_comm J I |>.trans u
    have diffb := avoids card sub alpha u b hb' z zT zU bi (fun x hx y hy => bj x y hx hy)
    have diffc := avoids card sub alpha ju c hc' t tT tU cj (fun x hx y hy => ci x y hx hy)
    refine select e card ni nj d u ⟨?_,?_,?_,?_,?_⟩
    · intro x hx
      exact fun adj => pb x z (mem_union_right _ (sub (u ▸ mem_union_left J hx)))
        (mem_union_right _ zT) adj (bi x hx)
    · intro x hx
      exact fun adj => pc x t (mem_union_right _ (sub (ju ▸ mem_union_left I hx)))
        (mem_union_right _ tT) adj (cj x hx)
    · obtain ⟨g,hg,⟨gp,gq,gz,gt⟩,gu,_⟩ := paint
      exact (pattern_iff e nd part dis _ _ _ _ _).mpr
        ⟨g,fun x hx y hy => hg x y hx hy,gu,gp,gq,gz,gt⟩
    · exact join e nd part dis u b hb' bp bq bz bt 2 (.inl rfl)
        (fun x hx => (hi x hx).1) (fun x hx y hy => bj x y hx hy)
        (fun x hx => ⟨by rw [← bz]; exact diffb x hx,by rw [← bt]; exact (hj x hx).2⟩)
    · exact join e nd part dis ju c hc' cp cq cz ct 3 (.inr rfl)
        (fun x hx => (hj x hx).1) (fun x hx y hy => ci x y hx hy)
        (fun x hx => ⟨(hi x hx).2,by rw [← ct]; exact diffc x hx⟩)
  · right
    have own (a : Fin G.n → Fin 6) (fresh : ∀ x ∈ U, a x ∈ ({0,4,5} : Finset (Fin 6))) :
        Own G e A (pattern p q z t a 1 1 2 3) := by
      obtain ⟨g,hg,⟨gp,gq,gz,gt⟩,gu,_⟩ := all a fresh
      exact (pattern_iff e nd part dis _ _ _ _ _).mpr
        ⟨g,fun x hx y hy => hg x y hx hy,gu,gp,gq,gz,gt⟩
    constructor
    · intro x _
      apply own
      intro v _
      split <;> simp
    · intro x y _ _ _
      apply own
      intro v _
      split_ifs <;> simp

#print axioms add_patterns
#print axioms add_ordering
end Section6Pilot.OrderFamily
