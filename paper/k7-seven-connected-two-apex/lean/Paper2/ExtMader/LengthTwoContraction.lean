module

public import Paper2.ExtMader.CriticalColouring

@[expose] public section

namespace Paper2.ExtMader

open Set SimpleGraph TreeContraction

variable {V : Type} {G : SimpleGraph V} {k : ℕ}

/-- Contract a length-two path whose middle vertex has no other neighbours.
The quotient can keep the colour of the two ends when they have the same
colour. The map keeps all other vertices distinct. -/
theorem suppress_two_edges [Finite V] (c : G.Coloring (Fin k))
    {a b d : V} (hab : G.Adj a b) (hbd : G.Adj b d) (had : a ≠ d)
    (hc : c a = c d) (hn : ∀ y, G.Adj b y → y = a ∨ y = d) :
    ∃ (W : Type) (_ : Finite W) (q : V → W) (cq : (quotientGraph G q).Coloring (Fin k)),
      order W < order V ∧
      (∀ w, (G.induce (q ⁻¹' {w})).Connected) ∧
      (∀ x, x ≠ b → cq (q x) = c x) ∧ cq (q b) = c a ∧
      (∀ x y, q x = q y → x = y ∨ x ∈ ({a,b,d} : Set V) ∧ y ∈ ({a,b,d} : Set V)) := by
  classical
  let W := {x : V // x ≠ b ∧ x ≠ d}
  let a' : W := ⟨a,hab.ne,had⟩
  let q (x : V) : W := if h : x = b ∨ x = d then a' else ⟨x,not_or.mp h⟩
  have hqa : q a = a' := by simp [q,hab.ne,had,a']
  have hqb : q b = a' := by simp [q]
  have hqd : q d = a' := by simp [q]
  have hs : Function.Surjective q := by
    intro x
    exact ⟨x.1,by simp [q,x.2.1,x.2.2]⟩
  have hlt : order W < order V := by
    let := Fintype.ofFinite V
    let := Fintype.ofFinite W
    simp only [order,Nat.card_eq_fintype_card]
    exact Fintype.card_lt_of_surjective_not_injective q hs (fun h => hab.ne (h (hqa.trans hqb.symm)))
  have hclass (x y : V) (h : q x = q y) :
      x = y ∨ x ∈ ({a,b,d} : Set V) ∧ y ∈ ({a,b,d} : Set V) := by
    by_cases hx : x = b ∨ x = d <;> by_cases hy : y = b ∨ y = d
    · exact Or.inr ⟨Or.inr hx,Or.inr hy⟩
    · right
      refine ⟨Or.inr hx,Or.inl ?_⟩
      exact (congrArg Subtype.val (by simpa only [q,dite_eq_left hx,dite_eq_right hy] using h)).symm
    · right
      refine ⟨Or.inl ?_,Or.inr hy⟩
      exact congrArg Subtype.val (by simpa only [q,dite_eq_right hx,dite_eq_left hy] using h)
    · exact Or.inl (congrArg Subtype.val (by simpa only [q,dite_eq_right hx,dite_eq_right hy] using h))
  have heqfib : q ⁻¹' {a'} = ({a,b,d} : Set V) := by
    ext x
    constructor
    · intro hx
      rcases hclass x a ((Set.mem_singleton_iff.mp hx).trans hqa.symm) with he | he
      · exact Or.inl he
      · exact he.1
    · rintro (rfl | rfl | rfl)
      · exact hqa
      · exact hqb
      · exact hqd
  have hconn (w : W) : (G.induce (q ⁻¹' {w})).Connected := by
    by_cases hw : w = a'
    · subst w
      rw [heqfib]
      let p : G.Walk a d := Walk.cons hab (Walk.cons hbd Walk.nil)
      have h : {x | x ∈ p.support} = ({a,b,d} : Set V) := by
        ext x
        simp [p]
      rw [← h]
      exact p.connected_induce_support
    · have hf : q ⁻¹' {w} = {w.1} := by
        ext x
        have hy : q w.1 = w := by simp [q,w.2.1,w.2.2]
        refine ⟨?_,fun h => (Set.mem_singleton_iff.mp h).symm ▸ hy⟩
        intro hx
        have h := hclass x w.1 ((Set.mem_singleton_iff.mp hx).trans hy.symm)
        rcases h with h | ⟨_,h⟩
        · exact h
        · rcases h with h | h | h
          · exact (hw (Subtype.ext h)).elim
          · exact (w.2.1 h).elim
          · exact (w.2.2 h).elim
      rw [hf]
      simp
  have hcolour (x : V) (hx : x ≠ b) : c (q x).1 = c x := by
    by_cases hd : x = d
    · subst x
      rw [hqd]
      exact hc
    · simp [q,hx,hd]
  have hproper (u v : W) (h : (quotientGraph G q).Adj u v) : c u.1 ≠ c v.1 := by
    obtain ⟨hne,x,y,rfl,rfl,hxy⟩ := h
    have hx : x ≠ b := by
      rintro rfl
      rcases hn y hxy with rfl | rfl
      · exact hne (hqb.trans hqa.symm)
      · exact hne (hqb.trans hqd.symm)
    have hy : y ≠ b := by
      rintro rfl
      rcases hn x hxy.symm with rfl | rfl
      · exact hne (hqa.trans hqb.symm)
      · exact hne (hqd.trans hqb.symm)
    rw [hcolour x hx,hcolour y hy]
    exact c.valid hxy
  refine ⟨W,inferInstance,q,⟨fun w => c w.1,hproper _ _⟩,hlt,hconn,hcolour,?_,hclass⟩
  change c (q b).1 = c a
  rw [hqb]

end Paper2.ExtMader
