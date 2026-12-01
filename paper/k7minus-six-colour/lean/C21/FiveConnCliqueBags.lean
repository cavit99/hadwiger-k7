import C21.RootedSeparation

/-! Extend a rooted five-clique model by two adjacent connected pairs. -/

namespace C21.Graph.FiveConn

open RootedSeparation

variable {G : Graph}

/-- The five bags on B and the two pairs outside its closed side give
all twenty-one contacts of a seven-clique. -/
theorem cliqueWithPairs {r : Fin 5 ↪ Fin G.n} {B : Finset (Fin G.n)}
    (K : RootedModel (⊤ : SimpleGraph (Fin 5)) G r B id) {a u c w : Fin G.n}
    (au : G.graph.Adj a u) (cw : G.graph.Adj c w) (ac : G.graph.Adj a c)
    (away : ∀ z ∈ ({a,u,c,w} : Finset _), z ∉ B ∪ rootSet r)
    (dis : Disjoint ({a,u} : Finset _) {c,w})
    (left : ∀ i, G.graph.Adj (r i) a ∨ G.graph.Adj (r i) u)
    (right : ∀ i, G.graph.Adj (r i) c ∨ G.graph.Adj (r i) w) :
    IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  classical
  let C : Bool → Finset (Fin G.n) := fun b => if b then {c,w} else {a,u}
  have apart {b i z} (cz : z ∈ C b) (kz : K.bag i z) : False := by
    apply away z _ (Finset.mem_union.mpr (K.support i z kz))
    cases b <;> simp only [C, Bool.false_eq_true, if_false, if_true, Finset.mem_insert, Finset.mem_singleton] at cz ⊢ <;> tauto
  have pairConn {s t : Fin G.n} (st : G.graph.Adj s t) :
      ∀ p ∈ ({s,t} : Finset _), ∀ q ∈ ({s,t} : Finset _),
        Within G.graph (· ∈ ({s,t} : Finset _)) p q := by
    intro p hp q hq
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact .refl (by simp)
    · exact .step (.refl (by simp)) st (by simp)
    · exact .step (.refl (by simp)) st.symm (by simp)
    · exact .refl (by simp)
  have cross (i : Fin 5) (b : Bool) : ∃ z ∈ C b, G.graph.Adj (r i) z := by
    cases b
    · rcases left i with h|h
      · exact ⟨a,by simp [C],h⟩
      · exact ⟨u,by simp [C],h⟩
    · rcases right i with h|h
      · exact ⟨c,by simp [C],h⟩
      · exact ⟨w,by simp [C],h⟩
  let bag : Fin 5 ⊕ Bool → Fin G.n → Prop := Sum.elim K.bag (fun b z => z ∈ C b)
  have M : Model (⊤ : SimpleGraph (Fin 5 ⊕ Bool)) G.graph := {
    bag := bag
    inhabited := by
      rintro (i | (_|_))
      · exact K.inhabited i
      · exact ⟨a,by simp [bag,C]⟩
      · exact ⟨c,by simp [bag,C]⟩
    exclusive := by
      rintro (i|b) (j|d) z hi hj
      · exact congrArg Sum.inl (K.exclusive hi hj)
      · exact (apart hj hi).elim
      · exact (apart hi hj).elim
      · cases b <;> cases d
        · rfl
        · exact (Finset.disjoint_left.mp dis hi hj).elim
        · exact (Finset.disjoint_left.mp dis hj hi).elim
        · rfl
    connected := by
      rintro (i | (_|_)) x y hx hy
      · exact K.connected hx hy
      · exact pairConn au x hx y hy
      · exact pairConn cw x hx y hy
    contact := by
      rintro (i|b) (j|d) ne
      · exact K.contact (show i ≠ j from fun h => ne (congrArg Sum.inl h))
      · obtain ⟨z,hz,e⟩ := cross i d
        exact ⟨r i,z,K.rooted i,hz,e⟩
      · obtain ⟨z,hz,e⟩ := cross j b
        exact ⟨z,r j,hz,K.rooted j,e.symm⟩
      · cases b <;> cases d
        · exact (ne rfl).elim
        · exact ⟨a,c,by simp [bag,C],by simp [bag,C],ac⟩
        · exact ⟨c,a,by simp [bag,C],by simp [bag,C],ac.symm⟩
        · exact (ne rfl).elim }
  let e : Fin 7 ≃ Fin 5 ⊕ Bool := Fintype.equivOfCardEq (by decide)
  have relabel : IsMinor (⊤ : SimpleGraph (Fin 7)) (⊤ : SimpleGraph (Fin 5 ⊕ Bool)) :=
    ⟨Model.ofInjectiveHom e e.injective (fun {i j} ne => e.injective.ne ne)⟩
  exact relabel.trans ⟨M⟩

end C21.Graph.FiveConn
