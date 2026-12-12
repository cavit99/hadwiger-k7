import SevenColour.KempeAttach
import C21.RootedSeparation

/-! Only the five-vertex, six-edge theorem and addition of a pendant
edge are needed. The sixth label is always the leaf, adjacent to label zero.
Inactive host vertices (colour none) model passage to the induced graph. -/
namespace SevenColour.Kempe
open C21 C21.Graph C21.Graph.RootedSeparation Finset

/-- Property (*) with a labelled transversal. Only demanded pairs need paths. -/
def StarProperty {n : ℕ} (H : SimpleGraph (Fin n)) : Prop :=
  ∀ (G : Graph) (r : Fin n ↪ Fin G.n) (c : Fin G.n → Option (Fin n)),
    (∀ i, c (r i) = some i) →
    (∀ x y i, G.graph.Adj x y → c x = some i → c y ≠ some i) →
    (∀ i j, H.Adj i j → Within G.graph (fun x => c x = some i ∨ c x = some j) (r i) (r j)) →
    ∃ M : Model H G.graph, (∀ i, M.bag i (r i)) ∧ ∀ i x, M.bag i x → c x ≠ none

def pendant (H : SimpleGraph (Fin 5)) : SimpleGraph (Fin 6) where
  Adj i j := (i = 5 ∧ j = 0) ∨ (j = 5 ∧ i = 0) ∨
    ∃ a b : Fin 5, a.castSucc = i ∧ b.castSucc = j ∧ H.Adj a b
  symm := by
    rintro i j (e | e | ⟨a,b,m,n,h⟩)
    · exact Or.inr (Or.inl e)
    · exact Or.inl e
    exact Or.inr (Or.inr ⟨b,a,n,m,h.symm⟩)
  loopless := by
    rintro i (⟨rfl,e⟩ | ⟨rfl,e⟩ | ⟨a,b,m,n,h⟩)
    · contradiction
    · contradiction
    exact h.ne (Fin.ext (congrArg (@Fin.val 6) (m.trans n.symm)))

/-- Kriesell–Mohr, Theorem 7. -/
def FiveTargets : Prop := ∀ H : SimpleGraph (Fin 5), edgeCount H ≤ 6 → StarProperty H

/-- Kriesell–Mohr, Lemma 1, specialised to a new leaf at label zero. -/
def AddLeaf : Prop := ∀ H : SimpleGraph (Fin 5), StarProperty H → StarProperty (pendant H)

def demand (E : List (Fin 5 × Fin 5)) : SimpleGraph (Fin 5) where
  Adj a b := a ≠ b ∧ ((a,b) ∈ E ∨ (b,a) ∈ E)
  symm := fun _ _ e => ⟨e.1.symm,e.2.symm⟩
  loopless := fun _ h => h.1 rfl

theorem demand_size (E : List (Fin 5 × Fin 5)) : edgeCount (demand E) ≤ E.length := by
  classical
  let f (p : Fin 5 × Fin 5) := s(p.1,p.2)
  have sub : (demand E).edgeFinset ⊆ E.toFinset.image f := by
    intro p
    induction p using Sym2.inductionOn with
    | _ a b =>
      intro m
      obtain ⟨_,h | h⟩ := SimpleGraph.mem_edgeFinset.mp m
      · exact mem_image.mpr ⟨(a,b),List.mem_toFinset.mpr h,rfl⟩
      exact mem_image.mpr ⟨(b,a),List.mem_toFinset.mpr h,Sym2.eq_swap⟩
  unfold edgeCount
  rw [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card]
  exact (card_le_card sub).trans (card_image_le.trans (List.toFinset_card_le _))

theorem demand_forces (five : FiveTargets) (leaf : AddLeaf)
    (E : List (Fin 5 × Fin 5)) (short : E.length ≤ 6) : Forces (pendant (demand E)) := by
  intro G r c web
  obtain ⟨M,roots,live⟩ := leaf _ (five _ ((demand_size E).trans short))
    G r c web.roots web.proper (fun i j _ => web.paths i j)
  exact ⟨⟨M,roots,live⟩⟩

#print axioms demand_forces

end SevenColour.Kempe
