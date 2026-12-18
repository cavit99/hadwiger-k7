import PaperFour

namespace PaperFour.JoinSeven
open C21 C21.Graph Finset
open scoped Classical
def modelReindex {W W' V : Type*} {H : SimpleGraph W} {H' : SimpleGraph W'}
    {G : SimpleGraph V} (e : W ≃ W')
    (he : ∀ a b, H.Adj a b ↔ H'.Adj (e a) (e b)) (M : Model H G) : Model H' G where
  bag w v := M.bag (e.symm w) v
  inhabited w := M.inhabited (e.symm w)
  exclusive := by
    intro i j x hi hj
    exact e.symm.injective (M.exclusive hi hj)
  connected := by
    intro i x y hx hy
    exact M.connected hx hy
  contact := by
    intro i j hij
    have hAdj : H.Adj (e.symm i) (e.symm j) := by
      apply (he (e.symm i) (e.symm j)).mpr
      rw [Equiv.apply_symm_apply e i, Equiv.apply_symm_apply e j]
      exact hij
    obtain ⟨x, y, hx, hy, hxy⟩ := M.contact hAdj
    exact ⟨x, y, hx, hy, hxy⟩

theorem top_equiv_adj {W W' : Type*} (e : W ≃ W') :
    ∀ a b, (⊤ : SimpleGraph W).Adj a b ↔ (⊤ : SimpleGraph W').Adj (e a) (e b) := by
  intro a b
  simp only [SimpleGraph.top_adj]
  exact e.injective.ne_iff.symm

theorem isMinor_reindex {W W' V : Type*} {H : SimpleGraph W} {H' : SimpleGraph W'}
    {G : SimpleGraph V} (e : W ≃ W')
    (he : ∀ a b, H.Adj a b ↔ H'.Adj (e a) (e b)) (h : IsMinor H G) : IsMinor H' G := by
  obtain ⟨M⟩ := h
  exact ⟨modelReindex e he M⟩
def cliquePlusTwoBag (G : Graph) (S B C : Finset (Fin G.n))
    (i : Option (Option ↥S)) (v : Fin G.n) : Prop :=
  i.elim (v ∈ B) (fun j => j.elim (v ∈ C) (fun s => v = s.1))

theorem clique_plus_two_indexed (G : Graph) (S B C : Finset (Fin G.n))
    (hS : S.card = 5)
    (hclique : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.graph.Adj x y)
    (hSB : Disjoint S B) (hSC : Disjoint S C) (hBC : Disjoint B C)
    (hBconn : ∀ x ∈ B, ∀ y ∈ B, Within G.graph (fun v => v ∈ B) x y)
    (hCconn : ∀ x ∈ C, ∀ y ∈ C, Within G.graph (fun v => v ∈ C) x y)
    (hSB_adj : ∀ x ∈ S, ∃ y ∈ B, G.graph.Adj x y)
    (hSC_adj : ∀ x ∈ S, ∃ y ∈ C, G.graph.Adj x y)
    (hBC_adj : ∃ x ∈ B, ∃ y ∈ C, G.graph.Adj x y) :
    C21.IsMinor (⊤ : SimpleGraph (Option (Option ↥S))) G.graph := by
  refine ⟨{
    bag := cliquePlusTwoBag G S B C
    inhabited := by
      have hSne : ∃ s, s ∈ S := by
        refine Finset.card_pos.mp ?_
        rw [hS]
        exact Nat.succ_pos 4
      obtain ⟨s0, hs0⟩ := hSne
      intro i
      cases i with
      | none =>
        obtain ⟨y, hy, hadj⟩ := hSB_adj s0 hs0
        exact ⟨y, hy⟩
      | some io =>
        cases io with
        | none =>
          obtain ⟨y, hy, hadj⟩ := hSC_adj s0 hs0
          exact ⟨y, hy⟩
        | some s =>
          exact ⟨s.1, rfl⟩
    exclusive := by
      intro i j x hi hj
      cases i with
      | none =>
        cases j with
        | none => rfl
        | some jo =>
          cases jo with
          | none =>
            have hiB : x ∈ B := hi
            have hjC : x ∈ C := hj
            exact absurd rfl ((Finset.disjoint_iff_ne.mp hBC) x hiB x hjC)
          | some t =>
            have hiB : x ∈ B := hi
            have hj' : x = t.1 := hj
            exact absurd hj'.symm ((Finset.disjoint_iff_ne.mp hSB) t.1 t.2 x hiB)
      | some io =>
        cases io with
        | none =>
          cases j with
          | none =>
            have hiC : x ∈ C := hi
            have hjB : x ∈ B := hj
            exact absurd rfl ((Finset.disjoint_iff_ne.mp hBC) x hjB x hiC)
          | some jo =>
            cases jo with
            | none => rfl
            | some t =>
              have hiC : x ∈ C := hi
              have hj' : x = t.1 := hj
              exact absurd hj'.symm ((Finset.disjoint_iff_ne.mp hSC) t.1 t.2 x hiC)
        | some s =>
          cases j with
          | none =>
            have hi' : x = s.1 := hi
            have hjB : x ∈ B := hj
            exact absurd hi'.symm ((Finset.disjoint_iff_ne.mp hSB) s.1 s.2 x hjB)
          | some jo =>
            cases jo with
            | none =>
              have hi' : x = s.1 := hi
              have hjC : x ∈ C := hj
              exact absurd hi'.symm ((Finset.disjoint_iff_ne.mp hSC) s.1 s.2 x hjC)
            | some t =>
              have hi' : x = s.1 := hi
              have hj' : x = t.1 := hj
              have heq : s = t := Subtype.ext (hi'.symm.trans hj')
              cases heq
              rfl
    connected := by
      intro i x y hx hy
      cases i with
      | none =>
        exact hBconn x hx y hy
      | some io =>
        cases io with
        | none =>
          exact hCconn x hx y hy
        | some s =>
          have hx' : x = s.1 := hx
          have hy' : y = s.1 := hy
          subst hx'
          subst hy'
          exact Within.refl rfl
    contact := by
      intro i j hij
      rw [SimpleGraph.top_adj] at hij
      cases i with
      | none =>
        cases j with
        | none => exact absurd rfl hij
        | some jo =>
          cases jo with
          | none =>
            obtain ⟨x, hx, y, hy, hxy⟩ := hBC_adj
            exact ⟨x, y, hx, hy, hxy⟩
          | some s =>
            obtain ⟨y, hy, hadj⟩ := hSB_adj s.1 s.2
            exact ⟨y, s.1, hy, rfl, hadj.symm⟩
      | some io =>
        cases io with
        | none =>
          cases j with
          | none =>
            obtain ⟨x, hx, y, hy, hxy⟩ := hBC_adj
            exact ⟨y, x, hy, hx, hxy.symm⟩
          | some jo =>
            cases jo with
            | none => exact absurd rfl hij
            | some s =>
              obtain ⟨y, hy, hadj⟩ := hSC_adj s.1 s.2
              exact ⟨y, s.1, hy, rfl, hadj.symm⟩
        | some s =>
          cases j with
          | none =>
            obtain ⟨y, hy, hadj⟩ := hSB_adj s.1 s.2
            exact ⟨s.1, y, rfl, hy, hadj⟩
          | some jo =>
            cases jo with
            | none =>
              obtain ⟨y, hy, hadj⟩ := hSC_adj s.1 s.2
              exact ⟨s.1, y, rfl, hy, hadj⟩
            | some t =>
              have hst : s ≠ t := by
                intro h
                cases h
                exact hij rfl
              have hval : s.1 ≠ t.1 := fun h => hst (Subtype.ext h)
              exact ⟨s.1, t.1, rfl, rfl, hclique s.1 s.2 t.1 t.2 hval⟩
  }⟩

theorem clique_plus_two : ∀ (G : Graph) (S B C : Finset (Fin G.n)), S.card = 5 →
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.graph.Adj x y) →
    Disjoint S B → Disjoint S C → Disjoint B C →
    (∀ x ∈ B, ∀ y ∈ B, Within G.graph (fun v => v ∈ B) x y) →
    (∀ x ∈ C, ∀ y ∈ C, Within G.graph (fun v => v ∈ C) x y) →
    (∀ x ∈ S, ∃ y ∈ B, G.graph.Adj x y) →
    (∀ x ∈ S, ∃ y ∈ C, G.graph.Adj x y) →
    (∃ x ∈ B, ∃ y ∈ C, G.graph.Adj x y) →
    C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  intro G S B C hS hclique hSB hSC hBC hBconn hCconn hSB_adj hSC_adj hBC_adj
  have hM : C21.IsMinor (⊤ : SimpleGraph (Option (Option ↥S))) G.graph :=
    clique_plus_two_indexed G S B C hS hclique hSB hSC hBC hBconn hCconn hSB_adj
      hSC_adj hBC_adj
  have hcard : Fintype.card (Option (Option ↥S)) = Fintype.card (Fin 7) := by
    rw [Fintype.card_fin, Fintype.card_option, Fintype.card_option, Fintype.card_coe, hS]
  let e : Option (Option ↥S) ≃ Fin 7 := Fintype.equivOfCardEq hcard
  exact isMinor_reindex e (top_equiv_adj e) hM

end PaperFour.JoinSeven

#print axioms PaperFour.JoinSeven.clique_plus_two
