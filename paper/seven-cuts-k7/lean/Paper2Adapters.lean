import C21.Reduction
import Paper2.Basic

/-! Lean 4.35 bridge from C21 to Paper 2. -/

private theorem count_complement {α : Type} [Fintype α] (s : Finset α) (A B : Set α)
    (ha : ∀ a ∈ s, a ∉ A) (hb : ∀ a ∈ s, a ∉ B) :
    s.card ≤ (A ∪ B)ᶜ.ncard := by
  rw [← Set.ncard_coe_finset s]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  intro x hx
  simp only [Set.mem_compl_iff, Set.mem_union, not_or]
  exact ⟨ha x hx, hb x hx⟩

theorem C21.Graph.toPaper2Connected (k : ℕ) (G : C21.Graph) (h : C21.Graph.KConnected k G) :
    Paper2.IsKConnected k G.graph := by
  classical
  constructor
  · simpa [Paper2.order, Nat.card_eq_fintype_card, Fintype.card_fin] using h.1
  · intro A B hA hB hd hno
    have hk : k ≤ (G.boundary A.toFinset).card := by
      apply h.2
      · exact Set.toFinset_nonempty.mpr hA
      · exact Set.toFinset_nonempty.mpr hB
      · constructor
        · rw [← Finset.disjoint_coe, Set.coe_toFinset, Set.coe_toFinset]; exact hd
        · intro a ha b hb
          exact hno a (Set.mem_toFinset.mp ha) b (Set.mem_toFinset.mp hb)
    refine hk.trans (count_complement (G.boundary A.toFinset) A B ?_ ?_)
    · intro x hx
      exact Set.mem_toFinset.not.mp ((C21.mem_vertexBoundary G.graph A.toFinset x).mp hx).1
    · intro x hx hxb
      rcases (C21.mem_vertexBoundary G.graph A.toFinset x).mp hx with ⟨_, ⟨a, ha, hadj⟩⟩
      exact hno a (Set.mem_toFinset.mp ha) x hxb hadj

theorem C21.Graph.ofPaper2Connected (k : ℕ) (G : C21.Graph) (h : Paper2.IsKConnected k G.graph) :
    C21.Graph.KConnected k G := by
  classical
  constructor
  · simpa [Paper2.order, Nat.card_fin] using h.1
  · intro A B hA hB hsep
    let S : Set (Fin G.n) := ((↑A : Set (Fin G.n)) ∪ ↑(G.boundary A))ᶜ
    have hBsub : (↑B : Set (Fin G.n)) ⊆ S := by
      intro b hb
      rw [Set.mem_compl_iff, Set.mem_union]
      push Not
      refine ⟨Finset.disjoint_right.mp hsep.1 (Finset.mem_coe.mp hb), ?_⟩
      intro hbnd
      rcases (C21.mem_vertexBoundary G.graph A b).1 hbnd with ⟨_, a, ha, hadj⟩
      exact hsep.2 a ha b (Finset.mem_coe.mp hb) hadj
    have hSsub : S ⊆ (↑A : Set (Fin G.n))ᶜ :=
      Set.compl_subset_compl.mpr Set.subset_union_left
    have hk :=
      h.2 (↑A) S (Finset.coe_nonempty.mpr hA)
        (Set.Nonempty.mono hBsub (Finset.coe_nonempty.mpr hB))
        ((disjoint_compl_right (a := (↑A : Set (Fin G.n)))).mono_right hSsub)
        (by
          intro a ha b hb hadj
          have hbA : b ∉ A := by simpa using hSsub hb
          have hbnd : b ∈ G.boundary A :=
            (C21.mem_vertexBoundary G.graph A b).2 ⟨hbA, a, Finset.mem_coe.mp ha, hadj⟩
          have : b ∉ (↑A : Set (Fin G.n)) ∪ ↑(G.boundary A) := by simpa [S] using hb
          exact this (Or.inr hbnd))
    have hsub : ((↑A : Set (Fin G.n)) ∪ S)ᶜ ⊆ ↑(G.boundary A) := by
      intro x hx
      have hxA : x ∉ (↑A : Set (Fin G.n)) := fun h => hx (Or.inl h)
      have hxS : x ∉ S := fun h => hx (Or.inr h)
      by_contra hxB
      exact hxS (fun h => h.elim hxA hxB)
    exact hk.trans <| (Set.ncard_le_ncard hsub (G.boundary A).finite_toSet).trans_eq
      (Set.ncard_coe_finset _)

theorem C21.Graph.kConnected_iff_paper2 (k : ℕ) (G : C21.Graph) :
    C21.Graph.KConnected k G ↔ Paper2.IsKConnected k G.graph :=
  ⟨toPaper2Connected k G, ofPaper2Connected k G⟩

namespace C21

theorem Within.asWalk {V : Type} {G : SimpleGraph V} {S : Set V} {x y : V}
    (p : Within G (· ∈ S) x y) : ∃ q : G.Walk y x, ∀ z ∈ q.support, z ∈ S := by
  induction p with
  | refl hx => exact ⟨.nil, by simpa using hx⟩
  | step _ e hz ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨.cons e.symm q, ?_⟩
    simpa using And.intro hz hq

def Model.toPaper2 {W V : Type} {H : SimpleGraph W} {G : SimpleGraph V}
    (M : Model H G) : Paper2.MinorModel H G where
  bag := M.bag
  connected i := by
    obtain ⟨x,hx⟩ := M.inhabited i
    refine @SimpleGraph.Connected.mk _ _ ?_ ⟨⟨x,hx⟩⟩
    intro a b
    obtain ⟨q,hq⟩ := Within.asWalk (S := M.bag i) (M.connected b.property a.property)
    exact ⟨q.induce (M.bag i) hq⟩
  disjoint := fun _ _ ne => Set.disjoint_left.mpr fun _ ha hb => ne (M.exclusive ha hb)
  contact := by
    intro i j ij
    obtain ⟨x,y,hx,hy,e⟩ := M.contact ij
    exact ⟨x,hx,y,hy,e⟩
end C21
