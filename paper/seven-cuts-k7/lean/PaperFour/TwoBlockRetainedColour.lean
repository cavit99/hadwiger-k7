import PaperFour.SideContract
import PaperFour.Quotient
import PaperFour.DiskTriplePaint

namespace PaperFour.TwoBlockRetainedColour
open C21 C21.Graph Finset
open scoped Classical
theorem two_block_retained_colour : ∀ (G : Graph) (T A B X Y : Finset (Fin G.n)), SevenColour.CriticalAt 6 G → Disjoint A (B ∪ T) → X ⊆ A ∪ T → Y ⊆ A ∪ T → Disjoint X Y → 2 ≤ X.card → Y.Nonempty → (∀ W ∈ [X,Y], (∀ u ∈ W, ∀ v ∈ W, Within G.graph (fun z => z ∈ W) u v) ∧ G.graph.IsIndepSet (↑(W ∩ T) : Set (Fin G.n))) → ∃ f : Fin G.n → Fin 6, (∀ u ∈ B ∪ T, ∀ v ∈ B ∪ T, G.graph.Adj u v → f u ≠ f v) ∧ (∀ W ∈ [X,Y], ∀ u ∈ W ∩ T, (∀ v ∈ W ∩ T, f u = f v) ∧ (∀ z ∈ B ∪ T, z ∉ W → (∃ w ∈ W, G.graph.Adj w z) → f u ≠ f z)) := by
  classical
  intro G T A B X Y hcrit hA hX hY hXY hcard _hYne hblocks
  have block_cases {W : Finset (Fin G.n)} (hW : W ∈ [X,Y]) :
      W = X ∨ W = Y := by
    simpa using hW
  have block_unique {W W' : Finset (Fin G.n)} {v : Fin G.n}
      (hW : W ∈ [X,Y]) (hW' : W' ∈ [X,Y]) (hv : v ∈ W) (hv' : v ∈ W') :
      W = W' := by
    rcases block_cases hW with h | h <;> rcases block_cases hW' with h' | h'
    · exact h.trans h'.symm
    · rw [h] at hv
      rw [h'] at hv'
      exact ((Finset.disjoint_left.mp hXY) hv hv').elim
    · rw [h] at hv
      rw [h'] at hv'
      exact ((Finset.disjoint_left.mp hXY) hv' hv).elim
    · exact h.trans h'.symm
  have adj_ne {u v : Fin G.n} (e : G.graph.Adj u v) : u ≠ v := by
    intro h
    rw [h] at e
    first
    | exact G.graph.loopless _ e
    | exact e.ne rfl
  let J : SimpleGraph (Fin G.n) :=
    { Adj := fun u v => G.graph.Adj u v ∧ ∃ W ∈ [X,Y], u ∈ W ∧ v ∈ W
      symm := by
        constructor
        intro u v h
        obtain ⟨e, W, hW, hu, hv⟩ := h
        exact ⟨e.symm, W, hW, hv, hu⟩
      loopless := by
        constructor
        intro u h
        exact adj_ne h.1 rfl }
  have hJG : J ≤ G.graph := by
    intro u v h
    exact h.1
  have within_reach (W : Finset (Fin G.n)) (hW : W ∈ [X,Y]) {u v : Fin G.n}
      (p : Within G.graph (fun z => z ∈ W) u v) : J.Reachable u v := by
    induction p with
    | refl => exact ⟨SimpleGraph.Walk.nil⟩
    | step p e hz ih =>
        have e' : J.Adj _ _ := ⟨e, W, hW, p.finish, hz⟩
        exact ih.trans ⟨SimpleGraph.Walk.cons e' SimpleGraph.Walk.nil⟩
  have reach_cases (u v : Fin G.n) (p : J.Reachable u v) :
      u = v ∨ ∃ W ∈ [X,Y], u ∈ W ∧ v ∈ W := by
    obtain ⟨p⟩ := p
    induction p with
    | nil => exact Or.inl rfl
    | @cons a b c e p ih =>
        obtain ⟨W, hW, ha, hb⟩ := e.2
        rcases ih with h | ⟨W', hW', hb', hc⟩
        · exact Or.inr ⟨W, hW, ha, by rwa [← h]⟩
        · have he := block_unique hW hW' hb hb'
          exact Or.inr ⟨W, hW, ha, by rwa [he]⟩
  have trace_mem {W : Finset (Fin G.n)} (hW : W ∈ [X,Y]) {v : Fin G.n}
      (hv : v ∈ W) (hret : v ∈ B ∪ T) : v ∈ W ∩ T := by
    have hsub : W ⊆ A ∪ T := by
      rcases block_cases hW with h | h
      · rw [h]
        exact hX
      · rw [h]
        exact hY
    refine Finset.mem_inter.mpr ⟨hv, ?_⟩
    rcases Finset.mem_union.mp (hsub hv) with ha | ht
    · exact ((Finset.disjoint_left.mp hA) ha hret).elim
    · exact ht
  have hXblock : X ∈ [X,Y] := by simp
  have hcard' : 1 < X.card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard'
  have habJ : J.Reachable a b :=
    within_reach X hXblock ((hblocks X hXblock).1 a ha b hb)
  obtain ⟨f, heq, hneq⟩ :=
    PaperFour.Quotient.colour_components G 6 hcrit J hJG a b habJ hab
  refine ⟨f, ?_, ?_⟩
  · intro u hu v hv e
    apply hneq u v e
    intro p
    rcases reach_cases u v p with h | ⟨W, hW, huW, hvW⟩
    · exact adj_ne e h
    · have huT : u ∈ (↑(W ∩ T) : Set (Fin G.n)) := trace_mem hW huW hu
      have hvT : v ∈ (↑(W ∩ T) : Set (Fin G.n)) := trace_mem hW hvW hv
      exact (hblocks W hW).2 huT hvT (adj_ne e) e
  · intro W hW u hu
    have huW := (Finset.mem_inter.mp hu).1
    have colour_in_block (v : Fin G.n) (hv : v ∈ W) : f u = f v :=
      heq u v (within_reach W hW ((hblocks W hW).1 u huW v hv))
    constructor
    · intro v hv
      exact colour_in_block v (Finset.mem_inter.mp hv).1
    · intro z _hz hzW hcontact
      obtain ⟨w, hw, e⟩ := hcontact
      have hwz : ¬ J.Reachable w z := by
        intro p
        apply hzW
        rcases reach_cases w z p with h | ⟨W', hW', hw', hz'⟩
        · rwa [← h]
        · rwa [block_unique hW hW' hw hw']
      rw [colour_in_block w hw]
      exact hneq w z e hwz

end PaperFour.TwoBlockRetainedColour

#print axioms PaperFour.TwoBlockRetainedColour.two_block_retained_colour
