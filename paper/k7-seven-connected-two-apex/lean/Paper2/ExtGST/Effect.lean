module

public import GraphMinor.GM22.Section2Basic

@[expose] public section

namespace Paper2.ExtGST

open Set Graph GraphMinor Surface GM06 GM09 GM22

/-- Recover disjoint paths with the prescribed pairing from a subgraph
with the same terminal connectivity. -/
theorem exists_disjoint_paths_of_sameEffectOn {α β ι : Type} {L M : Graph α β}
    {Z : Set α} (a b : ι → α)
    (ha : ∀ i, a i ∈ Z) (hb : ∀ i, b i ∈ Z)
    (hlink : ∀ i, AreConnectedIn L (a i) (b i))
    (hsep : Pairwise fun i j => ¬ AreConnectedIn L (a i) (a j))
    (heff : HasSameEffectOn M L Z) :
    ∃ W : ∀ i, GraphWalk M (a i) (b i),
      (∀ i, (W i).IsSimple) ∧ Pairwise fun i j =>
        Disjoint {v | v ∈ (W i).support} {v | v ∈ (W j).support} := by
  classical
  have he := effectOn_eq_iff_areConnectedIn.1 heff
  have hc (i : ι) : AreConnectedIn M (a i) (b i) :=
    (he _ (ha i) _ (hb i)).2 (hlink i)
  choose C hC hCa hCb using hc
  have make (i : ι) :
      ∃ W : GraphWalk M (a i) (b i), W.IsSimple ∧ ∀ v ∈ W.support, v ∈ V(C i) := by
    obtain ⟨w⟩ := (hC i).2.1.2 _ (hCa i) _ (hCb i)
    obtain ⟨w', hw', hs, _⟩ := exists_isSimple_subwalk w
    obtain ⟨u, hu, _⟩ := exists_walk_up_of_le (hC i).1 w'
    refine ⟨u, ?_, fun v hv => ?_⟩
    · change u.support.Nodup
      rw [hu]
      exact hw'
    · exact w.mem_vertexSet_of_mem_support (hs v (hu ▸ hv))
  choose W hW hWC using make
  refine ⟨W, hW, fun i j hij => disjoint_left.2 fun v hvi hvj => ?_⟩
  have hEq := isGraphComponent_eq_of_mem_inter (hC i) (hC j) ⟨v, hWC i v hvi, hWC j v hvj⟩
  exact hsep hij ((he _ (ha i) _ (ha j)).1 ⟨C i, hC i, hCa i, hEq.symm ▸ hCa j⟩)

end Paper2.ExtGST
