import PaperFour

namespace PaperFour.Cuts
open C21 C21.Graph Finset
open scoped Classical
theorem full_boundary : ∀ (G : Graph) (T : Finset (Fin G.n)), PaperFour.Cut G T →
    (∀ S ⊂ T, ¬ PaperFour.Cut G S) →
    ∀ a ∉ T, ∃ A : Finset (Fin G.n),
      (∀ x, x ∈ A ↔ Within G.graph (fun v => v ∉ T) a x) ∧ G.boundary A = T := by
  intro G T hCut hmin a ha
  rcases hCut with ⟨W, hWne, hWdis, hWbnd, ⟨b0, hb0W, hb0T⟩⟩
  let B : Fin G.n → Prop := fun v => v ∉ T
  let A := univ.filter (fun x => Within G.graph B a x)
  have hmem : ∀ x, x ∈ A ↔ Within G.graph B a x := by
    intro x
    simp [A, mem_filter, mem_univ]
  have hbd : ∀ {S : Finset (Fin G.n)} {v : Fin G.n},
      v ∈ G.boundary S ↔ v ∉ S ∧ ∃ u ∈ S, G.graph.Adj u v := by
    intro S v
    simpa [Graph.boundary] using mem_vertexBoundary G.graph S v
  have hcross : ∀ {u v}, G.graph.Adj u v → u ∈ W → v ∉ W → v ∈ T := by
    intro u v huv hu hv
    exact hWbnd (hbd.mpr ⟨hv, u, hu, huv⟩)
  have hpres : ∀ {x y}, Within G.graph B x y → (x ∈ W ↔ y ∈ W) := by
    intro x y p
    induction p with
    | refl _ => exact Iff.rfl
    | step q adj hz ih =>
      apply Iff.trans ih
      constructor
      · intro hy
        by_contra hzn
        exact hz (hcross adj hy hzn)
      · intro hzW
        by_contra hyn
        exact q.finish (hcross adj.symm hzW hyn)
  have hleft : ∃ c, c ∉ A ∧ c ∉ T := by
    by_cases haW : a ∈ W
    · refine ⟨b0, ?_, hb0T⟩
      intro hbA
      exact hb0W ((hpres ((hmem b0).1 hbA)).1 haW)
    · rcases hWne with ⟨c, hcW⟩
      refine ⟨c, ?_, (disjoint_left.mp hWdis) hcW⟩
      intro hcA
      exact haW ((hpres ((hmem c).1 hcA)).2 hcW)
  have hAne : A.Nonempty := ⟨a, (hmem a).2 (Within.refl ha)⟩
  have hSub : G.boundary A ⊆ T := by
    intro v hv
    rcases hbd.mp hv with ⟨hvA, u, hu, hadj⟩
    by_contra hvT
    exact hvA ((hmem v).2 (((hmem u).1 hu).step hadj hvT))
  have hCutA : Cut G (G.boundary A) := by
    refine ⟨A, hAne, ?_, subset_refl _, ?_⟩
    · rw [disjoint_left]
      intro x hx hxb
      exact (hbd.mp hxb).1 hx
    · rcases hleft with ⟨c, hcA, hcT⟩
      exact ⟨c, hcA, fun hcb => hcT (hSub hcb)⟩
  have hEq : G.boundary A = T := by
    by_contra hne
    exact hmin (G.boundary A) (Finset.ssubset_iff_subset_ne.2 ⟨hSub, hne⟩) hCutA
  exact ⟨A, hmem, hEq⟩

end PaperFour.Cuts
