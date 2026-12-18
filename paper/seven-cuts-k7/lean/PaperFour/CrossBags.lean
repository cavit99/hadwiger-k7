import PaperFour.Bundle

namespace PaperFour.CrossBags
open C21 C21.Graph Finset
open scoped Classical
noncomputable def outBag (G : Graph) (T : Finset (Fin G.n)) (a : Fin G.n) : Finset (Fin G.n) := by
  classical
  exact Finset.univ.filter (fun x => Within G.graph (fun z => z ∉ T) a x)

theorem mem_outBag {G : Graph} {T : Finset (Fin G.n)} {a x : Fin G.n} :
    x ∈ outBag G T a ↔ Within G.graph (fun z => z ∉ T) a x := by
  constructor
  · intro hx
    rw [outBag] at hx
    exact (Finset.mem_filter.mp hx).2
  · intro hx
    rw [outBag]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩

theorem outBag_self {G : Graph} {T : Finset (Fin G.n)} {a : Fin G.n} (ha : a ∉ T) :
    a ∈ outBag G T a := by
  exact mem_outBag.mpr (Within.refl ha)

theorem outBag_disjoint {G : Graph} {T : Finset (Fin G.n)} {a : Fin G.n} :
    Disjoint (outBag G T a) T := by
  rw [Finset.disjoint_left]
  intro x hx
  exact Within.finish (B := fun z => z ∉ T) (x := a) (y := x) (mem_outBag.mp hx)
theorem outBag_separated (G : Graph) (T : Finset (Fin G.n)) (a b : Fin G.n)
    (hnab : ¬ Within G.graph (fun z => z ∉ T) a b) :
    G.Separated (outBag G T a) (outBag G T b) := by
  show Disjoint (outBag G T a) (outBag G T b) ∧
      ∀ x ∈ outBag G T a, ∀ y ∈ outBag G T b, ¬ G.graph.Adj x y
  refine ⟨?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hxA hxB
    exact hnab ((mem_outBag.mp hxA).trans (Within.reverse (mem_outBag.mp hxB)))
  · intro x hxA y hyB hxy
    have hyT : y ∉ T := (mem_outBag.mp hyB).finish
    exact hnab (((mem_outBag.mp hxA).step hxy hyT).trans (Within.reverse (mem_outBag.mp hyB)))

theorem outBag_boundary_subset (G : Graph) (T : Finset (Fin G.n)) (a : Fin G.n) :
    G.boundary (outBag G T a) ⊆ T := by
  intro v hv
  rcases PaperFour.Bundle.boundary_mem_iff.mp hv with ⟨hvA, x, hx, hadj⟩
  by_contra hvT
  exact hvA (mem_outBag.mpr ((mem_outBag.mp hx).step hadj hvT))

theorem outBag_boundary_eq (G : Graph) (T : Finset (Fin G.n)) (a b : Fin G.n)
    (hK : KConnected 7 G) (hcard : T.card = 7) (ha : a ∉ T) (hb : b ∉ T)
    (hnab : ¬ Within G.graph (fun z => z ∉ T) a b) :
    G.boundary (outBag G T a) = T := by
  by_cases hEq : G.boundary (outBag G T a) = T
  · exact hEq
  · have hsub : G.boundary (outBag G T a) ⊆ T := outBag_boundary_subset G T a
    have hss : G.boundary (outBag G T a) ⊂ T :=
      (Finset.ssubset_iff_subset_ne).mpr ⟨hsub, hEq⟩
    have hdis : Disjoint (outBag G T a) (G.boundary (outBag G T a)) := by
      rw [Finset.disjoint_left]
      intro x hxA hxS
      exact (PaperFour.Bundle.boundary_mem_iff.mp hxS).1 hxA
    have hCutS : PaperFour.Cut G (G.boundary (outBag G T a)) :=
      ⟨outBag G T a, ⟨a, outBag_self ha⟩, hdis, subset_refl _,
        ⟨b, fun hbA => hnab (mem_outBag.mp hbA), fun hbS => hb (hsub hbS)⟩⟩
    exact False.elim (PaperFour.Bundle.cut_minimal G T hK hcard _ hss hCutS)

theorem outBag_adj_all (G : Graph) (T : Finset (Fin G.n)) (a b : Fin G.n)
    (hK : KConnected 7 G) (hcard : T.card = 7) (ha : a ∉ T) (hb : b ∉ T)
    (hnab : ¬ Within G.graph (fun z => z ∉ T) a b) :
    ∀ t ∈ T, ∃ x ∈ outBag G T a, G.graph.Adj x t := by
  intro t ht
  have hEq : G.boundary (outBag G T a) = T :=
    outBag_boundary_eq G T a b hK hcard ha hb hnab
  have htB : t ∈ G.boundary (outBag G T a) := by
    rw [hEq]
    exact ht
  rcases PaperFour.Bundle.boundary_mem_iff.mp htB with ⟨_, x, hx, hadj⟩
  exact ⟨x, hx, hadj⟩

theorem cross_bags : ∀ (G : Graph) (T : Finset (Fin G.n)) (a b : Fin G.n), KConnected 7 G → T.card = 7 →
    PaperFour.Cut G T → a ∉ T → b ∉ T → ¬ Within G.graph (fun x => x ∉ T) a b →
    ∃ A B : Finset (Fin G.n), a ∈ A ∧ b ∈ B ∧ G.Separated A B ∧ Disjoint A T ∧ Disjoint B T ∧
      (∀ x, x ∈ A ↔ Within G.graph (fun z => z ∉ T) a x) ∧
      (∀ x, x ∈ B ↔ Within G.graph (fun z => z ∉ T) b x) ∧
      (∀ t ∈ T, ∃ x ∈ A, G.graph.Adj x t) ∧ (∀ t ∈ T, ∃ y ∈ B, G.graph.Adj y t) := by
  intro G T a b hK hcard _ ha hb hnab
  have hnba : ¬ Within G.graph (fun z => z ∉ T) b a := fun h => hnab (Within.reverse h)
  refine ⟨outBag G T a, outBag G T b, outBag_self ha, outBag_self hb,
    outBag_separated G T a b hnab, outBag_disjoint, outBag_disjoint, ?_, ?_, ?_, ?_⟩
  · intro x
    exact mem_outBag
  · intro x
    exact mem_outBag
  · exact outBag_adj_all G T a b hK hcard ha hb hnab
  · exact outBag_adj_all G T b a hK hcard hb ha hnba

end PaperFour.CrossBags

#print axioms PaperFour.CrossBags.cross_bags
