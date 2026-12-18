import PaperFour.SmallCutOrder
import PaperFour.SideComponent

namespace PaperFour.ThreeRootPastingHostConnectivity
open C21 C21.Graph Finset
open scoped Classical
theorem three_root_pasting_host_connectivity : ∀ (G : Graph) (T A B C : Finset (Fin G.n)) (J : SimpleGraph (Fin G.n)), KConnected 7 G → T.card = 7 → G.Separated A B → A.Nonempty → B.Nonempty → (∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B) → C ⊆ T → C.card = 3 → (∀ x ∈ A ∪ C, ∀ y ∈ A ∪ C, J.Adj x y ↔ (G.graph.Adj x y ∧ (x ∈ A ∨ y ∈ A)) ∨ (x ∈ C ∧ y ∈ C ∧ x ≠ y)) → 3 < (A ∪ C).card ∧ (∀ S ⊆ A ∪ C, S.card ≤ 2 → ∀ x ∈ (A ∪ C) \ S, ∀ y ∈ (A ∪ C) \ S, Within J (fun z => z ∈ (A ∪ C) \ S) x y) := by
  classical
  intro G T A B C J hconn hT hAB hA hB hpart hCT hC hJ
  have hAC : Disjoint A C := by
    refine Finset.disjoint_left.mpr ?_
    intro v hvA hvC
    exact ((hpart v).mp (hCT hvC)).1 hvA
  refine ⟨?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hAC, hC]
    have hpos : 0 < A.card := Finset.card_pos.mpr hA
    omega
  · intro S _ hS x hx y hy
    let H := (A ∪ C) \ S
    have hroot : ∃ r ∈ C, r ∈ H := by
      by_contra hn
      have hsub : C ⊆ S := by
        intro r hr
        by_contra hrs
        exact hn ⟨r, hr, Finset.mem_sdiff.mpr
          ⟨Finset.mem_union.mpr (Or.inr hr), hrs⟩⟩
      have hle := Finset.card_le_card hsub
      omega
    obtain ⟨r, hrC, hrH⟩ := hroot
    have hmem (D : Finset (Fin G.n)) (v : Fin G.n) (hv : v ∈ G.boundary D) :
        v ∉ D ∧ ∃ d ∈ D, G.graph.Adj d v := by
      first
      | exact (mem_vertexBoundary G.graph D v).mp hv
      | simpa [C21.Graph.boundary, C21.Graph.neighbours, and_comm,
          SimpleGraph.adj_comm] using hv
      | simpa [C21.Graph.boundary, C21.Graph.neighbours, C21.Graph.graph,
          and_comm, SimpleGraph.adj_comm] using hv
      | simp [C21.Graph.boundary, C21.Graph.neighbours] at hv
        first
        | obtain ⟨hvD, d, hd, he⟩ := hv
          have he' : G.graph.Adj v d := he
          exact ⟨hvD, d, hd, he'.symm⟩
        | obtain ⟨⟨d, hd, he⟩, hvD⟩ := hv
          have he' : G.graph.Adj v d := he
          exact ⟨hvD, d, hd, he'.symm⟩
      | exact?
    have hrooted (a : Fin G.n) (ha : a ∈ H) :
        Within J (fun z => z ∈ H) a r := by
      by_contra hn
      let D : Finset (Fin G.n) :=
        Finset.univ.filter (fun z => Within J (fun w => w ∈ H) a z)
      have hD (z : Fin G.n) : z ∈ D ↔ Within J (fun w => w ∈ H) a z := by
        simp [D]
      have hDA : D ⊆ A := by
        intro d hd
        have p := (hD d).mp hd
        have hdH : d ∈ (A ∪ C) \ S := p.finish
        rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hdH).1 with hdA | hdC
        · exact hdA
        · exfalso
          by_cases he : d = r
          · apply hn
            simpa only [he] using p
          · have heJ : J.Adj d r :=
              (hJ d (Finset.mem_union.mpr (Or.inr hdC))
                r (Finset.mem_union.mpr (Or.inr hrC))).mpr
                (Or.inr ⟨hdC, hrC, he⟩)
            exact hn (.step p heJ hrH)
      have hDB : G.Separated D B := by
        refine ⟨Finset.disjoint_left.mpr ?_, ?_⟩
        · intro d hd hdB
          exact (Finset.disjoint_left.mp hAB.1 (hDA hd)) hdB
        · intro d hd b hb
          exact hAB.2 d (hDA hd) b hb
      have hbnd : G.boundary D ⊆ S ∪ (T \ C) := by
        intro v hv
        obtain ⟨hvD, d, hd, hdv⟩ := hmem D v hv
        by_cases hvS : v ∈ S
        · exact Finset.mem_union.mpr (Or.inl hvS)
        have hvU : v ∉ A ∪ C := by
          intro hvU
          have hvH : v ∈ H := Finset.mem_sdiff.mpr ⟨hvU, hvS⟩
          have hdvJ : J.Adj d v :=
            (hJ d (Finset.mem_union.mpr (Or.inl (hDA hd))) v hvU).mpr
              (Or.inl ⟨hdv, Or.inl (hDA hd)⟩)
          exact hvD ((hD v).mpr (.step ((hD d).mp hd) hdvJ hvH))
        have hvA : v ∉ A := fun h => hvU (Finset.mem_union.mpr (Or.inl h))
        have hvC : v ∉ C := fun h => hvU (Finset.mem_union.mpr (Or.inr h))
        by_cases hvT : v ∈ T
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hvT, hvC⟩))
        · have hvB : v ∈ B := by
            by_contra hvB
            exact hvT ((hpart v).mpr ⟨hvA, hvB⟩)
          exact (hAB.2 d (hDA hd) v hvB hdv).elim
      have hDne : D.Nonempty := ⟨a, (hD a).mpr (.refl ha)⟩
      have hlower := hconn.2 D B hDne hB hDB
      have hupper := Finset.card_le_card hbnd
      have hsum := Finset.card_union_le S (T \ C)
      have hdiff : (T \ C).card = 4 := by
        rw [Finset.card_sdiff_of_subset hCT, hT, hC]
      omega
    change Within J (fun z => z ∈ H) x y
    exact (hrooted x hx).trans (hrooted y hy).reverse

end PaperFour.ThreeRootPastingHostConnectivity

#print axioms PaperFour.ThreeRootPastingHostConnectivity.three_root_pasting_host_connectivity
