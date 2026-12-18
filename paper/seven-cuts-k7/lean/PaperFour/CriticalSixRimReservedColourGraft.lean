import PaperFour.FourPinRimQuotientFourPalette
import PaperFour.Glue

namespace PaperFour.CriticalSixRimReservedColourGraft
open C21 C21.Graph Finset
open scoped Classical
theorem critical_six_rim_reserved_colour_graft : ∀ (G : Graph) (C : Finset (Fin G.n)) (r : Fin 4 → Fin G.n) (H : SimpleGraph (Fin G.n)) (g : Fin G.n → Fin 6), SevenColour.CriticalAt 6 G → Function.Injective r → let S := (univ : Finset (Fin 4)).image r; S ⊆ G.boundary C → (∀ i, H.Adj (r i) (r (i + 1))) → (∀ x ∈ C, ∀ y ∈ C, G.graph.Adj x y → H.Adj x y) → (∀ x ∈ C, ∀ i, G.graph.Adj x (r i) → H.Adj x (r i)) → (∀ (I : Finset (Fin 4)) (J : SimpleGraph (Sum (↥C) (↥I))), Nonempty (C21.Model J H) → ∃ k : Sum (↥C) (↥I) → Fin 4, ∀ x y, J.Adj x y → k x ≠ k y) → (∀ x ∉ C, ∀ y ∉ C, G.graph.Adj x y → g x ≠ g y) → let Z := (G.boundary C \ S).image g; let U := S.filter (fun x => g x ∉ Z); (Z.card ≤ 1 ∨ (Z.card = 2 ∧ (U.card ≤ 3 ∨ ∃ i : Fin 4, r i ∈ U ∧ r (i + 1) ∈ U ∧ g (r i) = g (r (i + 1))))) → False := by
  classical
  intro G C r H g hcrit hr S hS hrim hinside hpin hmodels hg Z U hz
  have hboundary (v : Fin G.n) :
      v ∈ G.boundary C ↔ v ∉ C ∧ ∃ u ∈ C, G.graph.Adj u v := by
    have hsym :
        (∃ u ∈ C, G.graph.Adj v u) ↔ ∃ u ∈ C, G.graph.Adj u v := by
      constructor
      · rintro ⟨u, hu, e⟩
        exact ⟨u, hu, e.symm⟩
      · rintro ⟨u, hu, e⟩
        exact ⟨u, hu, e.symm⟩
    first
    | simpa [hsym, and_comm]
    | simpa [C21.Graph.boundary, hsym, and_comm]
    | simpa [C21.Graph.boundary, C21.Graph.neighbours, hsym, and_comm]
    | simpa [C21.Graph.boundary, C21.Graph.neighbours, Finset.card_pos,
        Finset.Nonempty, SimpleGraph.adj_comm, and_comm, and_left_comm, and_assoc]
    | simpa [C21.Graph.boundary, C21.Graph.neighbours, C21.Graph.graph,
        Finset.card_pos, Finset.Nonempty, and_comm, and_left_comm, and_assoc]
    | rw [← hsym]
      simpa [C21.Graph.boundary, C21.Graph.neighbours, C21.Graph.graph,
        Finset.card_pos, Finset.Nonempty, and_comm, and_left_comm, and_assoc]
    | exact?
    | rw [← hsym]
      exact?
  have hrS (i : Fin 4) : r i ∈ S := by
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  have hrOut (i : Fin 4) : r i ∉ C :=
    ((hboundary (r i)).mp (hS (hrS i))).1
  have hScard : S.card ≤ 4 := by
    calc
      S.card ≤ (univ : Finset (Fin 4)).card := by
        apply Finset.card_image_le
      _ = 4 := by simp
  have hcompl (D : Finset (Fin 6)) :
      ((univ : Finset (Fin 6)) \ D).card = 6 - D.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ D)] <;> simp
  let P (K : Finset (Fin 6)) : Finset (Fin G.n) :=
    S.filter (fun x => g x ∈ K)
  have hP (K : Finset (Fin 6)) (x : Fin G.n) :
      x ∈ P K ↔ x ∈ S ∧ g x ∈ K := by
    simp [P]
  have hPS (K : Finset (Fin 6)) : P K ⊆ S := by
    intro x hx
    exact ((hP K x).mp hx).1
  obtain ⟨K, hKcard, hKZ, hgood⟩ :
      ∃ K : Finset (Fin 6), K.card = 4 ∧
        (∀ c ∈ K, c ∉ Z) ∧
        ( (P K).card ≤ 3 ∨ ∃ i : Fin 4,
          r i ∈ P K ∧ r (i + 1) ∈ P K ∧ g (r i) = g (r (i + 1))) := by
    rcases hz with hz | ⟨hz, hU⟩
    · let W : Finset (Fin 6) := insert (g (r 0)) Z
      have hW : W.card ≤ Z.card + 1 := by
        change (insert (g (r 0)) Z).card ≤ Z.card + 1
        first
        | exact Finset.card_insert_le _ _
        | exact Finset.card_insert_le
      have hL : 4 ≤ ((univ : Finset (Fin 6)) \ W).card := by
        rw [hcompl W]
        omega
      obtain ⟨K, hKL, hKcard⟩ := Finset.exists_subset_card_eq hL
      have hKW (c : Fin 6) (hc : c ∈ K) : c ∉ W :=
        (Finset.mem_sdiff.mp (hKL hc)).2
      refine ⟨K, hKcard, ?_, Or.inl ?_⟩
      · intro c hc hcZ
        exact hKW c hc (Finset.mem_insert_of_mem hcZ)
      · have hmiss : r 0 ∉ P K := by
          intro hm
          exact hKW (g (r 0)) ((hP K (r 0)).mp hm).2
            (Finset.mem_insert_self _ _)
        have hproper : P K ⊂ S := by
          refine lt_of_le_of_ne (hPS K) ?_
          intro heq
          apply hmiss
          rw [heq]
          exact hrS 0
        have hlt := Finset.card_lt_card hproper
        omega
    · let K : Finset (Fin 6) := univ \ Z
      have hKcard : K.card = 4 := by
        change ((univ : Finset (Fin 6)) \ Z).card = 4
        rw [hcompl Z, hz]
      have hPU : P K = U := by
        ext x
        rw [hP]
        simp [K, U]
      refine ⟨K, hKcard, ?_, ?_⟩
      · intro c hc
        have hc' : c ∈ (univ : Finset (Fin 6)) \ Z := hc
        exact (Finset.mem_sdiff.mp hc').2
      · simpa only [hPU] using hU
  obtain ⟨h, hhK, hhC, hhP⟩ :=
    PaperFour.FourPinRimQuotientFourPalette.four_pin_rim_quotient_four_palette
      G C r H hr hrOut hrim hinside hpin hmodels (P K) K g
      (hPS K) hKcard (fun x hx => ((hP K x).mp hx).2) hgood
  have hcross (x : Fin G.n) (hx : x ∈ C) (y : Fin G.n) (hy : y ∉ C)
      (e : G.graph.Adj x y) : h x ≠ g y := by
    intro he
    have hyK : g y ∈ K := by
      rw [← he]
      exact hhK x hx
    by_cases hyS : y ∈ S
    · exact hhP x hx y ((hP K y).mpr ⟨hyS, hyK⟩) e he
    · have hyB : y ∈ G.boundary C :=
        (hboundary y).mpr ⟨hy, x, hx, e⟩
      have hyZ : g y ∈ Z :=
        Finset.mem_image.mpr ⟨y, Finset.mem_sdiff.mpr ⟨hyB, hyS⟩, rfl⟩
      exact hKZ (g y) hyK hyZ
  let f : Fin G.n → Fin 6 := fun x => if x ∈ C then h x else g x
  have hf (x y : Fin G.n) (e : G.graph.Adj x y) : f x ≠ f y := by
    by_cases hx : x ∈ C <;> by_cases hy : y ∈ C
    · simpa [f, hx, hy] using hhC x hx y hy e
    · simpa [f, hx, hy] using hcross x hx y hy e
    · simpa [f, hx, hy] using (hcross y hy x hx e.symm).symm
    · simpa [f, hx, hy] using hg x hx y hy e
  have hcol : G.graph.Colorable 6 := by
    refine ⟨⟨f, ?_⟩⟩
    intro x y e
    exact hf x y e
  have hc := (C21.Graph.critical_iff_paper2 G).mp ((SevenColour.six_critical G).mp hcrit)
  have hnon : ¬ G.graph.Colorable 6 := by
    first
    | exact hc.1
    | exact hc.2
    | exact hcrit.1
    | exact?
    | unfold Paper2.MinorMinimalNonSixColourable at hc
      aesop
  exact hnon hcol

end PaperFour.CriticalSixRimReservedColourGraft

#print axioms PaperFour.CriticalSixRimReservedColourGraft.critical_six_rim_reserved_colour_graft
