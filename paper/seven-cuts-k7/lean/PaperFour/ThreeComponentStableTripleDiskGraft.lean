import PaperFour.FivePaletteFromThreePinDeletion
import PaperFour.Cuts
import PaperFour.TwoBlockRetainedColour

namespace PaperFour.ThreeComponentStableTripleDiskGraft
open C21 C21.Graph Finset
open scoped Classical
theorem three_component_stable_triple_disk_graft : ∀ (G : Graph) (C T U : Finset (Fin G.n)), SevenColour.CriticalAt 6 G → T.card = 7 → C.Nonempty → Disjoint C T → G.boundary C = T → (∀ x ∈ C, ∀ y ∈ C, Within G.graph (fun z => z ∈ C) x y) → U ⊆ T → U.card = 3 → G.graph.IsIndepSet (↑U : Set (Fin G.n)) → (∀ (S : Finset (Fin G.n)) (K : Finset (Fin 6)) (g : Fin G.n → Fin 6), S ⊆ T \ U → S.card ≤ 3 → K.card = 4 → (∀ x ∈ S, g x ∈ K) → (∀ x ∈ S, ∀ y ∈ S, G.graph.Adj x y → g x ≠ g y) → ∃ h : Fin G.n → Fin 6, (∀ x ∈ C, h x ∈ K) ∧ (∀ x ∈ C, ∀ y ∈ C, G.graph.Adj x y → h x ≠ h y) ∧ (∀ x ∈ C, ∀ y ∈ S, G.graph.Adj x y → h x ≠ g y)) → False := by
  classical
  intro G C T U hcrit hT hC hCT hfull hconn hUT hU hind extend
  have hmemBoundary (v : Fin G.n) :
      v ∈ G.boundary C ↔ v ∉ C ∧ ∃ x ∈ C, G.graph.Adj x v := by
    simpa only [C21.Graph.boundary] using (mem_vertexBoundary G.graph C v)
  have hboundary (v : Fin G.n) :
      v ∈ T ↔ v ∉ C ∧ ∃ x ∈ C, G.graph.Adj x v := by
    rw [← hfull]
    exact hmemBoundary v
  let W := T \ U
  have hWcard : W.card = 4 := by
    change (T \ U).card = 4
    rw [Finset.card_sdiff_of_subset hUT, hT, hU]
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < W.card by omega)
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < U.card by omega)
  obtain ⟨c, hc⟩ := hC
  let X := C ∪ U
  let Y : Finset (Fin G.n) := {w}
  let B : Finset (Fin G.n) := Finset.univ \ (C ∪ T)
  have hout (v : Fin G.n) : v ∈ B ∪ T ↔ v ∉ C := by
    by_cases hv : v ∈ T
    · have hn := (hboundary v).mp hv
      simp [B, hv, hn.1]
    · simp [B, hv]
  have hdisj : Disjoint C (B ∪ T) := by
    refine Finset.disjoint_left.mpr ?_
    intro v hvC hvBT
    exact (hout v).mp hvBT hvC
  have hXsub : X ⊆ C ∪ T := by
    intro v hv
    rcases Finset.mem_union.mp hv with hvC | hvU
    · exact Finset.mem_union.mpr (Or.inl hvC)
    · exact Finset.mem_union.mpr (Or.inr (hUT hvU))
  have hYsub : Y ⊆ C ∪ T := by
    intro v hv
    have he : v = w := Finset.mem_singleton.mp hv
    rw [he]
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mp hw).1)
  have hWX (v : Fin G.n) (hv : v ∈ W) : v ∉ X := by
    obtain ⟨hvT, hvU⟩ := Finset.mem_sdiff.mp hv
    intro hvX
    rcases Finset.mem_union.mp hvX with hvC | hvU'
    · exact ((hboundary v).mp hvT).1 hvC
    · exact hvU hvU'
  have hXY : Disjoint X Y := by
    refine Finset.disjoint_left.mpr ?_
    intro v hvX hvY
    have he : v = w := Finset.mem_singleton.mp hvY
    rw [he] at hvX
    exact hWX w hw hvX
  have hXsize : 2 ≤ X.card := by
    have hUX : U ⊆ X := fun _ hv => Finset.mem_union.mpr (Or.inr hv)
    have hle := Finset.card_le_card hUX
    omega
  have hXT : X ∩ T = U := by
    ext v
    constructor
    · intro hv
      obtain ⟨hvX, hvT⟩ := Finset.mem_inter.mp hv
      rcases Finset.mem_union.mp hvX with hvC | hvU
      · exact (((hboundary v).mp hvT).1 hvC).elim
      · exact hvU
    · intro hv
      exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inr hv), hUT hv⟩
  have hfrom (v : Fin G.n) (hv : v ∈ X) :
      Within G.graph (fun z => z ∈ X) c v := by
    have liftPath : ∀ z ∈ C, z ∈ X :=
      fun _ hz => Finset.mem_union.mpr (Or.inl hz)
    rcases Finset.mem_union.mp hv with hvC | hvU
    · exact (hconn c hc v hvC).mono liftPath
    · obtain ⟨a, ha, hav⟩ := ((hboundary v).mp (hUT hvU)).2
      exact ((hconn c hc a ha).mono liftPath).step hav hv
  have hblocks :
      ∀ D ∈ [X, Y],
        (∀ a ∈ D, ∀ b ∈ D, Within G.graph (fun z => z ∈ D) a b) ∧
          G.graph.IsIndepSet (↑(D ∩ T) : Set (Fin G.n)) := by
    intro D hD
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
    rcases hD with he | he
    · subst D
      rw [hXT]
      exact ⟨fun a ha b hb => (hfrom a ha).reverse.trans (hfrom b hb), hind⟩
    · subst D
      constructor
      · intro a ha b hb
        have haw : a = w := Finset.mem_singleton.mp ha
        have hbw : b = w := Finset.mem_singleton.mp hb
        rw [haw, hbw]
        exact Within.refl (show w ∈ Y by simp [Y])
      · intro a ha b hb hne
        have haY : a ∈ Y ∩ T := ha
        have hbY : b ∈ Y ∩ T := hb
        have haw : a = w := Finset.mem_singleton.mp (Finset.mem_inter.mp haY).1
        have hbw : b = w := Finset.mem_singleton.mp (Finset.mem_inter.mp hbY).1
        exact (hne (haw.trans hbw.symm)).elim
  obtain ⟨f, hf, hretain⟩ :=
    PaperFour.TwoBlockRetainedColour.two_block_retained_colour
      G T C B X Y hcrit hdisj hXsub hYsub hXY hXsize
      (show Y.Nonempty from ⟨w, by simp [Y]⟩) hblocks
  have huXT : u ∈ X ∩ T := by
    rw [hXT]
    exact hu
  obtain ⟨hsame, havoid⟩ := hretain X (by simp) u huXT
  let K : Finset (Fin 6) := Finset.univ.erase (f u)
  have hK : K.card = 5 := by
    simp [K, Finset.card_erase_of_mem]
  have hpin (v : Fin G.n) (hv : v ∈ W) : f v ∈ K := by
    have hvT := (Finset.mem_sdiff.mp hv).1
    obtain ⟨_, a, ha, hav⟩ := (hboundary v).mp hvT
    have hvout : v ∈ B ∪ T := Finset.mem_union.mpr (Or.inr hvT)
    have hne := havoid v hvout (hWX v hv)
      ⟨a, Finset.mem_union.mpr (Or.inl ha), hav⟩
    exact Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ _⟩
  have hWproper (a : Fin G.n) (ha : a ∈ W) (b : Fin G.n) (hb : b ∈ W)
      (e : G.graph.Adj a b) : f a ≠ f b :=
    hf a (Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mp ha).1))
      b (Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mp hb).1)) e
  have hCW : Disjoint C W := by
    refine Finset.disjoint_left.mpr ?_
    intro v hvC hvW
    exact ((hboundary v).mp (Finset.mem_sdiff.mp hvW).1).1 hvC
  obtain ⟨h, hhK, hh, hhpin⟩ :=
    PaperFour.FivePaletteFromThreePinDeletion.five_palette_from_three_pin_deletion
      G C W hCW (le_of_eq hWcard) extend K f hK hpin hWproper
  have hcross (a : Fin G.n) (ha : a ∈ C) (b : Fin G.n) (hb : b ∉ C)
      (e : G.graph.Adj a b) : h a ≠ f b := by
    have hbT := (hboundary b).mpr ⟨hb, a, ha, e⟩
    by_cases hbU : b ∈ U
    · have hbXT : b ∈ X ∩ T := by
        rw [hXT]
        exact hbU
      rw [← hsame b hbXT]
      have hm : h a ∈ Finset.univ.erase (f u) := hhK a ha
      exact (Finset.mem_erase.mp hm).1
    · exact hhpin a ha b (Finset.mem_sdiff.mpr ⟨hbT, hbU⟩) e
  let F : Fin G.n → Fin 6 := fun v => if v ∈ C then h v else f v
  have hF (a b : Fin G.n) (e : G.graph.Adj a b) : F a ≠ F b := by
    by_cases ha : a ∈ C <;> by_cases hb : b ∈ C
    · simpa [F, ha, hb] using hh a ha b hb e
    · simpa [F, ha, hb] using hcross a ha b hb e
    · simpa [F, ha, hb] using Ne.symm (hcross b hb a ha e.symm)
    · simpa [F, ha, hb] using hf a ((hout a).mpr ha) b ((hout b).mpr hb) e
  have hcol : G.graph.Colorable 6 := by
    refine ⟨⟨F, ?_⟩⟩
    intro a b e
    exact hF a b e
  apply hcrit.1
  first
  | exact hcol
  | exact ⟨F, hF⟩
  | exact ⟨F, by intro a b e; exact hF a b e⟩

end PaperFour.ThreeComponentStableTripleDiskGraft

#print axioms PaperFour.ThreeComponentStableTripleDiskGraft.three_component_stable_triple_disk_graft
