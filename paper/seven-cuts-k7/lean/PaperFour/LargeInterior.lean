import PaperFour.NoPair
import PaperFour.Bundle

namespace PaperFour.LargeInterior
open C21 C21.Graph Finset
open scoped Classical
theorem component_card_ne_one (G : Graph) (T : Finset (Fin G.n)) (hK : KConnected 7 G)
    (hcard : T.card = 7) (hCut : PaperFour.Cut G T) (hno : ∀ x, G.neighbours x ≠ T)
    (a : Fin G.n) (ha : a ∉ T) (A : Finset (Fin G.n))
    (hA : ∀ x, x ∈ A ↔ Within G.graph (fun v => v ∉ T) a x) : A.card ≠ 1 := by
  intro h1
  obtain ⟨b, hAeq⟩ := Finset.card_eq_one.mp h1
  have haA : a ∈ A := (hA a).mpr (Within.refl ha)
  have hba : b = a := by
    rw [hAeq] at haA
    exact (Finset.mem_singleton.mp haA).symm
  rw [hba] at hAeq
  have hsub : G.neighbours a ⊆ T := by
    intro w hw
    by_contra hwT
    have hadj : G.graph.Adj a w := (mem_neighbours G a w).mp hw
    have hstep : Within G.graph (fun v => v ∉ T) a w :=
      @Within.step _ G.graph (fun v => v ∉ T) a a w (Within.refl ha) hadj hwT
    have hwA : w ∈ A := (hA w).mpr hstep
    rw [hAeq] at hwA
    exact hadj.ne (Finset.mem_singleton.mp hwA).symm
  have hss : G.neighbours a ⊂ T := (Finset.ssubset_iff_subset_ne).mpr ⟨hsub, hno a⟩
  have hdis : Disjoint ({a} : Finset (Fin G.n)) (G.neighbours a) := by
    rw [Finset.disjoint_singleton_left]
    intro haN
    exact ((mem_neighbours G a a).mp haN).ne rfl
  have hbnd : G.boundary {a} ⊆ G.neighbours a := by
    intro v hv
    rw [PaperFour.Bundle.boundary_mem_iff] at hv
    obtain ⟨-, w, hw, hadj⟩ := hv
    have hwa : w = a := Finset.mem_singleton.mp hw
    rw [hwa] at hadj
    exact (mem_neighbours G a v).mpr hadj
  have hex : ∃ z, z ∉ ({a} : Finset (Fin G.n)) ∧ z ∉ G.neighbours a := by
    obtain ⟨C, hCne, hCdis, -, ⟨d, hdC, hdT⟩⟩ := hCut
    by_cases hda : d = a
    · obtain ⟨c, hc⟩ := hCne
      have hcT : c ∉ T := fun h => (Finset.disjoint_left.mp hCdis) hc h
      have hca : c ≠ a := by
        intro hceq
        have hdc : d ∈ C := by
          rw [hda, ← hceq]
          exact hc
        exact hdC hdc
      exact ⟨c, fun hcmem => hca (Finset.mem_singleton.mp hcmem), fun h => hcT (hsub h)⟩
    · exact ⟨d, fun hdmem => hda (Finset.mem_singleton.mp hdmem), fun h => hdT (hsub h)⟩
  exact PaperFour.Bundle.cut_minimal G T hK hcard (G.neighbours a) hss
    ⟨{a}, Finset.singleton_nonempty a, hdis, hbnd, hex⟩
theorem large_interior : ∀ (G : Graph) (T : Finset (Fin G.n)), G.Critical → KConnected 7 G → T.card = 7 →
    PaperFour.Cut G T → (∀ x, G.neighbours x ≠ T) →
    ∀ a ∉ T, ∀ A : Finset (Fin G.n), (∀ x, x ∈ A ↔ Within G.graph (fun v => v ∉ T) a x) →
    3 ≤ A.card := by
  intro G T hCrit hK hcard hCut hno a ha A hA
  have haA : a ∈ A := (hA a).2 (Within.refl ha)
  have hne1 : A.card ≠ 1 := component_card_ne_one G T hK hcard hCut hno a ha A hA
  have hne2 : A.card ≠ 2 := by
    intro htwo
    obtain ⟨u, v, huv, hAeq⟩ := Finset.card_eq_two.mp htwo
    have hmemA : ∀ x, x ∈ A ↔ x = u ∨ x = v := by
      intro x
      constructor
      · intro hx
        rw [hAeq, Finset.mem_insert, Finset.mem_singleton] at hx
        exact hx
      · intro hx
        rw [hAeq, Finset.mem_insert, Finset.mem_singleton]
        exact hx
    have hW : ∀ x, Within G.graph (fun z => z ∉ T) a x ↔ x = u ∨ x = v := by
      intro x
      rw [← hA x]
      exact hmemA x
    have huA : u ∈ A := (hmemA u).2 (Or.inl rfl)
    have hvA : v ∈ A := (hmemA v).2 (Or.inr rfl)
    have huT : u ∉ T := by
      cases (hA u).1 huA with
      | refl h => exact h
      | step _ _ h => exact h
    have hvT : v ∉ T := by
      cases (hA v).1 hvA with
      | refl h => exact h
      | step _ _ h => exact h
    rcases (hmemA a).1 haA with hau | hav
    · apply PaperFour.NoPair.no_pair_component G T a v hCrit hK hcard hCut (by rw [hau]; exact huv) ha hvT
      intro x
      rw [hW x, hau]
    · apply PaperFour.NoPair.no_pair_component G T a u hCrit hK hcard hCut (by rw [hav]; exact huv.symm) ha huT
      intro x
      rw [hW x, hav, or_comm]
  have hone : 1 ≤ A.card := Finset.card_pos.mpr ⟨a, haA⟩
  have htwo : 2 ≤ A.card := Nat.lt_of_le_of_ne hone hne1.symm
  exact Nat.lt_of_le_of_ne htwo hne2.symm

end PaperFour.LargeInterior

#print axioms PaperFour.LargeInterior.large_interior
