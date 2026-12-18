import PaperFour.BoundaryCut
import PaperFour.NoPair
import PaperFour.Bundle

namespace PaperFour.BoundarySize
open C21 C21.Graph Finset
open scoped Classical
theorem within_off_boundary_mem {G : Graph} {E : Finset (Fin G.n)} {x y : Fin G.n}
    (hx : x ∈ E) (p : Within G.graph (fun z => z ∉ G.boundary E) x y) : y ∈ E := by
  induction p with
  | refl _ => exact hx
  | step _ adj hz ih =>
      by_contra hzE
      exact hz (Bundle.boundary_mem_iff.mpr ⟨hzE, _, ih, adj⟩)

theorem not_mem_boundary_self {G : Graph} {E : Finset (Fin G.n)} {v : Fin G.n}
    (hv : v ∈ E) : v ∉ G.boundary E := by
  intro hb
  exact (Bundle.boundary_mem_iff.mp hb).1 hv

theorem minimum_three : ∀ (G : Graph) (A B E : Finset (Fin G.n)), G.Critical → KConnected 7 G → G.Separated A B → B.Nonempty →
    E ⊆ A → 2 ≤ E.card → (G.boundary E).card ≤ 7 →
    (∀ a ∉ G.boundary E, ∀ b ∉ G.boundary E, ∀ c ∉ G.boundary E,
      Within G.graph (fun z => z ∉ G.boundary E) a b ∨
      Within G.graph (fun z => z ∉ G.boundary E) a c ∨
      Within G.graph (fun z => z ∉ G.boundary E) b c) → 3 ≤ E.card := by
  intro G A B E hCrit hK hSep hBne hEA hcard2 hbd htrip
  by_contra hlt
  have hcard : E.card = 2 :=
    Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_le hlt)) hcard2
  obtain ⟨u, v, huv, hE⟩ := card_eq_two.mp hcard
  have huE : u ∈ E := by simp [hE]
  have hvE : v ∈ E := by simp [hE]
  have hEne : E.Nonempty := ⟨u, huE⟩
  obtain ⟨hbd7, hCut, hDB⟩ := BoundaryCut.boundary_cut G A B E hK hSep hBne hEA hEne hbd
  have huT : u ∉ G.boundary E := not_mem_boundary_self huE
  have hvT : v ∉ G.boundary E := not_mem_boundary_self hvE
  obtain ⟨w, hwB⟩ := hBne
  have hwT : w ∉ G.boundary E := by
    intro hw
    exact (disjoint_iff_ne.mp hDB) w hwB w hw rfl
  have hwE : w ∉ E := by
    intro hwE
    exact (disjoint_iff_ne.mp hSep.1) w (hEA hwE) w hwB rfl
  have hnot_uw : ¬ Within G.graph (fun z => z ∉ G.boundary E) u w := by
    intro p
    exact hwE (within_off_boundary_mem huE p)
  have hnot_vw : ¬ Within G.graph (fun z => z ∉ G.boundary E) v w := by
    intro p
    exact hwE (within_off_boundary_mem hvE p)
  have huvW : Within G.graph (fun z => z ∉ G.boundary E) u v := by
    rcases htrip u huT v hvT w hwT with huv' | huw | hvw
    · exact huv'
    · exact (hnot_uw huw).elim
    · exact (hnot_vw hvw).elim
  have hiff :
      ∀ x : Fin G.n, Within G.graph (fun z => z ∉ G.boundary E) u x ↔ x = u ∨ x = v := by
    intro x
    constructor
    · intro p
      have hxE : x ∈ E := within_off_boundary_mem huE p
      rw [hE] at hxE
      simpa [mem_insert, mem_singleton] using hxE
    · intro hx
      rcases hx with hx | hx
      · rw [hx]
        exact Within.refl huT
      · rw [hx]
        exact huvW
  exact NoPair.no_pair_component G (G.boundary E) u v hCrit hK hbd7 hCut huv huT hvT hiff

end PaperFour.BoundarySize

#print axioms PaperFour.BoundarySize.minimum_three
