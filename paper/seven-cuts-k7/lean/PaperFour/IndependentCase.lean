import PaperFour.PairFull
import PaperFour.TwoFresh

namespace PaperFour.IndependentCase
open C21 C21.Graph Finset
open scoped Classical
theorem independent_contacts (G : Graph) (T : Finset (Fin G.n)) (u v : Fin G.n)
    (hcrit : G.Critical) (h7 : KConnected 7 G) (hT : T.card = 7)
    (hcut : PaperFour.Cut G T) (huv : u ≠ v) (hu : u ∉ T) (hv : v ∉ T)
    (hcomp : ∀ x, Within G.graph (fun z => z ∉ T) u x ↔ x = u ∨ x = v) :
    (∀ t ∈ T, G.graph.Adj u t ∧ G.graph.Adj v t) ∧
      (∀ z, G.graph.Adj u z → z = v ∨ z ∈ T) ∧
        (∀ z, G.graph.Adj v z → z = u ∨ z ∈ T) := by
  obtain ⟨hnu, hnv⟩ :=
    PaperFour.PairFull.complete_pair_component G T u v hcrit h7 hT hcut huv hu hv hcomp
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    refine ⟨?_, ?_⟩
    · have ht' : t ∈ insert v T := Finset.mem_insert_of_mem ht
      rw [← hnu] at ht'
      exact (G.mem_neighbours u t).1 ht'
    · have ht' : t ∈ insert u T := Finset.mem_insert_of_mem ht
      rw [← hnv] at ht'
      exact (G.mem_neighbours v t).1 ht'
  · intro z hz
    have hz' : z ∈ G.neighbours u := (G.mem_neighbours u z).2 hz
    rw [hnu, Finset.mem_insert] at hz'
    exact hz'
  · intro z hz
    have hz' : z ∈ G.neighbours v := (G.mem_neighbours v z).2 hz
    rw [hnv, Finset.mem_insert] at hz'
    exact hz'
theorem independent_rest_clique (G : Graph) (T U : Finset (Fin G.n)) (u v : Fin G.n)
    (hcrit : G.Critical) (h7 : KConnected 7 G) (hT : T.card = 7)
    (hcut : PaperFour.Cut G T) (huv : u ≠ v) (hu : u ∉ T) (hv : v ∉ T)
    (hcomp : ∀ x, Within G.graph (fun z => z ∉ T) u x ↔ x = u ∨ x = v)
    (hUT : U ⊆ T) (hUc : U.card = 3) (hUi : G.graph.IsIndepSet (↑U : Set (Fin G.n))) :
    ∀ x ∈ T \ U, ∀ y ∈ T \ U, x ≠ y → G.graph.Adj x y := by
  intro x hx y hy hxy
  by_contra hna
  obtain ⟨hall, hNu, hNv⟩ :=
    independent_contacts G T u v hcrit h7 hT hcut huv hu hv hcomp
  obtain ⟨hxT, hxU⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hyT, hyU⟩ := Finset.mem_sdiff.mp hy
  have hPT : ({x, y} : Finset (Fin G.n)) ⊆ T :=
    Finset.insert_subset_iff.2 ⟨hxT, Finset.singleton_subset_iff.2 hyT⟩
  have hUP : Disjoint U ({x, y} : Finset (Fin G.n)) := by
    rw [Finset.disjoint_left]
    intro a ha hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · exact hxU ha
    · exact hyU ha
  have hPc : ({x, y} : Finset (Fin G.n)).card = 2 := Finset.card_pair hxy
  have hPi : G.graph.IsIndepSet (↑({x, y} : Finset (Fin G.n)) : Set (Fin G.n)) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact hna
    · exact fun h => hna (SimpleGraph.Adj.symm h)
    · exact absurd rfl hab
  exact PaperFour.TwoFresh.two_spare_colours G T U {x, y} u v hcrit huv hu hv hT hUc hPc
    hUT hPT hUP hUi hPi hall hNu hNv
theorem independent_link_witness : ∀ (G : Graph) (T : Finset (Fin G.n)) (u v : Fin G.n), G.Critical →
    KConnected 7 G → T.card = 7 → PaperFour.Cut G T →
    u ≠ v → u ∉ T → v ∉ T →
    (∀ x, Within G.graph (fun z => z ∉ T) u x ↔ x = u ∨ x = v) →
    (∃ U ⊆ T, U.card = 3 ∧ G.graph.IsIndepSet (↑U : Set (Fin G.n))) →
    ∃ A B : Finset (Fin G.n), A ⊆ T ∧ B ⊆ T ∧ Disjoint A B ∧ A.card = 3 ∧
      B.card ≤ 3 ∧ B.Nonempty ∧ (∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.graph.Adj x y) ∧
      (∀ x ∈ B, ∀ y ∈ B, Within G.graph (fun v => v ∈ B) x y) ∧
      (∀ x ∈ A, ∃ y ∈ B, G.graph.Adj x y) := by
  intro G T u v hcrit h7 hT hcut huv hu hv hcomp hU
  rcases hU with ⟨U, hUT, hUc, hUi⟩
  have hrest := independent_rest_clique G T U u v hcrit h7 hT hcut huv hu hv hcomp hUT hUc hUi
  have hcard : (T \ U).card = 4 := by
    rw [card_sdiff]
    first | rw [inter_eq_left.mpr hUT] | rw [inter_eq_right.mpr hUT]
    rw [hT, hUc]
  obtain ⟨b, hb⟩ := card_pos.mp (by rw [hcard]; decide : 0 < (T \ U).card)
  refine ⟨(T \ U).erase b, {b}, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact (mem_sdiff.mp (mem_of_mem_erase hx)).1
  · intro x hx
    have hxeq : x = b := mem_singleton.mp hx
    rw [hxeq]
    exact (mem_sdiff.mp hb).1
  · rw [disjoint_singleton_right]
    intro hx
    simp at hx
  · rw [card_erase_of_mem hb, hcard]
  · rw [card_singleton b]
    decide
  · exact ⟨b, mem_singleton_self b⟩
  · intro x hx y hy hxy
    exact hrest x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) hxy
  · intro x hx y hy
    rw [mem_singleton.mp hx, mem_singleton.mp hy]
    exact Within.refl (mem_singleton_self b)
  · intro x hx
    refine ⟨b, mem_singleton_self b, hrest x (mem_of_mem_erase hx) b hb ?_⟩
    intro hxb
    rw [hxb] at hx
    simp at hx

end PaperFour.IndependentCase

#print axioms PaperFour.IndependentCase.independent_link_witness
