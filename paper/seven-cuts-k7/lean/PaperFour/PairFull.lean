import PaperFour.Miss
import PaperFour.TwoBoundary

namespace PaperFour.PairFull
open C21 C21.Graph Finset
open scoped Classical
theorem complete_pair_orientation (G : Graph) (T : Finset (Fin G.n)) (u v : Fin G.n)
    (hcrit : G.Critical) (hadj : G.graph.Adj u v) (hu : u ∉ T) (hv : v ∉ T)
    (hcover : ∀ t ∈ T, G.graph.Adj u t ∨ G.graph.Adj v t)
    (hsubU : G.neighbours u ⊆ insert u (insert v T))
    (hsubV : G.neighbours v ⊆ insert u (insert v T))
    (hcu : (T \ G.neighbours u).card ≤ 1) (hcv : (T \ G.neighbours v).card ≤ 1) :
    G.neighbours u = insert v T := by
  have honlyU : ∀ z, G.graph.Adj u z → z = v ∨ z ∈ T := by
    intro z hz
    have hzmem : z ∈ insert u (insert v T) := hsubU ((G.mem_neighbours u z).mpr hz)
    rcases Finset.mem_insert.mp hzmem with hzu | hzrest
    · rw [hzu] at hz
      exact absurd hz (G.graph.loopless.irrefl (a := u))
    · rcases Finset.mem_insert.mp hzrest with hzv | hzT
      · exact Or.inl hzv
      · exact Or.inr hzT
  have honlyV : ∀ z, G.graph.Adj v z → z = u ∨ z ∈ T := by
    intro z hz
    have hzmem : z ∈ insert u (insert v T) := hsubV ((G.mem_neighbours v z).mpr hz)
    rcases Finset.mem_insert.mp hzmem with hzu | hzrest
    · exact Or.inl hzu
    · rcases Finset.mem_insert.mp hzrest with hzv | hzT
      · rw [hzv] at hz
        exact absurd hz (G.graph.loopless.irrefl (a := v))
      · exact Or.inr hzT
  have hTu : ∀ t ∈ T, G.graph.Adj u t := by
    intro t ht
    by_contra hmiss
    have hvp : G.graph.Adj v t := (hcover t ht).resolve_left hmiss
    have hrest : ∀ z ∈ T, z ≠ t → G.graph.Adj u z := by
      intro z hz hne
      by_contra hzmiss
      have htmem : t ∈ T \ G.neighbours u :=
        Finset.mem_sdiff.mpr ⟨ht, fun h => hmiss ((G.mem_neighbours u t).mp h)⟩
      have hzmem : z ∈ T \ G.neighbours u :=
        Finset.mem_sdiff.mpr ⟨hz, fun h => hzmiss ((G.mem_neighbours u z).mp h)⟩
      have heq : t = z := (Finset.card_le_one.mp hcu) t htmem z hzmem
      exact hne heq.symm
    exact Miss.force_complete_pair G T u v t hcrit hadj hu hv ht hmiss hvp honlyU honlyV hrest hcv
  refine Finset.Subset.antisymm ?_ ?_
  · intro x hx
    rcases honlyU x ((G.mem_neighbours u x).mp hx) with hxv | hxT
    · rw [hxv]
      exact Finset.mem_insert_self v T
    · exact Finset.mem_insert_of_mem hxT
  · intro x hx
    rcases Finset.mem_insert.mp hx with hxv | hxT
    · rw [hxv]
      exact (G.mem_neighbours u v).mpr hadj
    · exact (G.mem_neighbours u x).mpr (hTu x hxT)
theorem complete_pair_component : ∀ (G : Graph) (T : Finset (Fin G.n)) (u v : Fin G.n), G.Critical →
    KConnected 7 G → T.card = 7 → PaperFour.Cut G T →
    u ≠ v → u ∉ T → v ∉ T →
    (∀ x, Within G.graph (fun z => z ∉ T) u x ↔ x = u ∨ x = v) →
    G.neighbours u = insert v T ∧ G.neighbours v = insert u T := by
  intro G T u v hcrit hK hcard hcut huv hu hv hcomp
  rcases TwoBoundary.two_vertex_boundary G T u v hK hcard hcut huv hu hv hcomp with ⟨hadj, hcover, hloc⟩
  have hu_mem : u ∈ ({u, v} : Finset (Fin G.n)) := Finset.mem_insert_self u {v}
  have hv_mem : v ∈ ({u, v} : Finset (Fin G.n)) :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
  have hsubU : G.neighbours u ⊆ insert u (insert v T) := (hloc u hu_mem).1
  have hcu : (T \ G.neighbours u).card ≤ 1 := (hloc u hu_mem).2
  have hsubV : G.neighbours v ⊆ insert u (insert v T) := (hloc v hv_mem).1
  have hcv : (T \ G.neighbours v).card ≤ 1 := (hloc v hv_mem).2
  refine ⟨complete_pair_orientation G T u v hcrit hadj hu hv hcover hsubU hsubV hcu hcv, ?_⟩
  have hcover' : ∀ t ∈ T, G.graph.Adj v t ∨ G.graph.Adj u t := fun t ht => (hcover t ht).symm
  rw [Finset.insert_comm u v T] at hsubU hsubV
  exact complete_pair_orientation G T v u hcrit hadj.symm hv hu hcover' hsubV hsubU hcv hcu

end PaperFour.PairFull

#print axioms PaperFour.PairFull.complete_pair_component
