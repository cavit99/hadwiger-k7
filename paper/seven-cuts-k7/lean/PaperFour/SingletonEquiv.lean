import PaperFour.Singleton
import PaperFour.Bundle

namespace PaperFour.SingletonEquiv
open C21 C21.Graph Finset
open scoped Classical
theorem singleton_forward (G : Graph) (T : Finset (Fin G.n)) {v : Fin G.n}
    (hn : G.neighbours v = T) :
    v ∉ T ∧ ∀ x, Within G.graph (fun z => z ∉ T) v x → x = v := by
  constructor
  · intro hv
    have hmem : v ∈ G.neighbours v := by
      rw [hn]
      exact hv
    exact G.graph.loopless.irrefl v ((mem_neighbours G v v).mp hmem)
  · intro x hx
    exact (PaperFour.Singleton.within_off_cut_iff G T v x hn).mp hx
theorem singleton_reverse (G : Graph) (T : Finset (Fin G.n)) (v : Fin G.n)
    (hK : KConnected 7 G) (hcard : T.card = 7) (hCut : PaperFour.Cut G T)
    (hv : v ∉ T)
    (hiso : ∀ x, Within G.graph (fun z => z ∉ T) v x → x = v) :
    G.neighbours v = T := by
  have hvN : v ∉ G.neighbours v := by
    intro hmem
    exact G.graph.loopless.irrefl v ((mem_neighbours G v v).1 hmem)
  have hsub : G.neighbours v ⊆ T := by
    intro w hw
    by_contra hwT
    have hstep : Within G.graph (fun z => z ∉ T) v w :=
      Within.step (Within.refl hv) ((mem_neighbours G v w).1 hw) hwT
    have hwv : w = v := hiso w hstep
    rw [hwv] at hw
    exact hvN hw
  have hex : ∃ c, c ∉ T ∧ c ≠ v := by
    obtain ⟨A, hRest⟩ := hCut
    obtain ⟨hAne, hdis, _, hb⟩ := hRest
    obtain ⟨b, hbA, hbT⟩ := hb
    obtain ⟨a, ha⟩ := hAne
    have haT : a ∉ T := Finset.disjoint_left.mp hdis ha
    by_cases hav : a = v
    · refine ⟨b, hbT, ?_⟩
      intro hbv
      rw [hav] at ha
      rw [hbv] at hbA
      exact hbA ha
    · exact ⟨a, haT, hav⟩
  have hdisN : Disjoint ({v} : Finset (Fin G.n)) (G.neighbours v) :=
    Finset.disjoint_singleton_left.mpr hvN
  have hbnd : G.boundary ({v} : Finset (Fin G.n)) ⊆ G.neighbours v := by
    intro x hx
    rw [PaperFour.Bundle.boundary_mem_iff] at hx
    rcases hx with ⟨_, ⟨y, hy, hadj⟩⟩
    have hyv : y = v := Finset.mem_singleton.mp hy
    rw [hyv] at hadj
    exact (mem_neighbours G v x).2 hadj
  obtain ⟨c, hcT, hcv⟩ := hex
  have hcA : c ∉ ({v} : Finset (Fin G.n)) := by
    intro hc
    exact hcv (Finset.mem_singleton.mp hc)
  have hcN : c ∉ G.neighbours v := fun hmem => hcT (hsub hmem)
  have hC : PaperFour.Cut G (G.neighbours v) :=
    ⟨({v} : Finset (Fin G.n)), Finset.singleton_nonempty v, hdisN, hbnd, ⟨c, hcA, hcN⟩⟩
  by_contra hne
  exact absurd hC
    (PaperFour.Bundle.cut_minimal G T hK hcard (G.neighbours v)
      (⟨hsub, fun h => hne (Finset.Subset.antisymm hsub h)⟩))

theorem singleton_iff : ∀ (G : Graph) (T : Finset (Fin G.n)), KConnected 7 G → T.card = 7 → PaperFour.Cut G T →
    ∀ v, G.neighbours v = T ↔ v ∉ T ∧ ∀ x, Within G.graph (fun z => z ∉ T) v x → x = v := by
  intro G T hk hc ht v
  exact ⟨singleton_forward G T, fun h => singleton_reverse G T v hk hc ht h.1 h.2⟩

end PaperFour.SingletonEquiv

#print axioms PaperFour.SingletonEquiv.singleton_iff
