import Section6Pilot.Close245752
import Section6Pilot.Residual
import Section6Pilot.JointCase
import Section6Pilot.JointSecond
namespace Section6Pilot.CutCensus
open C21 C21.Graph Finset
variable {G : Graph} {T A B : Finset (Fin G.n)}
def last100 := residual.filter (fun m => m != 245752)
theorem size100 : last100.length = 100 := by decide +kernel

theorem remaining100 (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (cut : PaperFour.Cut G T) (sep : G.Separated A B)
    (outside : ∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) (card : T.card = 7)
    (U V : Finset (Fin G.n)) (hu : U ⊆ T) (hv : V ⊆ T)
    (cu : U.card = 3) (cv : V.card = 3) (dis : Disjoint U V)
    (su : G.graph.IsIndepSet ↑U) (sv : G.graph.IsIndepSet ↑V) :
    ∃ m ∈ last100, ∃ t : Fin 7 ≃ ↥T, ∀ i j,
      G.graph.Adj (t i) (t j) ↔ Census.bit m i j = true := by
  obtain ⟨m,hm,t,adj⟩ := remaining lit crit conn cut sep outside ha hb card U V hu hv cu cv dis su sv
  have ne : m ≠ 245752 := by
    rintro rfl
    exact Assemble245752.exclude lit crit conn cut sep outside ha hb adj
  exact ⟨m,List.mem_filter.mpr ⟨hm,by simp [ne]⟩,t,adj⟩
#print axioms remaining100
end Section6Pilot.CutCensus
