import Section6Pilot.CutCensus
import Section6Pilot.JointCase
import Section6Pilot.JointSecond
namespace Section6Pilot.CutCensus
open C21 C21.Graph Finset
variable {G : Graph} {T A B : Finset (Fin G.n)}
def residual := Census.masks.filter (fun m => m != 241483 && m != 241493)
theorem size : residual.length = 101 := by decide +kernel

theorem remaining (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (cut : PaperFour.Cut G T) (sep : G.Separated A B)
    (outside : ∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) (card : T.card = 7)
    (U V : Finset (Fin G.n)) (hu : U ⊆ T) (hv : V ⊆ T)
    (cu : U.card = 3) (cv : V.card = 3) (dis : Disjoint U V)
    (su : G.graph.IsIndepSet ↑U) (sv : G.graph.IsIndepSet ↑V) :
    ∃ m ∈ residual, ∃ t : Fin 7 ≃ ↥T, ∀ i j,
      G.graph.Adj (t i) (t j) ↔ Census.bit m i j = true := by
  obtain ⟨m,hm,t,adj⟩ := classify crit conn cut sep outside
    (card_pos.mp (by omega)) (card_pos.mp (by omega)) card U V hu hv cu cv dis su sv
  have a : m ≠ 241483 := by
    rintro rfl
    exact JointCase.exclude241483 lit crit cut sep outside ha hb adj
  have b : m ≠ 241493 := by
    rintro rfl
    exact JointCase.exclude241493 lit crit cut sep outside ha hb adj
  exact ⟨m,List.mem_filter.mpr ⟨hm,by simp [a,b]⟩,t,adj⟩
#print axioms remaining
end Section6Pilot.CutCensus
