import Section6Pilot.Remaining100
import Section6Pilot.Close36646
import Section6Pilot.Close104011
import Section6Pilot.Close112459
import Section6Pilot.Close112614
import Section6Pilot.Close241611
import Section6Pilot.Close245707
import Section6Pilot.Close507851
namespace Section6Pilot.CutCensus
open C21 C21.Graph Finset
variable {G : Graph} {T A B : Finset (Fin G.n)}
def last93 := last100.filter (fun m => !([36646, 104011, 112459, 112614, 241611, 245707, 507851] : List Nat).contains m)
theorem size93 : last93.length = 93 := by decide +kernel

theorem remaining93 (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (cut : PaperFour.Cut G T) (sep : G.Separated A B)
    (outside : ∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) (card : T.card = 7)
    (U V : Finset (Fin G.n)) (hu : U ⊆ T) (hv : V ⊆ T)
    (cu : U.card = 3) (cv : V.card = 3) (dis : Disjoint U V)
    (su : G.graph.IsIndepSet ↑U) (sv : G.graph.IsIndepSet ↑V) :
    ∃ m ∈ last93, ∃ t : Fin 7 ≃ ↥T, ∀ i j,
      G.graph.Adj (t i) (t j) ↔ Census.bit m i j = true := by
  obtain ⟨m,hm,t,adj⟩ := remaining100 lit crit conn cut sep outside ha hb card U V hu hv cu cv dis su sv
  have ne36646 : m ≠ 36646 := by
    rintro rfl
    exact Assemble36646.exclude lit crit conn cut sep outside ha hb adj
  have ne104011 : m ≠ 104011 := by
    rintro rfl
    exact Assemble104011.exclude lit crit conn cut sep outside ha hb adj
  have ne112459 : m ≠ 112459 := by
    rintro rfl
    exact Assemble112459.exclude lit crit conn cut sep outside ha hb adj
  have ne112614 : m ≠ 112614 := by
    rintro rfl
    exact Assemble112614.exclude lit crit conn cut sep outside ha hb adj
  have ne241611 : m ≠ 241611 := by
    rintro rfl
    exact Assemble241611.exclude lit crit conn cut sep outside ha hb adj
  have ne245707 : m ≠ 245707 := by
    rintro rfl
    exact Assemble245707.exclude lit crit conn cut sep outside ha hb adj
  have ne507851 : m ≠ 507851 := by
    rintro rfl
    exact Assemble507851.exclude lit crit conn cut sep outside ha hb adj
  exact ⟨m,List.mem_filter.mpr ⟨hm,by simp [ne36646,ne104011,ne112459,ne112614,ne241611,ne245707,ne507851]⟩,t,adj⟩
#print axioms remaining93
end Section6Pilot.CutCensus
