import Section6Pilot.Remaining65
import Section6Pilot.Close39856
import Section6Pilot.Close112550
import Section6Pilot.Close241634
import Section6Pilot.Close112546
import Section6Pilot.Close241492
import Section6Pilot.Close112612
import Section6Pilot.Close104099
namespace Section6Pilot.CutCensus
open C21 C21.Graph Finset
variable {G : Graph} {T A B : Finset (Fin G.n)}
def last58 := last65.filter (fun m => !([39856, 112550, 241634, 112546, 241492, 112612, 104099] : List Nat).contains m)
theorem size58 : last58.length = 58 := by decide +kernel

theorem remaining58 (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (cut : PaperFour.Cut G T) (sep : G.Separated A B)
    (outside : ∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) (card : T.card = 7)
    (U V : Finset (Fin G.n)) (hu : U ⊆ T) (hv : V ⊆ T)
    (cu : U.card = 3) (cv : V.card = 3) (dis : Disjoint U V)
    (su : G.graph.IsIndepSet ↑U) (sv : G.graph.IsIndepSet ↑V) :
    ∃ m ∈ last58, ∃ t : Fin 7 ≃ ↥T, ∀ i j,
      G.graph.Adj (t i) (t j) ↔ Census.bit m i j = true := by
  obtain ⟨m,hm,t,adj⟩ := remaining65 lit crit conn cut sep outside ha hb card U V hu hv cu cv dis su sv
  have ne39856 : m ≠ 39856 := by
    rintro rfl
    exact Assemble39856.exclude lit crit conn cut sep outside ha hb adj
  have ne112550 : m ≠ 112550 := by
    rintro rfl
    exact Assemble112550.exclude lit crit conn cut sep outside ha hb adj
  have ne241634 : m ≠ 241634 := by
    rintro rfl
    exact Assemble241634.exclude lit crit conn cut sep outside ha hb adj
  have ne112546 : m ≠ 112546 := by
    rintro rfl
    exact Assemble112546.exclude lit crit conn cut sep outside ha hb adj
  have ne241492 : m ≠ 241492 := by
    rintro rfl
    exact Assemble241492.exclude lit crit conn cut sep outside ha hb adj
  have ne112612 : m ≠ 112612 := by
    rintro rfl
    exact Assemble112612.exclude lit crit conn cut sep outside ha hb adj
  have ne104099 : m ≠ 104099 := by
    rintro rfl
    exact Assemble104099.exclude lit crit conn cut sep outside ha hb adj
  exact ⟨m,List.mem_filter.mpr ⟨hm,by simp [ne39856, ne112550, ne241634, ne112546, ne241492, ne112612, ne104099]⟩,t,adj⟩
#print axioms remaining58
end Section6Pilot.CutCensus
