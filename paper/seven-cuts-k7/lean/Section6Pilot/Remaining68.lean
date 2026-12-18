import Section6Pilot.Remaining83
import Section6Pilot.Close39572
import Section6Pilot.Close39574
import Section6Pilot.Close48020
import Section6Pilot.Close48021
import Section6Pilot.Close48030
import Section6Pilot.Close104012
import Section6Pilot.Close104013
import Section6Pilot.Close104172
import Section6Pilot.Close106274
import Section6Pilot.Close106278
import Section6Pilot.Close111558
import Section6Pilot.Close112470
import Section6Pilot.Close112478
import Section6Pilot.Close112610
import Section6Pilot.Close114662
namespace Section6Pilot.CutCensus
open C21 C21.Graph Finset
variable {G : Graph} {T A B : Finset (Fin G.n)}
def last68 := last83.filter (fun m => !([39572, 39574, 48020, 48021, 48030, 104012, 104013, 104172, 106274, 106278, 111558, 112470, 112478, 112610, 114662] : List Nat).contains m)
theorem size68 : last68.length = 68 := by decide +kernel

theorem remaining68 (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (cut : PaperFour.Cut G T) (sep : G.Separated A B)
    (outside : ∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) (card : T.card = 7)
    (U V : Finset (Fin G.n)) (hu : U ⊆ T) (hv : V ⊆ T)
    (cu : U.card = 3) (cv : V.card = 3) (dis : Disjoint U V)
    (su : G.graph.IsIndepSet ↑U) (sv : G.graph.IsIndepSet ↑V) :
    ∃ m ∈ last68, ∃ t : Fin 7 ≃ ↥T, ∀ i j,
      G.graph.Adj (t i) (t j) ↔ Census.bit m i j = true := by
  obtain ⟨m,hm,t,adj⟩ := remaining83 lit crit conn cut sep outside ha hb card U V hu hv cu cv dis su sv
  have ne39572 : m ≠ 39572 := by
    rintro rfl
    exact Assemble39572.exclude lit crit conn cut sep outside ha hb adj
  have ne39574 : m ≠ 39574 := by
    rintro rfl
    exact Assemble39574.exclude lit crit conn cut sep outside ha hb adj
  have ne48020 : m ≠ 48020 := by
    rintro rfl
    exact Assemble48020.exclude lit crit conn cut sep outside ha hb adj
  have ne48021 : m ≠ 48021 := by
    rintro rfl
    exact Assemble48021.exclude lit crit conn cut sep outside ha hb adj
  have ne48030 : m ≠ 48030 := by
    rintro rfl
    exact Assemble48030.exclude lit crit conn cut sep outside ha hb adj
  have ne104012 : m ≠ 104012 := by
    rintro rfl
    exact Assemble104012.exclude lit crit conn cut sep outside ha hb adj
  have ne104013 : m ≠ 104013 := by
    rintro rfl
    exact Assemble104013.exclude lit crit conn cut sep outside ha hb adj
  have ne104172 : m ≠ 104172 := by
    rintro rfl
    exact Assemble104172.exclude lit crit conn cut sep outside ha hb adj
  have ne106274 : m ≠ 106274 := by
    rintro rfl
    exact Assemble106274.exclude lit crit conn cut sep outside ha hb adj
  have ne106278 : m ≠ 106278 := by
    rintro rfl
    exact Assemble106278.exclude lit crit conn cut sep outside ha hb adj
  have ne111558 : m ≠ 111558 := by
    rintro rfl
    exact Assemble111558.exclude lit crit conn cut sep outside ha hb adj
  have ne112470 : m ≠ 112470 := by
    rintro rfl
    exact Assemble112470.exclude lit crit conn cut sep outside ha hb adj
  have ne112478 : m ≠ 112478 := by
    rintro rfl
    exact Assemble112478.exclude lit crit conn cut sep outside ha hb adj
  have ne112610 : m ≠ 112610 := by
    rintro rfl
    exact Assemble112610.exclude lit crit conn cut sep outside ha hb adj
  have ne114662 : m ≠ 114662 := by
    rintro rfl
    exact Assemble114662.exclude lit crit conn cut sep outside ha hb adj
  exact ⟨m,List.mem_filter.mpr ⟨hm,by simp [ne39572, ne39574, ne48020, ne48021, ne48030, ne104012, ne104013, ne104172, ne106274, ne106278, ne111558, ne112470, ne112478, ne112610, ne114662]⟩,t,adj⟩
#print axioms remaining68
end Section6Pilot.CutCensus
