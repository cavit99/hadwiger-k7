import Section6Pilot.Remaining93
import Section6Pilot.Close39573
import Section6Pilot.Close35622
import Section6Pilot.Close39582
import Section6Pilot.Close104022
import Section6Pilot.Close104030
import Section6Pilot.Close48022
import Section6Pilot.Close35618
import Section6Pilot.Close112460
import Section6Pilot.Close39589
import Section6Pilot.Close112462
namespace Section6Pilot.CutCensus
open C21 C21.Graph Finset
variable {G : Graph} {T A B : Finset (Fin G.n)}
def last83 := last93.filter (fun m => !([39573, 35622, 39582, 104022, 104030, 48022, 35618, 112460, 39589, 112462] : List Nat).contains m)
theorem size83 : last83.length = 83 := by decide +kernel

theorem remaining83 (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (cut : PaperFour.Cut G T) (sep : G.Separated A B)
    (outside : ∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) (card : T.card = 7)
    (U V : Finset (Fin G.n)) (hu : U ⊆ T) (hv : V ⊆ T)
    (cu : U.card = 3) (cv : V.card = 3) (dis : Disjoint U V)
    (su : G.graph.IsIndepSet ↑U) (sv : G.graph.IsIndepSet ↑V) :
    ∃ m ∈ last83, ∃ t : Fin 7 ≃ ↥T, ∀ i j,
      G.graph.Adj (t i) (t j) ↔ Census.bit m i j = true := by
  obtain ⟨m,hm,t,adj⟩ := remaining93 lit crit conn cut sep outside ha hb card U V hu hv cu cv dis su sv
  have ne39573 : m ≠ 39573 := by
    rintro rfl
    exact Assemble39573.exclude lit crit conn cut sep outside ha hb adj
  have ne35622 : m ≠ 35622 := by
    rintro rfl
    exact Assemble35622.exclude lit crit conn cut sep outside ha hb adj
  have ne39582 : m ≠ 39582 := by
    rintro rfl
    exact Assemble39582.exclude lit crit conn cut sep outside ha hb adj
  have ne104022 : m ≠ 104022 := by
    rintro rfl
    exact Assemble104022.exclude lit crit conn cut sep outside ha hb adj
  have ne104030 : m ≠ 104030 := by
    rintro rfl
    exact Assemble104030.exclude lit crit conn cut sep outside ha hb adj
  have ne48022 : m ≠ 48022 := by
    rintro rfl
    exact Assemble48022.exclude lit crit conn cut sep outside ha hb adj
  have ne35618 : m ≠ 35618 := by
    rintro rfl
    exact Assemble35618.exclude lit crit conn cut sep outside ha hb adj
  have ne112460 : m ≠ 112460 := by
    rintro rfl
    exact Assemble112460.exclude lit crit conn cut sep outside ha hb adj
  have ne39589 : m ≠ 39589 := by
    rintro rfl
    exact Assemble39589.exclude lit crit conn cut sep outside ha hb adj
  have ne112462 : m ≠ 112462 := by
    rintro rfl
    exact Assemble112462.exclude lit crit conn cut sep outside ha hb adj
  exact ⟨m,List.mem_filter.mpr ⟨hm,by simp [ne39573, ne35622, ne39582, ne104022, ne104030, ne48022, ne35618, ne112460, ne39589, ne112462]⟩,t,adj⟩
#print axioms remaining83
end Section6Pilot.CutCensus
