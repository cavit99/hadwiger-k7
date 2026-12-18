import Section6Pilot.Remaining15
import Section6Pilot.Close39585
import Section6Pilot.Close104100
import Section6Pilot.Close35617
import Section6Pilot.Close39584
import Section6Pilot.Close104096
import Section6Pilot.Close112461
import Section6Pilot.Close111564
import Section6Pilot.Close241638
import Section6Pilot.Close106284
import Section6Pilot.Close245720
import Section6Pilot.Close111582
import Section6Pilot.Close111566
import Section6Pilot.Close114658
import Section6Pilot.Close40880
import Section6Pilot.Close102176
namespace Section6Pilot.CutCensus
open C21 C21.Graph Finset
variable {G : Graph} {T A B : Finset (Fin G.n)}
def last0 := last15.filter (fun m => !([39585, 104100, 35617, 39584, 104096, 112461, 111564, 241638, 106284, 245720, 111582, 111566, 114658, 40880, 102176] : List Nat).contains m)
theorem size0 : last0 = [] := by decide +kernel

theorem no_disjoint_triples (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (cut : PaperFour.Cut G T) (sep : G.Separated A B)
    (outside : ∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) (card : T.card = 7)
    (U V : Finset (Fin G.n)) (hu : U ⊆ T) (hv : V ⊆ T)
    (cu : U.card = 3) (cv : V.card = 3) (dis : Disjoint U V)
    (su : G.graph.IsIndepSet ↑U) (sv : G.graph.IsIndepSet ↑V) : False := by
  obtain ⟨m,hm,t,adj⟩ := remaining15 lit crit conn cut sep outside ha hb card U V hu hv cu cv dis su sv
  have ne39585 : m ≠ 39585 := by
    rintro rfl
    exact Assemble39585.exclude lit crit conn cut sep outside ha hb adj
  have ne104100 : m ≠ 104100 := by
    rintro rfl
    exact Assemble104100.exclude lit crit conn cut sep outside ha hb adj
  have ne35617 : m ≠ 35617 := by
    rintro rfl
    exact Assemble35617.exclude lit crit conn cut sep outside ha hb adj
  have ne39584 : m ≠ 39584 := by
    rintro rfl
    exact Assemble39584.exclude lit crit conn cut sep outside ha hb adj
  have ne104096 : m ≠ 104096 := by
    rintro rfl
    exact Assemble104096.exclude lit crit conn cut sep outside ha hb adj
  have ne112461 : m ≠ 112461 := by
    rintro rfl
    exact Assemble112461.exclude lit crit conn cut sep outside ha hb adj
  have ne111564 : m ≠ 111564 := by
    rintro rfl
    exact Assemble111564.exclude lit crit conn cut sep outside ha hb adj
  have ne241638 : m ≠ 241638 := by
    rintro rfl
    exact Assemble241638.exclude lit crit conn cut sep outside ha hb adj
  have ne106284 : m ≠ 106284 := by
    rintro rfl
    exact Assemble106284.exclude lit crit conn cut sep outside ha hb adj
  have ne245720 : m ≠ 245720 := by
    rintro rfl
    exact Assemble245720.exclude lit crit conn cut sep outside ha hb adj
  have ne111582 : m ≠ 111582 := by
    rintro rfl
    exact Assemble111582.exclude lit crit conn cut sep outside ha hb adj
  have ne111566 : m ≠ 111566 := by
    rintro rfl
    exact Assemble111566.exclude lit crit conn cut sep outside ha hb adj
  have ne114658 : m ≠ 114658 := by
    rintro rfl
    exact Assemble114658.exclude lit crit conn cut sep outside ha hb adj
  have ne40880 : m ≠ 40880 := by
    rintro rfl
    exact Assemble40880.exclude lit crit conn cut sep outside ha hb adj
  have ne102176 : m ≠ 102176 := by
    rintro rfl
    exact Assemble102176.exclude lit crit conn cut sep outside ha hb adj
  have h0 : m ∈ last0 := List.mem_filter.mpr ⟨hm,by simp [ne39585, ne104100, ne35617, ne39584, ne104096, ne112461, ne111564, ne241638, ne106284, ne245720, ne111582, ne111566, ne114658, ne40880, ne102176]⟩
  rw [size0] at h0
  exact List.not_mem_nil h0
#print axioms no_disjoint_triples
end Section6Pilot.CutCensus
