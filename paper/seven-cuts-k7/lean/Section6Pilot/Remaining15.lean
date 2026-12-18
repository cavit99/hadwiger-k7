import Section6Pilot.Remaining58
import Section6Pilot.Close35616
import Section6Pilot.Close35628
import Section6Pilot.Close35629
import Section6Pilot.Close36644
import Section6Pilot.Close36652
import Section6Pilot.Close39587
import Section6Pilot.Close39588
import Section6Pilot.Close39596
import Section6Pilot.Close39597
import Section6Pilot.Close39664
import Section6Pilot.Close39666
import Section6Pilot.Close39857
import Section6Pilot.Close39859
import Section6Pilot.Close40888
import Section6Pilot.Close102178
import Section6Pilot.Close102182
import Section6Pilot.Close102188
import Section6Pilot.Close104020
import Section6Pilot.Close104021
import Section6Pilot.Close104097
import Section6Pilot.Close104101
import Section6Pilot.Close104108
import Section6Pilot.Close104109
import Section6Pilot.Close104168
import Section6Pilot.Close104176
import Section6Pilot.Close104184
import Section6Pilot.Close104368
import Section6Pilot.Close104376
import Section6Pilot.Close104440
import Section6Pilot.Close106208
import Section6Pilot.Close106210
import Section6Pilot.Close106214
import Section6Pilot.Close106280
import Section6Pilot.Close106296
import Section6Pilot.Close106344
import Section6Pilot.Close106352
import Section6Pilot.Close106360
import Section6Pilot.Close106488
import Section6Pilot.Close112469
import Section6Pilot.Close114656
import Section6Pilot.Close237288
import Section6Pilot.Close237304
import Section6Pilot.Close237560
namespace Section6Pilot.CutCensus
open C21 C21.Graph Finset
variable {G : Graph} {T A B : Finset (Fin G.n)}
def last15 := last58.filter (fun m => !([35616, 35628, 35629, 36644, 36652, 39587, 39588, 39596, 39597, 39664, 39666, 39857, 39859, 40888, 102178, 102182, 102188, 104020, 104021, 104097, 104101, 104108, 104109, 104168, 104176, 104184, 104368, 104376, 104440, 106208, 106210, 106214, 106280, 106296, 106344, 106352, 106360, 106488, 112469, 114656, 237288, 237304, 237560] : List Nat).contains m)
theorem size15 : last15.length = 15 := by decide +kernel

theorem remaining15 (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (cut : PaperFour.Cut G T) (sep : G.Separated A B)
    (outside : ∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) (card : T.card = 7)
    (U V : Finset (Fin G.n)) (hu : U ⊆ T) (hv : V ⊆ T)
    (cu : U.card = 3) (cv : V.card = 3) (dis : Disjoint U V)
    (su : G.graph.IsIndepSet ↑U) (sv : G.graph.IsIndepSet ↑V) :
    ∃ m ∈ last15, ∃ t : Fin 7 ≃ ↥T, ∀ i j,
      G.graph.Adj (t i) (t j) ↔ Census.bit m i j = true := by
  obtain ⟨m,hm,t,adj⟩ := remaining58 lit crit conn cut sep outside ha hb card U V hu hv cu cv dis su sv
  have ne35616 : m ≠ 35616 := by
    rintro rfl
    exact Assemble35616.exclude lit crit conn cut sep outside ha hb adj
  have ne35628 : m ≠ 35628 := by
    rintro rfl
    exact Assemble35628.exclude lit crit conn cut sep outside ha hb adj
  have ne35629 : m ≠ 35629 := by
    rintro rfl
    exact Assemble35629.exclude lit crit conn cut sep outside ha hb adj
  have ne36644 : m ≠ 36644 := by
    rintro rfl
    exact Assemble36644.exclude lit crit conn cut sep outside ha hb adj
  have ne36652 : m ≠ 36652 := by
    rintro rfl
    exact Assemble36652.exclude lit crit conn cut sep outside ha hb adj
  have ne39587 : m ≠ 39587 := by
    rintro rfl
    exact Assemble39587.exclude lit crit conn cut sep outside ha hb adj
  have ne39588 : m ≠ 39588 := by
    rintro rfl
    exact Assemble39588.exclude lit crit conn cut sep outside ha hb adj
  have ne39596 : m ≠ 39596 := by
    rintro rfl
    exact Assemble39596.exclude lit crit conn cut sep outside ha hb adj
  have ne39597 : m ≠ 39597 := by
    rintro rfl
    exact Assemble39597.exclude lit crit conn cut sep outside ha hb adj
  have ne39664 : m ≠ 39664 := by
    rintro rfl
    exact Assemble39664.exclude lit crit conn cut sep outside ha hb adj
  have ne39666 : m ≠ 39666 := by
    rintro rfl
    exact Assemble39666.exclude lit crit conn cut sep outside ha hb adj
  have ne39857 : m ≠ 39857 := by
    rintro rfl
    exact Assemble39857.exclude lit crit conn cut sep outside ha hb adj
  have ne39859 : m ≠ 39859 := by
    rintro rfl
    exact Assemble39859.exclude lit crit conn cut sep outside ha hb adj
  have ne40888 : m ≠ 40888 := by
    rintro rfl
    exact Assemble40888.exclude lit crit conn cut sep outside ha hb adj
  have ne102178 : m ≠ 102178 := by
    rintro rfl
    exact Assemble102178.exclude lit crit conn cut sep outside ha hb adj
  have ne102182 : m ≠ 102182 := by
    rintro rfl
    exact Assemble102182.exclude lit crit conn cut sep outside ha hb adj
  have ne102188 : m ≠ 102188 := by
    rintro rfl
    exact Assemble102188.exclude lit crit conn cut sep outside ha hb adj
  have ne104020 : m ≠ 104020 := by
    rintro rfl
    exact Assemble104020.exclude lit crit conn cut sep outside ha hb adj
  have ne104021 : m ≠ 104021 := by
    rintro rfl
    exact Assemble104021.exclude lit crit conn cut sep outside ha hb adj
  have ne104097 : m ≠ 104097 := by
    rintro rfl
    exact Assemble104097.exclude lit crit conn cut sep outside ha hb adj
  have ne104101 : m ≠ 104101 := by
    rintro rfl
    exact Assemble104101.exclude lit crit conn cut sep outside ha hb adj
  have ne104108 : m ≠ 104108 := by
    rintro rfl
    exact Assemble104108.exclude lit crit conn cut sep outside ha hb adj
  have ne104109 : m ≠ 104109 := by
    rintro rfl
    exact Assemble104109.exclude lit crit conn cut sep outside ha hb adj
  have ne104168 : m ≠ 104168 := by
    rintro rfl
    exact Assemble104168.exclude lit crit conn cut sep outside ha hb adj
  have ne104176 : m ≠ 104176 := by
    rintro rfl
    exact Assemble104176.exclude lit crit conn cut sep outside ha hb adj
  have ne104184 : m ≠ 104184 := by
    rintro rfl
    exact Assemble104184.exclude lit crit conn cut sep outside ha hb adj
  have ne104368 : m ≠ 104368 := by
    rintro rfl
    exact Assemble104368.exclude lit crit conn cut sep outside ha hb adj
  have ne104376 : m ≠ 104376 := by
    rintro rfl
    exact Assemble104376.exclude lit crit conn cut sep outside ha hb adj
  have ne104440 : m ≠ 104440 := by
    rintro rfl
    exact Assemble104440.exclude lit crit conn cut sep outside ha hb adj
  have ne106208 : m ≠ 106208 := by
    rintro rfl
    exact Assemble106208.exclude lit crit conn cut sep outside ha hb adj
  have ne106210 : m ≠ 106210 := by
    rintro rfl
    exact Assemble106210.exclude lit crit conn cut sep outside ha hb adj
  have ne106214 : m ≠ 106214 := by
    rintro rfl
    exact Assemble106214.exclude lit crit conn cut sep outside ha hb adj
  have ne106280 : m ≠ 106280 := by
    rintro rfl
    exact Assemble106280.exclude lit crit conn cut sep outside ha hb adj
  have ne106296 : m ≠ 106296 := by
    rintro rfl
    exact Assemble106296.exclude lit crit conn cut sep outside ha hb adj
  have ne106344 : m ≠ 106344 := by
    rintro rfl
    exact Assemble106344.exclude lit crit conn cut sep outside ha hb adj
  have ne106352 : m ≠ 106352 := by
    rintro rfl
    exact Assemble106352.exclude lit crit conn cut sep outside ha hb adj
  have ne106360 : m ≠ 106360 := by
    rintro rfl
    exact Assemble106360.exclude lit crit conn cut sep outside ha hb adj
  have ne106488 : m ≠ 106488 := by
    rintro rfl
    exact Assemble106488.exclude lit crit conn cut sep outside ha hb adj
  have ne112469 : m ≠ 112469 := by
    rintro rfl
    exact Assemble112469.exclude lit crit conn cut sep outside ha hb adj
  have ne114656 : m ≠ 114656 := by
    rintro rfl
    exact Assemble114656.exclude lit crit conn cut sep outside ha hb adj
  have ne237288 : m ≠ 237288 := by
    rintro rfl
    exact Assemble237288.exclude lit crit conn cut sep outside ha hb adj
  have ne237304 : m ≠ 237304 := by
    rintro rfl
    exact Assemble237304.exclude lit crit conn cut sep outside ha hb adj
  have ne237560 : m ≠ 237560 := by
    rintro rfl
    exact Assemble237560.exclude lit crit conn cut sep outside ha hb adj
  exact ⟨m,List.mem_filter.mpr ⟨hm,by simp [ne35616, ne35628, ne35629, ne36644, ne36652, ne39587, ne39588, ne39596, ne39597, ne39664, ne39666, ne39857, ne39859, ne40888, ne102178, ne102182, ne102188, ne104020, ne104021, ne104097, ne104101, ne104108, ne104109, ne104168, ne104176, ne104184, ne104368, ne104376, ne104440, ne106208, ne106210, ne106214, ne106280, ne106296, ne106344, ne106352, ne106360, ne106488, ne112469, ne114656, ne237288, ne237304, ne237560]⟩,t,adj⟩
#print axioms remaining15
end Section6Pilot.CutCensus
