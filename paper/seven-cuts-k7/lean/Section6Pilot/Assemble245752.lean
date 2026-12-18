import Section6Pilot.Attach245752
import Section6Pilot.TradeIndex245752
import Section6Pilot.Batch01

namespace Section6Pilot.Assemble245752
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask245752 Attach245752
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
structure LastRows (v : Nat → Prop) : Prop where
  row5916 : v 389 → ¬ v 3 → False
  row5921 : v 389 → ¬ v 9 → False
  row5924 : v 2 → ¬ v 389 → ¬ v 6 → False
  row5926 : v 2 → ¬ v 389 → ¬ v 3 → False
  row5927 : v 390 → ¬ v 37 → False
  row5928 : v 390 → ¬ v 57 → False
  row5930 : v 390 → ¬ v 50 → False
  row5932 : v 390 → ¬ v 43 → False
  row5935 : v 36 → ¬ v 390 → ¬ v 40 → False
  row5936 : v 36 → ¬ v 390 → ¬ v 39 → False
  row5937 : v 36 → ¬ v 390 → ¬ v 37 → False
  row5938 : v 2 → ¬ v 23 → False
  row5939 : v 2 → ¬ v 16 → False
  row5940 : v 2 → ¬ v 9 → False
  row5941 : v 36 → ¬ v 57 → False
  row5942 : v 36 → ¬ v 50 → False
  row5943 : v 36 → ¬ v 43 → False

theorem inputs {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (h : TradeIndex.Context G t A B 245752)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (rest : Nat → Prop) (hr : LastRows (val t A B rest)) :
    R245752.Inputs (val t A B rest) := by
  let aux := Selector.aux t A B lookup rest
  have no := Membership.forbid t h.crit h.sep h.cut ps aux
  exact ⟨⟨⟨⟨⟨⟨⟨⟨no 1 (by decide), no 2 (by decide)⟩, ⟨no 4 (by decide), no 5 (by decide)⟩⟩, ⟨⟨no 8 (by decide), no 11 (by decide)⟩, ⟨no 12 (by decide), no 15 (by decide)⟩⟩⟩, ⟨⟨⟨no 18 (by decide), no 19 (by decide)⟩, ⟨no 22 (by decide), no 25 (by decide)⟩⟩, ⟨⟨no 26 (by decide), row160 h.agree rest⟩, ⟨row161 h.agree rest, row162 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row164 h.agree rest, row165 h.agree rest⟩, ⟨row166 h.agree rest, row167 h.agree rest⟩⟩, ⟨⟨row172 h.agree rest, row173 h.agree rest⟩, ⟨row175 h.agree rest, row178 h.agree rest⟩⟩⟩, ⟨⟨⟨row179 h.agree rest, row183 h.agree rest⟩, ⟨row200 h.agree rest, row201 h.agree rest⟩⟩, ⟨⟨row202 h.agree rest, row203 h.agree rest⟩, ⟨row204 h.agree rest, row205 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row230 h.agree rest, row231 h.agree rest⟩, ⟨row232 h.agree rest, row233 h.agree rest⟩⟩, ⟨⟨row234 h.agree rest, row235 h.agree rest⟩, ⟨row260 h.agree rest, row261 h.agree rest⟩⟩⟩, ⟨⟨⟨row262 h.agree rest, row263 h.agree rest⟩, ⟨row264 h.agree rest, row265 h.agree rest⟩⟩, ⟨⟨row298 h.agree rest, row299 h.agree rest⟩, ⟨row300 h.agree rest, row302 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row303 h.agree rest, row304 h.agree rest⟩, ⟨row305 h.agree rest, row310 h.agree rest⟩⟩, ⟨⟨row311 h.agree rest, row313 h.agree rest⟩, ⟨row316 h.agree rest, row317 h.agree rest⟩⟩⟩, ⟨⟨⟨row321 h.agree rest, row354 h.agree rest⟩, ⟨row355 h.agree rest, row356 h.agree rest⟩⟩, ⟨⟨row357 h.agree rest, row358 h.agree rest⟩, ⟨row359 h.agree rest, row392 h.agree rest⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row393 h.agree rest, row394 h.agree rest⟩, ⟨row395 h.agree rest, row396 h.agree rest⟩⟩, ⟨⟨row397 h.agree rest, row430 h.agree rest⟩, ⟨row431 h.agree rest, row432 h.agree rest⟩⟩⟩, ⟨⟨⟨row433 h.agree rest, row434 h.agree rest⟩, ⟨row435 h.agree rest, row460 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row461 h.agree rest lit h.crit h.sep h.cut ha hb, row2296 h.agree rest⟩, ⟨row2297 h.agree rest, row2326 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row2327 h.agree rest, row2372 h.agree rest⟩, ⟨row2373 h.agree rest, row2400 h.agree rest⟩⟩, ⟨⟨row2401 h.agree rest, row2436 h.agree rest⟩, ⟨row2452 h.agree rest, row2453 h.agree rest⟩⟩⟩, ⟨⟨⟨row2470 h.agree rest, row2471 h.agree rest⟩, ⟨row2506 h.agree rest, row2522 h.agree rest⟩⟩, ⟨⟨row2523 h.agree rest, row2560 h.agree rest⟩, ⟨row2561 h.agree rest, row2606 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row2607 h.agree rest lit h.crit h.sep h.cut ha hb, row2608 h.agree rest⟩, ⟨row2609 h.agree rest, row2638 h.agree rest⟩⟩, ⟨⟨row2639 h.agree rest, row2684 h.agree rest⟩, ⟨row2685 h.agree rest, row2712 h.agree rest⟩⟩⟩, ⟨⟨⟨row2713 h.agree rest, row2752 h.agree rest⟩, ⟨row2753 h.agree rest, row2782 h.agree rest⟩⟩, ⟨⟨row2783 h.agree rest, row2822 h.agree rest⟩, ⟨row2823 h.agree rest, row2872 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row2873 h.agree rest, row2918 h.agree rest lit h.crit h.sep h.cut ha hb⟩, ⟨row2919 h.agree rest lit h.crit h.sep h.cut ha hb, row2920 h.agree rest⟩⟩, ⟨⟨row2921 h.agree rest, row2950 h.agree rest⟩, ⟨row2951 h.agree rest, row2996 h.agree rest⟩⟩⟩, ⟨⟨⟨row2997 h.agree rest, row3024 h.agree rest⟩, ⟨row3025 h.agree rest, row3063 h.agree rest⟩⟩, ⟨⟨row3070 h.agree rest, row3071 h.agree rest⟩, ⟨row3094 h.agree rest, row3095 h.agree rest⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row3133 h.agree rest, row3140 h.agree rest⟩, ⟨row3141 h.agree rest, row3184 h.agree rest⟩⟩, ⟨⟨row3185 h.agree rest, row3230 h.agree rest lit h.crit h.sep h.cut ha hb⟩, ⟨row3231 h.agree rest lit h.crit h.sep h.cut ha hb, row5638 h.agree rest⟩⟩⟩, ⟨⟨⟨row5639 h.agree rest, row5640 h.agree rest⟩, ⟨row5645 h.agree rest, row5646 h.agree rest⟩⟩, ⟨⟨row5651 h.agree rest, row5657 h.agree rest⟩, ⟨row5662 h.agree rest, row5690 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row5691 h.agree rest, row5694 h.agree rest⟩, ⟨row5695 h.agree rest, row5698 h.agree rest⟩⟩, ⟨⟨row5699 h.agree rest, row5702 h.agree rest⟩, ⟨row5703 h.agree rest, row5722 h.agree rest⟩⟩⟩, ⟨⟨⟨row5723 h.agree rest, row5726 h.agree rest⟩, ⟨row5727 h.agree rest, row5730 h.agree rest⟩⟩, ⟨⟨row5731 h.agree rest, row5734 h.agree rest⟩, ⟨row5735 h.agree rest, row5760 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row5761 h.agree rest, row5796 h.agree rest⟩, ⟨row5797 h.agree rest, row5822 h.agree rest⟩⟩, ⟨⟨row5823 h.agree rest, row5824 h.agree rest⟩, ⟨row5825 h.agree rest, row5826 h.agree rest⟩⟩⟩, ⟨⟨⟨row5827 h.agree rest, row5828 h.agree rest⟩, ⟨row5829 h.agree rest, row5848 h.agree rest⟩⟩, ⟨⟨row5849 h.agree rest, row5850 h.agree rest⟩, ⟨row5851 h.agree rest, row5852 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row5853 h.agree rest, row5854 h.agree rest⟩, ⟨row5855 h.agree rest, row5874 h.agree rest⟩⟩, ⟨⟨row5879 h.agree rest, row5881 h.agree rest⟩, ⟨row5882 h.agree rest, row5887 h.agree rest⟩⟩⟩, ⟨⟨⟨row5899 h.agree rest, row5910 h.agree rest lit h.crit h.sep h.cut ha hb⟩, ⟨row5911 h.agree rest lit h.crit h.sep h.cut ha hb, TradeIndex.Mask245752.row5912 h aux⟩⟩, ⟨⟨TradeIndex.Mask245752.row5914 h aux, hr.row5916⟩, ⟨hr.row5921, hr.row5924⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨hr.row5926, hr.row5927⟩, ⟨hr.row5928, hr.row5930⟩⟩, ⟨⟨hr.row5932, hr.row5935⟩, ⟨hr.row5936, hr.row5937⟩⟩⟩, ⟨⟨⟨hr.row5938, hr.row5939⟩, ⟨hr.row5940, hr.row5941⟩⟩, ⟨hr.row5942, hr.row5943⟩⟩⟩⟩⟩
#print axioms inputs
end Section6Pilot.Assemble245752
