import Section6Pilot.Attach507851
import Section6Pilot.TradeIndex
import Section6Pilot.Batch00

namespace Section6Pilot.Assemble507851
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask507851 Attach507851
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
structure LastRows (v : Nat → Prop) : Prop where
  c3520 : v 1 → ¬ v 4 → False
  c3522 : v 1 → ¬ v 2 → False
  c3523 : v 25 → ¬ v 28 → False
  c3525 : v 25 → ¬ v 26 → False
  c3526 : v 1 → ¬ v 16 → False
  c3527 : v 1 → ¬ v 11 → False
  c3528 : v 1 → ¬ v 6 → False
  c3529 : v 25 → ¬ v 40 → False
  c3530 : v 25 → ¬ v 35 → False
  c3531 : v 25 → ¬ v 30 → False
theorem inputs {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (h : TradeIndex.Context G t A B 507851)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (rest : Nat → Prop) (hr : LastRows (val t A B rest)) :
    R507851.Inputs (val t A B rest) := by
  let aux := Selector.aux t A B lookup rest
  have no := Membership.forbid t h.crit h.sep h.cut ps aux
  exact ⟨⟨⟨⟨⟨⟨⟨no 1 (by decide), no 2 (by decide)⟩, ⟨no 3 (by decide), no 5 (by decide)⟩⟩, ⟨⟨no 6 (by decide), no 7 (by decide)⟩, ⟨no 8 (by decide), no 10 (by decide)⟩⟩⟩, ⟨⟨⟨no 11 (by decide), no 12 (by decide)⟩, ⟨no 13 (by decide), no 15 (by decide)⟩⟩, ⟨⟨no 16 (by decide), no 17 (by decide)⟩, ⟨no 18 (by decide), row113 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row117 h.agree rest, row118 h.agree rest⟩, ⟨row119 h.agree rest, row126 h.agree rest⟩⟩, ⟨⟨row127 h.agree rest, row129 h.agree rest⟩, ⟨row131 h.agree rest, row133 h.agree rest⟩⟩⟩, ⟨⟨⟨row135 h.agree rest, row139 h.agree rest⟩, ⟨row144 h.agree rest, row145 h.agree rest⟩⟩, ⟨⟨row147 h.agree rest, row149 h.agree rest⟩, ⟨row151 h.agree rest, row168 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row169 h.agree rest, row171 h.agree rest⟩, ⟨row173 h.agree rest, row175 h.agree rest⟩⟩, ⟨⟨row192 h.agree rest, row193 h.agree rest⟩, ⟨row195 h.agree rest, row197 h.agree rest⟩⟩⟩, ⟨⟨⟨row199 h.agree rest, row216 h.agree rest⟩, ⟨row217 h.agree rest, row219 h.agree rest⟩⟩, ⟨⟨row221 h.agree rest, row223 h.agree rest⟩, ⟨row240 h.agree rest, row241 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row243 h.agree rest, row245 h.agree rest⟩, ⟨row247 h.agree rest, row264 h.agree rest⟩⟩, ⟨⟨row265 h.agree rest, row267 h.agree rest⟩, ⟨row269 h.agree rest, row271 h.agree rest⟩⟩⟩, ⟨⟨⟨row291 h.agree rest, row295 h.agree rest⟩, ⟨row296 h.agree rest, row297 h.agree rest⟩⟩, ⟨⟨row304 h.agree rest, row305 h.agree rest⟩, ⟨row307 h.agree rest, row309 h.agree rest⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row311 h.agree rest, row313 h.agree rest⟩, ⟨row317 h.agree rest, row322 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row323 h.agree rest lit h.crit h.sep h.cut ha hb, row2690 h.agree rest⟩, ⟨row2694 h.agree rest, row2696 h.agree rest⟩⟩⟩, ⟨⟨⟨row2704 h.agree rest, row2712 h.agree rest⟩, ⟨row2716 h.agree rest, row2722 h.agree rest⟩⟩, ⟨⟨row2724 h.agree rest, row2726 h.agree rest⟩, ⟨row2728 h.agree rest, row2746 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row2748 h.agree rest, row2750 h.agree rest⟩, ⟨row2752 h.agree rest, row2770 h.agree rest⟩⟩, ⟨⟨row2772 h.agree rest, row2774 h.agree rest⟩, ⟨row2776 h.agree rest, row2794 h.agree rest⟩⟩⟩, ⟨⟨⟨row2796 h.agree rest, row2798 h.agree rest⟩, ⟨row2800 h.agree rest, row2818 h.agree rest⟩⟩, ⟨⟨row2820 h.agree rest, row2822 h.agree rest⟩, ⟨row2824 h.agree rest, row2842 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row2844 h.agree rest, row2846 h.agree rest⟩, ⟨row2848 h.agree rest, row2868 h.agree rest⟩⟩, ⟨⟨row2872 h.agree rest, row2874 h.agree rest⟩, ⟨row2882 h.agree rest, row2890 h.agree rest⟩⟩⟩, ⟨⟨⟨row2894 h.agree rest, row2900 h.agree rest lit h.crit h.sep h.cut ha hb⟩, ⟨hr.c3520, hr.c3522⟩⟩, ⟨⟨hr.c3523, hr.c3525⟩, ⟨hr.c3526, hr.c3527⟩⟩⟩⟩, ⟨⟨hr.c3528, hr.c3529⟩, ⟨hr.c3530, hr.c3531⟩⟩⟩⟩⟩
#print axioms inputs
end Section6Pilot.Assemble507851
