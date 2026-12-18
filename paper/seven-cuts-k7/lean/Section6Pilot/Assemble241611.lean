import Section6Pilot.Attach241611
import Section6Pilot.TradeIndex
import Section6Pilot.Batch00

namespace Section6Pilot.Assemble241611
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask241611 Attach241611
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
structure LastRows (v : Nat → Prop) : Prop where
  c5255 : v 1 → ¬ v 4 → False
  c5256 : v 1 → ¬ v 3 → False
  c5257 : v 1 → ¬ v 2 → False
  c5258 : v 34 → ¬ v 37 → False
  c5259 : v 34 → ¬ v 36 → False
  c5260 : v 34 → ¬ v 35 → False
  c5261 : v 1 → ¬ v 20 → False
  c5262 : v 1 → ¬ v 15 → False
theorem inputs {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (h : TradeIndex.Context G t A B 241611)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (rest : Nat → Prop) (hr : LastRows (val t A B rest)) :
    R241611.Inputs (val t A B rest) := by
  let aux := Selector.aux t A B lookup rest
  have no := Membership.forbid t h.crit h.sep h.cut ps aux
  exact ⟨⟨⟨⟨⟨⟨⟨no 0 (by decide), no 1 (by decide)⟩, ⟨no 2 (by decide), no 3 (by decide)⟩⟩, ⟨⟨no 6 (by decide), no 10 (by decide)⟩, ⟨no 14 (by decide), no 17 (by decide)⟩⟩⟩, ⟨⟨⟨no 19 (by decide), no 20 (by decide)⟩, ⟨no 21 (by decide), no 22 (by decide)⟩⟩, ⟨⟨no 24 (by decide), row157 h.agree rest⟩, ⟨row159 h.agree rest, row161 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row203 h.agree rest, row205 h.agree rest⟩, ⟨row207 h.agree rest, row209 h.agree rest⟩⟩, ⟨⟨row237 h.agree rest, row241 h.agree rest⟩, ⟨row245 h.agree rest, row281 h.agree rest⟩⟩⟩, ⟨⟨⟨row283 h.agree rest, row289 h.agree rest⟩, ⟨row325 h.agree rest, row327 h.agree rest⟩⟩, ⟨⟨row333 h.agree rest, row369 h.agree rest⟩, ⟨row373 h.agree rest, row377 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row413 h.agree rest, row415 h.agree rest⟩, ⟨row417 h.agree rest, row419 h.agree rest⟩⟩, ⟨⟨row449 h.agree rest, row451 h.agree rest⟩, ⟨row453 h.agree rest, row495 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row4018 h.agree rest, row4023 h.agree rest⟩, ⟨row4024 h.agree rest, row4032 h.agree rest⟩⟩, ⟨⟨row4038 h.agree rest, row4065 h.agree rest⟩, ⟨row4066 h.agree rest, row4070 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row4074 h.agree rest, row4076 h.agree rest⟩, ⟨row4099 h.agree rest, row4100 h.agree rest⟩⟩, ⟨⟨row4101 h.agree rest, row4102 h.agree rest⟩, ⟨row4110 h.agree rest, row4143 h.agree rest⟩⟩⟩, ⟨⟨⟨row4144 h.agree rest, row4145 h.agree rest⟩, ⟨row4146 h.agree rest, row4154 h.agree rest⟩⟩, ⟨⟨row4187 h.agree rest, row4188 h.agree rest⟩, ⟨row4189 h.agree rest, row4190 h.agree rest⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row4198 h.agree rest, row4231 h.agree rest⟩, ⟨row4232 h.agree rest, row4233 h.agree rest⟩⟩, ⟨⟨row4234 h.agree rest, row4242 h.agree rest⟩, ⟨row4275 h.agree rest, row4276 h.agree rest⟩⟩⟩, ⟨⟨⟨row4280 h.agree rest, row4284 h.agree rest⟩, ⟨row4286 h.agree rest, row4310 h.agree rest⟩⟩, ⟨⟨row4315 h.agree rest, row4316 h.agree rest⟩, ⟨row4324 h.agree rest, row4330 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row4357 h.agree rest lit h.crit h.sep h.cut ha hb, row4358 h.agree rest lit h.crit h.sep h.cut ha hb⟩, ⟨hr.c5255, hr.c5256⟩⟩, ⟨⟨hr.c5257, hr.c5258⟩, ⟨hr.c5259, hr.c5260⟩⟩⟩, ⟨hr.c5261, hr.c5262⟩⟩⟩⟩
#print axioms inputs
end Section6Pilot.Assemble241611
