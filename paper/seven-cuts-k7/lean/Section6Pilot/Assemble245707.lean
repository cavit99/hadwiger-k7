import Section6Pilot.Attach245707
import Section6Pilot.TradeIndex
import Section6Pilot.Batch01

namespace Section6Pilot.Assemble245707
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask245707 Attach245707
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
structure LastRows (v : Nat → Prop) : Prop where
  c4312 : v 1 → ¬ v 4 → False
  c4313 : v 1 → ¬ v 3 → False
  c4314 : v 1 → ¬ v 2 → False
  c4315 : v 29 → ¬ v 32 → False
  c4316 : v 29 → ¬ v 31 → False
  c4317 : v 29 → ¬ v 30 → False
  c4318 : v 1 → ¬ v 18 → False
  c4319 : v 1 → ¬ v 13 → False
  c4320 : v 1 → ¬ v 7 → False
  c4321 : v 29 → ¬ v 46 → False
  c4322 : v 29 → ¬ v 41 → False
  c4323 : v 29 → ¬ v 35 → False
theorem inputs {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (h : TradeIndex.Context G t A B 245707)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (rest : Nat → Prop) (hr : LastRows (val t A B rest)) :
    R245707.Inputs (val t A B rest) := by
  let aux := Selector.aux t A B lookup rest
  have no := Membership.forbid t h.crit h.sep h.cut ps aux
  exact ⟨⟨⟨⟨⟨⟨⟨⟨no 1 (by decide), no 2 (by decide)⟩, ⟨no 3 (by decide), no 6 (by decide)⟩⟩, ⟨⟨no 9 (by decide), no 10 (by decide)⟩, ⟨no 12 (by decide), no 13 (by decide)⟩⟩⟩, ⟨⟨⟨no 14 (by decide), no 15 (by decide)⟩, ⟨no 17 (by decide), no 18 (by decide)⟩⟩, ⟨⟨no 19 (by decide), no 20 (by decide)⟩, ⟨row133 h.agree rest, row134 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row135 h.agree rest, row136 h.agree rest⟩, ⟨row137 h.agree rest, row138 h.agree rest⟩⟩, ⟨⟨row139 h.agree rest, row142 h.agree rest⟩, ⟨row144 h.agree rest, row145 h.agree rest⟩⟩⟩, ⟨⟨⟨row148 h.agree rest, row150 h.agree rest⟩, ⟨row152 h.agree rest, row155 h.agree rest⟩⟩, ⟨⟨row156 h.agree rest, row158 h.agree rest⟩, ⟨row170 h.agree rest, row171 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row173 h.agree rest, row174 h.agree rest⟩, ⟨row175 h.agree rest, row176 h.agree rest⟩⟩, ⟨⟨row177 h.agree rest, row198 h.agree rest⟩, ⟨row199 h.agree rest, row200 h.agree rest⟩⟩⟩, ⟨⟨⟨row201 h.agree rest, row202 h.agree rest⟩, ⟨row203 h.agree rest, row204 h.agree rest⟩⟩, ⟨⟨row205 h.agree rest, row226 h.agree rest⟩, ⟨row227 h.agree rest, row230 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row231 h.agree rest, row232 h.agree rest⟩, ⟨row233 h.agree rest, row264 h.agree rest⟩⟩, ⟨⟨row265 h.agree rest, row268 h.agree rest⟩, ⟨row269 h.agree rest, row270 h.agree rest⟩⟩⟩, ⟨⟨⟨row271 h.agree rest, row302 h.agree rest⟩, ⟨row303 h.agree rest, row304 h.agree rest⟩⟩, ⟨⟨row305 h.agree rest, row306 h.agree rest⟩, ⟨row307 h.agree rest, row308 h.agree rest⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row309 h.agree rest, row330 h.agree rest⟩, ⟨row331 h.agree rest, row333 h.agree rest⟩⟩, ⟨⟨row334 h.agree rest, row335 h.agree rest⟩, ⟨row336 h.agree rest, row337 h.agree rest⟩⟩⟩, ⟨⟨⟨row361 h.agree rest, row362 h.agree rest⟩, ⟨row363 h.agree rest, row364 h.agree rest⟩⟩, ⟨⟨row365 h.agree rest, row366 h.agree rest⟩, ⟨row367 h.agree rest, row370 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row372 h.agree rest, row373 h.agree rest⟩, ⟨row376 h.agree rest, row378 h.agree rest⟩⟩, ⟨⟨row380 h.agree rest, row383 h.agree rest⟩, ⟨row384 h.agree rest, row386 h.agree rest⟩⟩⟩, ⟨⟨⟨row398 h.agree rest lit h.crit h.sep h.cut ha hb, row399 h.agree rest lit h.crit h.sep h.cut ha hb⟩, ⟨row3300 h.agree rest, row3302 h.agree rest⟩⟩, ⟨⟨row3303 h.agree rest, row3304 h.agree rest⟩, ⟨row3305 h.agree rest, row3306 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row3309 h.agree rest, row3312 h.agree rest⟩, ⟨row3313 h.agree rest, row3314 h.agree rest⟩⟩, ⟨⟨row3317 h.agree rest, row3319 h.agree rest⟩, ⟨row3320 h.agree rest, row3327 h.agree rest⟩⟩⟩, ⟨⟨⟨row3338 h.agree rest, row3339 h.agree rest⟩, ⟨row3342 h.agree rest, row3343 h.agree rest⟩⟩, ⟨⟨row3344 h.agree rest, row3345 h.agree rest⟩, ⟨row3346 h.agree rest, row3347 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row3366 h.agree rest, row3367 h.agree rest⟩, ⟨row3370 h.agree rest, row3371 h.agree rest⟩⟩, ⟨⟨row3372 h.agree rest, row3373 h.agree rest⟩, ⟨row3374 h.agree rest, row3375 h.agree rest⟩⟩⟩, ⟨⟨⟨row3394 h.agree rest, row3395 h.agree rest⟩, ⟨row3398 h.agree rest, row3399 h.agree rest⟩⟩, ⟨⟨row3400 h.agree rest, row3432 h.agree rest⟩, ⟨row3433 h.agree rest, row3436 h.agree rest⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row3437 h.agree rest, row3438 h.agree rest⟩, ⟨row3470 h.agree rest, row3471 h.agree rest⟩⟩, ⟨⟨row3474 h.agree rest, row3475 h.agree rest⟩, ⟨row3476 h.agree rest, row3477 h.agree rest⟩⟩⟩, ⟨⟨⟨row3478 h.agree rest, row3479 h.agree rest⟩, ⟨row3498 h.agree rest, row3499 h.agree rest⟩⟩, ⟨⟨row3502 h.agree rest, row3503 h.agree rest⟩, ⟨row3504 h.agree rest, row3505 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row3506 h.agree rest, row3507 h.agree rest⟩, ⟨row3528 h.agree rest, row3530 h.agree rest⟩⟩, ⟨⟨row3531 h.agree rest, row3532 h.agree rest⟩, ⟨row3533 h.agree rest, row3534 h.agree rest⟩⟩⟩, ⟨⟨⟨row3537 h.agree rest, row3540 h.agree rest⟩, ⟨row3541 h.agree rest, row3542 h.agree rest⟩⟩, ⟨⟨row3545 h.agree rest, row3547 h.agree rest⟩, ⟨row3548 h.agree rest, row3555 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨row3566 h.agree rest lit h.crit h.sep h.cut ha hb, row3567 h.agree rest lit h.crit h.sep h.cut ha hb⟩, ⟨hr.c4312, hr.c4313⟩⟩, ⟨⟨hr.c4314, hr.c4315⟩, ⟨hr.c4316, hr.c4317⟩⟩⟩, ⟨⟨⟨hr.c4318, hr.c4319⟩, ⟨hr.c4320, hr.c4321⟩⟩, ⟨hr.c4322, hr.c4323⟩⟩⟩⟩⟩
#print axioms inputs
end Section6Pilot.Assemble245707
