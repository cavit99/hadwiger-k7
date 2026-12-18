import Section6Pilot.JointLink
import Section6Pilot.JointData

/-! Concrete joint exclusions from JointData, named by mask and core row.
The input structure per graph specifies exactly the one-way decoding needed
for these negative clauses. It is not a proof of the other attachment clauses. -/
namespace Section6Pilot.Joint.Rows
open C21 C21.Graph Section6Pilot.Route

variable {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} {p : Nat → Prop}

structure Setup (G : Graph) {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T)
    (A B : Finset (Fin G.n)) (g : Nat) : Prop where
  crit : SevenColour.CriticalAt 6 G
  sep : G.Separated A B
  cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B
  graph : ∀ k l, G.graph.Adj (t k) (t l) ↔ Census.bit g k l = true

structure Inputs112546 (G : Graph) {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T)
    (A B : Finset (Fin G.n)) (p : Nat → Prop) : Prop extends Setup G t A B 112546 where
  sel141 : p 141 → ∃ r : Selection G t A B (decode 112), r.I = decode 15
  sel143 : p 143 → ∃ r : Selection G t A B (decode 112), r.I = decode 13
  sel144 : p 144 → ∃ r : Selection G t B A (decode 112), r.I = decode 13
  sel145 : p 145 → ∃ r : Selection G t A B (decode 112), r.I = decode 11
  sel146 : p 146 → ∃ r : Selection G t B A (decode 112), r.I = decode 11
  sel147 : p 147 → ∃ r : Selection G t A B (decode 112), r.I = decode 9
  sel148 : p 148 → ∃ r : Selection G t B A (decode 112), r.I = decode 9
  sel149 : p 149 → ∃ r : Selection G t A B (decode 112), r.I = decode 7
  sel150 : p 150 → ∃ r : Selection G t B A (decode 112), r.I = decode 7
  sel152 : p 152 → ∃ r : Selection G t B A (decode 112), r.I = decode 5
  sel153 : p 153 → ∃ r : Selection G t A B (decode 112), r.I = decode 3
  sel154 : p 154 → ∃ r : Selection G t B A (decode 112), r.I = decode 3
  sel155 : p 155 → ∃ r : Selection G t A B (decode 112), r.I = decode 1
  sel156 : p 156 → ∃ r : Selection G t B A (decode 112), r.I = decode 1
  sel164 : p 164 → ∃ r : Selection G t B A (decode 104), r.I = decode 17
  sel221 : p 221 → ∃ r : Selection G t A B (decode 73), r.I = decode 54
  sel225 : p 225 → ∃ r : Selection G t A B (decode 73), r.I = decode 38
  sel227 : p 227 → ∃ r : Selection G t A B (decode 73), r.I = decode 34
  sel272 : p 272 → ∃ r : Selection G t B A (decode 56), r.I = decode 69
  sel276 : p 276 → ∃ r : Selection G t B A (decode 56), r.I = decode 65
  sel279 : p 279 → ∃ r : Selection G t A B (decode 56), r.I = decode 5
  sel283 : p 283 → ∃ r : Selection G t A B (decode 56), r.I = decode 1
  sel301 : p 301 → ∃ r : Selection G t A B (decode 50), r.I = decode 77
  sel303 : p 303 → ∃ r : Selection G t A B (decode 50), r.I = decode 73
  sel304 : p 304 → ∃ r : Selection G t B A (decode 50), r.I = decode 73
  sel307 : p 307 → ∃ r : Selection G t A B (decode 50), r.I = decode 65
  sel308 : p 308 → ∃ r : Selection G t B A (decode 50), r.I = decode 65
  sel310 : p 310 → ∃ r : Selection G t B A (decode 50), r.I = decode 13
  sel312 : p 312 → ∃ r : Selection G t B A (decode 50), r.I = decode 9
  sel313 : p 313 → ∃ r : Selection G t A B (decode 50), r.I = decode 5
  sel314 : p 314 → ∃ r : Selection G t B A (decode 50), r.I = decode 5
  sel315 : p 315 → ∃ r : Selection G t A B (decode 50), r.I = decode 1
  sel316 : p 316 → ∃ r : Selection G t B A (decode 50), r.I = decode 1
  sel317 : p 317 → ∃ r : Selection G t A B (decode 49), r.I = decode 78
  sel319 : p 319 → ∃ r : Selection G t A B (decode 49), r.I = decode 74
  sel321 : p 321 → ∃ r : Selection G t A B (decode 49), r.I = decode 70
  sel328 : p 328 → ∃ r : Selection G t B A (decode 49), r.I = decode 10
  sel329 : p 329 → ∃ r : Selection G t A B (decode 49), r.I = decode 6
  sel330 : p 330 → ∃ r : Selection G t B A (decode 49), r.I = decode 6
  sel331 : p 331 → ∃ r : Selection G t A B (decode 49), r.I = decode 2
  sel349 : p 349 → ∃ r : Selection G t A B (decode 42), r.I = decode 85
  sel351 : p 351 → ∃ r : Selection G t A B (decode 42), r.I = decode 81
  sel352 : p 352 → ∃ r : Selection G t B A (decode 42), r.I = decode 81
  sel353 : p 353 → ∃ r : Selection G t A B (decode 42), r.I = decode 69
  sel355 : p 355 → ∃ r : Selection G t A B (decode 42), r.I = decode 65
  sel357 : p 357 → ∃ r : Selection G t A B (decode 42), r.I = decode 21
  sel358 : p 358 → ∃ r : Selection G t B A (decode 42), r.I = decode 21
  sel359 : p 359 → ∃ r : Selection G t A B (decode 42), r.I = decode 17
  sel360 : p 360 → ∃ r : Selection G t B A (decode 42), r.I = decode 17
  sel361 : p 361 → ∃ r : Selection G t A B (decode 42), r.I = decode 5
  sel362 : p 362 → ∃ r : Selection G t B A (decode 42), r.I = decode 5
  sel363 : p 363 → ∃ r : Selection G t A B (decode 42), r.I = decode 1
  sel364 : p 364 → ∃ r : Selection G t B A (decode 42), r.I = decode 1
  sel365 : p 365 → ∃ r : Selection G t A B (decode 41), r.I = decode 86
  sel369 : p 369 → ∃ r : Selection G t A B (decode 41), r.I = decode 70
  sel371 : p 371 → ∃ r : Selection G t A B (decode 41), r.I = decode 66
  sel373 : p 373 → ∃ r : Selection G t A B (decode 41), r.I = decode 22
  sel374 : p 374 → ∃ r : Selection G t B A (decode 41), r.I = decode 22
  sel375 : p 375 → ∃ r : Selection G t A B (decode 41), r.I = decode 18
  sel376 : p 376 → ∃ r : Selection G t B A (decode 41), r.I = decode 18
  sel429 : p 429 → ∃ r : Selection G t A B (decode 25), r.I = decode 102
  sel433 : p 433 → ∃ r : Selection G t A B (decode 25), r.I = decode 70
  sel437 : p 437 → ∃ r : Selection G t A B (decode 25), r.I = decode 38
  sel438 : p 438 → ∃ r : Selection G t B A (decode 25), r.I = decode 38
  sel439 : p 439 → ∃ r : Selection G t A B (decode 25), r.I = decode 34
  sel440 : p 440 → ∃ r : Selection G t B A (decode 25), r.I = decode 34
  sel511 : p 511 → ∃ r : Selection G t A B (decode 11), r.I = decode 100
  sel512 : p 512 → ∃ r : Selection G t B A (decode 11), r.I = decode 100
  sel513 : p 513 → ∃ r : Selection G t A B (decode 11), r.I = decode 84
  sel514 : p 514 → ∃ r : Selection G t B A (decode 11), r.I = decode 84
  sel515 : p 515 → ∃ r : Selection G t A B (decode 11), r.I = decode 68
  sel516 : p 516 → ∃ r : Selection G t B A (decode 11), r.I = decode 68
  sel517 : p 517 → ∃ r : Selection G t A B (decode 11), r.I = decode 52
  sel518 : p 518 → ∃ r : Selection G t B A (decode 11), r.I = decode 52
  sel519 : p 519 → ∃ r : Selection G t A B (decode 11), r.I = decode 36
  sel520 : p 520 → ∃ r : Selection G t B A (decode 11), r.I = decode 36
  sel521 : p 521 → ∃ r : Selection G t A B (decode 11), r.I = decode 20
  sel522 : p 522 → ∃ r : Selection G t B A (decode 11), r.I = decode 20

section
variable (h : Inputs112546 G t A B p)
include h

theorem row112546_64298 : p 521 → p 362 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_521_362 h.sel521 h.sel362

theorem row112546_64300 : p 521 → p 360 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_521_360 h.sel521 h.sel360

theorem row112546_64301 : p 359 → p 522 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_359_522 h.sel359 h.sel522

theorem row112546_64415 : p 315 → p 520 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_315_520 h.sel315 h.sel520

theorem row112546_64421 : p 301 → p 520 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_301_520 h.sel301 h.sel520

theorem row112546_64490 : p 519 → p 154 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_519_154 h.sel519 h.sel154

theorem row112546_64491 : p 153 → p 520 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_153_520 h.sel153 h.sel520

theorem row112546_64493 : p 147 → p 520 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_147_520 h.sel147 h.sel520

theorem row112546_64495 : p 145 → p 520 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_145_520 h.sel145 h.sel520

theorem row112546_64496 : p 519 → p 144 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_519_144 h.sel519 h.sel144

theorem row112546_64497 : p 143 → p 520 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_143_520 h.sel143 h.sel520

theorem row112546_64499 : p 141 → p 520 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_141_520 h.sel141 h.sel520

theorem row112546_64556 : p 517 → p 316 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_517_316 h.sel517 h.sel316

theorem row112546_64557 : p 315 → p 518 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_315_518 h.sel315 h.sel518

theorem row112546_64558 : p 517 → p 314 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_517_314 h.sel517 h.sel314

theorem row112546_64559 : p 313 → p 518 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_313_518 h.sel313 h.sel518

theorem row112546_64560 : p 517 → p 312 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_517_312 h.sel517 h.sel312

theorem row112546_64562 : p 517 → p 310 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_517_310 h.sel517 h.sel310

theorem row112546_64564 : p 517 → p 308 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_517_308 h.sel517 h.sel308

theorem row112546_64565 : p 307 → p 518 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_307_518 h.sel307 h.sel518

theorem row112546_64566 : p 517 → p 304 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_517_304 h.sel517 h.sel304

theorem row112546_64567 : p 303 → p 518 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_303_518 h.sel303 h.sel518

theorem row112546_64611 : p 153 → p 518 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_153_518 h.sel153 h.sel518

theorem row112546_64612 : p 517 → p 150 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_517_150 h.sel517 h.sel150

theorem row112546_64613 : p 149 → p 518 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_149_518 h.sel149 h.sel518

theorem row112546_64655 : p 439 → p 516 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_439_516 h.sel439 h.sel516

theorem row112546_64657 : p 437 → p 516 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_437_516 h.sel437 h.sel516

theorem row112546_64713 : p 315 → p 516 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_315_516 h.sel315 h.sel516

theorem row112546_64719 : p 301 → p 516 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_301_516 h.sel301 h.sel516

theorem row112546_64790 : p 515 → p 154 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_515_154 h.sel515 h.sel154

theorem row112546_64791 : p 153 → p 516 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_153_516 h.sel153 h.sel516

theorem row112546_64794 : p 515 → p 144 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_515_144 h.sel515 h.sel144

theorem row112546_64875 : p 283 → p 514 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_283_514 h.sel283 h.sel514

theorem row112546_64879 : p 279 → p 514 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_279_514 h.sel279 h.sel514

theorem row112546_64929 : p 155 → p 514 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_155_514 h.sel155 h.sel514

theorem row112546_64932 : p 513 → p 144 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_513_144 h.sel513 h.sel144

theorem row112546_64933 : p 143 → p 514 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_143_514 h.sel143 h.sel514

theorem row112546_65043 : p 315 → p 512 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_315_512 h.sel315 h.sel512

theorem row112546_65045 : p 313 → p 512 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_313_512 h.sel313 h.sel512

theorem row112546_65049 : p 307 → p 512 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_307_512 h.sel307 h.sel512

theorem row112546_65051 : p 301 → p 512 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_301_512 h.sel301 h.sel512

theorem row112546_65142 : p 511 → p 154 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_511_154 h.sel511 h.sel154

theorem row112546_65143 : p 153 → p 512 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_153_512 h.sel153 h.sel512

theorem row112546_65144 : p 511 → p 150 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_511_150 h.sel511 h.sel150

theorem row112546_65145 : p 149 → p 512 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_149_512 h.sel149 h.sel512

theorem row112546_65146 : p 511 → p 144 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_511_144 h.sel511 h.sel144

theorem row112546_70037 : p 301 → p 440 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_301_440 h.sel301 h.sel440

theorem row112546_70122 : p 439 → p 144 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_439_144 h.sel439 h.sel144

theorem row112546_70217 : p 301 → p 438 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_301_438 h.sel301 h.sel438

theorem row112546_70310 : p 437 → p 144 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_437_144 h.sel437 h.sel144

theorem row112546_70510 : p 433 → p 144 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_433_144 h.sel433 h.sel144

theorem row112546_70734 : p 429 → p 144 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_429_144 h.sel429 h.sel144

theorem row112546_74092 : p 303 → p 376 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_303_376 h.sel303 h.sel376

theorem row112546_74187 : p 375 → p 148 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_375_148 h.sel375 h.sel148

theorem row112546_74234 : p 303 → p 374 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_303_374 h.sel303 h.sel374

theorem row112546_74281 : p 373 → p 148 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_373_148 h.sel373 h.sel148

theorem row112546_74291 : p 371 → p 360 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_371_360 h.sel371 h.sel360

theorem row112546_74524 : p 369 → p 148 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_369_148 h.sel369 h.sel148

theorem row112546_74578 : p 365 → p 316 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_365_316 h.sel365 h.sel316

theorem row112546_74664 : p 319 → p 364 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_319_364 h.sel319 h.sel364

theorem row112546_74777 : p 363 → p 164 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_363_164 h.sel363 h.sel164

theorem row112546_74839 : p 319 → p 362 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_319_362 h.sel319 h.sel362

theorem row112546_74946 : p 361 → p 164 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_361_164 h.sel361 h.sel164

theorem row112546_75115 : p 359 → p 164 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_359_164 h.sel359 h.sel164

theorem row112546_75192 : p 227 → p 358 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_227_358 h.sel227 h.sel358

theorem row112546_75211 : p 357 → p 164 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_357_164 h.sel357 h.sel164

theorem row112546_75277 : p 355 → p 164 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_355_164 h.sel355 h.sel164

theorem row112546_75327 : p 353 → p 164 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_353_164 h.sel353 h.sel164

theorem row112546_75354 : p 319 → p 352 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_319_352 h.sel319 h.sel352

theorem row112546_75445 : p 351 → p 164 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_351_164 h.sel351 h.sel164

theorem row112546_75513 : p 349 → p 164 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_349_164 h.sel349 h.sel164

theorem row112546_76393 : p 331 → p 148 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_331_148 h.sel331 h.sel148

theorem row112546_76411 : p 315 → p 330 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_315_330 h.sel315 h.sel330

theorem row112546_76510 : p 329 → p 148 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_329_148 h.sel329 h.sel148

theorem row112546_76526 : p 315 → p 328 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_315_328 h.sel315 h.sel328

theorem row112546_76831 : p 321 → p 150 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_321_150 h.sel321 h.sel150

theorem row112546_76837 : p 319 → p 314 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_319_314 h.sel319 h.sel314

theorem row112546_76839 : p 319 → p 312 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_319_312 h.sel319 h.sel312

theorem row112546_76869 : p 319 → p 150 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_319_150 h.sel319 h.sel150

theorem row112546_76871 : p 319 → p 146 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_319_146 h.sel319 h.sel146

theorem row112546_76961 : p 317 → p 150 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_317_150 h.sel317 h.sel150

theorem row112546_76963 : p 317 → p 148 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_317_148 h.sel317 h.sel148

theorem row112546_77090 : p 313 → p 276 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_313_276 h.sel313 h.sel276

theorem row112546_77092 : p 313 → p 272 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_313_272 h.sel313 h.sel272

theorem row112546_77122 : p 313 → p 156 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_313_156 h.sel313 h.sel156

theorem row112546_77124 : p 313 → p 152 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_313_152 h.sel313 h.sel152

theorem row112546_77126 : p 313 → p 150 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_313_150 h.sel313 h.sel150

theorem row112546_79285 : p 225 → p 148 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_225_148 h.sel225 h.sel148

theorem row112546_79347 : p 221 → p 148 → False :=
  forbid h.crit h.sep h.cut h.graph cert112546_221_148 h.sel221 h.sel148

#print axioms row112546_79347
end

structure Inputs112550 (G : Graph) {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T)
    (A B : Finset (Fin G.n)) (p : Nat → Prop) : Prop extends Setup G t A B 112550 where
  sel111 : p 111 → ∃ r : Selection G t A B (decode 112), r.I = decode 15
  sel112 : p 112 → ∃ r : Selection G t B A (decode 112), r.I = decode 15
  sel114 : p 114 → ∃ r : Selection G t B A (decode 112), r.I = decode 13
  sel115 : p 115 → ∃ r : Selection G t A B (decode 112), r.I = decode 11
  sel116 : p 116 → ∃ r : Selection G t B A (decode 112), r.I = decode 11
  sel118 : p 118 → ∃ r : Selection G t B A (decode 112), r.I = decode 9
  sel119 : p 119 → ∃ r : Selection G t A B (decode 112), r.I = decode 7
  sel120 : p 120 → ∃ r : Selection G t B A (decode 112), r.I = decode 7
  sel121 : p 121 → ∃ r : Selection G t A B (decode 112), r.I = decode 5
  sel122 : p 122 → ∃ r : Selection G t B A (decode 112), r.I = decode 5
  sel123 : p 123 → ∃ r : Selection G t A B (decode 112), r.I = decode 3
  sel124 : p 124 → ∃ r : Selection G t B A (decode 112), r.I = decode 3
  sel125 : p 125 → ∃ r : Selection G t A B (decode 112), r.I = decode 1
  sel126 : p 126 → ∃ r : Selection G t B A (decode 112), r.I = decode 1
  sel255 : p 255 → ∃ r : Selection G t A B (decode 49), r.I = decode 78
  sel257 : p 257 → ∃ r : Selection G t A B (decode 49), r.I = decode 74
  sel259 : p 259 → ∃ r : Selection G t A B (decode 49), r.I = decode 70
  sel261 : p 261 → ∃ r : Selection G t A B (decode 49), r.I = decode 66
  sel263 : p 263 → ∃ r : Selection G t A B (decode 49), r.I = decode 14
  sel265 : p 265 → ∃ r : Selection G t A B (decode 49), r.I = decode 10
  sel267 : p 267 → ∃ r : Selection G t A B (decode 49), r.I = decode 6
  sel269 : p 269 → ∃ r : Selection G t A B (decode 49), r.I = decode 2
  sel287 : p 287 → ∃ r : Selection G t A B (decode 42), r.I = decode 85
  sel289 : p 289 → ∃ r : Selection G t A B (decode 42), r.I = decode 81
  sel291 : p 291 → ∃ r : Selection G t A B (decode 42), r.I = decode 69
  sel293 : p 293 → ∃ r : Selection G t A B (decode 42), r.I = decode 65
  sel295 : p 295 → ∃ r : Selection G t A B (decode 42), r.I = decode 21
  sel297 : p 297 → ∃ r : Selection G t A B (decode 42), r.I = decode 17
  sel299 : p 299 → ∃ r : Selection G t A B (decode 42), r.I = decode 5
  sel301 : p 301 → ∃ r : Selection G t A B (decode 42), r.I = decode 1
  sel431 : p 431 → ∃ r : Selection G t A B (decode 11), r.I = decode 116
  sel432 : p 432 → ∃ r : Selection G t B A (decode 11), r.I = decode 116
  sel433 : p 433 → ∃ r : Selection G t A B (decode 11), r.I = decode 100
  sel434 : p 434 → ∃ r : Selection G t B A (decode 11), r.I = decode 100
  sel435 : p 435 → ∃ r : Selection G t A B (decode 11), r.I = decode 84
  sel436 : p 436 → ∃ r : Selection G t B A (decode 11), r.I = decode 84
  sel437 : p 437 → ∃ r : Selection G t A B (decode 11), r.I = decode 68
  sel438 : p 438 → ∃ r : Selection G t B A (decode 11), r.I = decode 68
  sel439 : p 439 → ∃ r : Selection G t A B (decode 11), r.I = decode 52
  sel440 : p 440 → ∃ r : Selection G t B A (decode 11), r.I = decode 52
  sel441 : p 441 → ∃ r : Selection G t A B (decode 11), r.I = decode 36
  sel442 : p 442 → ∃ r : Selection G t B A (decode 11), r.I = decode 36
  sel443 : p 443 → ∃ r : Selection G t A B (decode 11), r.I = decode 20
  sel444 : p 444 → ∃ r : Selection G t B A (decode 11), r.I = decode 20
  sel445 : p 445 → ∃ r : Selection G t A B (decode 11), r.I = decode 4
  sel446 : p 446 → ∃ r : Selection G t B A (decode 11), r.I = decode 4

section
variable (h : Inputs112550 G t A B p)
include h

theorem row112550_44600 : p 441 → p 446 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_441_446 h.sel441 h.sel446

theorem row112550_44821 : p 445 → p 126 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_445_126 h.sel445 h.sel126

theorem row112550_44823 : p 445 → p 124 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_445_124 h.sel445 h.sel124

theorem row112550_44825 : p 445 → p 122 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_445_122 h.sel445 h.sel122

theorem row112550_44831 : p 445 → p 114 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_445_114 h.sel445 h.sel114

theorem row112550_44833 : p 445 → p 112 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_445_112 h.sel445 h.sel112

theorem row112550_44916 : p 291 → p 444 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_291_444 h.sel291 h.sel444

theorem row112550_45015 : p 443 → p 126 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_443_126 h.sel443 h.sel126

theorem row112550_45017 : p 443 → p 124 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_443_124 h.sel443 h.sel124

theorem row112550_45019 : p 443 → p 122 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_443_122 h.sel443 h.sel122

theorem row112550_45021 : p 443 → p 116 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_443_116 h.sel443 h.sel116

theorem row112550_45023 : p 443 → p 114 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_443_114 h.sel443 h.sel114

theorem row112550_45025 : p 443 → p 112 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_443_112 h.sel443 h.sel112

theorem row112550_45027 : p 441 → p 440 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_441_440 h.sel441 h.sel440

theorem row112550_45029 : p 441 → p 438 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_441_438 h.sel441 h.sel438

theorem row112550_45031 : p 441 → p 432 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_441_432 h.sel441 h.sel432

theorem row112550_45108 : p 291 → p 442 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_291_442 h.sel291 h.sel442

theorem row112550_45207 : p 441 → p 126 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_441_126 h.sel441 h.sel126

theorem row112550_45209 : p 441 → p 124 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_441_124 h.sel441 h.sel124

theorem row112550_45213 : p 441 → p 116 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_441_116 h.sel441 h.sel116

theorem row112550_45215 : p 441 → p 114 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_441_114 h.sel441 h.sel114

theorem row112550_45217 : p 441 → p 112 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_441_112 h.sel441 h.sel112

theorem row112550_45425 : p 439 → p 126 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_439_126 h.sel439 h.sel126

theorem row112550_45427 : p 439 → p 124 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_439_124 h.sel439 h.sel124

theorem row112550_45429 : p 439 → p 122 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_439_122 h.sel439 h.sel122

theorem row112550_45435 : p 439 → p 116 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_439_116 h.sel439 h.sel116

theorem row112550_45437 : p 439 → p 114 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_439_114 h.sel439 h.sel114

theorem row112550_45439 : p 439 → p 112 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_439_112 h.sel439 h.sel112

theorem row112550_45643 : p 437 → p 126 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_437_126 h.sel437 h.sel126

theorem row112550_45645 : p 437 → p 124 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_437_124 h.sel437 h.sel124

theorem row112550_45647 : p 437 → p 122 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_437_122 h.sel437 h.sel122

theorem row112550_45651 : p 437 → p 116 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_437_116 h.sel437 h.sel116

theorem row112550_45653 : p 437 → p 114 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_437_114 h.sel437 h.sel114

theorem row112550_45655 : p 437 → p 112 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_437_112 h.sel437 h.sel112

theorem row112550_45754 : p 291 → p 436 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_291_436 h.sel291 h.sel436

theorem row112550_45871 : p 435 → p 126 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_435_126 h.sel435 h.sel126

theorem row112550_45873 : p 435 → p 124 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_435_124 h.sel435 h.sel124

theorem row112550_45875 : p 435 → p 122 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_435_122 h.sel435 h.sel122

theorem row112550_45881 : p 435 → p 116 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_435_116 h.sel435 h.sel116

theorem row112550_45883 : p 435 → p 114 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_435_114 h.sel435 h.sel114

theorem row112550_45885 : p 435 → p 112 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_435_112 h.sel435 h.sel112

theorem row112550_45976 : p 291 → p 434 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_291_434 h.sel291 h.sel434

theorem row112550_46099 : p 433 → p 126 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_433_126 h.sel433 h.sel126

theorem row112550_46101 : p 433 → p 124 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_433_124 h.sel433 h.sel124

theorem row112550_46103 : p 433 → p 122 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_433_122 h.sel433 h.sel122

theorem row112550_46109 : p 433 → p 116 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_433_116 h.sel433 h.sel116

theorem row112550_46111 : p 433 → p 114 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_433_114 h.sel433 h.sel114

theorem row112550_46113 : p 433 → p 112 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_433_112 h.sel433 h.sel112

theorem row112550_46365 : p 431 → p 126 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_431_126 h.sel431 h.sel126

theorem row112550_46367 : p 431 → p 124 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_431_124 h.sel431 h.sel124

theorem row112550_46369 : p 431 → p 122 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_431_122 h.sel431 h.sel122

theorem row112550_46375 : p 431 → p 116 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_431_116 h.sel431 h.sel116

theorem row112550_46377 : p 431 → p 114 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_431_114 h.sel431 h.sel114

theorem row112550_46379 : p 431 → p 112 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_431_112 h.sel431 h.sel112

theorem row112550_55270 : p 301 → p 122 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_301_122 h.sel301 h.sel122

theorem row112550_55429 : p 299 → p 122 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_299_122 h.sel299 h.sel122

theorem row112550_55584 : p 297 → p 122 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_297_122 h.sel297 h.sel122

theorem row112550_55741 : p 295 → p 122 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_295_122 h.sel295 h.sel122

theorem row112550_55839 : p 293 → p 122 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_293_122 h.sel293 h.sel122

theorem row112550_56039 : p 289 → p 122 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_289_122 h.sel289 h.sel122

theorem row112550_56169 : p 287 → p 122 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_287_122 h.sel287 h.sel122

theorem row112550_56982 : p 269 → p 120 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_269_120 h.sel269 h.sel120

theorem row112550_57105 : p 267 → p 120 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_267_120 h.sel267 h.sel120

theorem row112550_57234 : p 265 → p 120 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_265_120 h.sel265 h.sel120

theorem row112550_57361 : p 263 → p 120 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_263_120 h.sel263 h.sel120

theorem row112550_57437 : p 261 → p 120 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_261_120 h.sel261 h.sel120

theorem row112550_57519 : p 259 → p 120 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_259_120 h.sel259 h.sel120

theorem row112550_57601 : p 257 → p 120 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_257_120 h.sel257 h.sel120

theorem row112550_57691 : p 255 → p 120 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_255_120 h.sel255 h.sel120

theorem row112550_60323 : p 125 → p 118 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_125_118 h.sel125 h.sel118

theorem row112550_60333 : p 123 → p 118 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_123_118 h.sel123 h.sel118

theorem row112550_60343 : p 121 → p 118 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_121_118 h.sel121 h.sel118

theorem row112550_60351 : p 119 → p 118 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_119_118 h.sel119 h.sel118

theorem row112550_60360 : p 115 → p 118 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_115_118 h.sel115 h.sel118

theorem row112550_60362 : p 111 → p 118 → False :=
  forbid h.crit h.sep h.cut h.graph cert112550_111_118 h.sel111 h.sel118

#print axioms row112550_60362
end

structure Inputs112612 (G : Graph) {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T)
    (A B : Finset (Fin G.n)) (p : Nat → Prop) : Prop extends Setup G t A B 112612 where
  sel124 : p 124 → ∃ r : Selection G t B A (decode 112), r.I = decode 13
  sel128 : p 128 → ∃ r : Selection G t B A (decode 112), r.I = decode 9
  sel130 : p 130 → ∃ r : Selection G t B A (decode 112), r.I = decode 7
  sel132 : p 132 → ∃ r : Selection G t B A (decode 112), r.I = decode 5
  sel134 : p 134 → ∃ r : Selection G t B A (decode 112), r.I = decode 3
  sel136 : p 136 → ∃ r : Selection G t B A (decode 112), r.I = decode 1
  sel137 : p 137 → ∃ r : Selection G t A B (decode 100), r.I = decode 27
  sel138 : p 138 → ∃ r : Selection G t B A (decode 100), r.I = decode 27
  sel139 : p 139 → ∃ r : Selection G t A B (decode 100), r.I = decode 25
  sel140 : p 140 → ∃ r : Selection G t B A (decode 100), r.I = decode 25
  sel141 : p 141 → ∃ r : Selection G t A B (decode 100), r.I = decode 19
  sel142 : p 142 → ∃ r : Selection G t B A (decode 100), r.I = decode 19
  sel143 : p 143 → ∃ r : Selection G t A B (decode 100), r.I = decode 17
  sel144 : p 144 → ∃ r : Selection G t B A (decode 100), r.I = decode 17
  sel145 : p 145 → ∃ r : Selection G t A B (decode 100), r.I = decode 11
  sel146 : p 146 → ∃ r : Selection G t B A (decode 100), r.I = decode 11
  sel148 : p 148 → ∃ r : Selection G t B A (decode 100), r.I = decode 9
  sel149 : p 149 → ∃ r : Selection G t A B (decode 100), r.I = decode 3
  sel150 : p 150 → ∃ r : Selection G t B A (decode 100), r.I = decode 3
  sel151 : p 151 → ∃ r : Selection G t A B (decode 100), r.I = decode 1
  sel152 : p 152 → ∃ r : Selection G t B A (decode 100), r.I = decode 1
  sel201 : p 201 → ∃ r : Selection G t A B (decode 74), r.I = decode 53
  sel202 : p 202 → ∃ r : Selection G t B A (decode 74), r.I = decode 53
  sel203 : p 203 → ∃ r : Selection G t A B (decode 74), r.I = decode 49
  sel204 : p 204 → ∃ r : Selection G t B A (decode 74), r.I = decode 49
  sel205 : p 205 → ∃ r : Selection G t A B (decode 74), r.I = decode 37
  sel206 : p 206 → ∃ r : Selection G t B A (decode 74), r.I = decode 37
  sel207 : p 207 → ∃ r : Selection G t A B (decode 74), r.I = decode 33
  sel208 : p 208 → ∃ r : Selection G t B A (decode 74), r.I = decode 33
  sel209 : p 209 → ∃ r : Selection G t A B (decode 74), r.I = decode 21
  sel211 : p 211 → ∃ r : Selection G t A B (decode 74), r.I = decode 17
  sel213 : p 213 → ∃ r : Selection G t A B (decode 74), r.I = decode 5
  sel214 : p 214 → ∃ r : Selection G t B A (decode 74), r.I = decode 5
  sel215 : p 215 → ∃ r : Selection G t A B (decode 74), r.I = decode 1
  sel216 : p 216 → ∃ r : Selection G t B A (decode 74), r.I = decode 1
  sel217 : p 217 → ∃ r : Selection G t A B (decode 70), r.I = decode 57
  sel218 : p 218 → ∃ r : Selection G t B A (decode 70), r.I = decode 57
  sel219 : p 219 → ∃ r : Selection G t A B (decode 70), r.I = decode 49
  sel220 : p 220 → ∃ r : Selection G t B A (decode 70), r.I = decode 49
  sel221 : p 221 → ∃ r : Selection G t A B (decode 70), r.I = decode 41
  sel222 : p 222 → ∃ r : Selection G t B A (decode 70), r.I = decode 41
  sel223 : p 223 → ∃ r : Selection G t A B (decode 70), r.I = decode 33
  sel224 : p 224 → ∃ r : Selection G t B A (decode 70), r.I = decode 33
  sel225 : p 225 → ∃ r : Selection G t A B (decode 70), r.I = decode 25
  sel226 : p 226 → ∃ r : Selection G t B A (decode 70), r.I = decode 25
  sel227 : p 227 → ∃ r : Selection G t A B (decode 70), r.I = decode 17
  sel228 : p 228 → ∃ r : Selection G t B A (decode 70), r.I = decode 17
  sel229 : p 229 → ∃ r : Selection G t A B (decode 70), r.I = decode 9
  sel230 : p 230 → ∃ r : Selection G t B A (decode 70), r.I = decode 9
  sel232 : p 232 → ∃ r : Selection G t B A (decode 70), r.I = decode 1
  sel233 : p 233 → ∃ r : Selection G t A B (decode 69), r.I = decode 58
  sel234 : p 234 → ∃ r : Selection G t B A (decode 69), r.I = decode 58
  sel235 : p 235 → ∃ r : Selection G t A B (decode 69), r.I = decode 50
  sel237 : p 237 → ∃ r : Selection G t A B (decode 69), r.I = decode 42
  sel238 : p 238 → ∃ r : Selection G t B A (decode 69), r.I = decode 42
  sel239 : p 239 → ∃ r : Selection G t A B (decode 69), r.I = decode 34
  sel240 : p 240 → ∃ r : Selection G t B A (decode 69), r.I = decode 34
  sel241 : p 241 → ∃ r : Selection G t A B (decode 69), r.I = decode 26
  sel243 : p 243 → ∃ r : Selection G t A B (decode 69), r.I = decode 18
  sel244 : p 244 → ∃ r : Selection G t B A (decode 69), r.I = decode 18
  sel246 : p 246 → ∃ r : Selection G t B A (decode 69), r.I = decode 10
  sel247 : p 247 → ∃ r : Selection G t A B (decode 69), r.I = decode 2
  sel248 : p 248 → ∃ r : Selection G t B A (decode 69), r.I = decode 2
  sel297 : p 297 → ∃ r : Selection G t A B (decode 49), r.I = decode 78
  sel299 : p 299 → ∃ r : Selection G t A B (decode 49), r.I = decode 74
  sel305 : p 305 → ∃ r : Selection G t A B (decode 49), r.I = decode 14
  sel307 : p 307 → ∃ r : Selection G t A B (decode 49), r.I = decode 10
  sel309 : p 309 → ∃ r : Selection G t A B (decode 49), r.I = decode 6
  sel311 : p 311 → ∃ r : Selection G t A B (decode 49), r.I = decode 2
  sel329 : p 329 → ∃ r : Selection G t A B (decode 42), r.I = decode 85
  sel330 : p 330 → ∃ r : Selection G t B A (decode 42), r.I = decode 85
  sel331 : p 331 → ∃ r : Selection G t A B (decode 42), r.I = decode 81
  sel332 : p 332 → ∃ r : Selection G t B A (decode 42), r.I = decode 81
  sel333 : p 333 → ∃ r : Selection G t A B (decode 42), r.I = decode 69
  sel334 : p 334 → ∃ r : Selection G t B A (decode 42), r.I = decode 69
  sel335 : p 335 → ∃ r : Selection G t A B (decode 42), r.I = decode 65
  sel336 : p 336 → ∃ r : Selection G t B A (decode 42), r.I = decode 65
  sel337 : p 337 → ∃ r : Selection G t A B (decode 42), r.I = decode 21
  sel339 : p 339 → ∃ r : Selection G t A B (decode 42), r.I = decode 17
  sel341 : p 341 → ∃ r : Selection G t A B (decode 42), r.I = decode 5
  sel342 : p 342 → ∃ r : Selection G t B A (decode 42), r.I = decode 5
  sel343 : p 343 → ∃ r : Selection G t A B (decode 42), r.I = decode 1
  sel344 : p 344 → ∃ r : Selection G t B A (decode 42), r.I = decode 1
  sel345 : p 345 → ∃ r : Selection G t A B (decode 38), r.I = decode 89
  sel346 : p 346 → ∃ r : Selection G t B A (decode 38), r.I = decode 89
  sel347 : p 347 → ∃ r : Selection G t A B (decode 38), r.I = decode 81
  sel348 : p 348 → ∃ r : Selection G t B A (decode 38), r.I = decode 81
  sel349 : p 349 → ∃ r : Selection G t A B (decode 38), r.I = decode 73
  sel350 : p 350 → ∃ r : Selection G t B A (decode 38), r.I = decode 73
  sel351 : p 351 → ∃ r : Selection G t A B (decode 38), r.I = decode 65
  sel352 : p 352 → ∃ r : Selection G t B A (decode 38), r.I = decode 65
  sel353 : p 353 → ∃ r : Selection G t A B (decode 38), r.I = decode 25
  sel354 : p 354 → ∃ r : Selection G t B A (decode 38), r.I = decode 25
  sel355 : p 355 → ∃ r : Selection G t A B (decode 38), r.I = decode 17
  sel356 : p 356 → ∃ r : Selection G t B A (decode 38), r.I = decode 17
  sel357 : p 357 → ∃ r : Selection G t A B (decode 38), r.I = decode 9
  sel358 : p 358 → ∃ r : Selection G t B A (decode 38), r.I = decode 9
  sel359 : p 359 → ∃ r : Selection G t A B (decode 38), r.I = decode 1
  sel360 : p 360 → ∃ r : Selection G t B A (decode 38), r.I = decode 1
  sel362 : p 362 → ∃ r : Selection G t B A (decode 37), r.I = decode 90
  sel364 : p 364 → ∃ r : Selection G t B A (decode 37), r.I = decode 82
  sel366 : p 366 → ∃ r : Selection G t B A (decode 37), r.I = decode 74
  sel370 : p 370 → ∃ r : Selection G t B A (decode 37), r.I = decode 26
  sel372 : p 372 → ∃ r : Selection G t B A (decode 37), r.I = decode 18
  sel376 : p 376 → ∃ r : Selection G t B A (decode 37), r.I = decode 2
  sel457 : p 457 → ∃ r : Selection G t A B (decode 14), r.I = decode 113
  sel458 : p 458 → ∃ r : Selection G t B A (decode 14), r.I = decode 113
  sel459 : p 459 → ∃ r : Selection G t A B (decode 14), r.I = decode 97
  sel460 : p 460 → ∃ r : Selection G t B A (decode 14), r.I = decode 97
  sel461 : p 461 → ∃ r : Selection G t A B (decode 14), r.I = decode 81
  sel462 : p 462 → ∃ r : Selection G t B A (decode 14), r.I = decode 81
  sel463 : p 463 → ∃ r : Selection G t A B (decode 14), r.I = decode 65
  sel464 : p 464 → ∃ r : Selection G t B A (decode 14), r.I = decode 65
  sel465 : p 465 → ∃ r : Selection G t A B (decode 14), r.I = decode 49
  sel466 : p 466 → ∃ r : Selection G t B A (decode 14), r.I = decode 49
  sel467 : p 467 → ∃ r : Selection G t A B (decode 14), r.I = decode 33
  sel468 : p 468 → ∃ r : Selection G t B A (decode 14), r.I = decode 33
  sel469 : p 469 → ∃ r : Selection G t A B (decode 14), r.I = decode 17
  sel470 : p 470 → ∃ r : Selection G t B A (decode 14), r.I = decode 17
  sel472 : p 472 → ∃ r : Selection G t B A (decode 14), r.I = decode 1
  sel476 : p 476 → ∃ r : Selection G t B A (decode 13), r.I = decode 98
  sel478 : p 478 → ∃ r : Selection G t B A (decode 13), r.I = decode 82
  sel480 : p 480 → ∃ r : Selection G t B A (decode 13), r.I = decode 66
  sel482 : p 482 → ∃ r : Selection G t B A (decode 13), r.I = decode 50
  sel484 : p 484 → ∃ r : Selection G t B A (decode 13), r.I = decode 34
  sel489 : p 489 → ∃ r : Selection G t A B (decode 11), r.I = decode 116
  sel490 : p 490 → ∃ r : Selection G t B A (decode 11), r.I = decode 116
  sel491 : p 491 → ∃ r : Selection G t A B (decode 11), r.I = decode 100
  sel493 : p 493 → ∃ r : Selection G t A B (decode 11), r.I = decode 84
  sel494 : p 494 → ∃ r : Selection G t B A (decode 11), r.I = decode 84
  sel495 : p 495 → ∃ r : Selection G t A B (decode 11), r.I = decode 68
  sel496 : p 496 → ∃ r : Selection G t B A (decode 11), r.I = decode 68
  sel497 : p 497 → ∃ r : Selection G t A B (decode 11), r.I = decode 52
  sel498 : p 498 → ∃ r : Selection G t B A (decode 11), r.I = decode 52
  sel499 : p 499 → ∃ r : Selection G t A B (decode 11), r.I = decode 36
  sel500 : p 500 → ∃ r : Selection G t B A (decode 11), r.I = decode 36
  sel501 : p 501 → ∃ r : Selection G t A B (decode 11), r.I = decode 20
  sel503 : p 503 → ∃ r : Selection G t A B (decode 11), r.I = decode 4
  sel504 : p 504 → ∃ r : Selection G t B A (decode 11), r.I = decode 4
  sel505 : p 505 → ∃ r : Selection G t A B (decode 7), r.I = decode 120
  sel506 : p 506 → ∃ r : Selection G t B A (decode 7), r.I = decode 120
  sel507 : p 507 → ∃ r : Selection G t A B (decode 7), r.I = decode 104
  sel508 : p 508 → ∃ r : Selection G t B A (decode 7), r.I = decode 104
  sel509 : p 509 → ∃ r : Selection G t A B (decode 7), r.I = decode 88
  sel510 : p 510 → ∃ r : Selection G t B A (decode 7), r.I = decode 88
  sel511 : p 511 → ∃ r : Selection G t A B (decode 7), r.I = decode 72
  sel512 : p 512 → ∃ r : Selection G t B A (decode 7), r.I = decode 72
  sel513 : p 513 → ∃ r : Selection G t A B (decode 7), r.I = decode 56
  sel514 : p 514 → ∃ r : Selection G t B A (decode 7), r.I = decode 56
  sel515 : p 515 → ∃ r : Selection G t A B (decode 7), r.I = decode 40
  sel516 : p 516 → ∃ r : Selection G t B A (decode 7), r.I = decode 40
  sel517 : p 517 → ∃ r : Selection G t A B (decode 7), r.I = decode 24
  sel518 : p 518 → ∃ r : Selection G t B A (decode 7), r.I = decode 24
  sel519 : p 519 → ∃ r : Selection G t A B (decode 7), r.I = decode 8
  sel520 : p 520 → ∃ r : Selection G t B A (decode 7), r.I = decode 8

section
variable (h : Inputs112612 G t A B p)
include h

theorem row112612_52453 : p 519 → p 220 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_519_220 h.sel519 h.sel220

theorem row112612_52462 : p 209 → p 520 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_209_520 h.sel209 h.sel520

theorem row112612_52464 : p 207 → p 520 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_207_520 h.sel207 h.sel520

theorem row112612_52515 : p 519 → p 152 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_519_152 h.sel519 h.sel152

theorem row112612_52517 : p 519 → p 150 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_519_150 h.sel519 h.sel150

theorem row112612_52519 : p 519 → p 148 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_519_148 h.sel519 h.sel148

theorem row112612_52523 : p 519 → p 144 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_519_144 h.sel519 h.sel144

theorem row112612_52525 : p 519 → p 142 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_519_142 h.sel519 h.sel142

theorem row112612_52527 : p 519 → p 140 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_519_140 h.sel519 h.sel140

theorem row112612_52529 : p 519 → p 138 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_519_138 h.sel519 h.sel138

theorem row112612_52551 : p 517 → p 504 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_517_504 h.sel517 h.sel504

theorem row112612_52553 : p 517 → p 500 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_517_500 h.sel517 h.sel500

theorem row112612_52555 : p 517 → p 496 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_517_496 h.sel517 h.sel496

theorem row112612_52557 : p 517 → p 494 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_517_494 h.sel517 h.sel494

theorem row112612_52559 : p 517 → p 490 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_517_490 h.sel517 h.sel490

theorem row112612_52643 : p 517 → p 334 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_517_334 h.sel517 h.sel334

theorem row112612_52645 : p 517 → p 332 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_517_332 h.sel517 h.sel332

theorem row112612_52647 : p 517 → p 330 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_517_330 h.sel517 h.sel330

theorem row112612_52705 : p 517 → p 216 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_517_216 h.sel517 h.sel216

theorem row112612_52707 : p 517 → p 214 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_517_214 h.sel517 h.sel214

theorem row112612_52712 : p 209 → p 518 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_209_518 h.sel209 h.sel518

theorem row112612_52713 : p 517 → p 208 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_517_208 h.sel517 h.sel208

theorem row112612_52714 : p 207 → p 518 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_207_518 h.sel207 h.sel518

theorem row112612_52715 : p 517 → p 206 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_517_206 h.sel517 h.sel206

theorem row112612_52717 : p 517 → p 204 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_517_204 h.sel517 h.sel204

theorem row112612_52718 : p 203 → p 518 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_203_518 h.sel203 h.sel518

theorem row112612_52757 : p 517 → p 142 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_517_142 h.sel517 h.sel142

theorem row112612_52857 : p 515 → p 356 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_515_356 h.sel515 h.sel356

theorem row112612_52858 : p 355 → p 516 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_355_516 h.sel355 h.sel516

theorem row112612_52863 : p 515 → p 344 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_515_344 h.sel515 h.sel344

theorem row112612_52865 : p 515 → p 342 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_515_342 h.sel515 h.sel342

theorem row112612_52871 : p 515 → p 336 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_515_336 h.sel515 h.sel336

theorem row112612_52872 : p 335 → p 516 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_335_516 h.sel335 h.sel516

theorem row112612_52873 : p 515 → p 334 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_515_334 h.sel515 h.sel334

theorem row112612_52874 : p 333 → p 516 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_333_516 h.sel333 h.sel516

theorem row112612_52875 : p 515 → p 332 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_515_332 h.sel515 h.sel332

theorem row112612_52876 : p 331 → p 516 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_331_516 h.sel331 h.sel516

theorem row112612_52877 : p 515 → p 330 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_515_330 h.sel515 h.sel330

theorem row112612_52878 : p 329 → p 516 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_329_516 h.sel329 h.sel516

theorem row112612_52940 : p 215 → p 516 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_215_516 h.sel215 h.sel516

theorem row112612_52942 : p 213 → p 516 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_213_516 h.sel213 h.sel516

theorem row112612_52944 : p 211 → p 516 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_211_516 h.sel211 h.sel516

theorem row112612_52946 : p 209 → p 516 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_209_516 h.sel209 h.sel516

theorem row112612_52948 : p 207 → p 516 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_207_516 h.sel207 h.sel516

theorem row112612_52952 : p 203 → p 516 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_203_516 h.sel203 h.sel516

theorem row112612_52993 : p 515 → p 142 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_515_142 h.sel515 h.sel142

theorem row112612_53011 : p 513 → p 504 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_513_504 h.sel513 h.sel504

theorem row112612_53014 : p 499 → p 514 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_499_514 h.sel499 h.sel514

theorem row112612_53015 : p 513 → p 498 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_513_498 h.sel513 h.sel498

theorem row112612_53016 : p 497 → p 514 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_497_514 h.sel497 h.sel514

theorem row112612_53017 : p 513 → p 496 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_513_496 h.sel513 h.sel496

theorem row112612_53018 : p 495 → p 514 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_495_514 h.sel495 h.sel514

theorem row112612_53020 : p 493 → p 514 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_493_514 h.sel493 h.sel514

theorem row112612_53021 : p 513 → p 490 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_513_490 h.sel513 h.sel490

theorem row112612_53081 : p 513 → p 356 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_513_356 h.sel513 h.sel356

theorem row112612_53082 : p 355 → p 514 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_355_514 h.sel355 h.sel514

theorem row112612_53098 : p 331 → p 514 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_331_514 h.sel331 h.sel514

theorem row112612_53162 : p 209 → p 514 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_209_514 h.sel209 h.sel514

theorem row112612_53164 : p 207 → p 514 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_207_514 h.sel207 h.sel514

theorem row112612_53168 : p 203 → p 514 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_203_514 h.sel203 h.sel514

theorem row112612_53203 : p 513 → p 142 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_513_142 h.sel513 h.sel142

theorem row112612_53253 : p 469 → p 512 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_469_512 h.sel469 h.sel512

theorem row112612_53255 : p 467 → p 512 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_467_512 h.sel467 h.sel512

theorem row112612_53257 : p 465 → p 512 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_465_512 h.sel465 h.sel512

theorem row112612_53259 : p 463 → p 512 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_463_512 h.sel463 h.sel512

theorem row112612_53261 : p 461 → p 512 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_461_512 h.sel461 h.sel512

theorem row112612_53263 : p 459 → p 512 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_459_512 h.sel459 h.sel512

theorem row112612_53265 : p 457 → p 512 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_457_512 h.sel457 h.sel512

theorem row112612_53344 : p 511 → p 356 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_511_356 h.sel511 h.sel356

theorem row112612_53345 : p 355 → p 512 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_355_512 h.sel355 h.sel512

theorem row112612_53426 : p 511 → p 244 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_511_244 h.sel511 h.sel244

theorem row112612_53434 : p 511 → p 234 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_511_234 h.sel511 h.sel234

theorem row112612_53435 : p 233 → p 512 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_233_512 h.sel233 h.sel512

theorem row112612_53446 : p 511 → p 220 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_511_220 h.sel511 h.sel220

theorem row112612_53457 : p 209 → p 512 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_209_512 h.sel209 h.sel512

theorem row112612_53459 : p 207 → p 512 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_207_512 h.sel207 h.sel512

theorem row112612_53653 : p 509 → p 356 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_509_356 h.sel509 h.sel356

theorem row112612_53654 : p 355 → p 510 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_355_510 h.sel355 h.sel510

theorem row112612_53731 : p 509 → p 248 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_509_248 h.sel509 h.sel248

theorem row112612_53732 : p 247 → p 510 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_247_510 h.sel247 h.sel510

theorem row112612_53735 : p 509 → p 244 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_509_244 h.sel509 h.sel244

theorem row112612_53736 : p 243 → p 510 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_243_510 h.sel243 h.sel510

theorem row112612_53738 : p 241 → p 510 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_241_510 h.sel241 h.sel510

theorem row112612_53739 : p 509 → p 240 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_509_240 h.sel509 h.sel240

theorem row112612_53740 : p 239 → p 510 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_239_510 h.sel239 h.sel510

theorem row112612_53742 : p 237 → p 510 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_237_510 h.sel237 h.sel510

theorem row112612_53744 : p 235 → p 510 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_235_510 h.sel235 h.sel510

theorem row112612_53745 : p 509 → p 234 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_509_234 h.sel509 h.sel234

theorem row112612_53746 : p 233 → p 510 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_233_510 h.sel233 h.sel510

theorem row112612_53768 : p 209 → p 510 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_209_510 h.sel209 h.sel510

theorem row112612_53770 : p 207 → p 510 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_207_510 h.sel207 h.sel510

theorem row112612_53825 : p 509 → p 142 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_509_142 h.sel509 h.sel142

theorem row112612_53843 : p 507 → p 496 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_507_496 h.sel507 h.sel496

theorem row112612_53907 : p 507 → p 360 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_507_360 h.sel507 h.sel360

theorem row112612_53908 : p 359 → p 508 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_359_508 h.sel359 h.sel508

theorem row112612_53909 : p 507 → p 358 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_507_358 h.sel507 h.sel358

theorem row112612_53911 : p 507 → p 356 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_507_356 h.sel507 h.sel356

theorem row112612_53912 : p 355 → p 508 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_355_508 h.sel355 h.sel508

theorem row112612_53913 : p 507 → p 350 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_507_350 h.sel507 h.sel350

theorem row112612_53914 : p 349 → p 508 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_349_508 h.sel349 h.sel508

theorem row112612_53915 : p 507 → p 348 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_507_348 h.sel507 h.sel348

theorem row112612_53916 : p 347 → p 508 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_347_508 h.sel347 h.sel508

theorem row112612_53917 : p 507 → p 346 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_507_346 h.sel507 h.sel346

theorem row112612_53918 : p 345 → p 508 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_345_508 h.sel345 h.sel508

theorem row112612_53990 : p 209 → p 508 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_209_508 h.sel209 h.sel508

theorem row112612_53992 : p 207 → p 508 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_207_508 h.sel207 h.sel508

theorem row112612_53994 : p 203 → p 508 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_203_508 h.sel203 h.sel508

theorem row112612_54031 : p 507 → p 142 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_507_142 h.sel507 h.sel142

theorem row112612_54045 : p 505 → p 504 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_505_504 h.sel505 h.sel504

theorem row112612_54047 : p 505 → p 498 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_505_498 h.sel505 h.sel498

theorem row112612_54049 : p 505 → p 496 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_505_496 h.sel505 h.sel496

theorem row112612_54053 : p 505 → p 490 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_505_490 h.sel505 h.sel490

theorem row112612_54128 : p 359 → p 506 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_359_506 h.sel359 h.sel506

theorem row112612_54130 : p 357 → p 506 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_357_506 h.sel357 h.sel506

theorem row112612_54131 : p 505 → p 356 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_505_356 h.sel505 h.sel356

theorem row112612_54132 : p 355 → p 506 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_355_506 h.sel355 h.sel506

theorem row112612_54134 : p 349 → p 506 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_349_506 h.sel349 h.sel506

theorem row112612_54136 : p 347 → p 506 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_347_506 h.sel347 h.sel506

theorem row112612_54138 : p 345 → p 506 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_345_506 h.sel345 h.sel506

theorem row112612_54208 : p 229 → p 506 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_229_506 h.sel229 h.sel506

theorem row112612_54210 : p 227 → p 506 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_227_506 h.sel227 h.sel506

theorem row112612_54212 : p 225 → p 506 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_225_506 h.sel225 h.sel506

theorem row112612_54214 : p 223 → p 506 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_223_506 h.sel223 h.sel506

theorem row112612_54216 : p 221 → p 506 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_221_506 h.sel221 h.sel506

theorem row112612_54218 : p 219 → p 506 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_219_506 h.sel219 h.sel506

theorem row112612_54220 : p 215 → p 506 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_215_506 h.sel215 h.sel506

theorem row112612_54222 : p 213 → p 506 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_213_506 h.sel213 h.sel506

theorem row112612_54224 : p 209 → p 506 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_209_506 h.sel209 h.sel506

theorem row112612_54226 : p 207 → p 506 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_207_506 h.sel207 h.sel506

theorem row112612_54228 : p 203 → p 506 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_203_506 h.sel203 h.sel506

theorem row112612_54277 : p 505 → p 142 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_505_142 h.sel505 h.sel142

theorem row112612_54422 : p 503 → p 360 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_503_360 h.sel503 h.sel360

theorem row112612_54429 : p 353 → p 504 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_353_504 h.sel353 h.sel504

theorem row112612_54431 : p 351 → p 504 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_351_504 h.sel351 h.sel504

theorem row112612_54433 : p 349 → p 504 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_349_504 h.sel349 h.sel504

theorem row112612_54435 : p 347 → p 504 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_347_504 h.sel347 h.sel504

theorem row112612_54726 : p 501 → p 360 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_501_360 h.sel501 h.sel360

theorem row112612_54944 : p 499 → p 360 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_499_360 h.sel499 h.sel360

theorem row112612_54951 : p 351 → p 500 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_351_500 h.sel351 h.sel500

theorem row112612_55021 : p 217 → p 500 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_217_500 h.sel217 h.sel500

theorem row112612_55027 : p 211 → p 500 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_211_500 h.sel211 h.sel500

theorem row112612_55029 : p 209 → p 500 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_209_500 h.sel209 h.sel500

theorem row112612_55033 : p 203 → p 500 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_203_500 h.sel203 h.sel500

theorem row112612_55168 : p 497 → p 360 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_497_360 h.sel497 h.sel360

theorem row112612_55169 : p 359 → p 498 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_359_498 h.sel359 h.sel498

theorem row112612_55173 : p 355 → p 498 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_355_498 h.sel355 h.sel498

theorem row112612_55175 : p 353 → p 498 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_353_498 h.sel353 h.sel498

theorem row112612_55177 : p 351 → p 498 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_351_498 h.sel351 h.sel498

theorem row112612_55179 : p 349 → p 498 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_349_498 h.sel349 h.sel498

theorem row112612_55181 : p 347 → p 498 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_347_498 h.sel347 h.sel498

theorem row112612_55203 : p 311 → p 498 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_311_498 h.sel311 h.sel498

theorem row112612_55205 : p 309 → p 498 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_309_498 h.sel309 h.sel498

theorem row112612_55207 : p 307 → p 498 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_307_498 h.sel307 h.sel498

theorem row112612_55209 : p 305 → p 498 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_305_498 h.sel305 h.sel498

theorem row112612_55213 : p 299 → p 498 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_299_498 h.sel299 h.sel498

theorem row112612_55269 : p 217 → p 498 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_217_498 h.sel217 h.sel498

theorem row112612_55311 : p 151 → p 498 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_151_498 h.sel151 h.sel498

theorem row112612_55313 : p 149 → p 498 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_149_498 h.sel149 h.sel498

theorem row112612_55317 : p 145 → p 498 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_145_498 h.sel145 h.sel498

theorem row112612_55319 : p 143 → p 498 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_143_498 h.sel143 h.sel498

theorem row112612_55321 : p 141 → p 498 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_141_498 h.sel141 h.sel498

theorem row112612_55323 : p 137 → p 498 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_137_498 h.sel137 h.sel498

theorem row112612_55453 : p 495 → p 360 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_495_360 h.sel495 h.sel360

theorem row112612_55454 : p 359 → p 496 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_359_496 h.sel359 h.sel496

theorem row112612_55460 : p 353 → p 496 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_353_496 h.sel353 h.sel496

theorem row112612_55462 : p 351 → p 496 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_351_496 h.sel351 h.sel496

theorem row112612_55464 : p 349 → p 496 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_349_496 h.sel349 h.sel496

theorem row112612_55466 : p 347 → p 496 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_347_496 h.sel347 h.sel496

theorem row112612_55804 : p 493 → p 360 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_493_360 h.sel493 h.sel360

theorem row112612_55805 : p 359 → p 494 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_359_494 h.sel359 h.sel494

theorem row112612_55811 : p 353 → p 494 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_353_494 h.sel353 h.sel494

theorem row112612_55813 : p 351 → p 494 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_351_494 h.sel351 h.sel494

theorem row112612_55815 : p 349 → p 494 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_349_494 h.sel349 h.sel494

theorem row112612_55817 : p 347 → p 494 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_347_494 h.sel347 h.sel494

theorem row112612_55819 : p 345 → p 494 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_345_494 h.sel345 h.sel494

theorem row112612_56108 : p 491 → p 360 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_491_360 h.sel491 h.sel360

theorem row112612_56391 : p 489 → p 360 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_489_360 h.sel489 h.sel360

theorem row112612_56398 : p 353 → p 490 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_353_490 h.sel353 h.sel490

theorem row112612_56400 : p 351 → p 490 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_351_490 h.sel351 h.sel490

theorem row112612_56402 : p 349 → p 490 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_349_490 h.sel349 h.sel490

theorem row112612_56404 : p 347 → p 490 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_347_490 h.sel347 h.sel490

theorem row112612_56406 : p 345 → p 490 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_345_490 h.sel345 h.sel490

theorem row112612_57426 : p 297 → p 484 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_297_484 h.sel297 h.sel484

theorem row112612_57771 : p 297 → p 482 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_297_482 h.sel297 h.sel482

theorem row112612_58119 : p 139 → p 480 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_139_480 h.sel139 h.sel480

theorem row112612_58261 : p 139 → p 478 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_139_478 h.sel139 h.sel478

theorem row112612_58365 : p 297 → p 476 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_297_476 h.sel297 h.sel476

theorem row112612_58998 : p 203 → p 472 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_203_472 h.sel203 h.sel472

theorem row112612_59262 : p 203 → p 470 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_203_470 h.sel203 h.sel470

theorem row112612_59442 : p 467 → p 350 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_467_350 h.sel467 h.sel350

theorem row112612_59589 : p 203 → p 468 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_203_468 h.sel203 h.sel468

theorem row112612_59775 : p 465 → p 350 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_465_350 h.sel465 h.sel350

theorem row112612_59908 : p 203 → p 466 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_203_466 h.sel203 h.sel466

theorem row112612_60080 : p 463 → p 350 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_463_350 h.sel463 h.sel350

theorem row112612_60213 : p 203 → p 464 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_203_464 h.sel203 h.sel464

theorem row112612_60403 : p 461 → p 350 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_461_350 h.sel461 h.sel350

theorem row112612_60550 : p 203 → p 462 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_203_462 h.sel203 h.sel462

theorem row112612_60671 : p 459 → p 350 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_459_350 h.sel459 h.sel350

theorem row112612_60734 : p 203 → p 460 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_203_460 h.sel203 h.sel460

theorem row112612_60827 : p 457 → p 350 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_457_350 h.sel457 h.sel350

theorem row112612_60906 : p 203 → p 458 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_203_458 h.sel203 h.sel458

theorem row112612_68695 : p 337 → p 376 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_337_376 h.sel337 h.sel376

theorem row112612_69125 : p 337 → p 372 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_337_372 h.sel337 h.sel372

theorem row112612_69311 : p 337 → p 370 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_337_370 h.sel337 h.sel370

theorem row112612_69525 : p 337 → p 366 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_337_366 h.sel337 h.sel366

theorem row112612_69639 : p 337 → p 364 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_337_364 h.sel337 h.sel364

theorem row112612_69763 : p 337 → p 362 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_337_362 h.sel337 h.sel362

theorem row112612_70002 : p 205 → p 360 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_205_360 h.sel205 h.sel360

theorem row112612_70006 : p 201 → p 360 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_201_360 h.sel201 h.sel360

theorem row112612_70209 : p 205 → p 358 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_205_358 h.sel205 h.sel358

theorem row112612_70213 : p 201 → p 358 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_201_358 h.sel201 h.sel358

theorem row112612_70398 : p 205 → p 356 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_205_356 h.sel205 h.sel356

theorem row112612_70402 : p 201 → p 356 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_201_356 h.sel201 h.sel356

theorem row112612_70468 : p 343 → p 354 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_343_354 h.sel343 h.sel354

theorem row112612_70470 : p 341 → p 354 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_341_354 h.sel341 h.sel354

theorem row112612_70472 : p 339 → p 354 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_339_354 h.sel339 h.sel354

theorem row112612_70474 : p 337 → p 354 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_337_354 h.sel337 h.sel354

theorem row112612_70476 : p 335 → p 354 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_335_354 h.sel335 h.sel354

theorem row112612_70478 : p 333 → p 354 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_333_354 h.sel333 h.sel354

theorem row112612_70480 : p 331 → p 354 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_331_354 h.sel331 h.sel354

theorem row112612_70482 : p 329 → p 354 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_329_354 h.sel329 h.sel354

theorem row112612_70552 : p 205 → p 354 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_205_354 h.sel205 h.sel354

theorem row112612_70556 : p 201 → p 354 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_201_354 h.sel201 h.sel354

theorem row112612_70612 : p 343 → p 352 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_343_352 h.sel343 h.sel352

theorem row112612_70614 : p 341 → p 352 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_341_352 h.sel341 h.sel352

theorem row112612_70616 : p 339 → p 352 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_339_352 h.sel339 h.sel352

theorem row112612_70618 : p 337 → p 352 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_337_352 h.sel337 h.sel352

theorem row112612_70620 : p 335 → p 352 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_335_352 h.sel335 h.sel352

theorem row112612_70622 : p 333 → p 352 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_333_352 h.sel333 h.sel352

theorem row112612_70624 : p 331 → p 352 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_331_352 h.sel331 h.sel352

theorem row112612_70626 : p 329 → p 352 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_329_352 h.sel329 h.sel352

theorem row112612_70688 : p 211 → p 352 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_211_352 h.sel211 h.sel352

theorem row112612_70690 : p 209 → p 352 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_209_352 h.sel209 h.sel352

theorem row112612_70692 : p 207 → p 352 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_207_352 h.sel207 h.sel352

theorem row112612_70694 : p 205 → p 352 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_205_352 h.sel205 h.sel352

theorem row112612_70696 : p 203 → p 352 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_203_352 h.sel203 h.sel352

theorem row112612_70698 : p 201 → p 352 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_201_352 h.sel201 h.sel352

theorem row112612_70840 : p 205 → p 350 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_205_350 h.sel205 h.sel350

theorem row112612_70844 : p 201 → p 350 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_201_350 h.sel201 h.sel350

theorem row112612_70982 : p 215 → p 348 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_215_348 h.sel215 h.sel348

theorem row112612_70984 : p 213 → p 348 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_213_348 h.sel213 h.sel348

theorem row112612_70986 : p 209 → p 348 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_209_348 h.sel209 h.sel348

theorem row112612_70988 : p 207 → p 348 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_207_348 h.sel207 h.sel348

theorem row112612_70990 : p 205 → p 348 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_205_348 h.sel205 h.sel348

theorem row112612_70992 : p 203 → p 348 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_203_348 h.sel203 h.sel348

theorem row112612_70994 : p 201 → p 348 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_201_348 h.sel201 h.sel348

theorem row112612_71085 : p 345 → p 248 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_345_248 h.sel345 h.sel248

theorem row112612_71086 : p 247 → p 346 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_247_346 h.sel247 h.sel346

theorem row112612_71087 : p 345 → p 246 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_345_246 h.sel345 h.sel246

theorem row112612_71089 : p 345 → p 244 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_345_244 h.sel345 h.sel244

theorem row112612_71090 : p 243 → p 346 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_243_346 h.sel243 h.sel346

theorem row112612_71093 : p 345 → p 240 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_345_240 h.sel345 h.sel240

theorem row112612_71094 : p 239 → p 346 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_239_346 h.sel239 h.sel346

theorem row112612_71095 : p 345 → p 238 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_345_238 h.sel345 h.sel238

theorem row112612_71096 : p 237 → p 346 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_237_346 h.sel237 h.sel346

theorem row112612_71118 : p 207 → p 346 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_207_346 h.sel207 h.sel346

theorem row112612_71120 : p 205 → p 346 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_205_346 h.sel205 h.sel346

theorem row112612_71121 : p 345 → p 202 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_345_202 h.sel345 h.sel202

theorem row112612_71122 : p 201 → p 346 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_201_346 h.sel201 h.sel346

theorem row112612_71814 : p 339 → p 136 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_339_136 h.sel339 h.sel136

theorem row112612_71816 : p 339 → p 134 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_339_134 h.sel339 h.sel134

theorem row112612_71818 : p 339 → p 132 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_339_132 h.sel339 h.sel132

theorem row112612_71820 : p 339 → p 130 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_339_130 h.sel339 h.sel130

theorem row112612_71822 : p 339 → p 128 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_339_128 h.sel339 h.sel128

theorem row112612_71826 : p 339 → p 124 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_339_124 h.sel339 h.sel124

theorem row112612_72030 : p 335 → p 248 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_335_248 h.sel335 h.sel248

theorem row112612_72034 : p 335 → p 238 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_335_238 h.sel335 h.sel238

theorem row112612_72036 : p 335 → p 234 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_335_234 h.sel335 h.sel234

theorem row112612_72084 : p 335 → p 152 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_335_152 h.sel335 h.sel152

theorem row112612_72086 : p 335 → p 150 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_335_150 h.sel335 h.sel150

theorem row112612_72090 : p 335 → p 144 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_335_144 h.sel335 h.sel144

theorem row112612_72092 : p 335 → p 138 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_335_138 h.sel335 h.sel138

theorem row112612_72297 : p 333 → p 136 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_333_136 h.sel333 h.sel136

theorem row112612_72299 : p 333 → p 134 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_333_134 h.sel333 h.sel134

theorem row112612_72301 : p 333 → p 132 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_333_132 h.sel333 h.sel132

theorem row112612_72303 : p 333 → p 130 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_333_130 h.sel333 h.sel130

theorem row112612_72305 : p 333 → p 128 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_333_128 h.sel333 h.sel128

theorem row112612_72309 : p 333 → p 124 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_333_124 h.sel333 h.sel124

theorem row112612_72590 : p 329 → p 136 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_329_136 h.sel329 h.sel136

theorem row112612_72592 : p 329 → p 134 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_329_134 h.sel329 h.sel134

theorem row112612_72594 : p 329 → p 132 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_329_132 h.sel329 h.sel132

theorem row112612_72596 : p 329 → p 130 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_329_130 h.sel329 h.sel130

theorem row112612_72598 : p 329 → p 128 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_329_128 h.sel329 h.sel128

theorem row112612_72602 : p 329 → p 124 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_329_124 h.sel329 h.sel124

theorem row112612_77441 : p 211 → p 232 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_211_232 h.sel211 h.sel232

theorem row112612_77534 : p 211 → p 230 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_211_230 h.sel211 h.sel230

theorem row112612_77631 : p 211 → p 228 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_211_228 h.sel211 h.sel228

theorem row112612_77718 : p 211 → p 226 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_211_226 h.sel211 h.sel226

theorem row112612_77807 : p 211 → p 224 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_211_224 h.sel211 h.sel224

theorem row112612_77889 : p 211 → p 222 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_211_222 h.sel211 h.sel222

theorem row112612_78030 : p 211 → p 218 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_211_218 h.sel211 h.sel218

theorem row112612_78282 : p 211 → p 152 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_211_152 h.sel211 h.sel152

theorem row112612_78284 : p 211 → p 150 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_211_150 h.sel211 h.sel150

theorem row112612_78286 : p 211 → p 148 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_211_148 h.sel211 h.sel148

theorem row112612_78288 : p 211 → p 146 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_211_146 h.sel211 h.sel146

theorem row112612_78290 : p 211 → p 144 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_211_144 h.sel211 h.sel144

theorem row112612_78292 : p 211 → p 140 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_211_140 h.sel211 h.sel140

theorem row112612_78294 : p 211 → p 138 → False :=
  forbid h.crit h.sep h.cut h.graph cert112612_211_138 h.sel211 h.sel138

#print axioms row112612_78294
end

structure Inputs241483 (G : Graph) {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T)
    (A B : Finset (Fin G.n)) (p : Nat → Prop) : Prop extends Setup G t A B 241483 where
  sel82 : p 82 → ∃ r : Selection G t B A (decode 112), r.I = decode 15
  sel83 : p 83 → ∃ r : Selection G t A B (decode 112), r.I = decode 13
  sel84 : p 84 → ∃ r : Selection G t B A (decode 112), r.I = decode 13
  sel85 : p 85 → ∃ r : Selection G t A B (decode 112), r.I = decode 11
  sel86 : p 86 → ∃ r : Selection G t B A (decode 112), r.I = decode 11
  sel87 : p 87 → ∃ r : Selection G t A B (decode 112), r.I = decode 9
  sel88 : p 88 → ∃ r : Selection G t B A (decode 112), r.I = decode 9
  sel89 : p 89 → ∃ r : Selection G t A B (decode 112), r.I = decode 7
  sel90 : p 90 → ∃ r : Selection G t B A (decode 112), r.I = decode 7
  sel91 : p 91 → ∃ r : Selection G t A B (decode 112), r.I = decode 5
  sel92 : p 92 → ∃ r : Selection G t B A (decode 112), r.I = decode 5
  sel93 : p 93 → ∃ r : Selection G t A B (decode 112), r.I = decode 3
  sel94 : p 94 → ∃ r : Selection G t B A (decode 112), r.I = decode 3
  sel96 : p 96 → ∃ r : Selection G t B A (decode 112), r.I = decode 1
  sel289 : p 289 → ∃ r : Selection G t A B (decode 14), r.I = decode 113
  sel291 : p 291 → ∃ r : Selection G t A B (decode 14), r.I = decode 97
  sel293 : p 293 → ∃ r : Selection G t A B (decode 14), r.I = decode 81
  sel295 : p 295 → ∃ r : Selection G t A B (decode 14), r.I = decode 65
  sel297 : p 297 → ∃ r : Selection G t A B (decode 14), r.I = decode 49
  sel299 : p 299 → ∃ r : Selection G t A B (decode 14), r.I = decode 33
  sel301 : p 301 → ∃ r : Selection G t A B (decode 14), r.I = decode 17
  sel303 : p 303 → ∃ r : Selection G t A B (decode 14), r.I = decode 1

section
variable (h : Inputs241483 G t A B p)
include h

theorem row241483_28158 : p 303 → p 94 → False :=
  forbid h.crit h.sep h.cut h.graph cert241483_303_94 h.sel303 h.sel94

theorem row241483_28160 : p 303 → p 92 → False :=
  forbid h.crit h.sep h.cut h.graph cert241483_303_92 h.sel303 h.sel92

theorem row241483_28162 : p 303 → p 90 → False :=
  forbid h.crit h.sep h.cut h.graph cert241483_303_90 h.sel303 h.sel90

theorem row241483_28164 : p 303 → p 88 → False :=
  forbid h.crit h.sep h.cut h.graph cert241483_303_88 h.sel303 h.sel88

theorem row241483_28166 : p 303 → p 86 → False :=
  forbid h.crit h.sep h.cut h.graph cert241483_303_86 h.sel303 h.sel86

theorem row241483_28168 : p 303 → p 84 → False :=
  forbid h.crit h.sep h.cut h.graph cert241483_303_84 h.sel303 h.sel84

theorem row241483_28170 : p 303 → p 82 → False :=
  forbid h.crit h.sep h.cut h.graph cert241483_303_82 h.sel303 h.sel82

theorem row241483_28308 : p 301 → p 94 → False :=
  forbid h.crit h.sep h.cut h.graph cert241483_301_94 h.sel301 h.sel94

theorem row241483_28310 : p 301 → p 92 → False :=
  forbid h.crit h.sep h.cut h.graph cert241483_301_92 h.sel301 h.sel92

theorem row241483_28312 : p 301 → p 90 → False :=
  forbid h.crit h.sep h.cut h.graph cert241483_301_90 h.sel301 h.sel90

theorem row241483_28314 : p 301 → p 88 → False :=
  forbid h.crit h.sep h.cut h.graph cert241483_301_88 h.sel301 h.sel88

theorem row241483_28316 : p 301 → p 86 → False :=
  forbid h.crit h.sep h.cut h.graph cert241483_301_86 h.sel301 h.sel86

theorem row241483_28318 : p 301 → p 84 → False :=
  forbid h.crit h.sep h.cut h.graph cert241483_301_84 h.sel301 h.sel84

theorem row241483_28320 : p 301 → p 82 → False :=
  forbid h.crit h.sep h.cut h.graph cert241483_301_82 h.sel301 h.sel82

theorem row241483_28456 : p 299 → p 94 → False :=
  forbid h.crit h.sep h.cut h.graph cert241483_299_94 h.sel299 h.sel94

theorem row241483_28458 : p 299 → p 92 → False :=
  forbid h.crit h.sep h.cut h.graph cert241483_299_92 h.sel299 h.sel92

theorem row241483_28460 : p 299 → p 90 → False :=
  forbid h.crit h.sep h.cut h.graph cert241483_299_90 h.sel299 h.sel90

theorem row241483_28462 : p 299 → p 88 → False :=
  forbid h.crit h.sep h.cut h.graph cert241483_299_88 h.sel299 h.sel88

theorem row241483_28464 : p 299 → p 86 → False :=
  forbid h.crit h.sep h.cut h.graph cert241483_299_86 h.sel299 h.sel86

theorem row241483_28466 : p 299 → p 84 → False :=
  forbid h.crit h.sep h.cut h.graph cert241483_299_84 h.sel299 h.sel84

theorem row241483_28468 : p 299 → p 82 → False :=
  forbid h.crit h.sep h.cut h.graph cert241483_299_82 h.sel299 h.sel82

theorem row241483_28606 : p 297 → p 94 → False :=
  forbid h.crit h.sep h.cut h.graph cert241483_297_94 h.sel297 h.sel94

theorem row241483_28608 : p 297 → p 92 → False :=
  forbid h.crit h.sep h.cut h.graph cert241483_297_92 h.sel297 h.sel92

theorem row241483_28610 : p 297 → p 90 → False :=
  forbid h.crit h.sep h.cut h.graph cert241483_297_90 h.sel297 h.sel90

theorem row241483_28612 : p 297 → p 88 → False :=
  forbid h.crit h.sep h.cut h.graph cert241483_297_88 h.sel297 h.sel88

theorem row241483_28614 : p 297 → p 86 → False :=
  forbid h.crit h.sep h.cut h.graph cert241483_297_86 h.sel297 h.sel86

theorem row241483_28616 : p 297 → p 84 → False :=
  forbid h.crit h.sep h.cut h.graph cert241483_297_84 h.sel297 h.sel84

theorem row241483_28618 : p 297 → p 82 → False :=
  forbid h.crit h.sep h.cut h.graph cert241483_297_82 h.sel297 h.sel82

theorem row241483_28752 : p 295 → p 94 → False :=
  forbid h.crit h.sep h.cut h.graph cert241483_295_94 h.sel295 h.sel94

theorem row241483_28754 : p 295 → p 92 → False :=
  forbid h.crit h.sep h.cut h.graph cert241483_295_92 h.sel295 h.sel92

theorem row241483_28756 : p 295 → p 90 → False :=
  forbid h.crit h.sep h.cut h.graph cert241483_295_90 h.sel295 h.sel90

theorem row241483_28758 : p 295 → p 88 → False :=
  forbid h.crit h.sep h.cut h.graph cert241483_295_88 h.sel295 h.sel88

theorem row241483_28760 : p 295 → p 86 → False :=
  forbid h.crit h.sep h.cut h.graph cert241483_295_86 h.sel295 h.sel86

theorem row241483_28762 : p 295 → p 84 → False :=
  forbid h.crit h.sep h.cut h.graph cert241483_295_84 h.sel295 h.sel84

theorem row241483_28764 : p 295 → p 82 → False :=
  forbid h.crit h.sep h.cut h.graph cert241483_295_82 h.sel295 h.sel82

theorem row241483_28900 : p 293 → p 94 → False :=
  forbid h.crit h.sep h.cut h.graph cert241483_293_94 h.sel293 h.sel94

theorem row241483_28902 : p 293 → p 92 → False :=
  forbid h.crit h.sep h.cut h.graph cert241483_293_92 h.sel293 h.sel92

theorem row241483_28904 : p 293 → p 90 → False :=
  forbid h.crit h.sep h.cut h.graph cert241483_293_90 h.sel293 h.sel90

theorem row241483_28906 : p 293 → p 88 → False :=
  forbid h.crit h.sep h.cut h.graph cert241483_293_88 h.sel293 h.sel88

theorem row241483_28908 : p 293 → p 86 → False :=
  forbid h.crit h.sep h.cut h.graph cert241483_293_86 h.sel293 h.sel86

theorem row241483_28910 : p 293 → p 84 → False :=
  forbid h.crit h.sep h.cut h.graph cert241483_293_84 h.sel293 h.sel84

theorem row241483_28912 : p 293 → p 82 → False :=
  forbid h.crit h.sep h.cut h.graph cert241483_293_82 h.sel293 h.sel82

theorem row241483_29046 : p 291 → p 94 → False :=
  forbid h.crit h.sep h.cut h.graph cert241483_291_94 h.sel291 h.sel94

theorem row241483_29048 : p 291 → p 92 → False :=
  forbid h.crit h.sep h.cut h.graph cert241483_291_92 h.sel291 h.sel92

theorem row241483_29050 : p 291 → p 90 → False :=
  forbid h.crit h.sep h.cut h.graph cert241483_291_90 h.sel291 h.sel90

theorem row241483_29052 : p 291 → p 88 → False :=
  forbid h.crit h.sep h.cut h.graph cert241483_291_88 h.sel291 h.sel88

theorem row241483_29054 : p 291 → p 86 → False :=
  forbid h.crit h.sep h.cut h.graph cert241483_291_86 h.sel291 h.sel86

theorem row241483_29056 : p 291 → p 84 → False :=
  forbid h.crit h.sep h.cut h.graph cert241483_291_84 h.sel291 h.sel84

theorem row241483_29058 : p 291 → p 82 → False :=
  forbid h.crit h.sep h.cut h.graph cert241483_291_82 h.sel291 h.sel82

theorem row241483_29218 : p 289 → p 94 → False :=
  forbid h.crit h.sep h.cut h.graph cert241483_289_94 h.sel289 h.sel94

theorem row241483_29220 : p 289 → p 92 → False :=
  forbid h.crit h.sep h.cut h.graph cert241483_289_92 h.sel289 h.sel92

theorem row241483_29222 : p 289 → p 90 → False :=
  forbid h.crit h.sep h.cut h.graph cert241483_289_90 h.sel289 h.sel90

theorem row241483_29224 : p 289 → p 88 → False :=
  forbid h.crit h.sep h.cut h.graph cert241483_289_88 h.sel289 h.sel88

theorem row241483_29226 : p 289 → p 86 → False :=
  forbid h.crit h.sep h.cut h.graph cert241483_289_86 h.sel289 h.sel86

theorem row241483_29228 : p 289 → p 84 → False :=
  forbid h.crit h.sep h.cut h.graph cert241483_289_84 h.sel289 h.sel84

theorem row241483_29230 : p 289 → p 82 → False :=
  forbid h.crit h.sep h.cut h.graph cert241483_289_82 h.sel289 h.sel82

theorem row241483_34147 : p 93 → p 96 → False :=
  forbid h.crit h.sep h.cut h.graph cert241483_93_96 h.sel93 h.sel96

theorem row241483_34149 : p 91 → p 96 → False :=
  forbid h.crit h.sep h.cut h.graph cert241483_91_96 h.sel91 h.sel96

theorem row241483_34151 : p 89 → p 96 → False :=
  forbid h.crit h.sep h.cut h.graph cert241483_89_96 h.sel89 h.sel96

theorem row241483_34153 : p 87 → p 96 → False :=
  forbid h.crit h.sep h.cut h.graph cert241483_87_96 h.sel87 h.sel96

theorem row241483_34155 : p 85 → p 96 → False :=
  forbid h.crit h.sep h.cut h.graph cert241483_85_96 h.sel85 h.sel96

theorem row241483_34157 : p 83 → p 96 → False :=
  forbid h.crit h.sep h.cut h.graph cert241483_83_96 h.sel83 h.sel96

#print axioms row241483_34157
end

structure Inputs241492 (G : Graph) {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T)
    (A B : Finset (Fin G.n)) (p : Nat → Prop) : Prop extends Setup G t A B 241492 where
  sel147 : p 147 → ∃ r : Selection G t A B (decode 104), r.I = decode 19
  sel149 : p 149 → ∃ r : Selection G t A B (decode 104), r.I = decode 17
  sel155 : p 155 → ∃ r : Selection G t A B (decode 104), r.I = decode 3
  sel157 : p 157 → ∃ r : Selection G t A B (decode 104), r.I = decode 1
  sel192 : p 192 → ∃ r : Selection G t B A (decode 97), r.I = decode 30
  sel193 : p 193 → ∃ r : Selection G t A B (decode 97), r.I = decode 26
  sel194 : p 194 → ∃ r : Selection G t B A (decode 97), r.I = decode 26
  sel195 : p 195 → ∃ r : Selection G t A B (decode 97), r.I = decode 22
  sel196 : p 196 → ∃ r : Selection G t B A (decode 97), r.I = decode 22
  sel197 : p 197 → ∃ r : Selection G t A B (decode 97), r.I = decode 18
  sel198 : p 198 → ∃ r : Selection G t B A (decode 97), r.I = decode 18
  sel199 : p 199 → ∃ r : Selection G t A B (decode 97), r.I = decode 14
  sel201 : p 201 → ∃ r : Selection G t A B (decode 97), r.I = decode 10
  sel202 : p 202 → ∃ r : Selection G t B A (decode 97), r.I = decode 10
  sel203 : p 203 → ∃ r : Selection G t A B (decode 97), r.I = decode 6
  sel204 : p 204 → ∃ r : Selection G t B A (decode 97), r.I = decode 6
  sel205 : p 205 → ∃ r : Selection G t A B (decode 97), r.I = decode 2
  sel206 : p 206 → ∃ r : Selection G t B A (decode 97), r.I = decode 2
  sel271 : p 271 → ∃ r : Selection G t A B (decode 73), r.I = decode 54
  sel272 : p 272 → ∃ r : Selection G t B A (decode 73), r.I = decode 54
  sel273 : p 273 → ∃ r : Selection G t A B (decode 73), r.I = decode 50
  sel274 : p 274 → ∃ r : Selection G t B A (decode 73), r.I = decode 50
  sel275 : p 275 → ∃ r : Selection G t A B (decode 73), r.I = decode 38
  sel276 : p 276 → ∃ r : Selection G t B A (decode 73), r.I = decode 38
  sel277 : p 277 → ∃ r : Selection G t A B (decode 73), r.I = decode 34
  sel278 : p 278 → ∃ r : Selection G t B A (decode 73), r.I = decode 34
  sel279 : p 279 → ∃ r : Selection G t A B (decode 73), r.I = decode 22
  sel280 : p 280 → ∃ r : Selection G t B A (decode 73), r.I = decode 22
  sel281 : p 281 → ∃ r : Selection G t A B (decode 73), r.I = decode 18
  sel282 : p 282 → ∃ r : Selection G t B A (decode 73), r.I = decode 18
  sel283 : p 283 → ∃ r : Selection G t A B (decode 73), r.I = decode 6
  sel285 : p 285 → ∃ r : Selection G t A B (decode 73), r.I = decode 2
  sel286 : p 286 → ∃ r : Selection G t B A (decode 73), r.I = decode 2
  sel351 : p 351 → ∃ r : Selection G t A B (decode 44), r.I = decode 83
  sel352 : p 352 → ∃ r : Selection G t B A (decode 44), r.I = decode 83
  sel353 : p 353 → ∃ r : Selection G t A B (decode 44), r.I = decode 81
  sel354 : p 354 → ∃ r : Selection G t B A (decode 44), r.I = decode 81
  sel355 : p 355 → ∃ r : Selection G t A B (decode 44), r.I = decode 67
  sel357 : p 357 → ∃ r : Selection G t A B (decode 44), r.I = decode 65
  sel358 : p 358 → ∃ r : Selection G t B A (decode 44), r.I = decode 65
  sel359 : p 359 → ∃ r : Selection G t A B (decode 44), r.I = decode 19
  sel360 : p 360 → ∃ r : Selection G t B A (decode 44), r.I = decode 19
  sel361 : p 361 → ∃ r : Selection G t A B (decode 44), r.I = decode 17
  sel362 : p 362 → ∃ r : Selection G t B A (decode 44), r.I = decode 17
  sel363 : p 363 → ∃ r : Selection G t A B (decode 44), r.I = decode 3
  sel365 : p 365 → ∃ r : Selection G t A B (decode 44), r.I = decode 1
  sel399 : p 399 → ∃ r : Selection G t A B (decode 37), r.I = decode 90
  sel400 : p 400 → ∃ r : Selection G t B A (decode 37), r.I = decode 90
  sel401 : p 401 → ∃ r : Selection G t A B (decode 37), r.I = decode 82
  sel402 : p 402 → ∃ r : Selection G t B A (decode 37), r.I = decode 82
  sel403 : p 403 → ∃ r : Selection G t A B (decode 37), r.I = decode 74
  sel404 : p 404 → ∃ r : Selection G t B A (decode 37), r.I = decode 74
  sel405 : p 405 → ∃ r : Selection G t A B (decode 37), r.I = decode 66
  sel406 : p 406 → ∃ r : Selection G t B A (decode 37), r.I = decode 66
  sel407 : p 407 → ∃ r : Selection G t A B (decode 37), r.I = decode 26
  sel408 : p 408 → ∃ r : Selection G t B A (decode 37), r.I = decode 26
  sel409 : p 409 → ∃ r : Selection G t A B (decode 37), r.I = decode 18
  sel410 : p 410 → ∃ r : Selection G t B A (decode 37), r.I = decode 18
  sel411 : p 411 → ∃ r : Selection G t A B (decode 37), r.I = decode 10
  sel413 : p 413 → ∃ r : Selection G t A B (decode 37), r.I = decode 2
  sel414 : p 414 → ∃ r : Selection G t B A (decode 37), r.I = decode 2
  sel415 : p 415 → ∃ r : Selection G t A B (decode 35), r.I = decode 92
  sel417 : p 417 → ∃ r : Selection G t A B (decode 35), r.I = decode 84
  sel419 : p 419 → ∃ r : Selection G t A B (decode 35), r.I = decode 76
  sel421 : p 421 → ∃ r : Selection G t A B (decode 35), r.I = decode 68
  sel425 : p 425 → ∃ r : Selection G t A B (decode 35), r.I = decode 20
  sel427 : p 427 → ∃ r : Selection G t A B (decode 35), r.I = decode 12
  sel429 : p 429 → ∃ r : Selection G t A B (decode 35), r.I = decode 4
  sel447 : p 447 → ∃ r : Selection G t A B (decode 26), r.I = decode 101
  sel448 : p 448 → ∃ r : Selection G t B A (decode 26), r.I = decode 101
  sel449 : p 449 → ∃ r : Selection G t A B (decode 26), r.I = decode 97
  sel450 : p 450 → ∃ r : Selection G t B A (decode 26), r.I = decode 97
  sel451 : p 451 → ∃ r : Selection G t A B (decode 26), r.I = decode 69
  sel452 : p 452 → ∃ r : Selection G t B A (decode 26), r.I = decode 69
  sel453 : p 453 → ∃ r : Selection G t A B (decode 26), r.I = decode 65
  sel454 : p 454 → ∃ r : Selection G t B A (decode 26), r.I = decode 65
  sel455 : p 455 → ∃ r : Selection G t A B (decode 26), r.I = decode 37
  sel456 : p 456 → ∃ r : Selection G t B A (decode 26), r.I = decode 37
  sel457 : p 457 → ∃ r : Selection G t A B (decode 26), r.I = decode 33
  sel458 : p 458 → ∃ r : Selection G t B A (decode 26), r.I = decode 33
  sel461 : p 461 → ∃ r : Selection G t A B (decode 26), r.I = decode 1
  sel462 : p 462 → ∃ r : Selection G t B A (decode 26), r.I = decode 1
  sel495 : p 495 → ∃ r : Selection G t A B (decode 14), r.I = decode 113
  sel497 : p 497 → ∃ r : Selection G t A B (decode 14), r.I = decode 97
  sel499 : p 499 → ∃ r : Selection G t A B (decode 14), r.I = decode 81
  sel501 : p 501 → ∃ r : Selection G t A B (decode 14), r.I = decode 65
  sel503 : p 503 → ∃ r : Selection G t A B (decode 14), r.I = decode 49
  sel505 : p 505 → ∃ r : Selection G t A B (decode 14), r.I = decode 33
  sel507 : p 507 → ∃ r : Selection G t A B (decode 14), r.I = decode 17
  sel511 : p 511 → ∃ r : Selection G t A B (decode 13), r.I = decode 114
  sel512 : p 512 → ∃ r : Selection G t B A (decode 13), r.I = decode 114
  sel513 : p 513 → ∃ r : Selection G t A B (decode 13), r.I = decode 98
  sel514 : p 514 → ∃ r : Selection G t B A (decode 13), r.I = decode 98
  sel516 : p 516 → ∃ r : Selection G t B A (decode 13), r.I = decode 82
  sel517 : p 517 → ∃ r : Selection G t A B (decode 13), r.I = decode 66
  sel518 : p 518 → ∃ r : Selection G t B A (decode 13), r.I = decode 66
  sel519 : p 519 → ∃ r : Selection G t A B (decode 13), r.I = decode 50
  sel520 : p 520 → ∃ r : Selection G t B A (decode 13), r.I = decode 50
  sel522 : p 522 → ∃ r : Selection G t B A (decode 13), r.I = decode 34
  sel523 : p 523 → ∃ r : Selection G t A B (decode 13), r.I = decode 18
  sel524 : p 524 → ∃ r : Selection G t B A (decode 13), r.I = decode 18
  sel525 : p 525 → ∃ r : Selection G t A B (decode 13), r.I = decode 2
  sel527 : p 527 → ∃ r : Selection G t A B (decode 11), r.I = decode 116
  sel528 : p 528 → ∃ r : Selection G t B A (decode 11), r.I = decode 116
  sel529 : p 529 → ∃ r : Selection G t A B (decode 11), r.I = decode 100
  sel530 : p 530 → ∃ r : Selection G t B A (decode 11), r.I = decode 100
  sel531 : p 531 → ∃ r : Selection G t A B (decode 11), r.I = decode 84
  sel532 : p 532 → ∃ r : Selection G t B A (decode 11), r.I = decode 84
  sel533 : p 533 → ∃ r : Selection G t A B (decode 11), r.I = decode 68
  sel534 : p 534 → ∃ r : Selection G t B A (decode 11), r.I = decode 68
  sel535 : p 535 → ∃ r : Selection G t A B (decode 11), r.I = decode 52
  sel536 : p 536 → ∃ r : Selection G t B A (decode 11), r.I = decode 52
  sel537 : p 537 → ∃ r : Selection G t A B (decode 11), r.I = decode 36
  sel538 : p 538 → ∃ r : Selection G t B A (decode 11), r.I = decode 36
  sel539 : p 539 → ∃ r : Selection G t A B (decode 11), r.I = decode 20
  sel540 : p 540 → ∃ r : Selection G t B A (decode 11), r.I = decode 20
  sel541 : p 541 → ∃ r : Selection G t A B (decode 11), r.I = decode 4
  sel543 : p 543 → ∃ r : Selection G t A B (decode 7), r.I = decode 120
  sel544 : p 544 → ∃ r : Selection G t B A (decode 7), r.I = decode 120
  sel545 : p 545 → ∃ r : Selection G t A B (decode 7), r.I = decode 104
  sel546 : p 546 → ∃ r : Selection G t B A (decode 7), r.I = decode 104
  sel547 : p 547 → ∃ r : Selection G t A B (decode 7), r.I = decode 88
  sel548 : p 548 → ∃ r : Selection G t B A (decode 7), r.I = decode 88
  sel549 : p 549 → ∃ r : Selection G t A B (decode 7), r.I = decode 72
  sel550 : p 550 → ∃ r : Selection G t B A (decode 7), r.I = decode 72
  sel551 : p 551 → ∃ r : Selection G t A B (decode 7), r.I = decode 56
  sel552 : p 552 → ∃ r : Selection G t B A (decode 7), r.I = decode 56
  sel553 : p 553 → ∃ r : Selection G t A B (decode 7), r.I = decode 40
  sel554 : p 554 → ∃ r : Selection G t B A (decode 7), r.I = decode 40
  sel555 : p 555 → ∃ r : Selection G t A B (decode 7), r.I = decode 24
  sel556 : p 556 → ∃ r : Selection G t B A (decode 7), r.I = decode 24
  sel557 : p 557 → ∃ r : Selection G t A B (decode 7), r.I = decode 8
  sel558 : p 558 → ∃ r : Selection G t B A (decode 7), r.I = decode 8

section
variable (h : Inputs241492 G t A B p)
include h

theorem row241492_56763 : p 557 → p 456 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_557_456 h.sel557 h.sel456

theorem row241492_56911 : p 557 → p 276 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_557_276 h.sel557 h.sel276

theorem row241492_56915 : p 557 → p 272 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_557_272 h.sel557 h.sel272

theorem row241492_56983 : p 557 → p 196 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_557_196 h.sel557 h.sel196

theorem row241492_56984 : p 195 → p 558 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_195_558 h.sel195 h.sel558

theorem row241492_57093 : p 555 → p 456 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_555_456 h.sel555 h.sel456

theorem row241492_57108 : p 425 → p 556 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_425_556 h.sel425 h.sel556

theorem row241492_57136 : p 359 → p 556 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_359_556 h.sel359 h.sel556

theorem row241492_57138 : p 357 → p 556 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_357_556 h.sel357 h.sel556

theorem row241492_57173 : p 555 → p 282 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_555_282 h.sel555 h.sel282

theorem row241492_57174 : p 281 → p 556 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_281_556 h.sel281 h.sel556

theorem row241492_57175 : p 555 → p 276 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_555_276 h.sel555 h.sel276

theorem row241492_57225 : p 555 → p 196 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_555_196 h.sel555 h.sel196

theorem row241492_57226 : p 195 → p 556 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_195_556 h.sel195 h.sel556

theorem row241492_57307 : p 553 → p 456 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_553_456 h.sel553 h.sel456

theorem row241492_57364 : p 361 → p 554 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_361_554 h.sel361 h.sel554

theorem row241492_57366 : p 359 → p 554 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_359_554 h.sel359 h.sel554

theorem row241492_57368 : p 357 → p 554 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_357_554 h.sel357 h.sel554

theorem row241492_57370 : p 355 → p 554 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_355_554 h.sel355 h.sel554

theorem row241492_57413 : p 553 → p 282 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_553_282 h.sel553 h.sel282

theorem row241492_57465 : p 553 → p 196 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_553_196 h.sel553 h.sel196

theorem row241492_57466 : p 195 → p 554 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_195_554 h.sel195 h.sel554

theorem row241492_57512 : p 425 → p 552 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_425_552 h.sel425 h.sel552

theorem row241492_57530 : p 359 → p 552 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_359_552 h.sel359 h.sel552

theorem row241492_57532 : p 357 → p 552 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_357_552 h.sel357 h.sel552

theorem row241492_57545 : p 551 → p 282 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_551_282 h.sel551 h.sel282

theorem row241492_57546 : p 281 → p 552 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_281_552 h.sel281 h.sel552

theorem row241492_57561 : p 551 → p 196 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_551_196 h.sel551 h.sel196

theorem row241492_57562 : p 195 → p 552 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_195_552 h.sel195 h.sel552

theorem row241492_57736 : p 359 → p 550 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_359_550 h.sel359 h.sel550

theorem row241492_57738 : p 357 → p 550 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_357_550 h.sel357 h.sel550

theorem row241492_57803 : p 549 → p 282 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_549_282 h.sel549 h.sel282

theorem row241492_57804 : p 281 → p 550 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_281_550 h.sel281 h.sel550

theorem row241492_57807 : p 549 → p 276 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_549_276 h.sel549 h.sel276

theorem row241492_57863 : p 549 → p 196 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_549_196 h.sel549 h.sel196

theorem row241492_57864 : p 195 → p 550 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_195_550 h.sel195 h.sel550

theorem row241492_57990 : p 425 → p 548 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_425_548 h.sel425 h.sel548

theorem row241492_58024 : p 359 → p 548 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_359_548 h.sel359 h.sel548

theorem row241492_58026 : p 357 → p 548 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_357_548 h.sel357 h.sel548

theorem row241492_58073 : p 547 → p 282 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_547_282 h.sel547 h.sel282

theorem row241492_58074 : p 281 → p 548 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_281_548 h.sel281 h.sel548

theorem row241492_58133 : p 547 → p 196 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_547_196 h.sel547 h.sel196

theorem row241492_58134 : p 195 → p 548 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_195_548 h.sel195 h.sel548

theorem row241492_58288 : p 359 → p 546 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_359_546 h.sel359 h.sel546

theorem row241492_58290 : p 357 → p 546 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_357_546 h.sel357 h.sel546

theorem row241492_58292 : p 355 → p 546 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_355_546 h.sel355 h.sel546

theorem row241492_58345 : p 545 → p 282 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_545_282 h.sel545 h.sel282

theorem row241492_58346 : p 281 → p 546 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_281_546 h.sel281 h.sel546

theorem row241492_58347 : p 545 → p 276 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_545_276 h.sel545 h.sel276

theorem row241492_58409 : p 545 → p 196 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_545_196 h.sel545 h.sel196

theorem row241492_58410 : p 195 → p 546 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_195_546 h.sel195 h.sel546

theorem row241492_58560 : p 361 → p 544 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_361_544 h.sel361 h.sel544

theorem row241492_58562 : p 359 → p 544 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_359_544 h.sel359 h.sel544

theorem row241492_58564 : p 357 → p 544 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_357_544 h.sel357 h.sel544

theorem row241492_58566 : p 355 → p 544 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_355_544 h.sel355 h.sel544

theorem row241492_58619 : p 543 → p 282 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_543_282 h.sel543 h.sel282

theorem row241492_58620 : p 281 → p 544 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_281_544 h.sel281 h.sel544

theorem row241492_58621 : p 543 → p 276 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_543_276 h.sel543 h.sel276

theorem row241492_58689 : p 543 → p 196 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_543_196 h.sel543 h.sel196

theorem row241492_58690 : p 195 → p 544 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_195_544 h.sel195 h.sel544

theorem row241492_58963 : p 541 → p 276 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_541_276 h.sel541 h.sel276

theorem row241492_58967 : p 541 → p 272 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_541_272 h.sel541 h.sel272

theorem row241492_59043 : p 541 → p 194 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_541_194 h.sel541 h.sel194

theorem row241492_59275 : p 539 → p 194 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_539_194 h.sel539 h.sel194

theorem row241492_59276 : p 193 → p 540 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_193_540 h.sel193 h.sel540

theorem row241492_59365 : p 537 → p 458 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_537_458 h.sel537 h.sel458

theorem row241492_59404 : p 413 → p 538 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_413_538 h.sel413 h.sel538

theorem row241492_59577 : p 537 → p 194 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_537_194 h.sel537 h.sel194

theorem row241492_59578 : p 193 → p 538 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_193_538 h.sel193 h.sel538

theorem row241492_59837 : p 535 → p 194 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_535_194 h.sel535 h.sel194

theorem row241492_59838 : p 193 → p 536 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_193_536 h.sel193 h.sel536

theorem row241492_59985 : p 533 → p 354 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_533_354 h.sel533 h.sel354

theorem row241492_59986 : p 353 → p 534 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_353_534 h.sel353 h.sel534

theorem row241492_60029 : p 533 → p 276 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_533_276 h.sel533 h.sel276

theorem row241492_60079 : p 533 → p 194 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_533_194 h.sel533 h.sel194

theorem row241492_60080 : p 193 → p 534 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_193_534 h.sel193 h.sel534

theorem row241492_60110 : p 149 → p 534 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_149_534 h.sel149 h.sel534

theorem row241492_60175 : p 531 → p 194 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_531_194 h.sel531 h.sel194

theorem row241492_60176 : p 193 → p 532 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_193_532 h.sel193 h.sel532

theorem row241492_60241 : p 529 → p 458 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_529_458 h.sel529 h.sel458

theorem row241492_60316 : p 353 → p 530 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_353_530 h.sel353 h.sel530

theorem row241492_60361 : p 529 → p 276 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_529_276 h.sel529 h.sel276

theorem row241492_60362 : p 275 → p 530 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_275_530 h.sel275 h.sel530

theorem row241492_60429 : p 529 → p 194 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_529_194 h.sel529 h.sel194

theorem row241492_60430 : p 193 → p 530 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_193_530 h.sel193 h.sel530

theorem row241492_60515 : p 527 → p 458 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_527_458 h.sel527 h.sel458

theorem row241492_60637 : p 527 → p 276 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_527_276 h.sel527 h.sel276

theorem row241492_60638 : p 275 → p 528 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_275_528 h.sel275 h.sel528

theorem row241492_60705 : p 527 → p 194 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_527_194 h.sel527 h.sel194

theorem row241492_60706 : p 193 → p 528 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_193_528 h.sel193 h.sel528

theorem row241492_61027 : p 525 → p 204 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_525_204 h.sel525 h.sel204

theorem row241492_61271 : p 523 → p 276 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_523_276 h.sel523 h.sel276

theorem row241492_61272 : p 275 → p 524 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_275_524 h.sel275 h.sel524

theorem row241492_61448 : p 413 → p 522 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_413_522 h.sel413 h.sel522

theorem row241492_61827 : p 519 → p 204 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_519_204 h.sel519 h.sel204

theorem row241492_61828 : p 203 → p 520 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_203_520 h.sel203 h.sel520

theorem row241492_61868 : p 149 → p 520 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_149_520 h.sel149 h.sel520

theorem row241492_61932 : p 413 → p 518 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_413_518 h.sel413 h.sel518

theorem row241492_62037 : p 517 → p 204 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_517_204 h.sel517 h.sel204

theorem row241492_62038 : p 203 → p 518 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_203_518 h.sel203 h.sel518

theorem row241492_62348 : p 149 → p 516 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_149_516 h.sel149 h.sel516

theorem row241492_62443 : p 513 → p 204 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_513_204 h.sel513 h.sel204

theorem row241492_62444 : p 203 → p 514 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_203_514 h.sel203 h.sel514

theorem row241492_62606 : p 361 → p 512 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_361_512 h.sel361 h.sel512

theorem row241492_62612 : p 355 → p 512 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_355_512 h.sel355 h.sel512

theorem row241492_62614 : p 353 → p 512 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_353_512 h.sel353 h.sel512

theorem row241492_62749 : p 511 → p 204 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_511_204 h.sel511 h.sel204

theorem row241492_63193 : p 507 → p 454 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_507_454 h.sel507 h.sel454

theorem row241492_63489 : p 505 → p 454 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_505_454 h.sel505 h.sel454

theorem row241492_63777 : p 503 → p 454 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_503_454 h.sel503 h.sel454

theorem row241492_64023 : p 501 → p 454 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_501_454 h.sel501 h.sel454

theorem row241492_64303 : p 499 → p 454 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_499_454 h.sel499 h.sel454

theorem row241492_64531 : p 497 → p 454 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_497_454 h.sel497 h.sel454

theorem row241492_64687 : p 495 → p 454 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_495_454 h.sel495 h.sel454

theorem row241492_68101 : p 353 → p 462 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_353_462 h.sel353 h.sel462

theorem row241492_68102 : p 461 → p 352 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_461_352 h.sel461 h.sel352

theorem row241492_68103 : p 351 → p 462 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_351_462 h.sel351 h.sel462

theorem row241492_68586 : p 429 → p 458 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_429_458 h.sel429 h.sel458

theorem row241492_68590 : p 421 → p 458 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_421_458 h.sel421 h.sel458

theorem row241492_68592 : p 417 → p 458 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_417_458 h.sel417 h.sel458

theorem row241492_68596 : p 409 → p 458 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_409_458 h.sel409 h.sel458

theorem row241492_68602 : p 399 → p 458 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_399_458 h.sel399 h.sel458

theorem row241492_68629 : p 457 → p 352 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_457_352 h.sel457 h.sel352

theorem row241492_68630 : p 351 → p 458 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_351_458 h.sel351 h.sel458

theorem row241492_68666 : p 281 → p 458 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_281_458 h.sel281 h.sel458

theorem row241492_68694 : p 201 → p 458 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_201_458 h.sel201 h.sel458

theorem row241492_68720 : p 155 → p 458 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_155_458 h.sel155 h.sel458

theorem row241492_68726 : p 147 → p 458 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_147_458 h.sel147 h.sel458

theorem row241492_68771 : p 409 → p 456 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_409_456 h.sel409 h.sel456

theorem row241492_68775 : p 403 → p 456 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_403_456 h.sel403 h.sel456

theorem row241492_68779 : p 399 → p 456 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_399_456 h.sel399 h.sel456

theorem row241492_68817 : p 355 → p 456 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_355_456 h.sel355 h.sel456

theorem row241492_68818 : p 455 → p 352 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_455_352 h.sel455 h.sel352

theorem row241492_68819 : p 351 → p 456 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_351_456 h.sel351 h.sel456

theorem row241492_68871 : p 281 → p 456 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_281_456 h.sel281 h.sel456

theorem row241492_68927 : p 201 → p 456 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_201_456 h.sel201 h.sel456

theorem row241492_68961 : p 155 → p 456 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_155_456 h.sel155 h.sel456

theorem row241492_68967 : p 147 → p 456 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_147_456 h.sel147 h.sel456

theorem row241492_69051 : p 453 → p 352 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_453_352 h.sel453 h.sel352

theorem row241492_69052 : p 351 → p 454 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_351_454 h.sel351 h.sel454

theorem row241492_69262 : p 353 → p 452 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_353_452 h.sel353 h.sel452

theorem row241492_69263 : p 451 → p 352 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_451_352 h.sel451 h.sel352

theorem row241492_69264 : p 351 → p 452 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_351_452 h.sel351 h.sel452

theorem row241492_69374 : p 409 → p 450 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_409_450 h.sel409 h.sel450

theorem row241492_69392 : p 355 → p 450 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_355_450 h.sel355 h.sel450

theorem row241492_69393 : p 449 → p 352 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_449_352 h.sel449 h.sel352

theorem row241492_69394 : p 351 → p 450 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_351_450 h.sel351 h.sel450

theorem row241492_69406 : p 281 → p 450 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_281_450 h.sel281 h.sel450

theorem row241492_69434 : p 155 → p 450 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_155_450 h.sel155 h.sel450

theorem row241492_69438 : p 147 → p 450 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_147_450 h.sel147 h.sel450

theorem row241492_69484 : p 355 → p 448 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_355_448 h.sel355 h.sel448

theorem row241492_69486 : p 353 → p 448 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_353_448 h.sel353 h.sel448

theorem row241492_69487 : p 447 → p 352 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_447_352 h.sel447 h.sel352

theorem row241492_69488 : p 351 → p 448 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_351_448 h.sel351 h.sel448

theorem row241492_71273 : p 429 → p 272 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_429_272 h.sel429 h.sel272

theorem row241492_71532 : p 427 → p 272 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_427_272 h.sel427 h.sel272

theorem row241492_71604 : p 427 → p 192 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_427_192 h.sel427 h.sel192

theorem row241492_71847 : p 425 → p 192 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_425_192 h.sel425 h.sel192

theorem row241492_72041 : p 421 → p 272 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_421_272 h.sel421 h.sel272

theorem row241492_72167 : p 419 → p 362 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_419_362 h.sel419 h.sel362

theorem row241492_72175 : p 419 → p 354 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_419_354 h.sel419 h.sel354

theorem row241492_72225 : p 419 → p 272 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_419_272 h.sel419 h.sel272

theorem row241492_72425 : p 417 → p 272 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_417_272 h.sel417 h.sel272

theorem row241492_72545 : p 415 → p 362 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_415_362 h.sel415 h.sel362

theorem row241492_72553 : p 415 → p 354 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_415_354 h.sel415 h.sel354

theorem row241492_72593 : p 415 → p 272 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_415_272 h.sel415 h.sel272

theorem row241492_72737 : p 361 → p 414 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_361_414 h.sel361 h.sel414

theorem row241492_72743 : p 355 → p 414 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_355_414 h.sel355 h.sel414

theorem row241492_72745 : p 353 → p 414 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_353_414 h.sel353 h.sel414

theorem row241492_72808 : p 413 → p 276 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_413_276 h.sel413 h.sel276

theorem row241492_72864 : p 413 → p 204 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_413_204 h.sel413 h.sel204

theorem row241492_73073 : p 411 → p 276 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_411_276 h.sel411 h.sel276

theorem row241492_73145 : p 411 → p 204 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_411_204 h.sel411 h.sel204

theorem row241492_73271 : p 361 → p 410 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_361_410 h.sel361 h.sel410

theorem row241492_73277 : p 355 → p 410 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_355_410 h.sel355 h.sel410

theorem row241492_73279 : p 353 → p 410 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_353_410 h.sel353 h.sel410

theorem row241492_73352 : p 409 → p 280 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_409_280 h.sel409 h.sel280

theorem row241492_73356 : p 409 → p 276 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_409_276 h.sel409 h.sel276

theorem row241492_73428 : p 409 → p 204 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_409_204 h.sel409 h.sel204

theorem row241492_73566 : p 407 → p 276 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_407_276 h.sel407 h.sel276

theorem row241492_73610 : p 407 → p 204 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_407_204 h.sel407 h.sel204

theorem row241492_73611 : p 203 → p 408 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_203_408 h.sel203 h.sel408

theorem row241492_73706 : p 405 → p 204 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_405_204 h.sel405 h.sel204

theorem row241492_73707 : p 203 → p 406 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_203_406 h.sel203 h.sel406

theorem row241492_73816 : p 403 → p 280 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_403_280 h.sel403 h.sel280

theorem row241492_73858 : p 403 → p 204 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_403_204 h.sel403 h.sel204

theorem row241492_73859 : p 203 → p 404 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_203_404 h.sel203 h.sel404

theorem row241492_73946 : p 361 → p 402 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_361_402 h.sel361 h.sel402

theorem row241492_73952 : p 353 → p 402 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_353_402 h.sel353 h.sel402

theorem row241492_74023 : p 401 → p 276 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_401_276 h.sel401 h.sel276

theorem row241492_74085 : p 401 → p 204 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_401_204 h.sel401 h.sel204

theorem row241492_74231 : p 399 → p 280 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_399_280 h.sel399 h.sel280

theorem row241492_74285 : p 399 → p 204 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_399_204 h.sel399 h.sel204

theorem row241492_74286 : p 203 → p 400 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_203_400 h.sel203 h.sel400

theorem row241492_77209 : p 365 → p 286 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_365_286 h.sel365 h.sel286

theorem row241492_77440 : p 363 → p 286 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_363_286 h.sel363 h.sel286

theorem row241492_77534 : p 363 → p 192 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_363_192 h.sel363 h.sel192

theorem row241492_77634 : p 361 → p 286 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_361_286 h.sel361 h.sel286

theorem row241492_77640 : p 361 → p 274 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_361_274 h.sel361 h.sel274

theorem row241492_77672 : p 361 → p 206 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_361_206 h.sel361 h.sel206

theorem row241492_77680 : p 361 → p 198 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_361_198 h.sel361 h.sel198

theorem row241492_77718 : p 355 → p 360 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_355_360 h.sel355 h.sel360

theorem row241492_77777 : p 359 → p 286 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_359_286 h.sel359 h.sel286

theorem row241492_77907 : p 355 → p 358 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_355_358 h.sel355 h.sel358

theorem row241492_77976 : p 357 → p 286 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_357_286 h.sel357 h.sel286

theorem row241492_78070 : p 357 → p 192 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_357_192 h.sel357 h.sel192

theorem row241492_78172 : p 355 → p 286 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_355_286 h.sel355 h.sel286

theorem row241492_78176 : p 355 → p 282 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_355_282 h.sel355 h.sel282

theorem row241492_78178 : p 355 → p 280 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_355_280 h.sel355 h.sel280

theorem row241492_78180 : p 355 → p 274 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_355_274 h.sel355 h.sel274

theorem row241492_78222 : p 355 → p 206 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_355_206 h.sel355 h.sel206

theorem row241492_78224 : p 355 → p 204 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_355_204 h.sel355 h.sel204

theorem row241492_78228 : p 355 → p 198 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_355_198 h.sel355 h.sel198

theorem row241492_78302 : p 353 → p 286 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_353_286 h.sel353 h.sel286

theorem row241492_78306 : p 353 → p 282 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_353_282 h.sel353 h.sel282

theorem row241492_78308 : p 353 → p 274 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_353_274 h.sel353 h.sel274

theorem row241492_78338 : p 353 → p 206 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_353_206 h.sel353 h.sel206

theorem row241492_78342 : p 353 → p 198 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_353_198 h.sel353 h.sel198

theorem row241492_78410 : p 351 → p 286 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_351_286 h.sel351 h.sel286

theorem row241492_82633 : p 285 → p 276 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_285_276 h.sel285 h.sel276

theorem row241492_82637 : p 285 → p 272 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_285_272 h.sel285 h.sel272

theorem row241492_82701 : p 285 → p 202 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_285_202 h.sel285 h.sel202

theorem row241492_82854 : p 283 → p 202 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_283_202 h.sel283 h.sel202

theorem row241492_82935 : p 281 → p 276 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_281_276 h.sel281 h.sel276

theorem row241492_82939 : p 281 → p 272 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_281_272 h.sel281 h.sel272

theorem row241492_83009 : p 281 → p 202 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_281_202 h.sel281 h.sel202

theorem row241492_83117 : p 279 → p 202 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_279_202 h.sel279 h.sel202

theorem row241492_83118 : p 201 → p 280 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_201_280 h.sel201 h.sel280

theorem row241492_83144 : p 155 → p 280 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_155_280 h.sel155 h.sel280

theorem row241492_83150 : p 147 → p 280 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_147_280 h.sel147 h.sel280

theorem row241492_83187 : p 277 → p 202 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_277_202 h.sel277 h.sel202

theorem row241492_83188 : p 201 → p 278 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_201_278 h.sel201 h.sel278

theorem row241492_83190 : p 199 → p 278 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_199_278 h.sel199 h.sel278

theorem row241492_83192 : p 197 → p 278 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_197_278 h.sel197 h.sel278

theorem row241492_83194 : p 193 → p 278 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_193_278 h.sel193 h.sel278

theorem row241492_83262 : p 205 → p 276 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_205_276 h.sel205 h.sel276

theorem row241492_83264 : p 203 → p 276 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_203_276 h.sel203 h.sel276

theorem row241492_83265 : p 275 → p 202 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_275_202 h.sel275 h.sel202

theorem row241492_83266 : p 201 → p 276 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_201_276 h.sel201 h.sel276

theorem row241492_83268 : p 199 → p 276 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_199_276 h.sel199 h.sel276

theorem row241492_83270 : p 197 → p 276 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_197_276 h.sel197 h.sel276

theorem row241492_83272 : p 193 → p 276 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_193_276 h.sel193 h.sel276

theorem row241492_83382 : p 273 → p 202 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_273_202 h.sel273 h.sel202

theorem row241492_83492 : p 271 → p 202 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_271_202 h.sel271 h.sel202

theorem row241492_86035 : p 157 → p 206 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_157_206 h.sel157 h.sel206

theorem row241492_86037 : p 155 → p 206 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_155_206 h.sel155 h.sel206

theorem row241492_86043 : p 149 → p 206 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_149_206 h.sel149 h.sel206

theorem row241492_86045 : p 147 → p 206 → False :=
  forbid h.crit h.sep h.cut h.graph cert241492_147_206 h.sel147 h.sel206

#print axioms row241492_86045
end

structure Inputs241493 (G : Graph) {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T)
    (A B : Finset (Fin G.n)) (p : Nat → Prop) : Prop extends Setup G t A B 241493 where
  sel130 : p 130 → ∃ r : Selection G t B A (decode 100), r.I = decode 27
  sel132 : p 132 → ∃ r : Selection G t B A (decode 100), r.I = decode 25
  sel134 : p 134 → ∃ r : Selection G t B A (decode 100), r.I = decode 19
  sel136 : p 136 → ∃ r : Selection G t B A (decode 100), r.I = decode 17
  sel138 : p 138 → ∃ r : Selection G t B A (decode 100), r.I = decode 11
  sel140 : p 140 → ∃ r : Selection G t B A (decode 100), r.I = decode 9
  sel142 : p 142 → ∃ r : Selection G t B A (decode 100), r.I = decode 3
  sel144 : p 144 → ∃ r : Selection G t B A (decode 100), r.I = decode 1
  sel433 : p 433 → ∃ r : Selection G t A B (decode 7), r.I = decode 120
  sel435 : p 435 → ∃ r : Selection G t A B (decode 7), r.I = decode 104
  sel437 : p 437 → ∃ r : Selection G t A B (decode 7), r.I = decode 88
  sel439 : p 439 → ∃ r : Selection G t A B (decode 7), r.I = decode 72
  sel441 : p 441 → ∃ r : Selection G t A B (decode 7), r.I = decode 56
  sel443 : p 443 → ∃ r : Selection G t A B (decode 7), r.I = decode 40
  sel445 : p 445 → ∃ r : Selection G t A B (decode 7), r.I = decode 24
  sel447 : p 447 → ∃ r : Selection G t A B (decode 7), r.I = decode 8

section
variable (h : Inputs241493 G t A B p)
include h

theorem row241493_37366 : p 447 → p 144 → False :=
  forbid h.crit h.sep h.cut h.graph cert241493_447_144 h.sel447 h.sel144

theorem row241493_37368 : p 447 → p 142 → False :=
  forbid h.crit h.sep h.cut h.graph cert241493_447_142 h.sel447 h.sel142

theorem row241493_37370 : p 447 → p 140 → False :=
  forbid h.crit h.sep h.cut h.graph cert241493_447_140 h.sel447 h.sel140

theorem row241493_37372 : p 447 → p 138 → False :=
  forbid h.crit h.sep h.cut h.graph cert241493_447_138 h.sel447 h.sel138

theorem row241493_37374 : p 447 → p 136 → False :=
  forbid h.crit h.sep h.cut h.graph cert241493_447_136 h.sel447 h.sel136

theorem row241493_37376 : p 447 → p 134 → False :=
  forbid h.crit h.sep h.cut h.graph cert241493_447_134 h.sel447 h.sel134

theorem row241493_37378 : p 447 → p 132 → False :=
  forbid h.crit h.sep h.cut h.graph cert241493_447_132 h.sel447 h.sel132

theorem row241493_37380 : p 447 → p 130 → False :=
  forbid h.crit h.sep h.cut h.graph cert241493_447_130 h.sel447 h.sel130

theorem row241493_37604 : p 445 → p 144 → False :=
  forbid h.crit h.sep h.cut h.graph cert241493_445_144 h.sel445 h.sel144

theorem row241493_37606 : p 445 → p 142 → False :=
  forbid h.crit h.sep h.cut h.graph cert241493_445_142 h.sel445 h.sel142

theorem row241493_37608 : p 445 → p 140 → False :=
  forbid h.crit h.sep h.cut h.graph cert241493_445_140 h.sel445 h.sel140

theorem row241493_37610 : p 445 → p 138 → False :=
  forbid h.crit h.sep h.cut h.graph cert241493_445_138 h.sel445 h.sel138

theorem row241493_37612 : p 445 → p 136 → False :=
  forbid h.crit h.sep h.cut h.graph cert241493_445_136 h.sel445 h.sel136

theorem row241493_37614 : p 445 → p 134 → False :=
  forbid h.crit h.sep h.cut h.graph cert241493_445_134 h.sel445 h.sel134

theorem row241493_37616 : p 445 → p 132 → False :=
  forbid h.crit h.sep h.cut h.graph cert241493_445_132 h.sel445 h.sel132

theorem row241493_37618 : p 445 → p 130 → False :=
  forbid h.crit h.sep h.cut h.graph cert241493_445_130 h.sel445 h.sel130

theorem row241493_37838 : p 443 → p 144 → False :=
  forbid h.crit h.sep h.cut h.graph cert241493_443_144 h.sel443 h.sel144

theorem row241493_37840 : p 443 → p 142 → False :=
  forbid h.crit h.sep h.cut h.graph cert241493_443_142 h.sel443 h.sel142

theorem row241493_37842 : p 443 → p 140 → False :=
  forbid h.crit h.sep h.cut h.graph cert241493_443_140 h.sel443 h.sel140

theorem row241493_37844 : p 443 → p 138 → False :=
  forbid h.crit h.sep h.cut h.graph cert241493_443_138 h.sel443 h.sel138

theorem row241493_37846 : p 443 → p 136 → False :=
  forbid h.crit h.sep h.cut h.graph cert241493_443_136 h.sel443 h.sel136

theorem row241493_37848 : p 443 → p 134 → False :=
  forbid h.crit h.sep h.cut h.graph cert241493_443_134 h.sel443 h.sel134

theorem row241493_37850 : p 443 → p 132 → False :=
  forbid h.crit h.sep h.cut h.graph cert241493_443_132 h.sel443 h.sel132

theorem row241493_37852 : p 443 → p 130 → False :=
  forbid h.crit h.sep h.cut h.graph cert241493_443_130 h.sel443 h.sel130

theorem row241493_37976 : p 441 → p 144 → False :=
  forbid h.crit h.sep h.cut h.graph cert241493_441_144 h.sel441 h.sel144

theorem row241493_37978 : p 441 → p 142 → False :=
  forbid h.crit h.sep h.cut h.graph cert241493_441_142 h.sel441 h.sel142

theorem row241493_37980 : p 441 → p 140 → False :=
  forbid h.crit h.sep h.cut h.graph cert241493_441_140 h.sel441 h.sel140

theorem row241493_37982 : p 441 → p 138 → False :=
  forbid h.crit h.sep h.cut h.graph cert241493_441_138 h.sel441 h.sel138

theorem row241493_37984 : p 441 → p 136 → False :=
  forbid h.crit h.sep h.cut h.graph cert241493_441_136 h.sel441 h.sel136

theorem row241493_37986 : p 441 → p 134 → False :=
  forbid h.crit h.sep h.cut h.graph cert241493_441_134 h.sel441 h.sel134

theorem row241493_37988 : p 441 → p 132 → False :=
  forbid h.crit h.sep h.cut h.graph cert241493_441_132 h.sel441 h.sel132

theorem row241493_37990 : p 441 → p 130 → False :=
  forbid h.crit h.sep h.cut h.graph cert241493_441_130 h.sel441 h.sel130

theorem row241493_38282 : p 439 → p 144 → False :=
  forbid h.crit h.sep h.cut h.graph cert241493_439_144 h.sel439 h.sel144

theorem row241493_38284 : p 439 → p 142 → False :=
  forbid h.crit h.sep h.cut h.graph cert241493_439_142 h.sel439 h.sel142

theorem row241493_38286 : p 439 → p 140 → False :=
  forbid h.crit h.sep h.cut h.graph cert241493_439_140 h.sel439 h.sel140

theorem row241493_38288 : p 439 → p 138 → False :=
  forbid h.crit h.sep h.cut h.graph cert241493_439_138 h.sel439 h.sel138

theorem row241493_38290 : p 439 → p 136 → False :=
  forbid h.crit h.sep h.cut h.graph cert241493_439_136 h.sel439 h.sel136

theorem row241493_38292 : p 439 → p 134 → False :=
  forbid h.crit h.sep h.cut h.graph cert241493_439_134 h.sel439 h.sel134

theorem row241493_38294 : p 439 → p 132 → False :=
  forbid h.crit h.sep h.cut h.graph cert241493_439_132 h.sel439 h.sel132

theorem row241493_38296 : p 439 → p 130 → False :=
  forbid h.crit h.sep h.cut h.graph cert241493_439_130 h.sel439 h.sel130

theorem row241493_38590 : p 437 → p 144 → False :=
  forbid h.crit h.sep h.cut h.graph cert241493_437_144 h.sel437 h.sel144

theorem row241493_38592 : p 437 → p 142 → False :=
  forbid h.crit h.sep h.cut h.graph cert241493_437_142 h.sel437 h.sel142

theorem row241493_38594 : p 437 → p 140 → False :=
  forbid h.crit h.sep h.cut h.graph cert241493_437_140 h.sel437 h.sel140

theorem row241493_38596 : p 437 → p 138 → False :=
  forbid h.crit h.sep h.cut h.graph cert241493_437_138 h.sel437 h.sel138

theorem row241493_38598 : p 437 → p 136 → False :=
  forbid h.crit h.sep h.cut h.graph cert241493_437_136 h.sel437 h.sel136

theorem row241493_38600 : p 437 → p 134 → False :=
  forbid h.crit h.sep h.cut h.graph cert241493_437_134 h.sel437 h.sel134

theorem row241493_38602 : p 437 → p 132 → False :=
  forbid h.crit h.sep h.cut h.graph cert241493_437_132 h.sel437 h.sel132

theorem row241493_38604 : p 437 → p 130 → False :=
  forbid h.crit h.sep h.cut h.graph cert241493_437_130 h.sel437 h.sel130

theorem row241493_38810 : p 435 → p 144 → False :=
  forbid h.crit h.sep h.cut h.graph cert241493_435_144 h.sel435 h.sel144

theorem row241493_38812 : p 435 → p 142 → False :=
  forbid h.crit h.sep h.cut h.graph cert241493_435_142 h.sel435 h.sel142

theorem row241493_38814 : p 435 → p 140 → False :=
  forbid h.crit h.sep h.cut h.graph cert241493_435_140 h.sel435 h.sel140

theorem row241493_38816 : p 435 → p 138 → False :=
  forbid h.crit h.sep h.cut h.graph cert241493_435_138 h.sel435 h.sel138

theorem row241493_38818 : p 435 → p 136 → False :=
  forbid h.crit h.sep h.cut h.graph cert241493_435_136 h.sel435 h.sel136

theorem row241493_38820 : p 435 → p 134 → False :=
  forbid h.crit h.sep h.cut h.graph cert241493_435_134 h.sel435 h.sel134

theorem row241493_38822 : p 435 → p 132 → False :=
  forbid h.crit h.sep h.cut h.graph cert241493_435_132 h.sel435 h.sel132

theorem row241493_38824 : p 435 → p 130 → False :=
  forbid h.crit h.sep h.cut h.graph cert241493_435_130 h.sel435 h.sel130

theorem row241493_39020 : p 433 → p 144 → False :=
  forbid h.crit h.sep h.cut h.graph cert241493_433_144 h.sel433 h.sel144

theorem row241493_39022 : p 433 → p 142 → False :=
  forbid h.crit h.sep h.cut h.graph cert241493_433_142 h.sel433 h.sel142

theorem row241493_39024 : p 433 → p 140 → False :=
  forbid h.crit h.sep h.cut h.graph cert241493_433_140 h.sel433 h.sel140

theorem row241493_39026 : p 433 → p 138 → False :=
  forbid h.crit h.sep h.cut h.graph cert241493_433_138 h.sel433 h.sel138

theorem row241493_39028 : p 433 → p 136 → False :=
  forbid h.crit h.sep h.cut h.graph cert241493_433_136 h.sel433 h.sel136

theorem row241493_39030 : p 433 → p 134 → False :=
  forbid h.crit h.sep h.cut h.graph cert241493_433_134 h.sel433 h.sel134

theorem row241493_39032 : p 433 → p 132 → False :=
  forbid h.crit h.sep h.cut h.graph cert241493_433_132 h.sel433 h.sel132

theorem row241493_39034 : p 433 → p 130 → False :=
  forbid h.crit h.sep h.cut h.graph cert241493_433_130 h.sel433 h.sel130

#print axioms row241493_39034
end

structure Inputs241634 (G : Graph) {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T)
    (A B : Finset (Fin G.n)) (p : Nat → Prop) : Prop extends Setup G t A B 241634 where
  sel105 : p 105 → ∃ r : Selection G t A B (decode 112), r.I = decode 15
  sel107 : p 107 → ∃ r : Selection G t A B (decode 112), r.I = decode 13
  sel109 : p 109 → ∃ r : Selection G t A B (decode 112), r.I = decode 11
  sel111 : p 111 → ∃ r : Selection G t A B (decode 112), r.I = decode 9
  sel113 : p 113 → ∃ r : Selection G t A B (decode 112), r.I = decode 7
  sel115 : p 115 → ∃ r : Selection G t A B (decode 112), r.I = decode 5
  sel117 : p 117 → ∃ r : Selection G t A B (decode 112), r.I = decode 3
  sel119 : p 119 → ∃ r : Selection G t A B (decode 112), r.I = decode 1
  sel121 : p 121 → ∃ r : Selection G t A B (decode 100), r.I = decode 27
  sel122 : p 122 → ∃ r : Selection G t B A (decode 100), r.I = decode 27
  sel123 : p 123 → ∃ r : Selection G t A B (decode 100), r.I = decode 25
  sel124 : p 124 → ∃ r : Selection G t B A (decode 100), r.I = decode 25
  sel125 : p 125 → ∃ r : Selection G t A B (decode 100), r.I = decode 19
  sel126 : p 126 → ∃ r : Selection G t B A (decode 100), r.I = decode 19
  sel127 : p 127 → ∃ r : Selection G t A B (decode 100), r.I = decode 17
  sel128 : p 128 → ∃ r : Selection G t B A (decode 100), r.I = decode 17
  sel130 : p 130 → ∃ r : Selection G t B A (decode 100), r.I = decode 11
  sel131 : p 131 → ∃ r : Selection G t A B (decode 100), r.I = decode 9
  sel132 : p 132 → ∃ r : Selection G t B A (decode 100), r.I = decode 9
  sel133 : p 133 → ∃ r : Selection G t A B (decode 100), r.I = decode 3
  sel134 : p 134 → ∃ r : Selection G t B A (decode 100), r.I = decode 3
  sel135 : p 135 → ∃ r : Selection G t A B (decode 100), r.I = decode 1
  sel136 : p 136 → ∃ r : Selection G t B A (decode 100), r.I = decode 1
  sel234 : p 234 → ∃ r : Selection G t B A (decode 70), r.I = decode 57
  sel236 : p 236 → ∃ r : Selection G t B A (decode 70), r.I = decode 49
  sel238 : p 238 → ∃ r : Selection G t B A (decode 70), r.I = decode 41
  sel240 : p 240 → ∃ r : Selection G t B A (decode 70), r.I = decode 33
  sel242 : p 242 → ∃ r : Selection G t B A (decode 70), r.I = decode 25
  sel244 : p 244 → ∃ r : Selection G t B A (decode 70), r.I = decode 17
  sel246 : p 246 → ∃ r : Selection G t B A (decode 70), r.I = decode 9
  sel248 : p 248 → ∃ r : Selection G t B A (decode 70), r.I = decode 1
  sel442 : p 442 → ∃ r : Selection G t B A (decode 14), r.I = decode 113
  sel444 : p 444 → ∃ r : Selection G t B A (decode 14), r.I = decode 97
  sel446 : p 446 → ∃ r : Selection G t B A (decode 14), r.I = decode 81
  sel448 : p 448 → ∃ r : Selection G t B A (decode 14), r.I = decode 65
  sel450 : p 450 → ∃ r : Selection G t B A (decode 14), r.I = decode 49
  sel452 : p 452 → ∃ r : Selection G t B A (decode 14), r.I = decode 33
  sel454 : p 454 → ∃ r : Selection G t B A (decode 14), r.I = decode 17
  sel456 : p 456 → ∃ r : Selection G t B A (decode 14), r.I = decode 1
  sel457 : p 457 → ∃ r : Selection G t A B (decode 13), r.I = decode 114
  sel459 : p 459 → ∃ r : Selection G t A B (decode 13), r.I = decode 98
  sel460 : p 460 → ∃ r : Selection G t B A (decode 13), r.I = decode 98
  sel461 : p 461 → ∃ r : Selection G t A B (decode 13), r.I = decode 82
  sel462 : p 462 → ∃ r : Selection G t B A (decode 13), r.I = decode 82
  sel463 : p 463 → ∃ r : Selection G t A B (decode 13), r.I = decode 66
  sel464 : p 464 → ∃ r : Selection G t B A (decode 13), r.I = decode 66
  sel465 : p 465 → ∃ r : Selection G t A B (decode 13), r.I = decode 50
  sel466 : p 466 → ∃ r : Selection G t B A (decode 13), r.I = decode 50
  sel467 : p 467 → ∃ r : Selection G t A B (decode 13), r.I = decode 34
  sel468 : p 468 → ∃ r : Selection G t B A (decode 13), r.I = decode 34
  sel469 : p 469 → ∃ r : Selection G t A B (decode 13), r.I = decode 18
  sel470 : p 470 → ∃ r : Selection G t B A (decode 13), r.I = decode 18
  sel471 : p 471 → ∃ r : Selection G t A B (decode 13), r.I = decode 2
  sel472 : p 472 → ∃ r : Selection G t B A (decode 13), r.I = decode 2
  sel489 : p 489 → ∃ r : Selection G t A B (decode 7), r.I = decode 120
  sel490 : p 490 → ∃ r : Selection G t B A (decode 7), r.I = decode 120
  sel491 : p 491 → ∃ r : Selection G t A B (decode 7), r.I = decode 104
  sel492 : p 492 → ∃ r : Selection G t B A (decode 7), r.I = decode 104
  sel493 : p 493 → ∃ r : Selection G t A B (decode 7), r.I = decode 88
  sel494 : p 494 → ∃ r : Selection G t B A (decode 7), r.I = decode 88
  sel495 : p 495 → ∃ r : Selection G t A B (decode 7), r.I = decode 72
  sel496 : p 496 → ∃ r : Selection G t B A (decode 7), r.I = decode 72
  sel497 : p 497 → ∃ r : Selection G t A B (decode 7), r.I = decode 56
  sel498 : p 498 → ∃ r : Selection G t B A (decode 7), r.I = decode 56
  sel499 : p 499 → ∃ r : Selection G t A B (decode 7), r.I = decode 40
  sel500 : p 500 → ∃ r : Selection G t B A (decode 7), r.I = decode 40
  sel501 : p 501 → ∃ r : Selection G t A B (decode 7), r.I = decode 24
  sel502 : p 502 → ∃ r : Selection G t B A (decode 7), r.I = decode 24
  sel503 : p 503 → ∃ r : Selection G t A B (decode 7), r.I = decode 8
  sel504 : p 504 → ∃ r : Selection G t B A (decode 7), r.I = decode 8

section
variable (h : Inputs241634 G t A B p)
include h

theorem row241634_44385 : p 503 → p 460 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_503_460 h.sel503 h.sel460

theorem row241634_44730 : p 115 → p 504 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_115_504 h.sel115 h.sel504

theorem row241634_44732 : p 113 → p 504 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_113_504 h.sel113 h.sel504

theorem row241634_44734 : p 111 → p 504 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_111_504 h.sel111 h.sel504

theorem row241634_44773 : p 501 → p 450 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_501_450 h.sel501 h.sel450

theorem row241634_45030 : p 115 → p 502 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_115_502 h.sel115 h.sel502

theorem row241634_45032 : p 113 → p 502 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_113_502 h.sel113 h.sel502

theorem row241634_45034 : p 111 → p 502 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_111_502 h.sel111 h.sel502

theorem row241634_45036 : p 109 → p 502 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_109_502 h.sel109 h.sel502

theorem row241634_45040 : p 105 → p 502 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_105_502 h.sel105 h.sel502

theorem row241634_45077 : p 499 → p 450 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_499_450 h.sel499 h.sel450

theorem row241634_45308 : p 115 → p 500 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_115_500 h.sel115 h.sel500

theorem row241634_45310 : p 113 → p 500 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_113_500 h.sel113 h.sel500

theorem row241634_45312 : p 111 → p 500 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_111_500 h.sel111 h.sel500

theorem row241634_45314 : p 109 → p 500 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_109_500 h.sel109 h.sel500

theorem row241634_45316 : p 105 → p 500 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_105_500 h.sel105 h.sel500

theorem row241634_45343 : p 497 → p 450 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_497_450 h.sel497 h.sel450

theorem row241634_45546 : p 115 → p 498 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_115_498 h.sel115 h.sel498

theorem row241634_45548 : p 113 → p 498 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_113_498 h.sel113 h.sel498

theorem row241634_45550 : p 111 → p 498 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_111_498 h.sel111 h.sel498

theorem row241634_45552 : p 109 → p 498 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_109_498 h.sel109 h.sel498

theorem row241634_45554 : p 105 → p 498 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_105_498 h.sel105 h.sel498

theorem row241634_45590 : p 495 → p 460 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_495_460 h.sel495 h.sel460

theorem row241634_45935 : p 115 → p 496 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_115_496 h.sel115 h.sel496

theorem row241634_45937 : p 113 → p 496 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_113_496 h.sel113 h.sel496

theorem row241634_45939 : p 111 → p 496 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_111_496 h.sel111 h.sel496

theorem row241634_45941 : p 109 → p 496 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_109_496 h.sel109 h.sel496

theorem row241634_45945 : p 105 → p 496 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_105_496 h.sel105 h.sel496

theorem row241634_45979 : p 493 → p 460 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_493_460 h.sel493 h.sel460

theorem row241634_46324 : p 115 → p 494 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_115_494 h.sel115 h.sel494

theorem row241634_46326 : p 113 → p 494 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_113_494 h.sel113 h.sel494

theorem row241634_46328 : p 111 → p 494 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_111_494 h.sel111 h.sel494

theorem row241634_46330 : p 109 → p 494 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_109_494 h.sel109 h.sel494

theorem row241634_46334 : p 105 → p 494 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_105_494 h.sel105 h.sel494

theorem row241634_46359 : p 491 → p 450 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_491_450 h.sel491 h.sel450

theorem row241634_46624 : p 115 → p 492 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_115_492 h.sel115 h.sel492

theorem row241634_46626 : p 113 → p 492 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_113_492 h.sel113 h.sel492

theorem row241634_46628 : p 111 → p 492 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_111_492 h.sel111 h.sel492

theorem row241634_46630 : p 109 → p 492 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_109_492 h.sel109 h.sel492

theorem row241634_46634 : p 105 → p 492 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_105_492 h.sel105 h.sel492

theorem row241634_46664 : p 489 → p 460 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_489_460 h.sel489 h.sel460

theorem row241634_47009 : p 115 → p 490 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_115_490 h.sel115 h.sel490

theorem row241634_47011 : p 113 → p 490 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_113_490 h.sel113 h.sel490

theorem row241634_47013 : p 111 → p 490 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_111_490 h.sel111 h.sel490

theorem row241634_47015 : p 109 → p 490 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_109_490 h.sel109 h.sel490

theorem row241634_47019 : p 105 → p 490 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_105_490 h.sel105 h.sel490

theorem row241634_49817 : p 471 → p 238 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_471_238 h.sel471 h.sel238

theorem row241634_49948 : p 107 → p 472 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_107_472 h.sel107 h.sel472

theorem row241634_50141 : p 469 → p 238 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_469_238 h.sel469 h.sel238

theorem row241634_50260 : p 107 → p 470 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_107_470 h.sel107 h.sel470

theorem row241634_50492 : p 467 → p 238 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_467_238 h.sel467 h.sel238

theorem row241634_50623 : p 107 → p 468 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_107_468 h.sel107 h.sel468

theorem row241634_50853 : p 465 → p 238 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_465_238 h.sel465 h.sel238

theorem row241634_50984 : p 107 → p 466 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_107_466 h.sel107 h.sel466

theorem row241634_51212 : p 463 → p 238 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_463_238 h.sel463 h.sel238

theorem row241634_51343 : p 107 → p 464 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_107_464 h.sel107 h.sel464

theorem row241634_51547 : p 461 → p 238 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_461_238 h.sel461 h.sel238

theorem row241634_51662 : p 107 → p 462 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_107_462 h.sel107 h.sel462

theorem row241634_51869 : p 459 → p 136 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_459_136 h.sel459 h.sel136

theorem row241634_52113 : p 457 → p 136 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_457_136 h.sel457 h.sel136

theorem row241634_52475 : p 119 → p 456 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_119_456 h.sel119 h.sel456

theorem row241634_52487 : p 107 → p 456 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_107_456 h.sel107 h.sel456

theorem row241634_52771 : p 119 → p 454 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_119_454 h.sel119 h.sel454

theorem row241634_52783 : p 107 → p 454 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_107_454 h.sel107 h.sel454

theorem row241634_53118 : p 119 → p 452 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_119_452 h.sel119 h.sel452

theorem row241634_53130 : p 107 → p 452 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_107_452 h.sel107 h.sel452

theorem row241634_53411 : p 135 → p 450 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_135_450 h.sel135 h.sel450

theorem row241634_53413 : p 133 → p 450 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_133_450 h.sel133 h.sel450

theorem row241634_53415 : p 131 → p 450 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_131_450 h.sel131 h.sel450

theorem row241634_53419 : p 127 → p 450 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_127_450 h.sel127 h.sel450

theorem row241634_53421 : p 125 → p 450 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_125_450 h.sel125 h.sel450

theorem row241634_53423 : p 123 → p 450 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_123_450 h.sel123 h.sel450

theorem row241634_53425 : p 121 → p 450 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_121_450 h.sel121 h.sel450

theorem row241634_53427 : p 119 → p 450 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_119_450 h.sel119 h.sel450

theorem row241634_53766 : p 119 → p 448 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_119_448 h.sel119 h.sel448

theorem row241634_53778 : p 107 → p 448 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_107_448 h.sel107 h.sel448

theorem row241634_54107 : p 119 → p 446 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_119_446 h.sel119 h.sel446

theorem row241634_54119 : p 107 → p 446 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_107_446 h.sel107 h.sel446

theorem row241634_54371 : p 119 → p 444 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_119_444 h.sel119 h.sel444

theorem row241634_54381 : p 107 → p 444 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_107_444 h.sel107 h.sel444

theorem row241634_54706 : p 119 → p 442 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_119_442 h.sel119 h.sel442

theorem row241634_54718 : p 107 → p 442 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_107_442 h.sel107 h.sel442

theorem row241634_74720 : p 117 → p 248 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_117_248 h.sel117 h.sel248

theorem row241634_74861 : p 117 → p 246 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_117_246 h.sel117 h.sel246

theorem row241634_74984 : p 117 → p 244 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_117_244 h.sel117 h.sel244

theorem row241634_75117 : p 117 → p 242 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_117_242 h.sel117 h.sel242

theorem row241634_75252 : p 117 → p 240 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_117_240 h.sel117 h.sel240

theorem row241634_75492 : p 117 → p 236 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_117_236 h.sel117 h.sel236

theorem row241634_75612 : p 117 → p 234 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_117_234 h.sel117 h.sel234

theorem row241634_79073 : p 117 → p 134 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_117_134 h.sel117 h.sel134

theorem row241634_79100 : p 117 → p 132 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_117_132 h.sel117 h.sel132

theorem row241634_79125 : p 117 → p 130 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_117_130 h.sel117 h.sel130

theorem row241634_79145 : p 117 → p 128 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_117_128 h.sel117 h.sel128

theorem row241634_79162 : p 117 → p 126 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_117_126 h.sel117 h.sel126

theorem row241634_79177 : p 117 → p 124 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_117_124 h.sel117 h.sel124

theorem row241634_79194 : p 117 → p 122 → False :=
  forbid h.crit h.sep h.cut h.graph cert241634_117_122 h.sel117 h.sel122

#print axioms row241634_79194
end

end Section6Pilot.Joint.Rows
