import Section6Pilot.SlotCheckFast
import Section6Pilot.IndexBasic241638
namespace Section6Pilot.Attach241638
open C21 C21.Graph Finset Section6Pilot.Hub Section6Pilot.Route Section6Pilot.Joint
open Family Section6Pilot.Membership IndexBasic IndexBasic.Mask241638 SlotCheck SlotCheckFast
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
def raw : List Raw := [[11, 36, 80], [11, 36, 16, 64], [11, 4, 112], [11, 4, 48, 64], [11, 4, 80, 32], [11, 4, 16, 96], [11, 4, 16, 32, 64], [3, 36, 72, 16], [3, 36, 8, 80], [3, 36, 8, 16, 64], [3, 4, 72, 48], [3, 4, 8, 112], [3, 4, 8, 48, 64], [3, 4, 72, 16, 32], [3, 4, 8, 80, 32], [3, 4, 8, 16, 96], [3, 4, 8, 16, 32, 64], [9, 2, 36, 80], [9, 2, 36, 16, 64], [9, 2, 4, 112], [9, 2, 4, 48, 64], [9, 2, 4, 80, 32], [9, 2, 4, 16, 96], [9, 2, 4, 16, 32, 64], [1, 10, 36, 80], [1, 10, 36, 16, 64], [1, 10, 4, 112], [1, 10, 4, 48, 64], [1, 10, 4, 80, 32], [1, 10, 4, 16, 96], [1, 10, 4, 16, 32, 64], [1, 2, 36, 72, 16], [1, 2, 36, 8, 80], [1, 2, 36, 8, 16, 64], [1, 2, 4, 72, 48], [1, 2, 4, 8, 112], [1, 2, 4, 8, 48, 64], [1, 2, 4, 72, 16, 32], [1, 2, 4, 8, 80, 32], [1, 2, 4, 8, 16, 96]]
def lookup : Nat → Option Selector.Spec
  | 81 => some ⟨false,112,15⟩
  | 82 => some ⟨true,112,15⟩
  | 83 => some ⟨false,112,13⟩
  | 84 => some ⟨true,112,13⟩
  | 85 => some ⟨false,112,11⟩
  | 86 => some ⟨true,112,11⟩
  | 87 => some ⟨false,112,9⟩
  | 88 => some ⟨true,112,9⟩
  | 89 => some ⟨false,112,7⟩
  | 90 => some ⟨true,112,7⟩
  | 91 => some ⟨false,112,5⟩
  | 92 => some ⟨true,112,5⟩
  | 93 => some ⟨false,112,3⟩
  | 94 => some ⟨true,112,3⟩
  | 95 => some ⟨false,112,1⟩
  | 96 => some ⟨true,112,1⟩
  | 97 => some ⟨false,100,27⟩
  | 98 => some ⟨true,100,27⟩
  | 99 => some ⟨false,100,25⟩
  | 100 => some ⟨true,100,25⟩
  | 101 => some ⟨false,100,19⟩
  | 102 => some ⟨true,100,19⟩
  | 103 => some ⟨false,100,17⟩
  | 104 => some ⟨true,100,17⟩
  | 105 => some ⟨false,100,11⟩
  | 106 => some ⟨true,100,11⟩
  | 107 => some ⟨false,100,9⟩
  | 108 => some ⟨true,100,9⟩
  | 109 => some ⟨false,100,3⟩
  | 110 => some ⟨true,100,3⟩
  | 111 => some ⟨false,100,1⟩
  | 112 => some ⟨true,100,1⟩
  | 113 => some ⟨false,88,39⟩
  | 114 => some ⟨true,88,39⟩
  | 115 => some ⟨false,88,37⟩
  | 116 => some ⟨true,88,37⟩
  | 117 => some ⟨false,88,35⟩
  | 118 => some ⟨true,88,35⟩
  | 119 => some ⟨false,88,33⟩
  | 120 => some ⟨true,88,33⟩
  | 121 => some ⟨false,88,7⟩
  | 122 => some ⟨true,88,7⟩
  | 123 => some ⟨false,88,5⟩
  | 124 => some ⟨true,88,5⟩
  | 125 => some ⟨false,88,3⟩
  | 126 => some ⟨true,88,3⟩
  | 127 => some ⟨false,88,1⟩
  | 128 => some ⟨true,88,1⟩
  | 129 => some ⟨false,84,43⟩
  | 130 => some ⟨true,84,43⟩
  | 131 => some ⟨false,84,41⟩
  | 132 => some ⟨true,84,41⟩
  | 133 => some ⟨false,84,35⟩
  | 134 => some ⟨true,84,35⟩
  | 135 => some ⟨false,84,33⟩
  | 136 => some ⟨true,84,33⟩
  | 137 => some ⟨false,84,11⟩
  | 138 => some ⟨true,84,11⟩
  | 139 => some ⟨false,84,9⟩
  | 140 => some ⟨true,84,9⟩
  | 141 => some ⟨false,84,3⟩
  | 142 => some ⟨true,84,3⟩
  | 143 => some ⟨false,84,1⟩
  | 144 => some ⟨true,84,1⟩
  | 145 => some ⟨false,82,45⟩
  | 146 => some ⟨true,82,45⟩
  | 147 => some ⟨false,82,41⟩
  | 148 => some ⟨true,82,41⟩
  | 149 => some ⟨false,82,37⟩
  | 150 => some ⟨true,82,37⟩
  | 151 => some ⟨false,82,33⟩
  | 152 => some ⟨true,82,33⟩
  | 153 => some ⟨false,82,13⟩
  | 154 => some ⟨true,82,13⟩
  | 155 => some ⟨false,82,9⟩
  | 156 => some ⟨true,82,9⟩
  | 157 => some ⟨false,82,5⟩
  | 158 => some ⟨true,82,5⟩
  | 159 => some ⟨false,82,1⟩
  | 160 => some ⟨true,82,1⟩
  | 161 => some ⟨false,81,46⟩
  | 162 => some ⟨true,81,46⟩
  | 163 => some ⟨false,81,42⟩
  | 164 => some ⟨true,81,42⟩
  | 165 => some ⟨false,81,38⟩
  | 166 => some ⟨true,81,38⟩
  | 167 => some ⟨false,81,34⟩
  | 168 => some ⟨true,81,34⟩
  | 169 => some ⟨false,81,14⟩
  | 170 => some ⟨true,81,14⟩
  | 171 => some ⟨false,81,10⟩
  | 172 => some ⟨true,81,10⟩
  | 173 => some ⟨false,81,6⟩
  | 174 => some ⟨true,81,6⟩
  | 175 => some ⟨false,81,2⟩
  | 176 => some ⟨true,81,2⟩
  | 177 => some ⟨false,76,51⟩
  | 178 => some ⟨true,76,51⟩
  | 179 => some ⟨false,76,49⟩
  | 180 => some ⟨true,76,49⟩
  | 181 => some ⟨false,76,35⟩
  | 182 => some ⟨true,76,35⟩
  | 183 => some ⟨false,76,33⟩
  | 184 => some ⟨true,76,33⟩
  | 185 => some ⟨false,76,19⟩
  | 186 => some ⟨true,76,19⟩
  | 187 => some ⟨false,76,17⟩
  | 188 => some ⟨true,76,17⟩
  | 189 => some ⟨false,76,3⟩
  | 190 => some ⟨true,76,3⟩
  | 191 => some ⟨false,76,1⟩
  | 192 => some ⟨true,76,1⟩
  | 193 => some ⟨false,70,57⟩
  | 194 => some ⟨true,70,57⟩
  | 195 => some ⟨false,70,49⟩
  | 196 => some ⟨true,70,49⟩
  | 197 => some ⟨false,70,41⟩
  | 198 => some ⟨true,70,41⟩
  | 199 => some ⟨false,70,33⟩
  | 200 => some ⟨true,70,33⟩
  | 201 => some ⟨false,70,25⟩
  | 202 => some ⟨true,70,25⟩
  | 203 => some ⟨false,70,17⟩
  | 204 => some ⟨true,70,17⟩
  | 205 => some ⟨false,70,9⟩
  | 206 => some ⟨true,70,9⟩
  | 207 => some ⟨false,70,1⟩
  | 208 => some ⟨true,70,1⟩
  | 209 => some ⟨false,69,58⟩
  | 210 => some ⟨true,69,58⟩
  | 211 => some ⟨false,69,50⟩
  | 212 => some ⟨true,69,50⟩
  | 213 => some ⟨false,69,42⟩
  | 214 => some ⟨true,69,42⟩
  | 215 => some ⟨false,69,34⟩
  | 216 => some ⟨true,69,34⟩
  | 217 => some ⟨false,69,26⟩
  | 218 => some ⟨true,69,26⟩
  | 219 => some ⟨false,69,18⟩
  | 220 => some ⟨true,69,18⟩
  | 221 => some ⟨false,69,10⟩
  | 222 => some ⟨true,69,10⟩
  | 223 => some ⟨false,69,2⟩
  | 224 => some ⟨true,69,2⟩
  | 225 => some ⟨false,52,75⟩
  | 226 => some ⟨true,52,75⟩
  | 227 => some ⟨false,52,73⟩
  | 228 => some ⟨true,52,73⟩
  | 229 => some ⟨false,52,67⟩
  | 230 => some ⟨true,52,67⟩
  | 231 => some ⟨false,52,65⟩
  | 232 => some ⟨true,52,65⟩
  | 233 => some ⟨false,52,11⟩
  | 234 => some ⟨true,52,11⟩
  | 235 => some ⟨false,52,9⟩
  | 236 => some ⟨true,52,9⟩
  | 237 => some ⟨false,52,3⟩
  | 238 => some ⟨true,52,3⟩
  | 239 => some ⟨false,52,1⟩
  | 240 => some ⟨true,52,1⟩
  | 241 => some ⟨false,44,83⟩
  | 242 => some ⟨true,44,83⟩
  | 243 => some ⟨false,44,81⟩
  | 244 => some ⟨true,44,81⟩
  | 245 => some ⟨false,44,67⟩
  | 246 => some ⟨true,44,67⟩
  | 247 => some ⟨false,44,65⟩
  | 248 => some ⟨true,44,65⟩
  | 249 => some ⟨false,44,19⟩
  | 250 => some ⟨true,44,19⟩
  | 251 => some ⟨false,44,17⟩
  | 252 => some ⟨true,44,17⟩
  | 253 => some ⟨false,44,3⟩
  | 254 => some ⟨true,44,3⟩
  | 255 => some ⟨false,44,1⟩
  | 256 => some ⟨true,44,1⟩
  | 257 => some ⟨false,38,89⟩
  | 258 => some ⟨true,38,89⟩
  | 259 => some ⟨false,38,81⟩
  | 260 => some ⟨true,38,81⟩
  | 261 => some ⟨false,38,73⟩
  | 262 => some ⟨true,38,73⟩
  | 263 => some ⟨false,38,65⟩
  | 264 => some ⟨true,38,65⟩
  | 265 => some ⟨false,38,25⟩
  | 266 => some ⟨true,38,25⟩
  | 267 => some ⟨false,38,17⟩
  | 268 => some ⟨true,38,17⟩
  | 269 => some ⟨false,38,9⟩
  | 270 => some ⟨true,38,9⟩
  | 271 => some ⟨false,38,1⟩
  | 272 => some ⟨true,38,1⟩
  | 273 => some ⟨false,37,90⟩
  | 274 => some ⟨true,37,90⟩
  | 275 => some ⟨false,37,82⟩
  | 276 => some ⟨true,37,82⟩
  | 277 => some ⟨false,37,74⟩
  | 278 => some ⟨true,37,74⟩
  | 279 => some ⟨false,37,66⟩
  | 280 => some ⟨true,37,66⟩
  | 281 => some ⟨false,37,26⟩
  | 282 => some ⟨true,37,26⟩
  | 283 => some ⟨false,37,18⟩
  | 284 => some ⟨true,37,18⟩
  | 285 => some ⟨false,37,10⟩
  | 286 => some ⟨true,37,10⟩
  | 287 => some ⟨false,37,2⟩
  | 288 => some ⟨true,37,2⟩
  | 289 => some ⟨false,28,99⟩
  | 290 => some ⟨true,28,99⟩
  | 291 => some ⟨false,28,97⟩
  | 292 => some ⟨true,28,97⟩
  | 293 => some ⟨false,28,67⟩
  | 294 => some ⟨true,28,67⟩
  | 295 => some ⟨false,28,65⟩
  | 296 => some ⟨true,28,65⟩
  | 297 => some ⟨false,28,35⟩
  | 298 => some ⟨true,28,35⟩
  | 299 => some ⟨false,28,33⟩
  | 300 => some ⟨true,28,33⟩
  | 301 => some ⟨false,28,3⟩
  | 302 => some ⟨true,28,3⟩
  | 303 => some ⟨false,28,1⟩
  | 304 => some ⟨true,28,1⟩
  | 305 => some ⟨false,22,105⟩
  | 306 => some ⟨true,22,105⟩
  | 307 => some ⟨false,22,97⟩
  | 308 => some ⟨true,22,97⟩
  | 309 => some ⟨false,22,73⟩
  | 310 => some ⟨true,22,73⟩
  | 311 => some ⟨false,22,65⟩
  | 312 => some ⟨true,22,65⟩
  | 313 => some ⟨false,22,41⟩
  | 314 => some ⟨true,22,41⟩
  | 315 => some ⟨false,22,33⟩
  | 316 => some ⟨true,22,33⟩
  | 317 => some ⟨false,22,9⟩
  | 318 => some ⟨true,22,9⟩
  | 319 => some ⟨false,22,1⟩
  | 320 => some ⟨true,22,1⟩
  | 321 => some ⟨false,21,106⟩
  | 322 => some ⟨true,21,106⟩
  | 323 => some ⟨false,21,98⟩
  | 324 => some ⟨true,21,98⟩
  | 325 => some ⟨false,21,74⟩
  | 326 => some ⟨true,21,74⟩
  | 327 => some ⟨false,21,66⟩
  | 328 => some ⟨true,21,66⟩
  | 329 => some ⟨false,21,42⟩
  | 330 => some ⟨true,21,42⟩
  | 331 => some ⟨false,21,34⟩
  | 332 => some ⟨true,21,34⟩
  | 333 => some ⟨false,21,10⟩
  | 334 => some ⟨true,21,10⟩
  | 335 => some ⟨false,21,2⟩
  | 336 => some ⟨true,21,2⟩
  | 337 => some ⟨false,19,108⟩
  | 338 => some ⟨true,19,108⟩
  | 339 => some ⟨false,19,100⟩
  | 340 => some ⟨true,19,100⟩
  | 341 => some ⟨false,19,76⟩
  | 342 => some ⟨true,19,76⟩
  | 343 => some ⟨false,19,68⟩
  | 344 => some ⟨true,19,68⟩
  | 345 => some ⟨false,19,44⟩
  | 346 => some ⟨true,19,44⟩
  | 347 => some ⟨false,19,36⟩
  | 348 => some ⟨true,19,36⟩
  | 349 => some ⟨false,19,12⟩
  | 350 => some ⟨true,19,12⟩
  | 351 => some ⟨false,19,4⟩
  | 352 => some ⟨true,19,4⟩
  | 353 => some ⟨false,14,113⟩
  | 354 => some ⟨true,14,113⟩
  | 355 => some ⟨false,14,97⟩
  | 356 => some ⟨true,14,97⟩
  | 357 => some ⟨false,14,81⟩
  | 358 => some ⟨true,14,81⟩
  | 359 => some ⟨false,14,65⟩
  | 360 => some ⟨true,14,65⟩
  | 361 => some ⟨false,14,49⟩
  | 362 => some ⟨true,14,49⟩
  | 363 => some ⟨false,14,33⟩
  | 364 => some ⟨true,14,33⟩
  | 365 => some ⟨false,14,17⟩
  | 366 => some ⟨true,14,17⟩
  | 367 => some ⟨false,14,1⟩
  | 368 => some ⟨true,14,1⟩
  | 369 => some ⟨false,13,114⟩
  | 370 => some ⟨true,13,114⟩
  | 371 => some ⟨false,13,98⟩
  | 372 => some ⟨true,13,98⟩
  | 373 => some ⟨false,13,82⟩
  | 374 => some ⟨true,13,82⟩
  | 375 => some ⟨false,13,66⟩
  | 376 => some ⟨true,13,66⟩
  | 377 => some ⟨false,13,50⟩
  | 378 => some ⟨true,13,50⟩
  | 379 => some ⟨false,13,34⟩
  | 380 => some ⟨true,13,34⟩
  | 381 => some ⟨false,13,18⟩
  | 382 => some ⟨true,13,18⟩
  | 383 => some ⟨false,13,2⟩
  | 384 => some ⟨true,13,2⟩
  | 385 => some ⟨false,11,116⟩
  | 386 => some ⟨true,11,116⟩
  | 387 => some ⟨false,11,100⟩
  | 388 => some ⟨true,11,100⟩
  | 389 => some ⟨false,11,84⟩
  | 390 => some ⟨true,11,84⟩
  | 391 => some ⟨false,11,68⟩
  | 392 => some ⟨true,11,68⟩
  | 393 => some ⟨false,11,52⟩
  | 394 => some ⟨true,11,52⟩
  | 395 => some ⟨false,11,36⟩
  | 396 => some ⟨true,11,36⟩
  | 397 => some ⟨false,11,20⟩
  | 398 => some ⟨true,11,20⟩
  | 399 => some ⟨false,11,4⟩
  | 400 => some ⟨true,11,4⟩
  | 401 => some ⟨false,7,120⟩
  | 402 => some ⟨true,7,120⟩
  | 403 => some ⟨false,7,104⟩
  | 404 => some ⟨true,7,104⟩
  | 405 => some ⟨false,7,88⟩
  | 406 => some ⟨true,7,88⟩
  | 407 => some ⟨false,7,72⟩
  | 408 => some ⟨true,7,72⟩
  | 409 => some ⟨false,7,56⟩
  | 410 => some ⟨true,7,56⟩
  | 411 => some ⟨false,7,40⟩
  | 412 => some ⟨true,7,40⟩
  | 413 => some ⟨false,7,24⟩
  | 414 => some ⟨true,7,24⟩
  | 415 => some ⟨false,7,8⟩
  | 416 => some ⟨true,7,8⟩
  | _ => none

theorem matched : Matched raw ps := by
  have h : ∀ j : Fin 40, (parts (raw.get j)).Nodup ∧ (parts (raw.get j)).toFinset = ps.get j := by intro j; fin_cases j <;> decide +kernel
  exact ⟨rfl,fun j h1 h2 => h ⟨j,h1⟩⟩

theorem bounded : raw.all (fun w => w.all (fun u => u < 128)) = true := by decide +kernel

variable {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
abbrev val (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) (rest : Nat → Prop) :=
  Selector.valuation t A B ps lookup rest
theorem row193 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 82 → positive (val t A B rest) [3] := by
  intro hv
  have hr : Selector.realizes t B A 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 82) (rev := true) (d := 112) (i := 15) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 112 11 112 = [3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row195 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 82 → positive (val t A B rest) [4] := by
  intro hv
  have hr : Selector.realizes t B A 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 82) (rev := true) (d := 112) (i := 15) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 112 11 48 = [4] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row196 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 81 → positive (val t A B rest) [46] := by
  intro hv
  have hr : Selector.realizes t A B 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 81) (rev := false) (d := 112) (i := 15) (by decide) rfl).mp hv
  have h : rowsFast raw 40 127 112 11 96 = [46] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row197 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 82 → positive (val t A B rest) [6] := by
  intro hv
  have hr : Selector.realizes t B A 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 82) (rev := true) (d := 112) (i := 15) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 112 11 96 = [6] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row198 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 81 → positive (val t A B rest) [52] := by
  intro hv
  have hr : Selector.realizes t A B 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 81) (rev := false) (d := 112) (i := 15) (by decide) rfl).mp hv
  have h : rowsFast raw 40 127 112 3 112 = [52] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row199 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 82 → positive (val t A B rest) [12] := by
  intro hv
  have hr : Selector.realizes t B A 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 82) (rev := true) (d := 112) (i := 15) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 112 3 112 = [12] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row203 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 82 → positive (val t A B rest) [20] := by
  intro hv
  have hr : Selector.realizes t B A 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 82) (rev := true) (d := 112) (i := 15) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 112 9 112 = [20] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row208 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 81 → positive (val t A B rest) [67] := by
  intro hv
  have hr : Selector.realizes t A B 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 81) (rev := false) (d := 112) (i := 15) (by decide) rfl).mp hv
  have h : rowsFast raw 40 127 112 10 112 = [67] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row209 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 82 → positive (val t A B rest) [27] := by
  intro hv
  have hr : Selector.realizes t B A 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 82) (rev := true) (d := 112) (i := 15) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 112 10 112 = [27] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row210 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 81 → positive (val t A B rest) [68] := by
  intro hv
  have hr : Selector.realizes t A B 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 81) (rev := false) (d := 112) (i := 15) (by decide) rfl).mp hv
  have h : rowsFast raw 40 127 112 10 48 = [68] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row212 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 81 → positive (val t A B rest) [70] := by
  intro hv
  have hr : Selector.realizes t A B 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 81) (rev := false) (d := 112) (i := 15) (by decide) rfl).mp hv
  have h : rowsFast raw 40 127 112 10 96 = [70] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row240 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 83 → positive (val t A B rest) [43, 60] := by
  intro hv
  have hr : Selector.realizes t A B 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 83) (rev := false) (d := 112) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 40 125 114 9 112 = [43, 60] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row241 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 84 → positive (val t A B rest) [3, 20] := by
  intro hv
  have hr : Selector.realizes t B A 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 84) (rev := true) (d := 112) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 114 9 112 = [3, 20] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row242 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 83 → positive (val t A B rest) [44, 61] := by
  intro hv
  have hr : Selector.realizes t A B 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 83) (rev := false) (d := 112) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 40 125 114 9 48 = [44, 61] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row243 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 84 → positive (val t A B rest) [4, 21] := by
  intro hv
  have hr : Selector.realizes t B A 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 84) (rev := true) (d := 112) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 114 9 48 = [4, 21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row244 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 83 → positive (val t A B rest) [46, 63] := by
  intro hv
  have hr : Selector.realizes t A B 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 83) (rev := false) (d := 112) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 40 125 114 9 96 = [46, 63] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row245 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 84 → positive (val t A B rest) [6, 23] := by
  intro hv
  have hr : Selector.realizes t B A 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 84) (rev := true) (d := 112) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 114 9 96 = [6, 23] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row249 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 84 → positive (val t A B rest) [12, 27, 36] := by
  intro hv
  have hr : Selector.realizes t B A 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 84) (rev := true) (d := 112) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 114 8 112 = [12, 27, 36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row277 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 86 → positive (val t A B rest) [3] := by
  intro hv
  have hr : Selector.realizes t B A 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 86) (rev := true) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 116 11 112 = [3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row279 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 86 → positive (val t A B rest) [4] := by
  intro hv
  have hr : Selector.realizes t B A 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 86) (rev := true) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 116 11 48 = [4] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row280 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 85 → positive (val t A B rest) [46] := by
  intro hv
  have hr : Selector.realizes t A B 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 85) (rev := false) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 40 123 116 11 96 = [46] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row281 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 86 → positive (val t A B rest) [6] := by
  intro hv
  have hr : Selector.realizes t B A 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 86) (rev := true) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 116 11 96 = [6] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row282 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 85 → positive (val t A B rest) [52] := by
  intro hv
  have hr : Selector.realizes t A B 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 85) (rev := false) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 40 123 116 3 112 = [52] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row283 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 86 → positive (val t A B rest) [12] := by
  intro hv
  have hr : Selector.realizes t B A 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 86) (rev := true) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 116 3 112 = [12] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row287 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 86 → positive (val t A B rest) [20] := by
  intro hv
  have hr : Selector.realizes t B A 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 86) (rev := true) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 116 9 112 = [20] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row292 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 85 → positive (val t A B rest) [67] := by
  intro hv
  have hr : Selector.realizes t A B 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 85) (rev := false) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 40 123 116 10 112 = [67] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row293 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 86 → positive (val t A B rest) [27] := by
  intro hv
  have hr : Selector.realizes t B A 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 86) (rev := true) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 116 10 112 = [27] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row294 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 85 → positive (val t A B rest) [68] := by
  intro hv
  have hr : Selector.realizes t A B 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 85) (rev := false) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 40 123 116 10 48 = [68] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row296 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 85 → positive (val t A B rest) [70] := by
  intro hv
  have hr : Selector.realizes t A B 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 85) (rev := false) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 40 123 116 10 96 = [70] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row344 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 87 → positive (val t A B rest) [43, 60] := by
  intro hv
  have hr : Selector.realizes t A B 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 87) (rev := false) (d := 112) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 40 121 118 9 112 = [43, 60] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row345 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 88 → positive (val t A B rest) [3, 20] := by
  intro hv
  have hr : Selector.realizes t B A 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 88) (rev := true) (d := 112) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 118 9 112 = [3, 20] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row346 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 87 → positive (val t A B rest) [44, 61] := by
  intro hv
  have hr : Selector.realizes t A B 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 87) (rev := false) (d := 112) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 40 121 118 9 48 = [44, 61] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row347 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 88 → positive (val t A B rest) [4, 21] := by
  intro hv
  have hr : Selector.realizes t B A 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 88) (rev := true) (d := 112) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 118 9 48 = [4, 21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row348 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 87 → positive (val t A B rest) [46, 63] := by
  intro hv
  have hr : Selector.realizes t A B 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 87) (rev := false) (d := 112) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 40 121 118 9 96 = [46, 63] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row349 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 88 → positive (val t A B rest) [6, 23] := by
  intro hv
  have hr : Selector.realizes t B A 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 88) (rev := true) (d := 112) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 118 9 96 = [6, 23] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row357 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 88 → positive (val t A B rest) [12, 27, 36] := by
  intro hv
  have hr : Selector.realizes t B A 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 88) (rev := true) (d := 112) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 118 8 112 = [12, 27, 36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row388 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 89 → positive (val t A B rest) [43, 52] := by
  intro hv
  have hr : Selector.realizes t A B 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 89) (rev := false) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 40 119 120 3 112 = [43, 52] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row389 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 90 → positive (val t A B rest) [3, 12] := by
  intro hv
  have hr : Selector.realizes t B A 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 90) (rev := true) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 120 3 112 = [3, 12] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row390 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 89 → positive (val t A B rest) [46, 56] := by
  intro hv
  have hr : Selector.realizes t A B 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 89) (rev := false) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 40 119 120 3 96 = [46, 56] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row391 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 90 → positive (val t A B rest) [6, 16] := by
  intro hv
  have hr : Selector.realizes t B A 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 90) (rev := true) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 120 3 96 = [6, 16] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row402 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 89 → positive (val t A B rest) [60, 67, 76] := by
  intro hv
  have hr : Selector.realizes t A B 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 89) (rev := false) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 40 119 120 2 112 = [60, 67, 76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row403 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 90 → positive (val t A B rest) [20, 27, 36] := by
  intro hv
  have hr : Selector.realizes t B A 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 90) (rev := true) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 120 2 112 = [20, 27, 36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row434 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 91 → positive (val t A B rest) [43, 67] := by
  intro hv
  have hr : Selector.realizes t A B 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 91) (rev := false) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 40 117 122 112 10 = [43, 67] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row435 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 92 → positive (val t A B rest) [3, 27] := by
  intro hv
  have hr : Selector.realizes t B A 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 92) (rev := true) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 122 112 10 = [3, 27] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row436 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 91 → positive (val t A B rest) [44, 68] := by
  intro hv
  have hr : Selector.realizes t A B 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 91) (rev := false) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 40 117 122 48 10 = [44, 68] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row437 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 92 → positive (val t A B rest) [4, 28] := by
  intro hv
  have hr : Selector.realizes t B A 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 92) (rev := true) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 122 48 10 = [4, 28] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row438 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 91 → positive (val t A B rest) [46, 70] := by
  intro hv
  have hr : Selector.realizes t A B 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 91) (rev := false) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 40 117 122 96 10 = [46, 70] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row439 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 92 → positive (val t A B rest) [6, 30] := by
  intro hv
  have hr : Selector.realizes t B A 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 92) (rev := true) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 122 96 10 = [6, 30] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row446 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 91 → positive (val t A B rest) [52, 60, 76] := by
  intro hv
  have hr : Selector.realizes t A B 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 91) (rev := false) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 40 117 122 112 8 = [52, 60, 76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row478 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 93 → positive (val t A B rest) [43, 52] := by
  intro hv
  have hr : Selector.realizes t A B 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 93) (rev := false) (d := 112) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 40 115 124 3 112 = [43, 52] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row479 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 94 → positive (val t A B rest) [3, 12] := by
  intro hv
  have hr : Selector.realizes t B A 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 94) (rev := true) (d := 112) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 124 3 112 = [3, 12] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row480 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 93 → positive (val t A B rest) [46, 56] := by
  intro hv
  have hr : Selector.realizes t A B 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 93) (rev := false) (d := 112) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 40 115 124 3 96 = [46, 56] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row481 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 94 → positive (val t A B rest) [6, 16] := by
  intro hv
  have hr : Selector.realizes t B A 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 94) (rev := true) (d := 112) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 124 3 96 = [6, 16] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row488 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 93 → positive (val t A B rest) [60, 67, 76] := by
  intro hv
  have hr : Selector.realizes t A B 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 93) (rev := false) (d := 112) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 40 115 124 2 112 = [60, 67, 76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row489 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 94 → positive (val t A B rest) [20, 27, 36] := by
  intro hv
  have hr : Selector.realizes t B A 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 94) (rev := true) (d := 112) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 124 2 112 = [20, 27, 36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row532 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 95 → positive (val t A B rest) [43, 67] := by
  intro hv
  have hr : Selector.realizes t A B 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 95) (rev := false) (d := 112) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 40 113 126 112 10 = [43, 67] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row533 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 96 → positive (val t A B rest) [3, 27] := by
  intro hv
  have hr : Selector.realizes t B A 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 96) (rev := true) (d := 112) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 113 126 112 10 = [3, 27] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row534 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 95 → positive (val t A B rest) [44, 68] := by
  intro hv
  have hr : Selector.realizes t A B 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 95) (rev := false) (d := 112) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 40 113 126 48 10 = [44, 68] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row535 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 96 → positive (val t A B rest) [4, 28] := by
  intro hv
  have hr : Selector.realizes t B A 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 96) (rev := true) (d := 112) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 113 126 48 10 = [4, 28] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row536 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 95 → positive (val t A B rest) [46, 70] := by
  intro hv
  have hr : Selector.realizes t A B 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 95) (rev := false) (d := 112) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 40 113 126 96 10 = [46, 70] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row537 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 96 → positive (val t A B rest) [6, 30] := by
  intro hv
  have hr : Selector.realizes t B A 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 96) (rev := true) (d := 112) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 113 126 96 10 = [6, 30] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row540 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 95 → positive (val t A B rest) [52, 60, 76] := by
  intro hv
  have hr : Selector.realizes t A B 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 95) (rev := false) (d := 112) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 40 113 126 112 8 = [52, 60, 76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row568 (agree : Realizes G t 241638) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [81, 83, 85, 87, 89, 91, 93, 95] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 112, ∀ j ∉ Joint.decode 112, Census.bit 241638 i j = true →
      (11 : Nat).testBit i.val ≠ (11 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 112) :=
    ⟨by decide,fun i => (11 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 112).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 112 →
      (univ \ Joint.decode 112).min' (by decide) ∈ J →
      ∃ i ∈ ([15, 13, 11, 9, 7, 5, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 81) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 81) (rev := false) (d := 112) (i := 15) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 15 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 83) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 83) (rev := false) (d := 112) (i := 13) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 13 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 85) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 85) (rev := false) (d := 112) (i := 11) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 87) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 87) (rev := false) (d := 112) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 89) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 89) (rev := false) (d := 112) (i := 7) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 91) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 91) (rev := false) (d := 112) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 93) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 93) (rev := false) (d := 112) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 95) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 95) (rev := false) (d := 112) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 1 from ⟨z,hi⟩)

theorem row569 (agree : Realizes G t 241638) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [82, 84, 86, 88, 90, 92, 94, 96] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 112, ∀ j ∉ Joint.decode 112, Census.bit 241638 i j = true →
      (11 : Nat).testBit i.val ≠ (11 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 112) :=
    ⟨by decide,fun i => (11 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 112).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 112 →
      (univ \ Joint.decode 112).min' (by decide) ∈ J →
      ∃ i ∈ ([15, 13, 11, 9, 7, 5, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 82) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 82) (rev := true) (d := 112) (i := 15) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 15 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 84) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 84) (rev := true) (d := 112) (i := 13) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 13 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 86) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 86) (rev := true) (d := 112) (i := 11) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 88) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 88) (rev := true) (d := 112) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 90) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 90) (rev := true) (d := 112) (i := 7) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 92) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 92) (rev := true) (d := 112) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 94) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 94) (rev := true) (d := 112) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 96) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 96) (rev := true) (d := 112) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 1 from ⟨z,hi⟩)

theorem row948 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 113 → positive (val t A B rest) [41, 43, 45] := by
  intro hv
  have hr : Selector.realizes t A B 88 39 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 113) (rev := false) (d := 88) (i := 39) (by decide) rfl).mp hv
  have h : rowsFast raw 40 127 88 11 80 = [41, 43, 45] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row949 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 114 → positive (val t A B rest) [1, 3, 5] := by
  intro hv
  have hr : Selector.realizes t B A 88 39 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 114) (rev := true) (d := 88) (i := 39) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 88 11 80 = [1, 3, 5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row955 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 114 → positive (val t A B rest) [18, 20, 22] := by
  intro hv
  have hr : Selector.realizes t B A 88 39 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 114) (rev := true) (d := 88) (i := 39) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 88 9 80 = [18, 20, 22] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row960 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 113 → positive (val t A B rest) [42, 44, 46, 47] := by
  intro hv
  have hr : Selector.realizes t A B 88 39 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 113) (rev := false) (d := 88) (i := 39) (by decide) rfl).mp hv
  have h : rowsFast raw 40 127 88 11 64 = [42, 44, 46, 47] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row961 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 114 → positive (val t A B rest) [2, 4, 6, 7] := by
  intro hv
  have hr : Selector.realizes t B A 88 39 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 114) (rev := true) (d := 88) (i := 39) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 88 11 64 = [2, 4, 6, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row982 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 115 → positive (val t A B rest) [43, 67] := by
  intro hv
  have hr : Selector.realizes t A B 88 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 115) (rev := false) (d := 88) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 40 125 90 112 10 = [43, 67] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row983 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 116 → positive (val t A B rest) [3, 27] := by
  intro hv
  have hr : Selector.realizes t B A 88 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 116) (rev := true) (d := 88) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 90 112 10 = [3, 27] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row986 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 115 → positive (val t A B rest) [46, 70] := by
  intro hv
  have hr : Selector.realizes t A B 88 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 115) (rev := false) (d := 88) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 40 125 90 96 10 = [46, 70] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row987 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 116 → positive (val t A B rest) [6, 30] := by
  intro hv
  have hr : Selector.realizes t B A 88 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 116) (rev := true) (d := 88) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 90 96 10 = [6, 30] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1038 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 117 → positive (val t A B rest) [41, 43, 45] := by
  intro hv
  have hr : Selector.realizes t A B 88 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 117) (rev := false) (d := 88) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 40 123 92 11 80 = [41, 43, 45] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1039 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 118 → positive (val t A B rest) [1, 3, 5] := by
  intro hv
  have hr : Selector.realizes t B A 88 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 118) (rev := true) (d := 88) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 92 11 80 = [1, 3, 5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1045 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 118 → positive (val t A B rest) [18, 20, 22] := by
  intro hv
  have hr : Selector.realizes t B A 88 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 118) (rev := true) (d := 88) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 92 9 80 = [18, 20, 22] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1050 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 117 → positive (val t A B rest) [42, 44, 46, 47] := by
  intro hv
  have hr : Selector.realizes t A B 88 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 117) (rev := false) (d := 88) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 40 123 92 11 64 = [42, 44, 46, 47] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1051 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 118 → positive (val t A B rest) [2, 4, 6, 7] := by
  intro hv
  have hr : Selector.realizes t B A 88 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 118) (rev := true) (d := 88) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 92 11 64 = [2, 4, 6, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1072 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 119 → positive (val t A B rest) [43, 67] := by
  intro hv
  have hr : Selector.realizes t A B 88 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 119) (rev := false) (d := 88) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 40 121 94 112 10 = [43, 67] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1073 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 120 → positive (val t A B rest) [3, 27] := by
  intro hv
  have hr : Selector.realizes t B A 88 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 120) (rev := true) (d := 88) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 94 112 10 = [3, 27] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1076 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 119 → positive (val t A B rest) [46, 70] := by
  intro hv
  have hr : Selector.realizes t A B 88 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 119) (rev := false) (d := 88) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 40 121 94 96 10 = [46, 70] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1077 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 120 → positive (val t A B rest) [6, 30] := by
  intro hv
  have hr : Selector.realizes t B A 88 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 120) (rev := true) (d := 88) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 94 96 10 = [6, 30] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1113 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 122 → positive (val t A B rest) [3] := by
  intro hv
  have hr : Selector.realizes t B A 88 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 122) (rev := true) (d := 88) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 120 11 112 = [3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1115 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 122 → positive (val t A B rest) [4] := by
  intro hv
  have hr : Selector.realizes t B A 88 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 122) (rev := true) (d := 88) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 120 11 48 = [4] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1117 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 122 → positive (val t A B rest) [6] := by
  intro hv
  have hr : Selector.realizes t B A 88 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 122) (rev := true) (d := 88) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 120 11 96 = [6] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1128 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 121 → positive (val t A B rest) [67] := by
  intro hv
  have hr : Selector.realizes t A B 88 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 121) (rev := false) (d := 88) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 40 95 120 10 112 = [67] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1129 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 122 → positive (val t A B rest) [27] := by
  intro hv
  have hr : Selector.realizes t B A 88 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 122) (rev := true) (d := 88) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 120 10 112 = [27] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1132 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 121 → positive (val t A B rest) [70] := by
  intro hv
  have hr : Selector.realizes t A B 88 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 121) (rev := false) (d := 88) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 40 95 120 10 96 = [70] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1141 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 122 → positive (val t A B rest) [18, 22] := by
  intro hv
  have hr : Selector.realizes t B A 88 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 122) (rev := true) (d := 88) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 120 9 80 = [18, 22] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1160 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 123 → positive (val t A B rest) [43, 60] := by
  intro hv
  have hr : Selector.realizes t A B 88 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 123) (rev := false) (d := 88) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 40 93 122 9 112 = [43, 60] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1161 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 124 → positive (val t A B rest) [3, 20] := by
  intro hv
  have hr : Selector.realizes t B A 88 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 124) (rev := true) (d := 88) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 93 122 9 112 = [3, 20] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1164 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 123 → positive (val t A B rest) [46, 63] := by
  intro hv
  have hr : Selector.realizes t A B 88 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 123) (rev := false) (d := 88) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 40 93 122 9 96 = [46, 63] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1165 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 124 → positive (val t A B rest) [6, 23] := by
  intro hv
  have hr : Selector.realizes t B A 88 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 124) (rev := true) (d := 88) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 93 122 9 96 = [6, 23] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1201 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 126 → positive (val t A B rest) [3] := by
  intro hv
  have hr : Selector.realizes t B A 88 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 126) (rev := true) (d := 88) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 91 124 11 112 = [3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1203 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 126 → positive (val t A B rest) [4] := by
  intro hv
  have hr : Selector.realizes t B A 88 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 126) (rev := true) (d := 88) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 91 124 11 48 = [4] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1205 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 126 → positive (val t A B rest) [6] := by
  intro hv
  have hr : Selector.realizes t B A 88 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 126) (rev := true) (d := 88) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 91 124 11 96 = [6] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1216 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 125 → positive (val t A B rest) [67] := by
  intro hv
  have hr : Selector.realizes t A B 88 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 125) (rev := false) (d := 88) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 40 91 124 10 112 = [67] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1217 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 126 → positive (val t A B rest) [27] := by
  intro hv
  have hr : Selector.realizes t B A 88 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 126) (rev := true) (d := 88) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 91 124 10 112 = [27] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1220 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 125 → positive (val t A B rest) [70] := by
  intro hv
  have hr : Selector.realizes t A B 88 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 125) (rev := false) (d := 88) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 40 91 124 10 96 = [70] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1235 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 126 → positive (val t A B rest) [18, 22] := by
  intro hv
  have hr : Selector.realizes t B A 88 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 126) (rev := true) (d := 88) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 91 124 9 80 = [18, 22] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1274 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 127 → positive (val t A B rest) [43, 60] := by
  intro hv
  have hr : Selector.realizes t A B 88 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 127) (rev := false) (d := 88) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 40 89 126 9 112 = [43, 60] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1275 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 128 → positive (val t A B rest) [3, 20] := by
  intro hv
  have hr : Selector.realizes t B A 88 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 128) (rev := true) (d := 88) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 89 126 9 112 = [3, 20] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1278 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 127 → positive (val t A B rest) [46, 63] := by
  intro hv
  have hr : Selector.realizes t A B 88 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 127) (rev := false) (d := 88) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 40 89 126 9 96 = [46, 63] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1279 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 128 → positive (val t A B rest) [6, 23] := by
  intro hv
  have hr : Selector.realizes t B A 88 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 128) (rev := true) (d := 88) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 89 126 9 96 = [6, 23] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1328 (agree : Realizes G t 241638) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [113, 115, 117, 119, 121, 123, 125, 127] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 88, ∀ j ∉ Joint.decode 88, Census.bit 241638 i j = true →
      (36 : Nat).testBit i.val ≠ (36 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 88) :=
    ⟨by decide,fun i => (36 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 88).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 88 →
      (univ \ Joint.decode 88).min' (by decide) ∈ J →
      ∃ i ∈ ([39, 37, 35, 33, 7, 5, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 113) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 113) (rev := false) (d := 88) (i := 39) (by decide) rfl).mpr
      (show Selector.realizes t A B 88 39 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 115) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 115) (rev := false) (d := 88) (i := 37) (by decide) rfl).mpr
      (show Selector.realizes t A B 88 37 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 117) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 117) (rev := false) (d := 88) (i := 35) (by decide) rfl).mpr
      (show Selector.realizes t A B 88 35 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 119) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 119) (rev := false) (d := 88) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t A B 88 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 121) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 121) (rev := false) (d := 88) (i := 7) (by decide) rfl).mpr
      (show Selector.realizes t A B 88 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 123) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 123) (rev := false) (d := 88) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t A B 88 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 125) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 125) (rev := false) (d := 88) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t A B 88 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 127) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 127) (rev := false) (d := 88) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 88 1 from ⟨z,hi⟩)

theorem row1329 (agree : Realizes G t 241638) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [114, 116, 118, 120, 122, 124, 126, 128] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 88, ∀ j ∉ Joint.decode 88, Census.bit 241638 i j = true →
      (36 : Nat).testBit i.val ≠ (36 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 88) :=
    ⟨by decide,fun i => (36 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 88).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 88 →
      (univ \ Joint.decode 88).min' (by decide) ∈ J →
      ∃ i ∈ ([39, 37, 35, 33, 7, 5, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 114) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 114) (rev := true) (d := 88) (i := 39) (by decide) rfl).mpr
      (show Selector.realizes t B A 88 39 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 116) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 116) (rev := true) (d := 88) (i := 37) (by decide) rfl).mpr
      (show Selector.realizes t B A 88 37 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 118) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 118) (rev := true) (d := 88) (i := 35) (by decide) rfl).mpr
      (show Selector.realizes t B A 88 35 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 120) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 120) (rev := true) (d := 88) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t B A 88 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 122) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 122) (rev := true) (d := 88) (i := 7) (by decide) rfl).mpr
      (show Selector.realizes t B A 88 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 124) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 124) (rev := true) (d := 88) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t B A 88 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 126) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 126) (rev := true) (d := 88) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t B A 88 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 128) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 128) (rev := true) (d := 88) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 88 1 from ⟨z,hi⟩)

theorem row1672 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 145 → positive (val t A B rest) [41, 43, 45] := by
  intro hv
  have hr : Selector.realizes t A B 82 45 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 145) (rev := false) (d := 82) (i := 45) (by decide) rfl).mp hv
  have h : rowsFast raw 40 127 82 11 80 = [41, 43, 45] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1673 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 146 → positive (val t A B rest) [1, 3, 5] := by
  intro hv
  have hr : Selector.realizes t B A 82 45 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 146) (rev := true) (d := 82) (i := 45) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 82 11 80 = [1, 3, 5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1708 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 147 → positive (val t A B rest) [41, 43, 45] := by
  intro hv
  have hr : Selector.realizes t A B 82 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 147) (rev := false) (d := 82) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 40 123 86 11 80 = [41, 43, 45] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1709 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 148 → positive (val t A B rest) [1, 3, 5] := by
  intro hv
  have hr : Selector.realizes t B A 82 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 148) (rev := true) (d := 82) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 86 11 80 = [1, 3, 5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1742 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 149 → positive (val t A B rest) [43, 67] := by
  intro hv
  have hr : Selector.realizes t A B 82 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 149) (rev := false) (d := 82) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 40 119 90 112 10 = [43, 67] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1743 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 150 → positive (val t A B rest) [3, 27] := by
  intro hv
  have hr : Selector.realizes t B A 82 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 150) (rev := true) (d := 82) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 90 112 10 = [3, 27] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1746 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 149 → positive (val t A B rest) [46, 70] := by
  intro hv
  have hr : Selector.realizes t A B 82 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 149) (rev := false) (d := 82) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 40 119 90 96 10 = [46, 70] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1747 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 150 → positive (val t A B rest) [6, 30] := by
  intro hv
  have hr : Selector.realizes t B A 82 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 150) (rev := true) (d := 82) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 90 96 10 = [6, 30] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1767 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 150 → positive (val t A B rest) [1, 5, 25, 29] := by
  intro hv
  have hr : Selector.realizes t B A 82 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 150) (rev := true) (d := 82) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 90 80 10 = [1, 5, 25, 29] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1798 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 151 → positive (val t A B rest) [43, 67] := by
  intro hv
  have hr : Selector.realizes t A B 82 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 151) (rev := false) (d := 82) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 40 115 94 112 10 = [43, 67] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1799 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 152 → positive (val t A B rest) [3, 27] := by
  intro hv
  have hr : Selector.realizes t B A 82 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 152) (rev := true) (d := 82) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 94 112 10 = [3, 27] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1802 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 151 → positive (val t A B rest) [46, 70] := by
  intro hv
  have hr : Selector.realizes t A B 82 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 151) (rev := false) (d := 82) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 40 115 94 96 10 = [46, 70] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1803 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 152 → positive (val t A B rest) [6, 30] := by
  intro hv
  have hr : Selector.realizes t B A 82 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 152) (rev := true) (d := 82) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 94 96 10 = [6, 30] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1817 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 152 → positive (val t A B rest) [1, 5, 25, 29] := by
  intro hv
  have hr : Selector.realizes t B A 82 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 152) (rev := true) (d := 82) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 94 80 10 = [1, 5, 25, 29] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1840 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 153 → positive (val t A B rest) [43] := by
  intro hv
  have hr : Selector.realizes t A B 82 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 153) (rev := false) (d := 82) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 40 95 114 11 112 = [43] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1841 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 154 → positive (val t A B rest) [3] := by
  intro hv
  have hr : Selector.realizes t B A 82 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 154) (rev := true) (d := 82) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 114 11 112 = [3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1845 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 154 → positive (val t A B rest) [6] := by
  intro hv
  have hr : Selector.realizes t B A 82 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 154) (rev := true) (d := 82) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 114 11 96 = [6] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1856 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 153 → positive (val t A B rest) [67] := by
  intro hv
  have hr : Selector.realizes t A B 82 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 153) (rev := false) (d := 82) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 40 95 114 10 112 = [67] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1860 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 153 → positive (val t A B rest) [70] := by
  intro hv
  have hr : Selector.realizes t A B 82 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 153) (rev := false) (d := 82) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 40 95 114 10 96 = [70] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1882 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 155 → positive (val t A B rest) [43] := by
  intro hv
  have hr : Selector.realizes t A B 82 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 155) (rev := false) (d := 82) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 40 91 118 11 112 = [43] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1883 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 156 → positive (val t A B rest) [3] := by
  intro hv
  have hr : Selector.realizes t B A 82 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 156) (rev := true) (d := 82) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 91 118 11 112 = [3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1887 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 156 → positive (val t A B rest) [6] := by
  intro hv
  have hr : Selector.realizes t B A 82 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 156) (rev := true) (d := 82) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 91 118 11 96 = [6] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1898 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 155 → positive (val t A B rest) [67] := by
  intro hv
  have hr : Selector.realizes t A B 82 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 155) (rev := false) (d := 82) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 40 91 118 10 112 = [67] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1902 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 155 → positive (val t A B rest) [70] := by
  intro hv
  have hr : Selector.realizes t A B 82 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 155) (rev := false) (d := 82) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 40 91 118 10 96 = [70] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1950 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 157 → positive (val t A B rest) [43, 52] := by
  intro hv
  have hr : Selector.realizes t A B 82 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 157) (rev := false) (d := 82) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 40 87 122 3 112 = [43, 52] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1951 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 158 → positive (val t A B rest) [3, 12] := by
  intro hv
  have hr : Selector.realizes t B A 82 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 158) (rev := true) (d := 82) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 122 3 112 = [3, 12] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1952 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 157 → positive (val t A B rest) [46, 56] := by
  intro hv
  have hr : Selector.realizes t A B 82 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 157) (rev := false) (d := 82) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 40 87 122 3 96 = [46, 56] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1992 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 159 → positive (val t A B rest) [43, 52] := by
  intro hv
  have hr : Selector.realizes t A B 82 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 159) (rev := false) (d := 82) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 40 83 126 3 112 = [43, 52] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1993 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 160 → positive (val t A B rest) [3, 12] := by
  intro hv
  have hr : Selector.realizes t B A 82 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 160) (rev := true) (d := 82) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 83 126 3 112 = [3, 12] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1994 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 159 → positive (val t A B rest) [46, 56] := by
  intro hv
  have hr : Selector.realizes t A B 82 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 159) (rev := false) (d := 82) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 40 83 126 3 96 = [46, 56] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2046 (agree : Realizes G t 241638) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [145, 147, 149, 151, 153, 155, 157, 159] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 82, ∀ j ∉ Joint.decode 82, Census.bit 241638 i j = true →
      (36 : Nat).testBit i.val ≠ (36 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 82) :=
    ⟨by decide,fun i => (36 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 82).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 82 →
      (univ \ Joint.decode 82).min' (by decide) ∈ J →
      ∃ i ∈ ([45, 41, 37, 33, 13, 9, 5, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 145) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 145) (rev := false) (d := 82) (i := 45) (by decide) rfl).mpr
      (show Selector.realizes t A B 82 45 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 147) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 147) (rev := false) (d := 82) (i := 41) (by decide) rfl).mpr
      (show Selector.realizes t A B 82 41 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 149) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 149) (rev := false) (d := 82) (i := 37) (by decide) rfl).mpr
      (show Selector.realizes t A B 82 37 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 151) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 151) (rev := false) (d := 82) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t A B 82 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 153) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 153) (rev := false) (d := 82) (i := 13) (by decide) rfl).mpr
      (show Selector.realizes t A B 82 13 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 155) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 155) (rev := false) (d := 82) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t A B 82 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 157) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 157) (rev := false) (d := 82) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t A B 82 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 159) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 159) (rev := false) (d := 82) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 82 1 from ⟨z,hi⟩)

theorem row2047 (agree : Realizes G t 241638) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [146, 148, 150, 152, 154, 156, 158, 160] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 82, ∀ j ∉ Joint.decode 82, Census.bit 241638 i j = true →
      (36 : Nat).testBit i.val ≠ (36 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 82) :=
    ⟨by decide,fun i => (36 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 82).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 82 →
      (univ \ Joint.decode 82).min' (by decide) ∈ J →
      ∃ i ∈ ([45, 41, 37, 33, 13, 9, 5, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 146) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 146) (rev := true) (d := 82) (i := 45) (by decide) rfl).mpr
      (show Selector.realizes t B A 82 45 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 148) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 148) (rev := true) (d := 82) (i := 41) (by decide) rfl).mpr
      (show Selector.realizes t B A 82 41 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 150) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 150) (rev := true) (d := 82) (i := 37) (by decide) rfl).mpr
      (show Selector.realizes t B A 82 37 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 152) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 152) (rev := true) (d := 82) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t B A 82 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 154) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 154) (rev := true) (d := 82) (i := 13) (by decide) rfl).mpr
      (show Selector.realizes t B A 82 13 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 156) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 156) (rev := true) (d := 82) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t B A 82 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 158) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 158) (rev := true) (d := 82) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t B A 82 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 160) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 160) (rev := true) (d := 82) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 82 1 from ⟨z,hi⟩)

theorem row2048 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 161 → positive (val t A B rest) [41, 43, 45] := by
  intro hv
  have hr : Selector.realizes t A B 81 46 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 161) (rev := false) (d := 81) (i := 46) (by decide) rfl).mp hv
  have h : rowsFast raw 40 127 81 11 80 = [41, 43, 45] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2049 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 162 → positive (val t A B rest) [1, 3, 5] := by
  intro hv
  have hr : Selector.realizes t B A 81 46 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 162) (rev := true) (d := 81) (i := 46) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 81 11 80 = [1, 3, 5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2084 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 163 → positive (val t A B rest) [41, 43, 45] := by
  intro hv
  have hr : Selector.realizes t A B 81 42 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 163) (rev := false) (d := 81) (i := 42) (by decide) rfl).mp hv
  have h : rowsFast raw 40 123 85 11 80 = [41, 43, 45] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2085 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 164 → positive (val t A B rest) [1, 3, 5] := by
  intro hv
  have hr : Selector.realizes t B A 81 42 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 164) (rev := true) (d := 81) (i := 42) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 85 11 80 = [1, 3, 5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2118 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 165 → positive (val t A B rest) [43, 60] := by
  intro hv
  have hr : Selector.realizes t A B 81 38 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 165) (rev := false) (d := 81) (i := 38) (by decide) rfl).mp hv
  have h : rowsFast raw 40 119 89 112 9 = [43, 60] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2119 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 166 → positive (val t A B rest) [3, 20] := by
  intro hv
  have hr : Selector.realizes t B A 81 38 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 166) (rev := true) (d := 81) (i := 38) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 89 112 9 = [3, 20] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2122 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 165 → positive (val t A B rest) [46, 63] := by
  intro hv
  have hr : Selector.realizes t A B 81 38 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 165) (rev := false) (d := 81) (i := 38) (by decide) rfl).mp hv
  have h : rowsFast raw 40 119 89 96 9 = [46, 63] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2143 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 166 → positive (val t A B rest) [1, 5, 18, 22] := by
  intro hv
  have hr : Selector.realizes t B A 81 38 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 166) (rev := true) (d := 81) (i := 38) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 89 80 9 = [1, 5, 18, 22] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2174 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 167 → positive (val t A B rest) [43, 60] := by
  intro hv
  have hr : Selector.realizes t A B 81 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 167) (rev := false) (d := 81) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 40 115 93 112 9 = [43, 60] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2175 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 168 → positive (val t A B rest) [3, 20] := by
  intro hv
  have hr : Selector.realizes t B A 81 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 168) (rev := true) (d := 81) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 93 112 9 = [3, 20] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2178 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 167 → positive (val t A B rest) [46, 63] := by
  intro hv
  have hr : Selector.realizes t A B 81 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 167) (rev := false) (d := 81) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 40 115 93 96 9 = [46, 63] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2193 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 168 → positive (val t A B rest) [1, 5, 18, 22] := by
  intro hv
  have hr : Selector.realizes t B A 81 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 168) (rev := true) (d := 81) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 93 80 9 = [1, 5, 18, 22] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2216 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 169 → positive (val t A B rest) [43] := by
  intro hv
  have hr : Selector.realizes t A B 81 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 169) (rev := false) (d := 81) (i := 14) (by decide) rfl).mp hv
  have h : rowsFast raw 40 95 113 11 112 = [43] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2217 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 170 → positive (val t A B rest) [3] := by
  intro hv
  have hr : Selector.realizes t B A 81 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 170) (rev := true) (d := 81) (i := 14) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 113 11 112 = [3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2220 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 169 → positive (val t A B rest) [46] := by
  intro hv
  have hr : Selector.realizes t A B 81 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 169) (rev := false) (d := 81) (i := 14) (by decide) rfl).mp hv
  have h : rowsFast raw 40 95 113 11 96 = [46] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2222 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 169 → positive (val t A B rest) [52] := by
  intro hv
  have hr : Selector.realizes t A B 81 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 169) (rev := false) (d := 81) (i := 14) (by decide) rfl).mp hv
  have h : rowsFast raw 40 95 113 3 112 = [52] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2223 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 170 → positive (val t A B rest) [12] := by
  intro hv
  have hr : Selector.realizes t B A 81 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 170) (rev := true) (d := 81) (i := 14) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 113 3 112 = [12] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2226 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 169 → positive (val t A B rest) [60] := by
  intro hv
  have hr : Selector.realizes t A B 81 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 169) (rev := false) (d := 81) (i := 14) (by decide) rfl).mp hv
  have h : rowsFast raw 40 95 113 9 112 = [60] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2230 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 169 → positive (val t A B rest) [63] := by
  intro hv
  have hr : Selector.realizes t A B 81 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 169) (rev := false) (d := 81) (i := 14) (by decide) rfl).mp hv
  have h : rowsFast raw 40 95 113 9 96 = [63] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2258 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 171 → positive (val t A B rest) [43] := by
  intro hv
  have hr : Selector.realizes t A B 81 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 171) (rev := false) (d := 81) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 40 91 117 11 112 = [43] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2259 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 172 → positive (val t A B rest) [3] := by
  intro hv
  have hr : Selector.realizes t B A 81 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 172) (rev := true) (d := 81) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 0 91 117 11 112 = [3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2262 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 171 → positive (val t A B rest) [46] := by
  intro hv
  have hr : Selector.realizes t A B 81 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 171) (rev := false) (d := 81) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 40 91 117 11 96 = [46] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2264 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 171 → positive (val t A B rest) [52] := by
  intro hv
  have hr : Selector.realizes t A B 81 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 171) (rev := false) (d := 81) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 40 91 117 3 112 = [52] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2265 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 172 → positive (val t A B rest) [12] := by
  intro hv
  have hr : Selector.realizes t B A 81 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 172) (rev := true) (d := 81) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 0 91 117 3 112 = [12] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2268 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 171 → positive (val t A B rest) [60] := by
  intro hv
  have hr : Selector.realizes t A B 81 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 171) (rev := false) (d := 81) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 40 91 117 9 112 = [60] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2272 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 171 → positive (val t A B rest) [63] := by
  intro hv
  have hr : Selector.realizes t A B 81 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 171) (rev := false) (d := 81) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 40 91 117 9 96 = [63] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2326 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 173 → positive (val t A B rest) [43, 52] := by
  intro hv
  have hr : Selector.realizes t A B 81 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 173) (rev := false) (d := 81) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 40 87 121 3 112 = [43, 52] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2327 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 174 → positive (val t A B rest) [3, 12] := by
  intro hv
  have hr : Selector.realizes t B A 81 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 174) (rev := true) (d := 81) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 121 3 112 = [3, 12] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2368 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 175 → positive (val t A B rest) [43, 52] := by
  intro hv
  have hr : Selector.realizes t A B 81 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 175) (rev := false) (d := 81) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 40 83 125 3 112 = [43, 52] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2369 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 176 → positive (val t A B rest) [3, 12] := by
  intro hv
  have hr : Selector.realizes t B A 81 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 176) (rev := true) (d := 81) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 83 125 3 112 = [3, 12] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2422 (agree : Realizes G t 241638) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [161, 163, 165, 167, 169, 171, 173, 175] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 81, ∀ j ∉ Joint.decode 81, Census.bit 241638 i j = true →
      (36 : Nat).testBit i.val ≠ (36 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 81) :=
    ⟨by decide,fun i => (36 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 81).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 81 →
      (univ \ Joint.decode 81).min' (by decide) ∈ J →
      ∃ i ∈ ([46, 42, 38, 34, 14, 10, 6, 2] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 161) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 161) (rev := false) (d := 81) (i := 46) (by decide) rfl).mpr
      (show Selector.realizes t A B 81 46 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 163) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 163) (rev := false) (d := 81) (i := 42) (by decide) rfl).mpr
      (show Selector.realizes t A B 81 42 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 165) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 165) (rev := false) (d := 81) (i := 38) (by decide) rfl).mpr
      (show Selector.realizes t A B 81 38 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 167) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 167) (rev := false) (d := 81) (i := 34) (by decide) rfl).mpr
      (show Selector.realizes t A B 81 34 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 169) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 169) (rev := false) (d := 81) (i := 14) (by decide) rfl).mpr
      (show Selector.realizes t A B 81 14 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 171) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 171) (rev := false) (d := 81) (i := 10) (by decide) rfl).mpr
      (show Selector.realizes t A B 81 10 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 173) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 173) (rev := false) (d := 81) (i := 6) (by decide) rfl).mpr
      (show Selector.realizes t A B 81 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 175) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 175) (rev := false) (d := 81) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t A B 81 2 from ⟨z,hi⟩)

theorem row2423 (agree : Realizes G t 241638) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [162, 164, 166, 168, 170, 172, 174, 176] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 81, ∀ j ∉ Joint.decode 81, Census.bit 241638 i j = true →
      (36 : Nat).testBit i.val ≠ (36 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 81) :=
    ⟨by decide,fun i => (36 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 81).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 81 →
      (univ \ Joint.decode 81).min' (by decide) ∈ J →
      ∃ i ∈ ([46, 42, 38, 34, 14, 10, 6, 2] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 162) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 162) (rev := true) (d := 81) (i := 46) (by decide) rfl).mpr
      (show Selector.realizes t B A 81 46 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 164) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 164) (rev := true) (d := 81) (i := 42) (by decide) rfl).mpr
      (show Selector.realizes t B A 81 42 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 166) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 166) (rev := true) (d := 81) (i := 38) (by decide) rfl).mpr
      (show Selector.realizes t B A 81 38 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 168) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 168) (rev := true) (d := 81) (i := 34) (by decide) rfl).mpr
      (show Selector.realizes t B A 81 34 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 170) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 170) (rev := true) (d := 81) (i := 14) (by decide) rfl).mpr
      (show Selector.realizes t B A 81 14 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 172) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 172) (rev := true) (d := 81) (i := 10) (by decide) rfl).mpr
      (show Selector.realizes t B A 81 10 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 174) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 174) (rev := true) (d := 81) (i := 6) (by decide) rfl).mpr
      (show Selector.realizes t B A 81 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 176) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 176) (rev := true) (d := 81) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t B A 81 2 from ⟨z,hi⟩)

theorem row3794 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 241 → positive (val t A B rest) [41, 42] := by
  intro hv
  have hr : Selector.realizes t A B 44 83 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 241) (rev := false) (d := 44) (i := 83) (by decide) rfl).mp hv
  have h : rowsFast raw 40 127 44 11 36 = [41, 42] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3796 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 241 → positive (val t A B rest) [58, 59] := by
  intro hv
  have hr : Selector.realizes t A B 44 83 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 241) (rev := false) (d := 44) (i := 83) (by decide) rfl).mp hv
  have h : rowsFast raw 40 127 44 9 36 = [58, 59] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3798 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 241 → positive (val t A B rest) [65, 66] := by
  intro hv
  have hr : Selector.realizes t A B 44 83 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 241) (rev := false) (d := 44) (i := 83) (by decide) rfl).mp hv
  have h : rowsFast raw 40 127 44 10 36 = [65, 66] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3812 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 241 → positive (val t A B rest) [67, 68, 69, 70, 71] := by
  intro hv
  have hr : Selector.realizes t A B 44 83 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 241) (rev := false) (d := 44) (i := 83) (by decide) rfl).mp hv
  have h : rowsFast raw 40 127 44 10 32 = [67, 68, 69, 70, 71] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3832 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 243 → positive (val t A B rest) [43, 67] := by
  intro hv
  have hr : Selector.realizes t A B 44 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 243) (rev := false) (d := 44) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 40 125 46 112 10 = [43, 67] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3844 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 243 → positive (val t A B rest) [41, 42, 58, 59] := by
  intro hv
  have hr : Selector.realizes t A B 44 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 243) (rev := false) (d := 44) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 40 125 46 9 36 = [41, 42, 58, 59] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3846 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 243 → positive (val t A B rest) [41, 42, 65, 66] := by
  intro hv
  have hr : Selector.realizes t A B 44 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 243) (rev := false) (d := 44) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 40 125 46 36 10 = [41, 42, 65, 66] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3882 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 245 → positive (val t A B rest) [41, 42] := by
  intro hv
  have hr : Selector.realizes t A B 44 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 245) (rev := false) (d := 44) (i := 67) (by decide) rfl).mp hv
  have h : rowsFast raw 40 111 60 11 36 = [41, 42] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3884 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 245 → positive (val t A B rest) [43, 44] := by
  intro hv
  have hr : Selector.realizes t A B 44 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 245) (rev := false) (d := 44) (i := 67) (by decide) rfl).mp hv
  have h : rowsFast raw 40 111 60 11 48 = [43, 44] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3886 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 245 → positive (val t A B rest) [58, 59] := by
  intro hv
  have hr : Selector.realizes t A B 44 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 245) (rev := false) (d := 44) (i := 67) (by decide) rfl).mp hv
  have h : rowsFast raw 40 111 60 9 36 = [58, 59] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3892 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 245 → positive (val t A B rest) [67, 68] := by
  intro hv
  have hr : Selector.realizes t A B 44 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 245) (rev := false) (d := 44) (i := 67) (by decide) rfl).mp hv
  have h : rowsFast raw 40 111 60 10 48 = [67, 68] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3932 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 247 → positive (val t A B rest) [41, 42, 58, 59] := by
  intro hv
  have hr : Selector.realizes t A B 44 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 247) (rev := false) (d := 44) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 40 109 62 9 36 = [41, 42, 58, 59] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3936 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 247 → positive (val t A B rest) [41, 42, 65, 66] := by
  intro hv
  have hr : Selector.realizes t A B 44 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 247) (rev := false) (d := 44) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 40 109 62 36 10 = [41, 42, 65, 66] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3938 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 247 → positive (val t A B rest) [43, 46, 67, 70] := by
  intro hv
  have hr : Selector.realizes t A B 44 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 247) (rev := false) (d := 44) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 40 109 62 96 10 = [43, 46, 67, 70] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3974 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 249 → positive (val t A B rest) [52, 56] := by
  intro hv
  have hr : Selector.realizes t A B 44 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 249) (rev := false) (d := 44) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 40 63 108 3 96 = [52, 56] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3978 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 249 → positive (val t A B rest) [60, 63] := by
  intro hv
  have hr : Selector.realizes t A B 44 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 249) (rev := false) (d := 44) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 40 63 108 9 96 = [60, 63] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3982 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 249 → positive (val t A B rest) [67, 70] := by
  intro hv
  have hr : Selector.realizes t A B 44 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 249) (rev := false) (d := 44) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 40 63 108 10 96 = [67, 70] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4020 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 251 → positive (val t A B rest) [41, 42, 58, 59] := by
  intro hv
  have hr : Selector.realizes t A B 44 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 251) (rev := false) (d := 44) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 40 61 110 9 36 = [41, 42, 58, 59] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4022 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 251 → positive (val t A B rest) [43, 46, 60, 63] := by
  intro hv
  have hr : Selector.realizes t A B 44 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 251) (rev := false) (d := 44) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 40 61 110 9 96 = [43, 46, 60, 63] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4024 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 251 → positive (val t A B rest) [41, 42, 65, 66] := by
  intro hv
  have hr : Selector.realizes t A B 44 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 251) (rev := false) (d := 44) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 40 61 110 36 10 = [41, 42, 65, 66] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4026 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 251 → positive (val t A B rest) [43, 44, 67, 68] := by
  intro hv
  have hr : Selector.realizes t A B 44 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 251) (rev := false) (d := 44) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 40 61 110 48 10 = [43, 44, 67, 68] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4058 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 253 → positive (val t A B rest) [43] := by
  intro hv
  have hr : Selector.realizes t A B 44 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 253) (rev := false) (d := 44) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 40 47 124 11 112 = [43] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4078 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 253 → positive (val t A B rest) [70] := by
  intro hv
  have hr : Selector.realizes t A B 44 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 253) (rev := false) (d := 44) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 40 47 124 10 96 = [70] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4122 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 255 → positive (val t A B rest) [43, 60] := by
  intro hv
  have hr : Selector.realizes t A B 44 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 255) (rev := false) (d := 44) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 40 45 126 9 112 = [43, 60] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4134 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 255 → positive (val t A B rest) [41, 42, 58, 59] := by
  intro hv
  have hr : Selector.realizes t A B 44 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 255) (rev := false) (d := 44) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 40 45 126 9 36 = [41, 42, 58, 59] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4140 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 255 → positive (val t A B rest) [41, 42, 65, 66] := by
  intro hv
  have hr : Selector.realizes t A B 44 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 255) (rev := false) (d := 44) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 40 45 126 36 10 = [41, 42, 65, 66] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4172 (agree : Realizes G t 241638) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [241, 243, 245, 247, 249, 251, 253, 255] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 44, ∀ j ∉ Joint.decode 44, Census.bit 241638 i j = true →
      (80 : Nat).testBit i.val ≠ (80 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 44) :=
    ⟨by decide,fun i => (80 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 44).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 44 →
      (univ \ Joint.decode 44).min' (by decide) ∈ J →
      ∃ i ∈ ([83, 81, 67, 65, 19, 17, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 241) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 241) (rev := false) (d := 44) (i := 83) (by decide) rfl).mpr
      (show Selector.realizes t A B 44 83 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 243) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 243) (rev := false) (d := 44) (i := 81) (by decide) rfl).mpr
      (show Selector.realizes t A B 44 81 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 245) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 245) (rev := false) (d := 44) (i := 67) (by decide) rfl).mpr
      (show Selector.realizes t A B 44 67 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 247) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 247) (rev := false) (d := 44) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t A B 44 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 249) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 249) (rev := false) (d := 44) (i := 19) (by decide) rfl).mpr
      (show Selector.realizes t A B 44 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 251) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 251) (rev := false) (d := 44) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t A B 44 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 253) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 253) (rev := false) (d := 44) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t A B 44 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 255) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 255) (rev := false) (d := 44) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 44 1 from ⟨z,hi⟩)

theorem row5846 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 337 → positive (val t A B rest) [43, 52] := by
  intro hv
  have hr : Selector.realizes t A B 19 108 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 337) (rev := false) (d := 19) (i := 108) (by decide) rfl).mp hv
  have h : rowsFast raw 40 127 19 112 3 = [43, 52] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5847 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 338 → positive (val t A B rest) [3, 12] := by
  intro hv
  have hr : Selector.realizes t B A 19 108 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 338) (rev := true) (d := 19) (i := 108) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 19 112 3 = [3, 12] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5888 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 339 → positive (val t A B rest) [43] := by
  intro hv
  have hr : Selector.realizes t A B 19 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 339) (rev := false) (d := 19) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 40 119 27 112 11 = [43] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5889 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 340 → positive (val t A B rest) [3] := by
  intro hv
  have hr : Selector.realizes t B A 19 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 340) (rev := true) (d := 19) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 27 112 11 = [3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5890 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 339 → positive (val t A B rest) [44] := by
  intro hv
  have hr : Selector.realizes t A B 19 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 339) (rev := false) (d := 19) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 40 119 27 48 11 = [44] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5894 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 339 → positive (val t A B rest) [52] := by
  intro hv
  have hr : Selector.realizes t A B 19 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 339) (rev := false) (d := 19) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 40 119 27 112 3 = [52] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5908 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 339 → positive (val t A B rest) [70] := by
  intro hv
  have hr : Selector.realizes t A B 19 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 339) (rev := false) (d := 19) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 40 119 27 96 10 = [70] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5940 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 341 → positive (val t A B rest) [43, 44] := by
  intro hv
  have hr : Selector.realizes t A B 19 76 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 341) (rev := false) (d := 19) (i := 76) (by decide) rfl).mp hv
  have h : rowsFast raw 40 95 51 11 48 = [43, 44] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5941 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 342 → positive (val t A B rest) [3, 4] := by
  intro hv
  have hr : Selector.realizes t B A 19 76 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 342) (rev := true) (d := 19) (i := 76) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 51 11 48 = [3, 4] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5966 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 341 → positive (val t A B rest) [41, 43, 45, 49, 52, 55] := by
  intro hv
  have hr : Selector.realizes t A B 19 76 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 341) (rev := false) (d := 19) (i := 76) (by decide) rfl).mp hv
  have h : rowsFast raw 40 95 51 80 3 = [41, 43, 45, 49, 52, 55] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5967 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 342 → positive (val t A B rest) [1, 3, 5, 9, 12, 15] := by
  intro hv
  have hr : Selector.realizes t B A 19 76 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 342) (rev := true) (d := 19) (i := 76) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 51 80 3 = [1, 3, 5, 9, 12, 15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5988 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 343 → positive (val t A B rest) [41, 43, 45] := by
  intro hv
  have hr : Selector.realizes t A B 19 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 343) (rev := false) (d := 19) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 40 87 59 80 11 = [41, 43, 45] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5989 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 344 → positive (val t A B rest) [1, 3, 5] := by
  intro hv
  have hr : Selector.realizes t B A 19 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 344) (rev := true) (d := 19) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 59 80 11 = [1, 3, 5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6024 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 345 → positive (val t A B rest) [41, 43, 45] := by
  intro hv
  have hr : Selector.realizes t A B 19 44 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 345) (rev := false) (d := 19) (i := 44) (by decide) rfl).mp hv
  have h : rowsFast raw 40 63 83 11 80 = [41, 43, 45] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6025 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 346 → positive (val t A B rest) [1, 3, 5] := by
  intro hv
  have hr : Selector.realizes t B A 19 44 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 346) (rev := true) (d := 19) (i := 44) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 83 11 80 = [1, 3, 5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6066 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 347 → positive (val t A B rest) [41, 42] := by
  intro hv
  have hr : Selector.realizes t A B 19 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 347) (rev := false) (d := 19) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 40 55 91 36 11 = [41, 42] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6067 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 348 → positive (val t A B rest) [1, 2] := by
  intro hv
  have hr : Selector.realizes t B A 19 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 348) (rev := true) (d := 19) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 91 36 11 = [1, 2] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6068 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 347 → positive (val t A B rest) [43, 44] := by
  intro hv
  have hr : Selector.realizes t A B 19 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 347) (rev := false) (d := 19) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 40 55 91 48 11 = [43, 44] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6069 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 348 → positive (val t A B rest) [3, 4] := by
  intro hv
  have hr : Selector.realizes t B A 19 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 348) (rev := true) (d := 19) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 91 48 11 = [3, 4] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6128 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 349 → positive (val t A B rest) [43] := by
  intro hv
  have hr : Selector.realizes t A B 19 12 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 349) (rev := false) (d := 19) (i := 12) (by decide) rfl).mp hv
  have h : rowsFast raw 40 31 115 11 112 = [43] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6129 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 350 → positive (val t A B rest) [3] := by
  intro hv
  have hr : Selector.realizes t B A 19 12 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 350) (rev := true) (d := 19) (i := 12) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 115 11 112 = [3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6130 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 349 → positive (val t A B rest) [44] := by
  intro hv
  have hr : Selector.realizes t A B 19 12 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 349) (rev := false) (d := 19) (i := 12) (by decide) rfl).mp hv
  have h : rowsFast raw 40 31 115 11 48 = [44] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6134 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 349 → positive (val t A B rest) [52] := by
  intro hv
  have hr : Selector.realizes t A B 19 12 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 349) (rev := false) (d := 19) (i := 12) (by decide) rfl).mp hv
  have h : rowsFast raw 40 31 115 3 112 = [52] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6148 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 349 → positive (val t A B rest) [70] := by
  intro hv
  have hr : Selector.realizes t A B 19 12 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 349) (rev := false) (d := 19) (i := 12) (by decide) rfl).mp hv
  have h : rowsFast raw 40 31 115 10 96 = [70] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6166 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 351 → positive (val t A B rest) [43, 52] := by
  intro hv
  have hr : Selector.realizes t A B 19 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 351) (rev := false) (d := 19) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 40 23 123 3 112 = [43, 52] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6167 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 352 → positive (val t A B rest) [3, 12] := by
  intro hv
  have hr : Selector.realizes t B A 19 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 352) (rev := true) (d := 19) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 0 23 123 3 112 = [3, 12] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6202 (agree : Realizes G t 241638) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [337, 339, 341, 343, 345, 347, 349, 351] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 19, ∀ j ∉ Joint.decode 19, Census.bit 241638 i j = true →
      (72 : Nat).testBit i.val ≠ (72 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 19) :=
    ⟨by decide,fun i => (72 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 19).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 19 →
      (univ \ Joint.decode 19).min' (by decide) ∈ J →
      ∃ i ∈ ([108, 100, 76, 68, 44, 36, 12, 4] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 337) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 337) (rev := false) (d := 19) (i := 108) (by decide) rfl).mpr
      (show Selector.realizes t A B 19 108 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 339) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 339) (rev := false) (d := 19) (i := 100) (by decide) rfl).mpr
      (show Selector.realizes t A B 19 100 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 341) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 341) (rev := false) (d := 19) (i := 76) (by decide) rfl).mpr
      (show Selector.realizes t A B 19 76 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 343) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 343) (rev := false) (d := 19) (i := 68) (by decide) rfl).mpr
      (show Selector.realizes t A B 19 68 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 345) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 345) (rev := false) (d := 19) (i := 44) (by decide) rfl).mpr
      (show Selector.realizes t A B 19 44 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 347) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 347) (rev := false) (d := 19) (i := 36) (by decide) rfl).mpr
      (show Selector.realizes t A B 19 36 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 349) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 349) (rev := false) (d := 19) (i := 12) (by decide) rfl).mpr
      (show Selector.realizes t A B 19 12 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 351) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 351) (rev := false) (d := 19) (i := 4) (by decide) rfl).mpr
      (show Selector.realizes t A B 19 4 from ⟨z,hi⟩)

theorem row6203 (agree : Realizes G t 241638) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [338, 340, 342, 344, 346, 348, 350, 352] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 19, ∀ j ∉ Joint.decode 19, Census.bit 241638 i j = true →
      (72 : Nat).testBit i.val ≠ (72 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 19) :=
    ⟨by decide,fun i => (72 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 19).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 19 →
      (univ \ Joint.decode 19).min' (by decide) ∈ J →
      ∃ i ∈ ([108, 100, 76, 68, 44, 36, 12, 4] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 338) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 338) (rev := true) (d := 19) (i := 108) (by decide) rfl).mpr
      (show Selector.realizes t B A 19 108 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 340) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 340) (rev := true) (d := 19) (i := 100) (by decide) rfl).mpr
      (show Selector.realizes t B A 19 100 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 342) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 342) (rev := true) (d := 19) (i := 76) (by decide) rfl).mpr
      (show Selector.realizes t B A 19 76 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 344) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 344) (rev := true) (d := 19) (i := 68) (by decide) rfl).mpr
      (show Selector.realizes t B A 19 68 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 346) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 346) (rev := true) (d := 19) (i := 44) (by decide) rfl).mpr
      (show Selector.realizes t B A 19 44 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 348) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 348) (rev := true) (d := 19) (i := 36) (by decide) rfl).mpr
      (show Selector.realizes t B A 19 36 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 350) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 350) (rev := true) (d := 19) (i := 12) (by decide) rfl).mpr
      (show Selector.realizes t B A 19 12 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 352) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 352) (rev := true) (d := 19) (i := 4) (by decide) rfl).mpr
      (show Selector.realizes t B A 19 4 from ⟨z,hi⟩)

theorem row6885 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 386 → positive (val t A B rest) [3] := by
  intro hv
  have hr : Selector.realizes t B A 11 116 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 386) (rev := true) (d := 11) (i := 116) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 11 112 11 = [3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6886 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 385 → positive (val t A B rest) [44] := by
  intro hv
  have hr : Selector.realizes t A B 11 116 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 385) (rev := false) (d := 11) (i := 116) (by decide) rfl).mp hv
  have h : rowsFast raw 40 127 11 48 11 = [44] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6887 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 386 → positive (val t A B rest) [4] := by
  intro hv
  have hr : Selector.realizes t B A 11 116 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 386) (rev := true) (d := 11) (i := 116) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 11 48 11 = [4] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6888 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 385 → positive (val t A B rest) [46] := by
  intro hv
  have hr : Selector.realizes t A B 11 116 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 385) (rev := false) (d := 11) (i := 116) (by decide) rfl).mp hv
  have h : rowsFast raw 40 127 11 96 11 = [46] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6896 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 385 → positive (val t A B rest) [61] := by
  intro hv
  have hr : Selector.realizes t A B 11 116 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 385) (rev := false) (d := 11) (i := 116) (by decide) rfl).mp hv
  have h : rowsFast raw 40 127 11 48 9 = [61] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6897 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 386 → positive (val t A B rest) [21] := by
  intro hv
  have hr : Selector.realizes t B A 11 116 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 386) (rev := true) (d := 11) (i := 116) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 11 48 9 = [21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6898 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 385 → positive (val t A B rest) [63] := by
  intro hv
  have hr : Selector.realizes t A B 11 116 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 385) (rev := false) (d := 11) (i := 116) (by decide) rfl).mp hv
  have h : rowsFast raw 40 127 11 96 9 = [63] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6899 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 386 → positive (val t A B rest) [23] := by
  intro hv
  have hr : Selector.realizes t B A 11 116 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 386) (rev := true) (d := 11) (i := 116) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 11 96 9 = [23] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6904 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 385 → positive (val t A B rest) [70] := by
  intro hv
  have hr : Selector.realizes t A B 11 116 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 385) (rev := false) (d := 11) (i := 116) (by decide) rfl).mp hv
  have h : rowsFast raw 40 127 11 96 10 = [70] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6942 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 387 → positive (val t A B rest) [43, 46] := by
  intro hv
  have hr : Selector.realizes t A B 11 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 387) (rev := false) (d := 11) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 40 111 27 96 11 = [43, 46] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6943 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 388 → positive (val t A B rest) [3, 6] := by
  intro hv
  have hr : Selector.realizes t B A 11 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 388) (rev := true) (d := 11) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 27 96 11 = [3, 6] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6944 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 387 → positive (val t A B rest) [52, 56] := by
  intro hv
  have hr : Selector.realizes t A B 11 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 387) (rev := false) (d := 11) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 40 111 27 96 3 = [52, 56] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6945 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 388 → positive (val t A B rest) [12, 16] := by
  intro hv
  have hr : Selector.realizes t B A 11 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 388) (rev := true) (d := 11) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 27 96 3 = [12, 16] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6948 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 387 → positive (val t A B rest) [60, 63] := by
  intro hv
  have hr : Selector.realizes t A B 11 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 387) (rev := false) (d := 11) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 40 111 27 96 9 = [60, 63] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6949 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 388 → positive (val t A B rest) [20, 23] := by
  intro hv
  have hr : Selector.realizes t B A 11 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 388) (rev := true) (d := 11) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 27 96 9 = [20, 23] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6952 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 387 → positive (val t A B rest) [67, 70] := by
  intro hv
  have hr : Selector.realizes t A B 11 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 387) (rev := false) (d := 11) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 40 111 27 96 10 = [67, 70] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6953 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 388 → positive (val t A B rest) [27, 30] := by
  intro hv
  have hr : Selector.realizes t B A 11 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 388) (rev := true) (d := 11) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 27 96 10 = [27, 30] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6978 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 389 → positive (val t A B rest) [41, 43, 45] := by
  intro hv
  have hr : Selector.realizes t A B 11 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 389) (rev := false) (d := 11) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 40 95 43 80 11 = [41, 43, 45] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6979 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 390 → positive (val t A B rest) [1, 3, 5] := by
  intro hv
  have hr : Selector.realizes t B A 11 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 390) (rev := true) (d := 11) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 43 80 11 = [1, 3, 5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7008 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 391 → positive (val t A B rest) [43, 44] := by
  intro hv
  have hr : Selector.realizes t A B 11 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 391) (rev := false) (d := 11) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 40 79 59 11 48 = [43, 44] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7009 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 392 → positive (val t A B rest) [3, 4] := by
  intro hv
  have hr : Selector.realizes t B A 11 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 392) (rev := true) (d := 11) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 59 11 48 = [3, 4] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7010 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 391 → positive (val t A B rest) [60, 61] := by
  intro hv
  have hr : Selector.realizes t A B 11 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 391) (rev := false) (d := 11) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 40 79 59 9 48 = [60, 61] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7011 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 392 → positive (val t A B rest) [20, 21] := by
  intro hv
  have hr : Selector.realizes t B A 11 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 392) (rev := true) (d := 11) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 59 9 48 = [20, 21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7012 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 391 → positive (val t A B rest) [67, 68] := by
  intro hv
  have hr : Selector.realizes t A B 11 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 391) (rev := false) (d := 11) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 40 79 59 10 48 = [67, 68] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7013 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 392 → positive (val t A B rest) [27, 28] := by
  intro hv
  have hr : Selector.realizes t B A 11 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 392) (rev := true) (d := 11) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 59 10 48 = [27, 28] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7050 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 393 → positive (val t A B rest) [43, 44] := by
  intro hv
  have hr : Selector.realizes t A B 11 52 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 393) (rev := false) (d := 11) (i := 52) (by decide) rfl).mp hv
  have h : rowsFast raw 40 63 75 48 11 = [43, 44] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7051 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 394 → positive (val t A B rest) [3, 4] := by
  intro hv
  have hr : Selector.realizes t B A 11 52 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 394) (rev := true) (d := 11) (i := 52) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 75 48 11 = [3, 4] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7054 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 393 → positive (val t A B rest) [60, 61] := by
  intro hv
  have hr : Selector.realizes t A B 11 52 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 393) (rev := false) (d := 11) (i := 52) (by decide) rfl).mp hv
  have h : rowsFast raw 40 63 75 48 9 = [60, 61] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7055 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 394 → positive (val t A B rest) [20, 21] := by
  intro hv
  have hr : Selector.realizes t B A 11 52 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 394) (rev := true) (d := 11) (i := 52) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 75 48 9 = [20, 21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7058 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 393 → positive (val t A B rest) [67, 68] := by
  intro hv
  have hr : Selector.realizes t A B 11 52 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 393) (rev := false) (d := 11) (i := 52) (by decide) rfl).mp hv
  have h : rowsFast raw 40 63 75 48 10 = [67, 68] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7059 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 394 → positive (val t A B rest) [27, 28] := by
  intro hv
  have hr : Selector.realizes t B A 11 52 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 394) (rev := true) (d := 11) (i := 52) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 75 48 10 = [27, 28] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7066 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 393 → positive (val t A B rest) [45, 46, 47] := by
  intro hv
  have hr : Selector.realizes t A B 11 52 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 393) (rev := false) (d := 11) (i := 52) (by decide) rfl).mp hv
  have h : rowsFast raw 40 63 75 32 11 = [45, 46, 47] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7106 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 395 → positive (val t A B rest) [41, 43, 45] := by
  intro hv
  have hr : Selector.realizes t A B 11 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 395) (rev := false) (d := 11) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 40 47 91 11 80 = [41, 43, 45] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7107 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 396 → positive (val t A B rest) [1, 3, 5] := by
  intro hv
  have hr : Selector.realizes t B A 11 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 396) (rev := true) (d := 11) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 91 11 80 = [1, 3, 5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7154 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 397 → positive (val t A B rest) [43, 46] := by
  intro hv
  have hr : Selector.realizes t A B 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 397) (rev := false) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 40 31 107 11 96 = [43, 46] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7155 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 398 → positive (val t A B rest) [3, 6] := by
  intro hv
  have hr : Selector.realizes t B A 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 398) (rev := true) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 107 11 96 = [3, 6] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7156 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 397 → positive (val t A B rest) [52, 56] := by
  intro hv
  have hr : Selector.realizes t A B 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 397) (rev := false) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 40 31 107 3 96 = [52, 56] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7157 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 398 → positive (val t A B rest) [12, 16] := by
  intro hv
  have hr : Selector.realizes t B A 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 398) (rev := true) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 107 3 96 = [12, 16] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7158 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 397 → positive (val t A B rest) [60, 63] := by
  intro hv
  have hr : Selector.realizes t A B 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 397) (rev := false) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 40 31 107 9 96 = [60, 63] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7159 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 398 → positive (val t A B rest) [20, 23] := by
  intro hv
  have hr : Selector.realizes t B A 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 398) (rev := true) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 107 9 96 = [20, 23] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7160 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 397 → positive (val t A B rest) [67, 70] := by
  intro hv
  have hr : Selector.realizes t A B 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 397) (rev := false) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 40 31 107 10 96 = [67, 70] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7161 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 398 → positive (val t A B rest) [27, 30] := by
  intro hv
  have hr : Selector.realizes t B A 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 398) (rev := true) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 107 10 96 = [27, 30] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7185 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 400 → positive (val t A B rest) [3] := by
  intro hv
  have hr : Selector.realizes t B A 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 400) (rev := true) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 123 11 112 = [3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7186 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 399 → positive (val t A B rest) [44] := by
  intro hv
  have hr : Selector.realizes t A B 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 399) (rev := false) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 40 15 123 11 48 = [44] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7187 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 400 → positive (val t A B rest) [4] := by
  intro hv
  have hr : Selector.realizes t B A 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 400) (rev := true) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 123 11 48 = [4] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7188 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 399 → positive (val t A B rest) [46] := by
  intro hv
  have hr : Selector.realizes t A B 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 399) (rev := false) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 40 15 123 11 96 = [46] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7196 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 399 → positive (val t A B rest) [61] := by
  intro hv
  have hr : Selector.realizes t A B 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 399) (rev := false) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 40 15 123 9 48 = [61] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7197 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 400 → positive (val t A B rest) [21] := by
  intro hv
  have hr : Selector.realizes t B A 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 400) (rev := true) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 123 9 48 = [21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7198 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 399 → positive (val t A B rest) [63] := by
  intro hv
  have hr : Selector.realizes t A B 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 399) (rev := false) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 40 15 123 9 96 = [63] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7199 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 400 → positive (val t A B rest) [23] := by
  intro hv
  have hr : Selector.realizes t B A 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 400) (rev := true) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 123 9 96 = [23] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7204 (agree : Realizes G t 241638) (rest : Nat → Prop) :
    val t A B rest 399 → positive (val t A B rest) [70] := by
  intro hv
  have hr : Selector.realizes t A B 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 399) (rev := false) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 40 15 123 10 96 = [70] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7226 (agree : Realizes G t 241638) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [385, 387, 389, 391, 393, 395, 397, 399] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 11, ∀ j ∉ Joint.decode 11, Census.bit 241638 i j = true →
      (112 : Nat).testBit i.val ≠ (112 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 11) :=
    ⟨by decide,fun i => (112 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 11).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 11 →
      (univ \ Joint.decode 11).min' (by decide) ∈ J →
      ∃ i ∈ ([116, 100, 84, 68, 52, 36, 20, 4] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 385) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 385) (rev := false) (d := 11) (i := 116) (by decide) rfl).mpr
      (show Selector.realizes t A B 11 116 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 387) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 387) (rev := false) (d := 11) (i := 100) (by decide) rfl).mpr
      (show Selector.realizes t A B 11 100 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 389) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 389) (rev := false) (d := 11) (i := 84) (by decide) rfl).mpr
      (show Selector.realizes t A B 11 84 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 391) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 391) (rev := false) (d := 11) (i := 68) (by decide) rfl).mpr
      (show Selector.realizes t A B 11 68 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 393) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 393) (rev := false) (d := 11) (i := 52) (by decide) rfl).mpr
      (show Selector.realizes t A B 11 52 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 395) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 395) (rev := false) (d := 11) (i := 36) (by decide) rfl).mpr
      (show Selector.realizes t A B 11 36 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 397) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 397) (rev := false) (d := 11) (i := 20) (by decide) rfl).mpr
      (show Selector.realizes t A B 11 20 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 399) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 399) (rev := false) (d := 11) (i := 4) (by decide) rfl).mpr
      (show Selector.realizes t A B 11 4 from ⟨z,hi⟩)

theorem row7227 (agree : Realizes G t 241638) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [386, 388, 390, 392, 394, 396, 398, 400] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 11, ∀ j ∉ Joint.decode 11, Census.bit 241638 i j = true →
      (112 : Nat).testBit i.val ≠ (112 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 11) :=
    ⟨by decide,fun i => (112 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 11).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 11 →
      (univ \ Joint.decode 11).min' (by decide) ∈ J →
      ∃ i ∈ ([116, 100, 84, 68, 52, 36, 20, 4] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 386) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 386) (rev := true) (d := 11) (i := 116) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 116 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 388) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 388) (rev := true) (d := 11) (i := 100) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 100 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 390) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 390) (rev := true) (d := 11) (i := 84) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 84 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 392) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 392) (rev := true) (d := 11) (i := 68) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 68 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 394) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 394) (rev := true) (d := 11) (i := 52) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 52 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 396) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 396) (rev := true) (d := 11) (i := 36) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 36 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 398) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 398) (rev := true) (d := 11) (i := 20) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 20 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 400) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 400) (rev := true) (d := 11) (i := 4) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 4 from ⟨z,hi⟩)

#print axioms matched
end Section6Pilot.Attach241638
