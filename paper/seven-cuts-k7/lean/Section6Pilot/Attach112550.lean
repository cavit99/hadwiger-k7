import Section6Pilot.SlotCheckFast
import Section6Pilot.IndexBasic112550
namespace Section6Pilot.Attach112550
open C21 C21.Graph Finset Section6Pilot.Hub Section6Pilot.Route Section6Pilot.Joint
open Family Section6Pilot.Membership IndexBasic IndexBasic.Mask112550 SlotCheck SlotCheckFast
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
def raw : List Raw := [[11, 68, 48], [11, 4, 112], [11, 4, 48, 64], [11, 68, 16, 32], [11, 4, 80, 32], [11, 4, 16, 96], [11, 4, 16, 32, 64], [3, 68, 8, 48], [3, 4, 72, 48], [3, 4, 8, 112], [3, 4, 8, 48, 64], [3, 68, 8, 16, 32], [3, 4, 72, 16, 32], [3, 4, 8, 80, 32], [3, 4, 8, 16, 96], [3, 4, 8, 16, 32, 64], [9, 34, 68, 16], [9, 34, 4, 80], [9, 34, 4, 16, 64], [9, 2, 68, 48], [9, 2, 4, 112], [9, 2, 4, 48, 64], [9, 2, 68, 16, 32], [9, 2, 4, 80, 32], [9, 2, 4, 16, 96], [9, 2, 4, 16, 32, 64], [17, 10, 68, 32], [17, 10, 4, 96], [17, 10, 4, 32, 64], [1, 10, 68, 48], [1, 10, 4, 112], [1, 10, 4, 48, 64], [1, 10, 68, 16, 32], [1, 10, 4, 80, 32], [1, 10, 4, 16, 96], [1, 10, 4, 16, 32, 64], [17, 34, 68, 8], [17, 34, 4, 72], [17, 34, 4, 8, 64], [17, 2, 68, 8, 32], [17, 2, 4, 72, 32], [17, 2, 4, 8, 96], [17, 2, 4, 8, 32, 64], [1, 34, 68, 8, 16], [1, 34, 4, 72, 16], [1, 34, 4, 8, 80], [1, 34, 4, 8, 16, 64], [1, 2, 68, 8, 48], [1, 2, 4, 72, 48], [1, 2, 4, 8, 112], [1, 2, 4, 8, 48, 64], [1, 2, 68, 8, 16, 32], [1, 2, 4, 72, 16, 32], [1, 2, 4, 8, 80, 32], [1, 2, 4, 8, 16, 96]]
def lookup : Nat → Option Selector.Spec
  | 111 => some ⟨false,112,15⟩
  | 112 => some ⟨true,112,15⟩
  | 113 => some ⟨false,112,13⟩
  | 114 => some ⟨true,112,13⟩
  | 115 => some ⟨false,112,11⟩
  | 116 => some ⟨true,112,11⟩
  | 117 => some ⟨false,112,9⟩
  | 118 => some ⟨true,112,9⟩
  | 119 => some ⟨false,112,7⟩
  | 120 => some ⟨true,112,7⟩
  | 121 => some ⟨false,112,5⟩
  | 122 => some ⟨true,112,5⟩
  | 123 => some ⟨false,112,3⟩
  | 124 => some ⟨true,112,3⟩
  | 125 => some ⟨false,112,1⟩
  | 126 => some ⟨true,112,1⟩
  | 127 => some ⟨false,100,27⟩
  | 128 => some ⟨true,100,27⟩
  | 129 => some ⟨false,100,25⟩
  | 130 => some ⟨true,100,25⟩
  | 131 => some ⟨false,100,19⟩
  | 132 => some ⟨true,100,19⟩
  | 133 => some ⟨false,100,17⟩
  | 134 => some ⟨true,100,17⟩
  | 135 => some ⟨false,100,11⟩
  | 136 => some ⟨true,100,11⟩
  | 137 => some ⟨false,100,9⟩
  | 138 => some ⟨true,100,9⟩
  | 139 => some ⟨false,100,3⟩
  | 140 => some ⟨true,100,3⟩
  | 141 => some ⟨false,100,1⟩
  | 142 => some ⟨true,100,1⟩
  | 143 => some ⟨false,84,43⟩
  | 144 => some ⟨true,84,43⟩
  | 145 => some ⟨false,84,41⟩
  | 146 => some ⟨true,84,41⟩
  | 147 => some ⟨false,84,35⟩
  | 148 => some ⟨true,84,35⟩
  | 149 => some ⟨false,84,33⟩
  | 150 => some ⟨true,84,33⟩
  | 151 => some ⟨false,84,11⟩
  | 152 => some ⟨true,84,11⟩
  | 153 => some ⟨false,84,9⟩
  | 154 => some ⟨true,84,9⟩
  | 155 => some ⟨false,84,3⟩
  | 156 => some ⟨true,84,3⟩
  | 157 => some ⟨false,84,1⟩
  | 158 => some ⟨true,84,1⟩
  | 159 => some ⟨false,76,51⟩
  | 160 => some ⟨true,76,51⟩
  | 161 => some ⟨false,76,49⟩
  | 162 => some ⟨true,76,49⟩
  | 163 => some ⟨false,76,35⟩
  | 164 => some ⟨true,76,35⟩
  | 165 => some ⟨false,76,33⟩
  | 166 => some ⟨true,76,33⟩
  | 167 => some ⟨false,76,19⟩
  | 168 => some ⟨true,76,19⟩
  | 169 => some ⟨false,76,17⟩
  | 170 => some ⟨true,76,17⟩
  | 171 => some ⟨false,76,3⟩
  | 172 => some ⟨true,76,3⟩
  | 173 => some ⟨false,76,1⟩
  | 174 => some ⟨true,76,1⟩
  | 175 => some ⟨false,70,57⟩
  | 176 => some ⟨true,70,57⟩
  | 177 => some ⟨false,70,49⟩
  | 178 => some ⟨true,70,49⟩
  | 179 => some ⟨false,70,41⟩
  | 180 => some ⟨true,70,41⟩
  | 181 => some ⟨false,70,33⟩
  | 182 => some ⟨true,70,33⟩
  | 183 => some ⟨false,70,25⟩
  | 184 => some ⟨true,70,25⟩
  | 185 => some ⟨false,70,17⟩
  | 186 => some ⟨true,70,17⟩
  | 187 => some ⟨false,70,9⟩
  | 188 => some ⟨true,70,9⟩
  | 189 => some ⟨false,70,1⟩
  | 190 => some ⟨true,70,1⟩
  | 191 => some ⟨false,69,58⟩
  | 192 => some ⟨true,69,58⟩
  | 193 => some ⟨false,69,50⟩
  | 194 => some ⟨true,69,50⟩
  | 195 => some ⟨false,69,42⟩
  | 196 => some ⟨true,69,42⟩
  | 197 => some ⟨false,69,34⟩
  | 198 => some ⟨true,69,34⟩
  | 199 => some ⟨false,69,26⟩
  | 200 => some ⟨true,69,26⟩
  | 201 => some ⟨false,69,18⟩
  | 202 => some ⟨true,69,18⟩
  | 203 => some ⟨false,69,10⟩
  | 204 => some ⟨true,69,10⟩
  | 205 => some ⟨false,69,2⟩
  | 206 => some ⟨true,69,2⟩
  | 207 => some ⟨false,56,71⟩
  | 208 => some ⟨true,56,71⟩
  | 209 => some ⟨false,56,69⟩
  | 210 => some ⟨true,56,69⟩
  | 211 => some ⟨false,56,67⟩
  | 212 => some ⟨true,56,67⟩
  | 213 => some ⟨false,56,65⟩
  | 214 => some ⟨true,56,65⟩
  | 215 => some ⟨false,56,7⟩
  | 216 => some ⟨true,56,7⟩
  | 217 => some ⟨false,56,5⟩
  | 218 => some ⟨true,56,5⟩
  | 219 => some ⟨false,56,3⟩
  | 220 => some ⟨true,56,3⟩
  | 221 => some ⟨false,56,1⟩
  | 222 => some ⟨true,56,1⟩
  | 223 => some ⟨false,52,75⟩
  | 224 => some ⟨true,52,75⟩
  | 225 => some ⟨false,52,73⟩
  | 226 => some ⟨true,52,73⟩
  | 227 => some ⟨false,52,67⟩
  | 228 => some ⟨true,52,67⟩
  | 229 => some ⟨false,52,65⟩
  | 230 => some ⟨true,52,65⟩
  | 231 => some ⟨false,52,11⟩
  | 232 => some ⟨true,52,11⟩
  | 233 => some ⟨false,52,9⟩
  | 234 => some ⟨true,52,9⟩
  | 235 => some ⟨false,52,3⟩
  | 236 => some ⟨true,52,3⟩
  | 237 => some ⟨false,52,1⟩
  | 238 => some ⟨true,52,1⟩
  | 239 => some ⟨false,50,77⟩
  | 240 => some ⟨true,50,77⟩
  | 241 => some ⟨false,50,73⟩
  | 242 => some ⟨true,50,73⟩
  | 243 => some ⟨false,50,69⟩
  | 244 => some ⟨true,50,69⟩
  | 245 => some ⟨false,50,65⟩
  | 246 => some ⟨true,50,65⟩
  | 247 => some ⟨false,50,13⟩
  | 248 => some ⟨true,50,13⟩
  | 249 => some ⟨false,50,9⟩
  | 250 => some ⟨true,50,9⟩
  | 251 => some ⟨false,50,5⟩
  | 252 => some ⟨true,50,5⟩
  | 253 => some ⟨false,50,1⟩
  | 254 => some ⟨true,50,1⟩
  | 255 => some ⟨false,49,78⟩
  | 256 => some ⟨true,49,78⟩
  | 257 => some ⟨false,49,74⟩
  | 258 => some ⟨true,49,74⟩
  | 259 => some ⟨false,49,70⟩
  | 260 => some ⟨true,49,70⟩
  | 261 => some ⟨false,49,66⟩
  | 262 => some ⟨true,49,66⟩
  | 263 => some ⟨false,49,14⟩
  | 264 => some ⟨true,49,14⟩
  | 265 => some ⟨false,49,10⟩
  | 266 => some ⟨true,49,10⟩
  | 267 => some ⟨false,49,6⟩
  | 268 => some ⟨true,49,6⟩
  | 269 => some ⟨false,49,2⟩
  | 270 => some ⟨true,49,2⟩
  | 271 => some ⟨false,44,83⟩
  | 272 => some ⟨true,44,83⟩
  | 273 => some ⟨false,44,81⟩
  | 274 => some ⟨true,44,81⟩
  | 275 => some ⟨false,44,67⟩
  | 276 => some ⟨true,44,67⟩
  | 277 => some ⟨false,44,65⟩
  | 278 => some ⟨true,44,65⟩
  | 279 => some ⟨false,44,19⟩
  | 280 => some ⟨true,44,19⟩
  | 281 => some ⟨false,44,17⟩
  | 282 => some ⟨true,44,17⟩
  | 283 => some ⟨false,44,3⟩
  | 284 => some ⟨true,44,3⟩
  | 285 => some ⟨false,44,1⟩
  | 286 => some ⟨true,44,1⟩
  | 287 => some ⟨false,42,85⟩
  | 288 => some ⟨true,42,85⟩
  | 289 => some ⟨false,42,81⟩
  | 290 => some ⟨true,42,81⟩
  | 291 => some ⟨false,42,69⟩
  | 292 => some ⟨true,42,69⟩
  | 293 => some ⟨false,42,65⟩
  | 294 => some ⟨true,42,65⟩
  | 295 => some ⟨false,42,21⟩
  | 296 => some ⟨true,42,21⟩
  | 297 => some ⟨false,42,17⟩
  | 298 => some ⟨true,42,17⟩
  | 299 => some ⟨false,42,5⟩
  | 300 => some ⟨true,42,5⟩
  | 301 => some ⟨false,42,1⟩
  | 302 => some ⟨true,42,1⟩
  | 303 => some ⟨false,38,89⟩
  | 304 => some ⟨true,38,89⟩
  | 305 => some ⟨false,38,81⟩
  | 306 => some ⟨true,38,81⟩
  | 307 => some ⟨false,38,73⟩
  | 308 => some ⟨true,38,73⟩
  | 309 => some ⟨false,38,65⟩
  | 310 => some ⟨true,38,65⟩
  | 311 => some ⟨false,38,25⟩
  | 312 => some ⟨true,38,25⟩
  | 313 => some ⟨false,38,17⟩
  | 314 => some ⟨true,38,17⟩
  | 315 => some ⟨false,38,9⟩
  | 316 => some ⟨true,38,9⟩
  | 317 => some ⟨false,38,1⟩
  | 318 => some ⟨true,38,1⟩
  | 319 => some ⟨false,37,90⟩
  | 320 => some ⟨true,37,90⟩
  | 321 => some ⟨false,37,82⟩
  | 322 => some ⟨true,37,82⟩
  | 323 => some ⟨false,37,74⟩
  | 324 => some ⟨true,37,74⟩
  | 325 => some ⟨false,37,66⟩
  | 326 => some ⟨true,37,66⟩
  | 327 => some ⟨false,37,26⟩
  | 328 => some ⟨true,37,26⟩
  | 329 => some ⟨false,37,18⟩
  | 330 => some ⟨true,37,18⟩
  | 331 => some ⟨false,37,10⟩
  | 332 => some ⟨true,37,10⟩
  | 333 => some ⟨false,37,2⟩
  | 334 => some ⟨true,37,2⟩
  | 335 => some ⟨false,28,99⟩
  | 336 => some ⟨true,28,99⟩
  | 337 => some ⟨false,28,97⟩
  | 338 => some ⟨true,28,97⟩
  | 339 => some ⟨false,28,67⟩
  | 340 => some ⟨true,28,67⟩
  | 341 => some ⟨false,28,65⟩
  | 342 => some ⟨true,28,65⟩
  | 343 => some ⟨false,28,35⟩
  | 344 => some ⟨true,28,35⟩
  | 345 => some ⟨false,28,33⟩
  | 346 => some ⟨true,28,33⟩
  | 347 => some ⟨false,28,3⟩
  | 348 => some ⟨true,28,3⟩
  | 349 => some ⟨false,28,1⟩
  | 350 => some ⟨true,28,1⟩
  | 351 => some ⟨false,25,102⟩
  | 352 => some ⟨true,25,102⟩
  | 353 => some ⟨false,25,98⟩
  | 354 => some ⟨true,25,98⟩
  | 355 => some ⟨false,25,70⟩
  | 356 => some ⟨true,25,70⟩
  | 357 => some ⟨false,25,66⟩
  | 358 => some ⟨true,25,66⟩
  | 359 => some ⟨false,25,38⟩
  | 360 => some ⟨true,25,38⟩
  | 361 => some ⟨false,25,34⟩
  | 362 => some ⟨true,25,34⟩
  | 363 => some ⟨false,25,6⟩
  | 364 => some ⟨true,25,6⟩
  | 365 => some ⟨false,25,2⟩
  | 366 => some ⟨true,25,2⟩
  | 367 => some ⟨false,22,105⟩
  | 368 => some ⟨true,22,105⟩
  | 369 => some ⟨false,22,97⟩
  | 370 => some ⟨true,22,97⟩
  | 371 => some ⟨false,22,73⟩
  | 372 => some ⟨true,22,73⟩
  | 373 => some ⟨false,22,65⟩
  | 374 => some ⟨true,22,65⟩
  | 375 => some ⟨false,22,41⟩
  | 376 => some ⟨true,22,41⟩
  | 377 => some ⟨false,22,33⟩
  | 378 => some ⟨true,22,33⟩
  | 379 => some ⟨false,22,9⟩
  | 380 => some ⟨true,22,9⟩
  | 381 => some ⟨false,22,1⟩
  | 382 => some ⟨true,22,1⟩
  | 383 => some ⟨false,21,106⟩
  | 384 => some ⟨true,21,106⟩
  | 385 => some ⟨false,21,98⟩
  | 386 => some ⟨true,21,98⟩
  | 387 => some ⟨false,21,74⟩
  | 388 => some ⟨true,21,74⟩
  | 389 => some ⟨false,21,66⟩
  | 390 => some ⟨true,21,66⟩
  | 391 => some ⟨false,21,42⟩
  | 392 => some ⟨true,21,42⟩
  | 393 => some ⟨false,21,34⟩
  | 394 => some ⟨true,21,34⟩
  | 395 => some ⟨false,21,10⟩
  | 396 => some ⟨true,21,10⟩
  | 397 => some ⟨false,21,2⟩
  | 398 => some ⟨true,21,2⟩
  | 399 => some ⟨false,14,113⟩
  | 400 => some ⟨true,14,113⟩
  | 401 => some ⟨false,14,97⟩
  | 402 => some ⟨true,14,97⟩
  | 403 => some ⟨false,14,81⟩
  | 404 => some ⟨true,14,81⟩
  | 405 => some ⟨false,14,65⟩
  | 406 => some ⟨true,14,65⟩
  | 407 => some ⟨false,14,49⟩
  | 408 => some ⟨true,14,49⟩
  | 409 => some ⟨false,14,33⟩
  | 410 => some ⟨true,14,33⟩
  | 411 => some ⟨false,14,17⟩
  | 412 => some ⟨true,14,17⟩
  | 413 => some ⟨false,14,1⟩
  | 414 => some ⟨true,14,1⟩
  | 415 => some ⟨false,13,114⟩
  | 416 => some ⟨true,13,114⟩
  | 417 => some ⟨false,13,98⟩
  | 418 => some ⟨true,13,98⟩
  | 419 => some ⟨false,13,82⟩
  | 420 => some ⟨true,13,82⟩
  | 421 => some ⟨false,13,66⟩
  | 422 => some ⟨true,13,66⟩
  | 423 => some ⟨false,13,50⟩
  | 424 => some ⟨true,13,50⟩
  | 425 => some ⟨false,13,34⟩
  | 426 => some ⟨true,13,34⟩
  | 427 => some ⟨false,13,18⟩
  | 428 => some ⟨true,13,18⟩
  | 429 => some ⟨false,13,2⟩
  | 430 => some ⟨true,13,2⟩
  | 431 => some ⟨false,11,116⟩
  | 432 => some ⟨true,11,116⟩
  | 433 => some ⟨false,11,100⟩
  | 434 => some ⟨true,11,100⟩
  | 435 => some ⟨false,11,84⟩
  | 436 => some ⟨true,11,84⟩
  | 437 => some ⟨false,11,68⟩
  | 438 => some ⟨true,11,68⟩
  | 439 => some ⟨false,11,52⟩
  | 440 => some ⟨true,11,52⟩
  | 441 => some ⟨false,11,36⟩
  | 442 => some ⟨true,11,36⟩
  | 443 => some ⟨false,11,20⟩
  | 444 => some ⟨true,11,20⟩
  | 445 => some ⟨false,11,4⟩
  | 446 => some ⟨true,11,4⟩
  | 447 => some ⟨false,7,120⟩
  | 448 => some ⟨true,7,120⟩
  | 449 => some ⟨false,7,104⟩
  | 450 => some ⟨true,7,104⟩
  | 451 => some ⟨false,7,88⟩
  | 452 => some ⟨true,7,88⟩
  | 453 => some ⟨false,7,72⟩
  | 454 => some ⟨true,7,72⟩
  | 455 => some ⟨false,7,56⟩
  | 456 => some ⟨true,7,56⟩
  | 457 => some ⟨false,7,40⟩
  | 458 => some ⟨true,7,40⟩
  | 459 => some ⟨false,7,24⟩
  | 460 => some ⟨true,7,24⟩
  | 461 => some ⟨false,7,8⟩
  | 462 => some ⟨true,7,8⟩
  | _ => none

theorem matched : Matched raw ps := by
  have h : ∀ j : Fin 55, (parts (raw.get j)).Nodup ∧ (parts (raw.get j)).toFinset = ps.get j := by intro j; fin_cases j <;> decide +kernel
  exact ⟨rfl,fun j h1 h2 => h ⟨j,h1⟩⟩

theorem bounded : raw.all (fun w => w.all (fun u => u < 128)) = true := by decide +kernel

variable {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
abbrev val (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) (rest : Nat → Prop) :=
  Selector.valuation t A B ps lookup rest

theorem row288 (agree : Realizes G t 112550) (rest : Nat → Prop) :
    val t A B rest 112 → positive (val t A B rest) [25] := by
  intro hv
  have hr : Selector.realizes t B A 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 112) (rev := true) (d := 112) (i := 15) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 112 9 96 = [25] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row335 (agree : Realizes G t 112550) (rest : Nat → Prop) :
    val t A B rest 113 → positive (val t A B rest) [57, 76] := by
  intro hv
  have hr : Selector.realizes t A B 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 113) (rev := false) (d := 112) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 55 125 114 9 112 = [57, 76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row416 (agree : Realizes G t 112550) (rest : Nat → Prop) :
    val t A B rest 116 → positive (val t A B rest) [25] := by
  intro hv
  have hr : Selector.realizes t B A 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 116) (rev := true) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 116 9 96 = [25] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row491 (agree : Realizes G t 112550) (rest : Nat → Prop) :
    val t A B rest 117 → positive (val t A B rest) [57, 76] := by
  intro hv
  have hr : Selector.realizes t A B 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 117) (rev := false) (d := 112) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 55 121 118 9 112 = [57, 76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row492 (agree : Realizes G t 112550) (rest : Nat → Prop) :
    val t A B rest 118 → positive (val t A B rest) [2, 21] := by
  intro hv
  have hr : Selector.realizes t B A 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 118) (rev := true) (d := 112) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 118 9 112 = [2, 21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row845 (agree : Realizes G t 112550) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [111, 113, 115, 117, 119, 121, 123, 125] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 112, ∀ j ∉ Joint.decode 112, Census.bit 112550 i j = true →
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
  · refine positive_of_mem (i := 111) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 111) (rev := false) (d := 112) (i := 15) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 15 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 113) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 113) (rev := false) (d := 112) (i := 13) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 13 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 115) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 115) (rev := false) (d := 112) (i := 11) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 117) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 117) (rev := false) (d := 112) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 119) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 119) (rev := false) (d := 112) (i := 7) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 121) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 121) (rev := false) (d := 112) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 123) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 123) (rev := false) (d := 112) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 125) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 125) (rev := false) (d := 112) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 1 from ⟨z,hi⟩)

theorem row846 (agree : Realizes G t 112550) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [112, 114, 116, 118, 120, 122, 124, 126] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 112, ∀ j ∉ Joint.decode 112, Census.bit 112550 i j = true →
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
  · refine positive_of_mem (i := 112) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 112) (rev := true) (d := 112) (i := 15) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 15 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 114) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 114) (rev := true) (d := 112) (i := 13) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 13 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 116) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 116) (rev := true) (d := 112) (i := 11) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 118) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 118) (rev := true) (d := 112) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 120) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 120) (rev := true) (d := 112) (i := 7) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 122) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 122) (rev := true) (d := 112) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 124) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 124) (rev := true) (d := 112) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 126) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 126) (rev := true) (d := 112) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 1 from ⟨z,hi⟩)

theorem row5637 (agree : Realizes G t 112550) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [255, 257, 259, 261, 263, 265, 267, 269] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 49, ∀ j ∉ Joint.decode 49, Census.bit 112550 i j = true →
      (68 : Nat).testBit i.val ≠ (68 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 49) :=
    ⟨by decide,fun i => (68 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 49).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 49 →
      (univ \ Joint.decode 49).min' (by decide) ∈ J →
      ∃ i ∈ ([78, 74, 70, 66, 14, 10, 6, 2] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 255) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 255) (rev := false) (d := 49) (i := 78) (by decide) rfl).mpr
      (show Selector.realizes t A B 49 78 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 257) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 257) (rev := false) (d := 49) (i := 74) (by decide) rfl).mpr
      (show Selector.realizes t A B 49 74 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 259) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 259) (rev := false) (d := 49) (i := 70) (by decide) rfl).mpr
      (show Selector.realizes t A B 49 70 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 261) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 261) (rev := false) (d := 49) (i := 66) (by decide) rfl).mpr
      (show Selector.realizes t A B 49 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 263) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 263) (rev := false) (d := 49) (i := 14) (by decide) rfl).mpr
      (show Selector.realizes t A B 49 14 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 265) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 265) (rev := false) (d := 49) (i := 10) (by decide) rfl).mpr
      (show Selector.realizes t A B 49 10 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 267) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 267) (rev := false) (d := 49) (i := 6) (by decide) rfl).mpr
      (show Selector.realizes t A B 49 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 269) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 269) (rev := false) (d := 49) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t A B 49 2 from ⟨z,hi⟩)

theorem row6533 (agree : Realizes G t 112550) (rest : Nat → Prop) :
    val t A B rest 299 → positive (val t A B rest) [80] := by
  intro hv
  have hr : Selector.realizes t A B 42 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 299) (rev := false) (d := 42) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 55 47 122 9 96 = [80] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6589 (agree : Realizes G t 112550) (rest : Nat → Prop) :
    val t A B rest 301 → positive (val t A B rest) [80] := by
  intro hv
  have hr : Selector.realizes t A B 42 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 301) (rev := false) (d := 42) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 55 43 126 9 96 = [80] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6649 (agree : Realizes G t 112550) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [287, 289, 291, 293, 295, 297, 299, 301] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 42, ∀ j ∉ Joint.decode 42, Census.bit 112550 i j = true →
      (68 : Nat).testBit i.val ≠ (68 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 42) :=
    ⟨by decide,fun i => (68 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 42).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 42 →
      (univ \ Joint.decode 42).min' (by decide) ∈ J →
      ∃ i ∈ ([85, 81, 69, 65, 21, 17, 5, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 287) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 287) (rev := false) (d := 42) (i := 85) (by decide) rfl).mpr
      (show Selector.realizes t A B 42 85 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 289) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 289) (rev := false) (d := 42) (i := 81) (by decide) rfl).mpr
      (show Selector.realizes t A B 42 81 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 291) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 291) (rev := false) (d := 42) (i := 69) (by decide) rfl).mpr
      (show Selector.realizes t A B 42 69 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 293) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 293) (rev := false) (d := 42) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t A B 42 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 295) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 295) (rev := false) (d := 42) (i := 21) (by decide) rfl).mpr
      (show Selector.realizes t A B 42 21 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 297) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 297) (rev := false) (d := 42) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t A B 42 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 299) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 299) (rev := false) (d := 42) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t A B 42 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 301) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 301) (rev := false) (d := 42) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 42 1 from ⟨z,hi⟩)

theorem row10521 (agree : Realizes G t 112550) (rest : Nat → Prop) :
    val t A B rest 431 → positive (val t A B rest) [80] := by
  intro hv
  have hr : Selector.realizes t A B 11 116 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 431) (rev := false) (d := 11) (i := 116) (by decide) rfl).mp hv
  have h : rowsFast raw 55 127 11 96 9 = [80] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10522 (agree : Realizes G t 112550) (rest : Nat → Prop) :
    val t A B rest 432 → positive (val t A B rest) [25] := by
  intro hv
  have hr : Selector.realizes t B A 11 116 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 432) (rev := true) (d := 11) (i := 116) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 11 96 9 = [25] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11009 (agree : Realizes G t 112550) (rest : Nat → Prop) :
    val t A B rest 445 → positive (val t A B rest) [80] := by
  intro hv
  have hr : Selector.realizes t A B 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 445) (rev := false) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 55 15 123 9 96 = [80] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11010 (agree : Realizes G t 112550) (rest : Nat → Prop) :
    val t A B rest 446 → positive (val t A B rest) [25] := by
  intro hv
  have hr : Selector.realizes t B A 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 446) (rev := true) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 123 9 96 = [25] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11053 (agree : Realizes G t 112550) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [431, 433, 435, 437, 439, 441, 443, 445] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 11, ∀ j ∉ Joint.decode 11, Census.bit 112550 i j = true →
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
  · refine positive_of_mem (i := 431) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 431) (rev := false) (d := 11) (i := 116) (by decide) rfl).mpr
      (show Selector.realizes t A B 11 116 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 433) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 433) (rev := false) (d := 11) (i := 100) (by decide) rfl).mpr
      (show Selector.realizes t A B 11 100 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 435) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 435) (rev := false) (d := 11) (i := 84) (by decide) rfl).mpr
      (show Selector.realizes t A B 11 84 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 437) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 437) (rev := false) (d := 11) (i := 68) (by decide) rfl).mpr
      (show Selector.realizes t A B 11 68 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 439) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 439) (rev := false) (d := 11) (i := 52) (by decide) rfl).mpr
      (show Selector.realizes t A B 11 52 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 441) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 441) (rev := false) (d := 11) (i := 36) (by decide) rfl).mpr
      (show Selector.realizes t A B 11 36 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 443) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 443) (rev := false) (d := 11) (i := 20) (by decide) rfl).mpr
      (show Selector.realizes t A B 11 20 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 445) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 445) (rev := false) (d := 11) (i := 4) (by decide) rfl).mpr
      (show Selector.realizes t A B 11 4 from ⟨z,hi⟩)

theorem row11054 (agree : Realizes G t 112550) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [432, 434, 436, 438, 440, 442, 444, 446] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 11, ∀ j ∉ Joint.decode 11, Census.bit 112550 i j = true →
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
  · refine positive_of_mem (i := 432) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 432) (rev := true) (d := 11) (i := 116) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 116 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 434) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 434) (rev := true) (d := 11) (i := 100) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 100 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 436) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 436) (rev := true) (d := 11) (i := 84) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 84 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 438) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 438) (rev := true) (d := 11) (i := 68) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 68 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 440) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 440) (rev := true) (d := 11) (i := 52) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 52 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 442) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 442) (rev := true) (d := 11) (i := 36) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 36 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 444) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 444) (rev := true) (d := 11) (i := 20) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 20 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 446) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 446) (rev := true) (d := 11) (i := 4) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 4 from ⟨z,hi⟩)

#print axioms matched
end Section6Pilot.Attach112550
