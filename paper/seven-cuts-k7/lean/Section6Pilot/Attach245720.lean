import Section6Pilot.SlotCheckFast
import Section6Pilot.IndexBasic245720
namespace Section6Pilot.Attach245720
open C21 C21.Graph Finset Section6Pilot.Hub Section6Pilot.Route Section6Pilot.Joint
open Family Section6Pilot.Membership IndexBasic IndexBasic.Mask245720 SlotCheck SlotCheckFast
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
def raw : List Raw := [[7, 72, 48], [7, 8, 112], [7, 8, 48, 64], [7, 72, 16, 32], [7, 8, 80, 32], [7, 8, 16, 96], [7, 8, 16, 32, 64], [3, 12, 112], [3, 12, 48, 64], [3, 12, 80, 32], [3, 12, 16, 96], [3, 12, 16, 32, 64], [3, 4, 72, 48], [3, 4, 8, 112], [3, 4, 8, 48, 64], [3, 4, 72, 16, 32], [3, 4, 8, 80, 32], [3, 4, 8, 16, 96], [3, 4, 8, 16, 32, 64], [5, 2, 72, 48], [5, 2, 8, 112], [5, 2, 8, 48, 64], [5, 2, 72, 16, 32], [5, 2, 8, 80, 32], [5, 2, 8, 16, 96], [5, 2, 8, 16, 32, 64], [1, 6, 72, 48], [1, 6, 8, 112], [1, 6, 8, 48, 64], [1, 6, 72, 16, 32], [1, 6, 8, 80, 32], [1, 6, 8, 16, 96], [1, 6, 8, 16, 32, 64], [1, 2, 12, 112], [1, 2, 12, 48, 64], [1, 2, 12, 80, 32], [1, 2, 12, 16, 96], [1, 2, 12, 16, 32, 64], [1, 2, 4, 72, 48], [1, 2, 4, 8, 112], [1, 2, 4, 8, 48, 64], [1, 2, 4, 72, 16, 32], [1, 2, 4, 8, 80, 32], [1, 2, 4, 8, 16, 96]]
def lookup : Nat → Option Selector.Spec
  | 89 => some ⟨false,112,15⟩
  | 90 => some ⟨true,112,15⟩
  | 91 => some ⟨false,112,13⟩
  | 92 => some ⟨true,112,13⟩
  | 93 => some ⟨false,112,11⟩
  | 94 => some ⟨true,112,11⟩
  | 95 => some ⟨false,112,9⟩
  | 96 => some ⟨true,112,9⟩
  | 97 => some ⟨false,112,7⟩
  | 98 => some ⟨true,112,7⟩
  | 99 => some ⟨false,112,5⟩
  | 100 => some ⟨true,112,5⟩
  | 101 => some ⟨false,112,3⟩
  | 102 => some ⟨true,112,3⟩
  | 103 => some ⟨false,112,1⟩
  | 104 => some ⟨true,112,1⟩
  | 105 => some ⟨false,104,23⟩
  | 106 => some ⟨true,104,23⟩
  | 107 => some ⟨false,104,21⟩
  | 108 => some ⟨true,104,21⟩
  | 109 => some ⟨false,104,19⟩
  | 110 => some ⟨true,104,19⟩
  | 111 => some ⟨false,104,17⟩
  | 112 => some ⟨true,104,17⟩
  | 113 => some ⟨false,104,7⟩
  | 114 => some ⟨true,104,7⟩
  | 115 => some ⟨false,104,5⟩
  | 116 => some ⟨true,104,5⟩
  | 117 => some ⟨false,104,3⟩
  | 118 => some ⟨true,104,3⟩
  | 119 => some ⟨false,104,1⟩
  | 120 => some ⟨true,104,1⟩
  | 121 => some ⟨false,88,39⟩
  | 122 => some ⟨true,88,39⟩
  | 123 => some ⟨false,88,37⟩
  | 124 => some ⟨true,88,37⟩
  | 125 => some ⟨false,88,35⟩
  | 126 => some ⟨true,88,35⟩
  | 127 => some ⟨false,88,33⟩
  | 128 => some ⟨true,88,33⟩
  | 129 => some ⟨false,88,7⟩
  | 130 => some ⟨true,88,7⟩
  | 131 => some ⟨false,88,5⟩
  | 132 => some ⟨true,88,5⟩
  | 133 => some ⟨false,88,3⟩
  | 134 => some ⟨true,88,3⟩
  | 135 => some ⟨false,88,1⟩
  | 136 => some ⟨true,88,1⟩
  | 137 => some ⟨false,76,51⟩
  | 138 => some ⟨true,76,51⟩
  | 139 => some ⟨false,76,49⟩
  | 140 => some ⟨true,76,49⟩
  | 141 => some ⟨false,76,35⟩
  | 142 => some ⟨true,76,35⟩
  | 143 => some ⟨false,76,33⟩
  | 144 => some ⟨true,76,33⟩
  | 145 => some ⟨false,76,19⟩
  | 146 => some ⟨true,76,19⟩
  | 147 => some ⟨false,76,17⟩
  | 148 => some ⟨true,76,17⟩
  | 149 => some ⟨false,76,3⟩
  | 150 => some ⟨true,76,3⟩
  | 151 => some ⟨false,76,1⟩
  | 152 => some ⟨true,76,1⟩
  | 153 => some ⟨false,74,53⟩
  | 154 => some ⟨true,74,53⟩
  | 155 => some ⟨false,74,49⟩
  | 156 => some ⟨true,74,49⟩
  | 157 => some ⟨false,74,37⟩
  | 158 => some ⟨true,74,37⟩
  | 159 => some ⟨false,74,33⟩
  | 160 => some ⟨true,74,33⟩
  | 161 => some ⟨false,74,21⟩
  | 162 => some ⟨true,74,21⟩
  | 163 => some ⟨false,74,17⟩
  | 164 => some ⟨true,74,17⟩
  | 165 => some ⟨false,74,5⟩
  | 166 => some ⟨true,74,5⟩
  | 167 => some ⟨false,74,1⟩
  | 168 => some ⟨true,74,1⟩
  | 169 => some ⟨false,73,54⟩
  | 170 => some ⟨true,73,54⟩
  | 171 => some ⟨false,73,50⟩
  | 172 => some ⟨true,73,50⟩
  | 173 => some ⟨false,73,38⟩
  | 174 => some ⟨true,73,38⟩
  | 175 => some ⟨false,73,34⟩
  | 176 => some ⟨true,73,34⟩
  | 177 => some ⟨false,73,22⟩
  | 178 => some ⟨true,73,22⟩
  | 179 => some ⟨false,73,18⟩
  | 180 => some ⟨true,73,18⟩
  | 181 => some ⟨false,73,6⟩
  | 182 => some ⟨true,73,6⟩
  | 183 => some ⟨false,73,2⟩
  | 184 => some ⟨true,73,2⟩
  | 185 => some ⟨false,67,60⟩
  | 186 => some ⟨true,67,60⟩
  | 187 => some ⟨false,67,52⟩
  | 188 => some ⟨true,67,52⟩
  | 189 => some ⟨false,67,44⟩
  | 190 => some ⟨true,67,44⟩
  | 191 => some ⟨false,67,36⟩
  | 192 => some ⟨true,67,36⟩
  | 193 => some ⟨false,67,28⟩
  | 194 => some ⟨true,67,28⟩
  | 195 => some ⟨false,67,20⟩
  | 196 => some ⟨true,67,20⟩
  | 197 => some ⟨false,67,12⟩
  | 198 => some ⟨true,67,12⟩
  | 199 => some ⟨false,67,4⟩
  | 200 => some ⟨true,67,4⟩
  | 201 => some ⟨false,56,71⟩
  | 202 => some ⟨true,56,71⟩
  | 203 => some ⟨false,56,69⟩
  | 204 => some ⟨true,56,69⟩
  | 205 => some ⟨false,56,67⟩
  | 206 => some ⟨true,56,67⟩
  | 207 => some ⟨false,56,65⟩
  | 208 => some ⟨true,56,65⟩
  | 209 => some ⟨false,56,7⟩
  | 210 => some ⟨true,56,7⟩
  | 211 => some ⟨false,56,5⟩
  | 212 => some ⟨true,56,5⟩
  | 213 => some ⟨false,56,3⟩
  | 214 => some ⟨true,56,3⟩
  | 215 => some ⟨false,56,1⟩
  | 216 => some ⟨true,56,1⟩
  | 217 => some ⟨false,52,75⟩
  | 218 => some ⟨true,52,75⟩
  | 219 => some ⟨false,52,73⟩
  | 220 => some ⟨true,52,73⟩
  | 221 => some ⟨false,52,67⟩
  | 222 => some ⟨true,52,67⟩
  | 223 => some ⟨false,52,65⟩
  | 224 => some ⟨true,52,65⟩
  | 225 => some ⟨false,52,11⟩
  | 226 => some ⟨true,52,11⟩
  | 227 => some ⟨false,52,9⟩
  | 228 => some ⟨true,52,9⟩
  | 229 => some ⟨false,52,3⟩
  | 230 => some ⟨true,52,3⟩
  | 231 => some ⟨false,52,1⟩
  | 232 => some ⟨true,52,1⟩
  | 233 => some ⟨false,50,77⟩
  | 234 => some ⟨true,50,77⟩
  | 235 => some ⟨false,50,73⟩
  | 236 => some ⟨true,50,73⟩
  | 237 => some ⟨false,50,69⟩
  | 238 => some ⟨true,50,69⟩
  | 239 => some ⟨false,50,65⟩
  | 240 => some ⟨true,50,65⟩
  | 241 => some ⟨false,50,13⟩
  | 242 => some ⟨true,50,13⟩
  | 243 => some ⟨false,50,9⟩
  | 244 => some ⟨true,50,9⟩
  | 245 => some ⟨false,50,5⟩
  | 246 => some ⟨true,50,5⟩
  | 247 => some ⟨false,50,1⟩
  | 248 => some ⟨true,50,1⟩
  | 249 => some ⟨false,49,78⟩
  | 250 => some ⟨true,49,78⟩
  | 251 => some ⟨false,49,74⟩
  | 252 => some ⟨true,49,74⟩
  | 253 => some ⟨false,49,70⟩
  | 254 => some ⟨true,49,70⟩
  | 255 => some ⟨false,49,66⟩
  | 256 => some ⟨true,49,66⟩
  | 257 => some ⟨false,49,14⟩
  | 258 => some ⟨true,49,14⟩
  | 259 => some ⟨false,49,10⟩
  | 260 => some ⟨true,49,10⟩
  | 261 => some ⟨false,49,6⟩
  | 262 => some ⟨true,49,6⟩
  | 263 => some ⟨false,49,2⟩
  | 264 => some ⟨true,49,2⟩
  | 265 => some ⟨false,44,83⟩
  | 266 => some ⟨true,44,83⟩
  | 267 => some ⟨false,44,81⟩
  | 268 => some ⟨true,44,81⟩
  | 269 => some ⟨false,44,67⟩
  | 270 => some ⟨true,44,67⟩
  | 271 => some ⟨false,44,65⟩
  | 272 => some ⟨true,44,65⟩
  | 273 => some ⟨false,44,19⟩
  | 274 => some ⟨true,44,19⟩
  | 275 => some ⟨false,44,17⟩
  | 276 => some ⟨true,44,17⟩
  | 277 => some ⟨false,44,3⟩
  | 278 => some ⟨true,44,3⟩
  | 279 => some ⟨false,44,1⟩
  | 280 => some ⟨true,44,1⟩
  | 281 => some ⟨false,42,85⟩
  | 282 => some ⟨true,42,85⟩
  | 283 => some ⟨false,42,81⟩
  | 284 => some ⟨true,42,81⟩
  | 285 => some ⟨false,42,69⟩
  | 286 => some ⟨true,42,69⟩
  | 287 => some ⟨false,42,65⟩
  | 288 => some ⟨true,42,65⟩
  | 289 => some ⟨false,42,21⟩
  | 290 => some ⟨true,42,21⟩
  | 291 => some ⟨false,42,17⟩
  | 292 => some ⟨true,42,17⟩
  | 293 => some ⟨false,42,5⟩
  | 294 => some ⟨true,42,5⟩
  | 295 => some ⟨false,42,1⟩
  | 296 => some ⟨true,42,1⟩
  | 297 => some ⟨false,41,86⟩
  | 298 => some ⟨true,41,86⟩
  | 299 => some ⟨false,41,82⟩
  | 300 => some ⟨true,41,82⟩
  | 301 => some ⟨false,41,70⟩
  | 302 => some ⟨true,41,70⟩
  | 303 => some ⟨false,41,66⟩
  | 304 => some ⟨true,41,66⟩
  | 305 => some ⟨false,41,22⟩
  | 306 => some ⟨true,41,22⟩
  | 307 => some ⟨false,41,18⟩
  | 308 => some ⟨true,41,18⟩
  | 309 => some ⟨false,41,6⟩
  | 310 => some ⟨true,41,6⟩
  | 311 => some ⟨false,41,2⟩
  | 312 => some ⟨true,41,2⟩
  | 313 => some ⟨false,35,92⟩
  | 314 => some ⟨true,35,92⟩
  | 315 => some ⟨false,35,84⟩
  | 316 => some ⟨true,35,84⟩
  | 317 => some ⟨false,35,76⟩
  | 318 => some ⟨true,35,76⟩
  | 319 => some ⟨false,35,68⟩
  | 320 => some ⟨true,35,68⟩
  | 321 => some ⟨false,35,28⟩
  | 322 => some ⟨true,35,28⟩
  | 323 => some ⟨false,35,20⟩
  | 324 => some ⟨true,35,20⟩
  | 325 => some ⟨false,35,12⟩
  | 326 => some ⟨true,35,12⟩
  | 327 => some ⟨false,35,4⟩
  | 328 => some ⟨true,35,4⟩
  | 329 => some ⟨false,28,99⟩
  | 330 => some ⟨true,28,99⟩
  | 331 => some ⟨false,28,97⟩
  | 332 => some ⟨true,28,97⟩
  | 333 => some ⟨false,28,67⟩
  | 334 => some ⟨true,28,67⟩
  | 335 => some ⟨false,28,65⟩
  | 336 => some ⟨true,28,65⟩
  | 337 => some ⟨false,28,35⟩
  | 338 => some ⟨true,28,35⟩
  | 339 => some ⟨false,28,33⟩
  | 340 => some ⟨true,28,33⟩
  | 341 => some ⟨false,28,3⟩
  | 342 => some ⟨true,28,3⟩
  | 343 => some ⟨false,28,1⟩
  | 344 => some ⟨true,28,1⟩
  | 345 => some ⟨false,26,101⟩
  | 346 => some ⟨true,26,101⟩
  | 347 => some ⟨false,26,97⟩
  | 348 => some ⟨true,26,97⟩
  | 349 => some ⟨false,26,69⟩
  | 350 => some ⟨true,26,69⟩
  | 351 => some ⟨false,26,65⟩
  | 352 => some ⟨true,26,65⟩
  | 353 => some ⟨false,26,37⟩
  | 354 => some ⟨true,26,37⟩
  | 355 => some ⟨false,26,33⟩
  | 356 => some ⟨true,26,33⟩
  | 357 => some ⟨false,26,5⟩
  | 358 => some ⟨true,26,5⟩
  | 359 => some ⟨false,26,1⟩
  | 360 => some ⟨true,26,1⟩
  | 361 => some ⟨false,25,102⟩
  | 362 => some ⟨true,25,102⟩
  | 363 => some ⟨false,25,98⟩
  | 364 => some ⟨true,25,98⟩
  | 365 => some ⟨false,25,70⟩
  | 366 => some ⟨true,25,70⟩
  | 367 => some ⟨false,25,66⟩
  | 368 => some ⟨true,25,66⟩
  | 369 => some ⟨false,25,38⟩
  | 370 => some ⟨true,25,38⟩
  | 371 => some ⟨false,25,34⟩
  | 372 => some ⟨true,25,34⟩
  | 373 => some ⟨false,25,6⟩
  | 374 => some ⟨true,25,6⟩
  | 375 => some ⟨false,25,2⟩
  | 376 => some ⟨true,25,2⟩
  | 377 => some ⟨false,19,108⟩
  | 378 => some ⟨true,19,108⟩
  | 379 => some ⟨false,19,100⟩
  | 380 => some ⟨true,19,100⟩
  | 381 => some ⟨false,19,76⟩
  | 382 => some ⟨true,19,76⟩
  | 383 => some ⟨false,19,68⟩
  | 384 => some ⟨true,19,68⟩
  | 385 => some ⟨false,19,44⟩
  | 386 => some ⟨true,19,44⟩
  | 387 => some ⟨false,19,36⟩
  | 388 => some ⟨true,19,36⟩
  | 389 => some ⟨false,19,12⟩
  | 390 => some ⟨true,19,12⟩
  | 391 => some ⟨false,19,4⟩
  | 392 => some ⟨true,19,4⟩
  | 393 => some ⟨false,14,113⟩
  | 394 => some ⟨true,14,113⟩
  | 395 => some ⟨false,14,97⟩
  | 396 => some ⟨true,14,97⟩
  | 397 => some ⟨false,14,81⟩
  | 398 => some ⟨true,14,81⟩
  | 399 => some ⟨false,14,65⟩
  | 400 => some ⟨true,14,65⟩
  | 401 => some ⟨false,14,49⟩
  | 402 => some ⟨true,14,49⟩
  | 403 => some ⟨false,14,33⟩
  | 404 => some ⟨true,14,33⟩
  | 405 => some ⟨false,14,17⟩
  | 406 => some ⟨true,14,17⟩
  | 407 => some ⟨false,14,1⟩
  | 408 => some ⟨true,14,1⟩
  | 409 => some ⟨false,13,114⟩
  | 410 => some ⟨true,13,114⟩
  | 411 => some ⟨false,13,98⟩
  | 412 => some ⟨true,13,98⟩
  | 413 => some ⟨false,13,82⟩
  | 414 => some ⟨true,13,82⟩
  | 415 => some ⟨false,13,66⟩
  | 416 => some ⟨true,13,66⟩
  | 417 => some ⟨false,13,50⟩
  | 418 => some ⟨true,13,50⟩
  | 419 => some ⟨false,13,34⟩
  | 420 => some ⟨true,13,34⟩
  | 421 => some ⟨false,13,18⟩
  | 422 => some ⟨true,13,18⟩
  | 423 => some ⟨false,13,2⟩
  | 424 => some ⟨true,13,2⟩
  | 425 => some ⟨false,11,116⟩
  | 426 => some ⟨true,11,116⟩
  | 427 => some ⟨false,11,100⟩
  | 428 => some ⟨true,11,100⟩
  | 429 => some ⟨false,11,84⟩
  | 430 => some ⟨true,11,84⟩
  | 431 => some ⟨false,11,68⟩
  | 432 => some ⟨true,11,68⟩
  | 433 => some ⟨false,11,52⟩
  | 434 => some ⟨true,11,52⟩
  | 435 => some ⟨false,11,36⟩
  | 436 => some ⟨true,11,36⟩
  | 437 => some ⟨false,11,20⟩
  | 438 => some ⟨true,11,20⟩
  | 439 => some ⟨false,11,4⟩
  | 440 => some ⟨true,11,4⟩
  | 441 => some ⟨false,7,120⟩
  | 442 => some ⟨true,7,120⟩
  | 443 => some ⟨false,7,104⟩
  | 444 => some ⟨true,7,104⟩
  | 445 => some ⟨false,7,88⟩
  | 446 => some ⟨true,7,88⟩
  | 447 => some ⟨false,7,72⟩
  | 448 => some ⟨true,7,72⟩
  | 449 => some ⟨false,7,56⟩
  | 450 => some ⟨true,7,56⟩
  | 451 => some ⟨false,7,40⟩
  | 452 => some ⟨true,7,40⟩
  | 453 => some ⟨false,7,24⟩
  | 454 => some ⟨true,7,24⟩
  | 455 => some ⟨false,7,8⟩
  | 456 => some ⟨true,7,8⟩
  | _ => none

theorem matched : Matched raw ps := by
  have h : ∀ j : Fin 44, (parts (raw.get j)).Nodup ∧ (parts (raw.get j)).toFinset = ps.get j := by intro j; fin_cases j <;> decide +kernel
  exact ⟨rfl,fun j h1 h2 => h ⟨j,h1⟩⟩

theorem bounded : raw.all (fun w => w.all (fun u => u < 128)) = true := by decide +kernel

variable {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
abbrev val (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) (rest : Nat → Prop) :=
  Selector.valuation t A B ps lookup rest
theorem row210 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 89 → positive (val t A B rest) [46] := by
  intro hv
  have hr : Selector.realizes t A B 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 89) (rev := false) (d := 112) (i := 15) (by decide) rfl).mp hv
  have h : rowsFast raw 44 127 112 7 112 = [46] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row211 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 90 → positive (val t A B rest) [2] := by
  intro hv
  have hr : Selector.realizes t B A 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 90) (rev := true) (d := 112) (i := 15) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 112 7 112 = [2] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row214 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 89 → positive (val t A B rest) [50] := by
  intro hv
  have hr : Selector.realizes t A B 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 89) (rev := false) (d := 112) (i := 15) (by decide) rfl).mp hv
  have h : rowsFast raw 44 127 112 7 96 = [50] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row217 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 90 → positive (val t A B rest) [21] := by
  intro hv
  have hr : Selector.realizes t B A 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 90) (rev := true) (d := 112) (i := 15) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 112 5 112 = [21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row218 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 89 → positive (val t A B rest) [68] := by
  intro hv
  have hr : Selector.realizes t A B 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 89) (rev := false) (d := 112) (i := 15) (by decide) rfl).mp hv
  have h : rowsFast raw 44 127 112 5 80 = [68] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row221 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 90 → positive (val t A B rest) [25] := by
  intro hv
  have hr : Selector.realizes t B A 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 90) (rev := true) (d := 112) (i := 15) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 112 5 96 = [25] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row222 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 89 → positive (val t A B rest) [72] := by
  intro hv
  have hr : Selector.realizes t A B 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 89) (rev := false) (d := 112) (i := 15) (by decide) rfl).mp hv
  have h : rowsFast raw 44 127 112 6 112 = [72] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row223 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 90 → positive (val t A B rest) [28] := by
  intro hv
  have hr : Selector.realizes t B A 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 90) (rev := true) (d := 112) (i := 15) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 112 6 112 = [28] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row225 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 90 → positive (val t A B rest) [31] := by
  intro hv
  have hr : Selector.realizes t B A 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 90) (rev := true) (d := 112) (i := 15) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 112 6 80 = [31] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row227 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 90 → positive (val t A B rest) [32] := by
  intro hv
  have hr : Selector.realizes t B A 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 90) (rev := true) (d := 112) (i := 15) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 112 6 96 = [32] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row231 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 90 → positive (val t A B rest) [8, 14] := by
  intro hv
  have hr : Selector.realizes t B A 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 90) (rev := true) (d := 112) (i := 15) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 112 3 112 = [8, 14] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row232 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 89 → positive (val t A B rest) [54, 61] := by
  intro hv
  have hr : Selector.realizes t A B 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 89) (rev := false) (d := 112) (i := 15) (by decide) rfl).mp hv
  have h : rowsFast raw 44 127 112 3 80 = [54, 61] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row241 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 90 → positive (val t A B rest) [8, 34] := by
  intro hv
  have hr : Selector.realizes t B A 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 90) (rev := true) (d := 112) (i := 15) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 112 12 112 = [8, 34] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row266 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 91 → positive (val t A B rest) [46, 65] := by
  intro hv
  have hr : Selector.realizes t A B 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 91) (rev := false) (d := 112) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 44 125 114 5 112 = [46, 65] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row267 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 92 → positive (val t A B rest) [2, 21] := by
  intro hv
  have hr : Selector.realizes t B A 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 92) (rev := true) (d := 112) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 114 5 112 = [2, 21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row270 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 91 → positive (val t A B rest) [50, 69] := by
  intro hv
  have hr : Selector.realizes t A B 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 91) (rev := false) (d := 112) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 44 125 114 5 96 = [50, 69] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row304 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 93 → positive (val t A B rest) [46, 52, 58] := by
  intro hv
  have hr : Selector.realizes t A B 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 93) (rev := false) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 44 123 116 3 112 = [46, 52, 58] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row305 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 94 → positive (val t A B rest) [2, 8, 14] := by
  intro hv
  have hr : Selector.realizes t B A 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 94) (rev := true) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 116 3 112 = [2, 8, 14] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row306 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 93 → positive (val t A B rest) [49, 54, 61] := by
  intro hv
  have hr : Selector.realizes t A B 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 93) (rev := false) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 44 123 116 3 80 = [49, 54, 61] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row308 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 93 → positive (val t A B rest) [50, 55, 62] := by
  intro hv
  have hr : Selector.realizes t A B 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 93) (rev := false) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 44 123 116 3 96 = [50, 55, 62] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row310 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 93 → positive (val t A B rest) [65, 72, 78, 84] := by
  intro hv
  have hr : Selector.realizes t A B 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 93) (rev := false) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 44 123 116 2 112 = [65, 72, 78, 84] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row311 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 94 → positive (val t A B rest) [21, 28, 34, 40] := by
  intro hv
  have hr : Selector.realizes t B A 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 94) (rev := true) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 116 2 112 = [21, 28, 34, 40] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row336 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 95 → positive (val t A B rest) [46, 72] := by
  intro hv
  have hr : Selector.realizes t A B 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 95) (rev := false) (d := 112) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 44 121 118 112 6 = [46, 72] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row337 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 96 → positive (val t A B rest) [2, 28] := by
  intro hv
  have hr : Selector.realizes t B A 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 96) (rev := true) (d := 112) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 118 112 6 = [2, 28] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row339 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 96 → positive (val t A B rest) [5, 31] := by
  intro hv
  have hr : Selector.realizes t B A 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 96) (rev := true) (d := 112) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 118 80 6 = [5, 31] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row340 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 95 → positive (val t A B rest) [50, 76] := by
  intro hv
  have hr : Selector.realizes t A B 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 95) (rev := false) (d := 112) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 44 121 118 96 6 = [50, 76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row341 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 96 → positive (val t A B rest) [6, 32] := by
  intro hv
  have hr : Selector.realizes t B A 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 96) (rev := true) (d := 112) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 118 96 6 = [6, 32] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row376 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 97 → positive (val t A B rest) [46] := by
  intro hv
  have hr : Selector.realizes t A B 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 97) (rev := false) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 44 119 120 7 112 = [46] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row377 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 98 → positive (val t A B rest) [2] := by
  intro hv
  have hr : Selector.realizes t B A 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 98) (rev := true) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 120 7 112 = [2] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row379 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 98 → positive (val t A B rest) [5] := by
  intro hv
  have hr : Selector.realizes t B A 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 98) (rev := true) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 120 7 80 = [5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row380 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 97 → positive (val t A B rest) [50] := by
  intro hv
  have hr : Selector.realizes t A B 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 97) (rev := false) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 44 119 120 7 96 = [50] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row383 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 98 → positive (val t A B rest) [21] := by
  intro hv
  have hr : Selector.realizes t B A 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 98) (rev := true) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 120 5 112 = [21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row384 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 97 → positive (val t A B rest) [68] := by
  intro hv
  have hr : Selector.realizes t A B 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 97) (rev := false) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 44 119 120 5 80 = [68] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row387 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 98 → positive (val t A B rest) [25] := by
  intro hv
  have hr : Selector.realizes t B A 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 98) (rev := true) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 120 5 96 = [25] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row388 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 97 → positive (val t A B rest) [72] := by
  intro hv
  have hr : Selector.realizes t A B 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 97) (rev := false) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 44 119 120 6 112 = [72] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row389 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 98 → positive (val t A B rest) [28] := by
  intro hv
  have hr : Selector.realizes t B A 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 98) (rev := true) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 120 6 112 = [28] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row391 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 98 → positive (val t A B rest) [31] := by
  intro hv
  have hr : Selector.realizes t B A 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 98) (rev := true) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 120 6 80 = [31] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row393 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 98 → positive (val t A B rest) [32] := by
  intro hv
  have hr : Selector.realizes t B A 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 98) (rev := true) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 120 6 96 = [32] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row401 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 98 → positive (val t A B rest) [8, 14] := by
  intro hv
  have hr : Selector.realizes t B A 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 98) (rev := true) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 120 3 112 = [8, 14] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row404 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 97 → positive (val t A B rest) [54, 61] := by
  intro hv
  have hr : Selector.realizes t A B 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 97) (rev := false) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 44 119 120 3 80 = [54, 61] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row434 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 99 → positive (val t A B rest) [46, 65] := by
  intro hv
  have hr : Selector.realizes t A B 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 99) (rev := false) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 44 117 122 5 112 = [46, 65] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row435 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 100 → positive (val t A B rest) [2, 21] := by
  intro hv
  have hr : Selector.realizes t B A 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 100) (rev := true) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 122 5 112 = [2, 21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row438 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 99 → positive (val t A B rest) [50, 69] := by
  intro hv
  have hr : Selector.realizes t A B 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 99) (rev := false) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 44 117 122 5 96 = [50, 69] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row475 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 102 → positive (val t A B rest) [8, 34] := by
  intro hv
  have hr : Selector.realizes t B A 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 102) (rev := true) (d := 112) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 124 112 12 = [8, 34] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row478 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 101 → positive (val t A B rest) [54, 80] := by
  intro hv
  have hr : Selector.realizes t A B 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 101) (rev := false) (d := 112) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 44 115 124 80 12 = [54, 80] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row482 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 101 → positive (val t A B rest) [46, 52, 58] := by
  intro hv
  have hr : Selector.realizes t A B 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 101) (rev := false) (d := 112) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 44 115 124 3 112 = [46, 52, 58] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row483 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 102 → positive (val t A B rest) [2, 8, 14] := by
  intro hv
  have hr : Selector.realizes t B A 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 102) (rev := true) (d := 112) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 124 3 112 = [2, 8, 14] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row484 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 101 → positive (val t A B rest) [49, 54, 61] := by
  intro hv
  have hr : Selector.realizes t A B 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 101) (rev := false) (d := 112) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 44 115 124 3 80 = [49, 54, 61] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row486 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 101 → positive (val t A B rest) [50, 55, 62] := by
  intro hv
  have hr : Selector.realizes t A B 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 101) (rev := false) (d := 112) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 44 115 124 3 96 = [50, 55, 62] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row490 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 101 → positive (val t A B rest) [65, 72, 78, 84] := by
  intro hv
  have hr : Selector.realizes t A B 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 101) (rev := false) (d := 112) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 44 115 124 2 112 = [65, 72, 78, 84] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row491 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 102 → positive (val t A B rest) [21, 28, 34, 40] := by
  intro hv
  have hr : Selector.realizes t B A 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 102) (rev := true) (d := 112) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 124 2 112 = [21, 28, 34, 40] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row504 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 101 → positive (val t A B rest) [46, 58, 65, 72, 84] := by
  intro hv
  have hr : Selector.realizes t A B 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 101) (rev := false) (d := 112) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 44 115 124 112 8 = [46, 58, 65, 72, 84] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row534 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 103 → positive (val t A B rest) [46, 72] := by
  intro hv
  have hr : Selector.realizes t A B 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 103) (rev := false) (d := 112) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 44 113 126 112 6 = [46, 72] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row535 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 104 → positive (val t A B rest) [2, 28] := by
  intro hv
  have hr : Selector.realizes t B A 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 104) (rev := true) (d := 112) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 113 126 112 6 = [2, 28] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row537 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 104 → positive (val t A B rest) [5, 31] := by
  intro hv
  have hr : Selector.realizes t B A 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 104) (rev := true) (d := 112) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 113 126 80 6 = [5, 31] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row538 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 103 → positive (val t A B rest) [50, 76] := by
  intro hv
  have hr : Selector.realizes t A B 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 103) (rev := false) (d := 112) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 44 113 126 96 6 = [50, 76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row539 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 104 → positive (val t A B rest) [6, 32] := by
  intro hv
  have hr : Selector.realizes t B A 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 104) (rev := true) (d := 112) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 113 126 96 6 = [6, 32] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row541 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 104 → positive (val t A B rest) [8, 34] := by
  intro hv
  have hr : Selector.realizes t B A 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 104) (rev := true) (d := 112) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 113 126 112 12 = [8, 34] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row572 (agree : Realizes G t 245720) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [89, 91, 93, 95, 97, 99, 101, 103] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 112, ∀ j ∉ Joint.decode 112, Census.bit 245720 i j = true →
      (12 : Nat).testBit i.val ≠ (12 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 112) :=
    ⟨by decide,fun i => (12 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 112).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 112 →
      (univ \ Joint.decode 112).min' (by decide) ∈ J →
      ∃ i ∈ ([15, 13, 11, 9, 7, 5, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 89) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 89) (rev := false) (d := 112) (i := 15) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 15 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 91) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 91) (rev := false) (d := 112) (i := 13) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 13 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 93) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 93) (rev := false) (d := 112) (i := 11) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 95) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 95) (rev := false) (d := 112) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 97) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 97) (rev := false) (d := 112) (i := 7) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 99) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 99) (rev := false) (d := 112) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 101) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 101) (rev := false) (d := 112) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 103) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 103) (rev := false) (d := 112) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 1 from ⟨z,hi⟩)

theorem row573 (agree : Realizes G t 245720) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [90, 92, 94, 96, 98, 100, 102, 104] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 112, ∀ j ∉ Joint.decode 112, Census.bit 245720 i j = true →
      (12 : Nat).testBit i.val ≠ (12 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 112) :=
    ⟨by decide,fun i => (12 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 112).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 112 →
      (univ \ Joint.decode 112).min' (by decide) ∈ J →
      ∃ i ∈ ([15, 13, 11, 9, 7, 5, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 90) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 90) (rev := true) (d := 112) (i := 15) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 15 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 92) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 92) (rev := true) (d := 112) (i := 13) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 13 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 94) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 94) (rev := true) (d := 112) (i := 11) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 96) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 96) (rev := true) (d := 112) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 98) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 98) (rev := true) (d := 112) (i := 7) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 100) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 100) (rev := true) (d := 112) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 102) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 102) (rev := true) (d := 112) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 104) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 104) (rev := true) (d := 112) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 1 from ⟨z,hi⟩)

theorem row597 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 106 → positive (val t A B rest) [8, 11, 34, 37] := by
  intro hv
  have hr : Selector.realizes t B A 104 23 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 106) (rev := true) (d := 104) (i := 23) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 104 12 96 = [8, 11, 34, 37] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row625 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 108 → positive (val t A B rest) [8, 11, 34, 37] := by
  intro hv
  have hr : Selector.realizes t B A 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 108) (rev := true) (d := 104) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 106 12 96 = [8, 11, 34, 37] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row663 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 110 → positive (val t A B rest) [11, 37] := by
  intro hv
  have hr : Selector.realizes t B A 104 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 110) (rev := true) (d := 104) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 108 96 12 = [11, 37] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row717 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 112 → positive (val t A B rest) [11, 37] := by
  intro hv
  have hr : Selector.realizes t B A 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 112) (rev := true) (d := 104) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 110 96 12 = [11, 37] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row769 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 114 → positive (val t A B rest) [1, 3] := by
  intro hv
  have hr : Selector.realizes t B A 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 114) (rev := true) (d := 104) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 120 7 48 = [1, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row775 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 114 → positive (val t A B rest) [8, 14] := by
  intro hv
  have hr : Selector.realizes t B A 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 114) (rev := true) (d := 104) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 120 3 112 = [8, 14] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row837 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 116 → positive (val t A B rest) [11, 37] := by
  intro hv
  have hr : Selector.realizes t B A 104 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 116) (rev := true) (d := 104) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 122 12 96 = [11, 37] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row871 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 118 → positive (val t A B rest) [2, 8, 14] := by
  intro hv
  have hr : Selector.realizes t B A 104 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 118) (rev := true) (d := 104) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 124 3 112 = [2, 8, 14] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row929 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 120 → positive (val t A B rest) [8, 11, 34, 37] := by
  intro hv
  have hr : Selector.realizes t B A 104 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 120) (rev := true) (d := 104) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 105 126 96 12 = [8, 11, 34, 37] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row961 (agree : Realizes G t 245720) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [106, 108, 110, 112, 114, 116, 118, 120] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 104, ∀ j ∉ Joint.decode 104, Census.bit 245720 i j = true →
      (16 : Nat).testBit i.val ≠ (16 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 104) :=
    ⟨by decide,fun i => (16 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 104).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 104 →
      (univ \ Joint.decode 104).min' (by decide) ∈ J →
      ∃ i ∈ ([23, 21, 19, 17, 7, 5, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 106) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 106) (rev := true) (d := 104) (i := 23) (by decide) rfl).mpr
      (show Selector.realizes t B A 104 23 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 108) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 108) (rev := true) (d := 104) (i := 21) (by decide) rfl).mpr
      (show Selector.realizes t B A 104 21 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 110) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 110) (rev := true) (d := 104) (i := 19) (by decide) rfl).mpr
      (show Selector.realizes t B A 104 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 112) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 112) (rev := true) (d := 104) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t B A 104 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 114) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 114) (rev := true) (d := 104) (i := 7) (by decide) rfl).mpr
      (show Selector.realizes t B A 104 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 116) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 116) (rev := true) (d := 104) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t B A 104 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 118) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 118) (rev := true) (d := 104) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t B A 104 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 120) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 120) (rev := true) (d := 104) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 104 1 from ⟨z,hi⟩)

theorem row1352 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 137 → positive (val t A B rest) [57, 60] := by
  intro hv
  have hr : Selector.realizes t A B 76 51 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 137) (rev := false) (d := 76) (i := 51) (by decide) rfl).mp hv
  have h : rowsFast raw 44 127 76 3 72 = [57, 60] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1356 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 137 → positive (val t A B rest) [71, 74] := by
  intro hv
  have hr : Selector.realizes t A B 76 51 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 137) (rev := false) (d := 76) (i := 51) (by decide) rfl).mp hv
  have h : rowsFast raw 44 127 76 6 72 = [71, 74] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1357 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 138 → positive (val t A B rest) [27, 30] := by
  intro hv
  have hr : Selector.realizes t B A 76 51 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 138) (rev := true) (d := 76) (i := 51) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 76 6 72 = [27, 30] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1359 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 138 → positive (val t A B rest) [8, 34] := by
  intro hv
  have hr : Selector.realizes t B A 76 51 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 138) (rev := true) (d := 76) (i := 51) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 76 112 12 = [8, 34] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1360 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 137 → positive (val t A B rest) [53, 79] := by
  intro hv
  have hr : Selector.realizes t A B 76 51 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 137) (rev := false) (d := 76) (i := 51) (by decide) rfl).mp hv
  have h : rowsFast raw 44 127 76 48 12 = [53, 79] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1361 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 138 → positive (val t A B rest) [9, 35] := by
  intro hv
  have hr : Selector.realizes t B A 76 51 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 138) (rev := true) (d := 76) (i := 51) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 76 48 12 = [9, 35] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1363 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 138 → positive (val t A B rest) [10, 36] := by
  intro hv
  have hr : Selector.realizes t B A 76 51 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 138) (rev := true) (d := 76) (i := 51) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 76 80 12 = [10, 36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1364 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 137 → positive (val t A B rest) [55, 81] := by
  intro hv
  have hr : Selector.realizes t A B 76 51 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 137) (rev := false) (d := 76) (i := 51) (by decide) rfl).mp hv
  have h : rowsFast raw 44 127 76 96 12 = [55, 81] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1365 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 138 → positive (val t A B rest) [11, 37] := by
  intro hv
  have hr : Selector.realizes t B A 76 51 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 138) (rev := true) (d := 76) (i := 51) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 76 96 12 = [11, 37] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1372 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 137 → positive (val t A B rest) [65, 66, 68, 69, 70] := by
  intro hv
  have hr : Selector.realizes t A B 76 51 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 137) (rev := false) (d := 76) (i := 51) (by decide) rfl).mp hv
  have h : rowsFast raw 44 127 76 5 64 = [65, 66, 68, 69, 70] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1388 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 137 → positive (val t A B rest) [50, 62, 69, 76, 88] := by
  intro hv
  have hr : Selector.realizes t A B 76 51 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 137) (rev := false) (d := 76) (i := 51) (by decide) rfl).mp hv
  have h : rowsFast raw 44 127 76 96 8 = [50, 62, 69, 76, 88] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1390 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 139 → positive (val t A B rest) [46, 72] := by
  intro hv
  have hr : Selector.realizes t A B 76 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 139) (rev := false) (d := 76) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 44 125 78 112 6 = [46, 72] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1391 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 140 → positive (val t A B rest) [2, 28] := by
  intro hv
  have hr : Selector.realizes t B A 76 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 140) (rev := true) (d := 76) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 78 112 6 = [2, 28] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1393 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 140 → positive (val t A B rest) [5, 31] := by
  intro hv
  have hr : Selector.realizes t B A 76 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 140) (rev := true) (d := 76) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 78 80 6 = [5, 31] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1394 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 139 → positive (val t A B rest) [50, 76] := by
  intro hv
  have hr : Selector.realizes t A B 76 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 139) (rev := false) (d := 76) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 44 125 78 96 6 = [50, 76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1395 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 140 → positive (val t A B rest) [6, 32] := by
  intro hv
  have hr : Selector.realizes t B A 76 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 140) (rev := true) (d := 76) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 78 96 6 = [6, 32] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1397 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 140 → positive (val t A B rest) [8, 34] := by
  intro hv
  have hr : Selector.realizes t B A 76 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 140) (rev := true) (d := 76) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 78 112 12 = [8, 34] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1415 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 140 → positive (val t A B rest) [1, 4, 27, 30] := by
  intro hv
  have hr : Selector.realizes t B A 76 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 140) (rev := true) (d := 76) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 78 72 6 = [1, 4, 27, 30] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1446 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 141 → positive (val t A B rest) [46, 49] := by
  intro hv
  have hr : Selector.realizes t A B 76 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 141) (rev := false) (d := 76) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 44 111 92 7 80 = [46, 49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1447 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 142 → positive (val t A B rest) [2, 5] := by
  intro hv
  have hr : Selector.realizes t B A 76 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 142) (rev := true) (d := 76) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 92 7 80 = [2, 5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1452 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 141 → positive (val t A B rest) [65, 68] := by
  intro hv
  have hr : Selector.realizes t A B 76 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 141) (rev := false) (d := 76) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 44 111 92 5 80 = [65, 68] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1455 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 142 → positive (val t A B rest) [27, 30] := by
  intro hv
  have hr : Selector.realizes t B A 76 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 142) (rev := true) (d := 76) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 92 6 72 = [27, 30] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1457 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 142 → positive (val t A B rest) [28, 31] := by
  intro hv
  have hr : Selector.realizes t B A 76 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 142) (rev := true) (d := 76) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 92 6 80 = [28, 31] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1500 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 143 → positive (val t A B rest) [46, 49, 65, 68] := by
  intro hv
  have hr : Selector.realizes t A B 76 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 143) (rev := false) (d := 76) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 44 109 94 5 80 = [46, 49, 65, 68] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1501 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 144 → positive (val t A B rest) [2, 5, 21, 24] := by
  intro hv
  have hr : Selector.realizes t B A 76 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 144) (rev := true) (d := 76) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 94 5 80 = [2, 5, 21, 24] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1503 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 144 → positive (val t A B rest) [1, 4, 27, 30] := by
  intro hv
  have hr : Selector.realizes t B A 76 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 144) (rev := true) (d := 76) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 94 72 6 = [1, 4, 27, 30] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1504 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 143 → positive (val t A B rest) [46, 50, 72, 76] := by
  intro hv
  have hr : Selector.realizes t A B 76 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 143) (rev := false) (d := 76) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 44 109 94 96 6 = [46, 50, 72, 76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1505 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 144 → positive (val t A B rest) [2, 6, 28, 32] := by
  intro hv
  have hr : Selector.realizes t B A 76 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 144) (rev := true) (d := 76) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 94 96 6 = [2, 6, 28, 32] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1507 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 144 → positive (val t A B rest) [8, 10, 34, 36] := by
  intro hv
  have hr : Selector.realizes t B A 76 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 144) (rev := true) (d := 76) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 94 12 80 = [8, 10, 34, 36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1509 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 144 → positive (val t A B rest) [8, 11, 34, 37] := by
  intro hv
  have hr : Selector.realizes t B A 76 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 144) (rev := true) (d := 76) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 94 96 12 = [8, 11, 34, 37] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1548 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 145 → positive (val t A B rest) [46, 50] := by
  intro hv
  have hr : Selector.realizes t A B 76 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 145) (rev := false) (d := 76) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 44 95 108 7 96 = [46, 50] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1549 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 146 → positive (val t A B rest) [2, 6] := by
  intro hv
  have hr : Selector.realizes t B A 76 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 146) (rev := true) (d := 76) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 108 7 96 = [2, 6] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1554 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 145 → positive (val t A B rest) [65, 69] := by
  intro hv
  have hr : Selector.realizes t A B 76 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 145) (rev := false) (d := 76) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 44 95 108 5 96 = [65, 69] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1557 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 146 → positive (val t A B rest) [27, 30] := by
  intro hv
  have hr : Selector.realizes t B A 76 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 146) (rev := true) (d := 76) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 108 6 72 = [27, 30] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1559 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 146 → positive (val t A B rest) [28, 32] := by
  intro hv
  have hr : Selector.realizes t B A 76 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 146) (rev := true) (d := 76) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 108 6 96 = [28, 32] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1602 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 147 → positive (val t A B rest) [46, 50, 65, 69] := by
  intro hv
  have hr : Selector.realizes t A B 76 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 147) (rev := false) (d := 76) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 44 93 110 5 96 = [46, 50, 65, 69] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1603 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 148 → positive (val t A B rest) [2, 6, 21, 25] := by
  intro hv
  have hr : Selector.realizes t B A 76 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 148) (rev := true) (d := 76) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 93 110 5 96 = [2, 6, 21, 25] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1605 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 148 → positive (val t A B rest) [1, 4, 27, 30] := by
  intro hv
  have hr : Selector.realizes t B A 76 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 148) (rev := true) (d := 76) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 93 110 72 6 = [1, 4, 27, 30] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1607 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 148 → positive (val t A B rest) [2, 5, 28, 31] := by
  intro hv
  have hr : Selector.realizes t B A 76 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 148) (rev := true) (d := 76) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 93 110 80 6 = [2, 5, 28, 31] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1609 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 148 → positive (val t A B rest) [8, 10, 34, 36] := by
  intro hv
  have hr : Selector.realizes t B A 76 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 148) (rev := true) (d := 76) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 93 110 80 12 = [8, 10, 34, 36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1611 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 148 → positive (val t A B rest) [8, 11, 34, 37] := by
  intro hv
  have hr : Selector.realizes t B A 76 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 148) (rev := true) (d := 76) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 93 110 12 96 = [8, 11, 34, 37] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1650 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 149 → positive (val t A B rest) [49] := by
  intro hv
  have hr : Selector.realizes t A B 76 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 149) (rev := false) (d := 76) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 44 79 124 7 80 = [49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1651 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 150 → positive (val t A B rest) [5] := by
  intro hv
  have hr : Selector.realizes t B A 76 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 150) (rev := true) (d := 76) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 124 7 80 = [5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1652 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 149 → positive (val t A B rest) [50] := by
  intro hv
  have hr : Selector.realizes t A B 76 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 149) (rev := false) (d := 76) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 44 79 124 7 96 = [50] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1655 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 150 → positive (val t A B rest) [21] := by
  intro hv
  have hr : Selector.realizes t B A 76 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 150) (rev := true) (d := 76) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 124 5 112 = [21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1656 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 149 → positive (val t A B rest) [68] := by
  intro hv
  have hr : Selector.realizes t A B 76 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 149) (rev := false) (d := 76) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 44 79 124 5 80 = [68] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1658 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 149 → positive (val t A B rest) [69] := by
  intro hv
  have hr : Selector.realizes t A B 76 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 149) (rev := false) (d := 76) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 44 79 124 5 96 = [69] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1663 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 150 → positive (val t A B rest) [31] := by
  intro hv
  have hr : Selector.realizes t B A 76 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 150) (rev := true) (d := 76) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 124 6 80 = [31] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1664 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 149 → positive (val t A B rest) [76] := by
  intro hv
  have hr : Selector.realizes t A B 76 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 149) (rev := false) (d := 76) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 44 79 124 6 96 = [76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1665 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 150 → positive (val t A B rest) [32] := by
  intro hv
  have hr : Selector.realizes t B A 76 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 150) (rev := true) (d := 76) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 124 6 96 = [32] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1667 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 150 → positive (val t A B rest) [1, 3] := by
  intro hv
  have hr : Selector.realizes t B A 76 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 150) (rev := true) (d := 76) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 124 7 48 = [1, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1693 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 150 → positive (val t A B rest) [8, 34] := by
  intro hv
  have hr : Selector.realizes t B A 76 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 150) (rev := true) (d := 76) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 124 12 112 = [8, 34] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1726 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 151 → positive (val t A B rest) [46, 65] := by
  intro hv
  have hr : Selector.realizes t A B 76 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 151) (rev := false) (d := 76) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 44 77 126 5 112 = [46, 65] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1727 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 152 → positive (val t A B rest) [2, 21] := by
  intro hv
  have hr : Selector.realizes t B A 76 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 152) (rev := true) (d := 76) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 77 126 5 112 = [2, 21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1730 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 151 → positive (val t A B rest) [50, 69] := by
  intro hv
  have hr : Selector.realizes t A B 76 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 151) (rev := false) (d := 76) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 44 77 126 5 96 = [50, 69] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1733 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 152 → positive (val t A B rest) [8, 34] := by
  intro hv
  have hr : Selector.realizes t B A 76 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 152) (rev := true) (d := 76) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 77 126 12 112 = [8, 34] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1753 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 152 → positive (val t A B rest) [1, 4, 27, 30] := by
  intro hv
  have hr : Selector.realizes t B A 76 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 152) (rev := true) (d := 76) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 77 126 72 6 = [1, 4, 27, 30] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1780 (agree : Realizes G t 245720) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [137, 139, 141, 143, 145, 147, 149, 151] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 76, ∀ j ∉ Joint.decode 76, Census.bit 245720 i j = true →
      (48 : Nat).testBit i.val ≠ (48 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 76) :=
    ⟨by decide,fun i => (48 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 76).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 76 →
      (univ \ Joint.decode 76).min' (by decide) ∈ J →
      ∃ i ∈ ([51, 49, 35, 33, 19, 17, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 137) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 137) (rev := false) (d := 76) (i := 51) (by decide) rfl).mpr
      (show Selector.realizes t A B 76 51 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 139) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 139) (rev := false) (d := 76) (i := 49) (by decide) rfl).mpr
      (show Selector.realizes t A B 76 49 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 141) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 141) (rev := false) (d := 76) (i := 35) (by decide) rfl).mpr
      (show Selector.realizes t A B 76 35 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 143) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 143) (rev := false) (d := 76) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t A B 76 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 145) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 145) (rev := false) (d := 76) (i := 19) (by decide) rfl).mpr
      (show Selector.realizes t A B 76 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 147) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 147) (rev := false) (d := 76) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t A B 76 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 149) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 149) (rev := false) (d := 76) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t A B 76 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 151) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 151) (rev := false) (d := 76) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 76 1 from ⟨z,hi⟩)

theorem row1781 (agree : Realizes G t 245720) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [138, 140, 142, 144, 146, 148, 150, 152] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 76, ∀ j ∉ Joint.decode 76, Census.bit 245720 i j = true →
      (48 : Nat).testBit i.val ≠ (48 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 76) :=
    ⟨by decide,fun i => (48 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 76).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 76 →
      (univ \ Joint.decode 76).min' (by decide) ∈ J →
      ∃ i ∈ ([51, 49, 35, 33, 19, 17, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 138) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 138) (rev := true) (d := 76) (i := 51) (by decide) rfl).mpr
      (show Selector.realizes t B A 76 51 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 140) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 140) (rev := true) (d := 76) (i := 49) (by decide) rfl).mpr
      (show Selector.realizes t B A 76 49 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 142) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 142) (rev := true) (d := 76) (i := 35) (by decide) rfl).mpr
      (show Selector.realizes t B A 76 35 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 144) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 144) (rev := true) (d := 76) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t B A 76 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 146) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 146) (rev := true) (d := 76) (i := 19) (by decide) rfl).mpr
      (show Selector.realizes t B A 76 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 148) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 148) (rev := true) (d := 76) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t B A 76 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 150) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 150) (rev := true) (d := 76) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t B A 76 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 152) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 152) (rev := true) (d := 76) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 76 1 from ⟨z,hi⟩)

theorem row1782 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 153 → positive (val t A B rest) [45, 48] := by
  intro hv
  have hr : Selector.realizes t A B 74 53 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 153) (rev := false) (d := 74) (i := 53) (by decide) rfl).mp hv
  have h : rowsFast raw 44 127 74 7 72 = [45, 48] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1820 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 155 → positive (val t A B rest) [52, 78] := by
  intro hv
  have hr : Selector.realizes t A B 74 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 155) (rev := false) (d := 74) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 44 123 78 112 12 = [52, 78] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1870 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 157 → positive (val t A B rest) [45, 48] := by
  intro hv
  have hr : Selector.realizes t A B 74 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 157) (rev := false) (d := 74) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 44 111 90 7 72 = [45, 48] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1910 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 159 → positive (val t A B rest) [45, 48, 57, 60] := by
  intro hv
  have hr : Selector.realizes t A B 74 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 159) (rev := false) (d := 74) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 44 107 94 3 72 = [45, 48, 57, 60] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1960 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 161 → positive (val t A B rest) [45, 48] := by
  intro hv
  have hr : Selector.realizes t A B 74 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 161) (rev := false) (d := 74) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 44 95 106 7 72 = [45, 48] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2000 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 163 → positive (val t A B rest) [45, 48, 57, 60] := by
  intro hv
  have hr : Selector.realizes t A B 74 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 163) (rev := false) (d := 74) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 44 91 110 3 72 = [45, 48, 57, 60] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2068 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 165 → positive (val t A B rest) [45, 47] := by
  intro hv
  have hr : Selector.realizes t A B 74 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 165) (rev := false) (d := 74) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 44 79 122 7 48 = [45, 47] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2122 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 167 → positive (val t A B rest) [46, 52, 58] := by
  intro hv
  have hr : Selector.realizes t A B 74 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 167) (rev := false) (d := 74) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 44 75 126 3 112 = [46, 52, 58] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2174 (agree : Realizes G t 245720) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [153, 155, 157, 159, 161, 163, 165, 167] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 74, ∀ j ∉ Joint.decode 74, Census.bit 245720 i j = true →
      (48 : Nat).testBit i.val ≠ (48 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 74) :=
    ⟨by decide,fun i => (48 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 74).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 74 →
      (univ \ Joint.decode 74).min' (by decide) ∈ J →
      ∃ i ∈ ([53, 49, 37, 33, 21, 17, 5, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 153) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 153) (rev := false) (d := 74) (i := 53) (by decide) rfl).mpr
      (show Selector.realizes t A B 74 53 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 155) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 155) (rev := false) (d := 74) (i := 49) (by decide) rfl).mpr
      (show Selector.realizes t A B 74 49 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 157) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 157) (rev := false) (d := 74) (i := 37) (by decide) rfl).mpr
      (show Selector.realizes t A B 74 37 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 159) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 159) (rev := false) (d := 74) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t A B 74 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 161) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 161) (rev := false) (d := 74) (i := 21) (by decide) rfl).mpr
      (show Selector.realizes t A B 74 21 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 163) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 163) (rev := false) (d := 74) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t A B 74 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 165) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 165) (rev := false) (d := 74) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t A B 74 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 167) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 167) (rev := false) (d := 74) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 74 1 from ⟨z,hi⟩)

theorem row2570 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 185 → positive (val t A B rest) [46, 52, 58] := by
  intro hv
  have hr : Selector.realizes t A B 67 60 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 185) (rev := false) (d := 67) (i := 60) (by decide) rfl).mp hv
  have h : rowsFast raw 44 127 67 112 3 = [46, 52, 58] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2571 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 186 → positive (val t A B rest) [2, 8, 14] := by
  intro hv
  have hr : Selector.realizes t B A 67 60 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 186) (rev := true) (d := 67) (i := 60) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 67 112 3 = [2, 8, 14] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2573 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 186 → positive (val t A B rest) [5, 10, 17] := by
  intro hv
  have hr : Selector.realizes t B A 67 60 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 186) (rev := true) (d := 67) (i := 60) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 67 80 3 = [5, 10, 17] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2575 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 186 → positive (val t A B rest) [6, 11, 18] := by
  intro hv
  have hr : Selector.realizes t B A 67 60 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 186) (rev := true) (d := 67) (i := 60) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 67 96 3 = [6, 11, 18] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2579 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 186 → positive (val t A B rest) [21, 28, 34, 40] := by
  intro hv
  have hr : Selector.realizes t B A 67 60 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 186) (rev := true) (d := 67) (i := 60) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 67 112 2 = [21, 28, 34, 40] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2619 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 188 → positive (val t A B rest) [27, 30] := by
  intro hv
  have hr : Selector.realizes t B A 67 52 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 188) (rev := true) (d := 67) (i := 52) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 75 6 72 = [27, 30] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2620 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 187 → positive (val t A B rest) [46, 52, 58] := by
  intro hv
  have hr : Selector.realizes t A B 67 52 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 187) (rev := false) (d := 67) (i := 52) (by decide) rfl).mp hv
  have h : rowsFast raw 44 119 75 112 3 = [46, 52, 58] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2621 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 188 → positive (val t A B rest) [2, 8, 14] := by
  intro hv
  have hr : Selector.realizes t B A 67 52 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 188) (rev := true) (d := 67) (i := 52) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 75 112 3 = [2, 8, 14] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2623 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 188 → positive (val t A B rest) [5, 10, 17] := by
  intro hv
  have hr : Selector.realizes t B A 67 52 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 188) (rev := true) (d := 67) (i := 52) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 75 80 3 = [5, 10, 17] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2625 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 188 → positive (val t A B rest) [6, 11, 18] := by
  intro hv
  have hr : Selector.realizes t B A 67 52 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 188) (rev := true) (d := 67) (i := 52) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 75 96 3 = [6, 11, 18] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2627 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 188 → positive (val t A B rest) [21, 28, 34, 40] := by
  intro hv
  have hr : Selector.realizes t B A 67 52 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 188) (rev := true) (d := 67) (i := 52) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 75 112 2 = [21, 28, 34, 40] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2654 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 189 → positive (val t A B rest) [46, 49] := by
  intro hv
  have hr : Selector.realizes t A B 67 44 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 189) (rev := false) (d := 67) (i := 44) (by decide) rfl).mp hv
  have h : rowsFast raw 44 111 83 7 80 = [46, 49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2655 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 190 → positive (val t A B rest) [2, 5] := by
  intro hv
  have hr : Selector.realizes t B A 67 44 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 190) (rev := true) (d := 67) (i := 44) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 83 7 80 = [2, 5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2656 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 189 → positive (val t A B rest) [65, 68] := by
  intro hv
  have hr : Selector.realizes t A B 67 44 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 189) (rev := false) (d := 67) (i := 44) (by decide) rfl).mp hv
  have h : rowsFast raw 44 111 83 5 80 = [65, 68] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2710 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 191 → positive (val t A B rest) [46, 49] := by
  intro hv
  have hr : Selector.realizes t A B 67 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 191) (rev := false) (d := 67) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 44 103 91 7 80 = [46, 49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2711 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 192 → positive (val t A B rest) [2, 5] := by
  intro hv
  have hr : Selector.realizes t B A 67 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 192) (rev := true) (d := 67) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 0 103 91 7 80 = [2, 5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2716 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 191 → positive (val t A B rest) [65, 68] := by
  intro hv
  have hr : Selector.realizes t A B 67 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 191) (rev := false) (d := 67) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 44 103 91 5 80 = [65, 68] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2748 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 193 → positive (val t A B rest) [46, 50] := by
  intro hv
  have hr : Selector.realizes t A B 67 28 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 193) (rev := false) (d := 67) (i := 28) (by decide) rfl).mp hv
  have h : rowsFast raw 44 95 99 7 96 = [46, 50] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2749 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 194 → positive (val t A B rest) [2, 6] := by
  intro hv
  have hr : Selector.realizes t B A 67 28 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 194) (rev := true) (d := 67) (i := 28) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 99 7 96 = [2, 6] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2750 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 193 → positive (val t A B rest) [65, 69] := by
  intro hv
  have hr : Selector.realizes t A B 67 28 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 193) (rev := false) (d := 67) (i := 28) (by decide) rfl).mp hv
  have h : rowsFast raw 44 95 99 5 96 = [65, 69] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2752 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 193 → positive (val t A B rest) [72, 76] := by
  intro hv
  have hr : Selector.realizes t A B 67 28 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 193) (rev := false) (d := 67) (i := 28) (by decide) rfl).mp hv
  have h : rowsFast raw 44 95 99 6 96 = [72, 76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2753 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 194 → positive (val t A B rest) [28, 32] := by
  intro hv
  have hr : Selector.realizes t B A 67 28 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 194) (rev := true) (d := 67) (i := 28) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 99 6 96 = [28, 32] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2804 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 195 → positive (val t A B rest) [46, 50] := by
  intro hv
  have hr : Selector.realizes t A B 67 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 195) (rev := false) (d := 67) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 44 87 107 7 96 = [46, 50] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2805 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 196 → positive (val t A B rest) [2, 6] := by
  intro hv
  have hr : Selector.realizes t B A 67 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 196) (rev := true) (d := 67) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 107 7 96 = [2, 6] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2810 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 195 → positive (val t A B rest) [65, 69] := by
  intro hv
  have hr : Selector.realizes t A B 67 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 195) (rev := false) (d := 67) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 44 87 107 5 96 = [65, 69] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2814 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 195 → positive (val t A B rest) [72, 76] := by
  intro hv
  have hr : Selector.realizes t A B 67 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 195) (rev := false) (d := 67) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 44 87 107 6 96 = [72, 76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2815 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 196 → positive (val t A B rest) [28, 32] := by
  intro hv
  have hr : Selector.realizes t B A 67 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 196) (rev := true) (d := 67) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 107 6 96 = [28, 32] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2842 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 197 → positive (val t A B rest) [46] := by
  intro hv
  have hr : Selector.realizes t A B 67 12 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 197) (rev := false) (d := 67) (i := 12) (by decide) rfl).mp hv
  have h : rowsFast raw 44 79 115 7 112 = [46] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2844 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 197 → positive (val t A B rest) [49] := by
  intro hv
  have hr : Selector.realizes t A B 67 12 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 197) (rev := false) (d := 67) (i := 12) (by decide) rfl).mp hv
  have h : rowsFast raw 44 79 115 7 80 = [49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2845 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 198 → positive (val t A B rest) [5] := by
  intro hv
  have hr : Selector.realizes t B A 67 12 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 198) (rev := true) (d := 67) (i := 12) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 115 7 80 = [5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2850 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 197 → positive (val t A B rest) [68] := by
  intro hv
  have hr : Selector.realizes t A B 67 12 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 197) (rev := false) (d := 67) (i := 12) (by decide) rfl).mp hv
  have h : rowsFast raw 44 79 115 5 80 = [68] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2855 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 198 → positive (val t A B rest) [28] := by
  intro hv
  have hr : Selector.realizes t B A 67 12 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 198) (rev := true) (d := 67) (i := 12) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 115 6 112 = [28] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2857 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 198 → positive (val t A B rest) [31] := by
  intro hv
  have hr : Selector.realizes t B A 67 12 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 198) (rev := true) (d := 67) (i := 12) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 115 6 80 = [31] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2908 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 199 → positive (val t A B rest) [46] := by
  intro hv
  have hr : Selector.realizes t A B 67 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 199) (rev := false) (d := 67) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 44 71 123 7 112 = [46] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2910 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 199 → positive (val t A B rest) [49] := by
  intro hv
  have hr : Selector.realizes t A B 67 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 199) (rev := false) (d := 67) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 44 71 123 7 80 = [49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2911 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 200 → positive (val t A B rest) [5] := by
  intro hv
  have hr : Selector.realizes t B A 67 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 200) (rev := true) (d := 67) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 0 71 123 7 80 = [5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2916 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 199 → positive (val t A B rest) [68] := by
  intro hv
  have hr : Selector.realizes t A B 67 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 199) (rev := false) (d := 67) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 44 71 123 5 80 = [68] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2921 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 200 → positive (val t A B rest) [28] := by
  intro hv
  have hr : Selector.realizes t B A 67 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 200) (rev := true) (d := 67) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 0 71 123 6 112 = [28] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2923 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 200 → positive (val t A B rest) [31] := by
  intro hv
  have hr : Selector.realizes t B A 67 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 200) (rev := true) (d := 67) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 0 71 123 6 80 = [31] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2960 (agree : Realizes G t 245720) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [185, 187, 189, 191, 193, 195, 197, 199] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 67, ∀ j ∉ Joint.decode 67, Census.bit 245720 i j = true →
      (48 : Nat).testBit i.val ≠ (48 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 67) :=
    ⟨by decide,fun i => (48 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 67).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 67 →
      (univ \ Joint.decode 67).min' (by decide) ∈ J →
      ∃ i ∈ ([60, 52, 44, 36, 28, 20, 12, 4] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 185) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 185) (rev := false) (d := 67) (i := 60) (by decide) rfl).mpr
      (show Selector.realizes t A B 67 60 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 187) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 187) (rev := false) (d := 67) (i := 52) (by decide) rfl).mpr
      (show Selector.realizes t A B 67 52 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 189) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 189) (rev := false) (d := 67) (i := 44) (by decide) rfl).mpr
      (show Selector.realizes t A B 67 44 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 191) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 191) (rev := false) (d := 67) (i := 36) (by decide) rfl).mpr
      (show Selector.realizes t A B 67 36 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 193) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 193) (rev := false) (d := 67) (i := 28) (by decide) rfl).mpr
      (show Selector.realizes t A B 67 28 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 195) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 195) (rev := false) (d := 67) (i := 20) (by decide) rfl).mpr
      (show Selector.realizes t A B 67 20 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 197) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 197) (rev := false) (d := 67) (i := 12) (by decide) rfl).mpr
      (show Selector.realizes t A B 67 12 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 199) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 199) (rev := false) (d := 67) (i := 4) (by decide) rfl).mpr
      (show Selector.realizes t A B 67 4 from ⟨z,hi⟩)

theorem row2961 (agree : Realizes G t 245720) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [186, 188, 190, 192, 194, 196, 198, 200] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 67, ∀ j ∉ Joint.decode 67, Census.bit 245720 i j = true →
      (48 : Nat).testBit i.val ≠ (48 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 67) :=
    ⟨by decide,fun i => (48 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 67).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 67 →
      (univ \ Joint.decode 67).min' (by decide) ∈ J →
      ∃ i ∈ ([60, 52, 44, 36, 28, 20, 12, 4] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 186) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 186) (rev := true) (d := 67) (i := 60) (by decide) rfl).mpr
      (show Selector.realizes t B A 67 60 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 188) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 188) (rev := true) (d := 67) (i := 52) (by decide) rfl).mpr
      (show Selector.realizes t B A 67 52 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 190) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 190) (rev := true) (d := 67) (i := 44) (by decide) rfl).mpr
      (show Selector.realizes t B A 67 44 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 192) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 192) (rev := true) (d := 67) (i := 36) (by decide) rfl).mpr
      (show Selector.realizes t B A 67 36 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 194) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 194) (rev := true) (d := 67) (i := 28) (by decide) rfl).mpr
      (show Selector.realizes t B A 67 28 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 196) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 196) (rev := true) (d := 67) (i := 20) (by decide) rfl).mpr
      (show Selector.realizes t B A 67 20 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 198) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 198) (rev := true) (d := 67) (i := 12) (by decide) rfl).mpr
      (show Selector.realizes t B A 67 12 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 200) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 200) (rev := true) (d := 67) (i := 4) (by decide) rfl).mpr
      (show Selector.realizes t B A 67 4 from ⟨z,hi⟩)

theorem row2974 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 201 → positive (val t A B rest) [52, 53, 78, 79] := by
  intro hv
  have hr : Selector.realizes t A B 56 71 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 201) (rev := false) (d := 56) (i := 71) (by decide) rfl).mp hv
  have h : rowsFast raw 44 127 56 12 48 = [52, 53, 78, 79] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2975 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 202 → positive (val t A B rest) [8, 9, 34, 35] := by
  intro hv
  have hr : Selector.realizes t B A 56 71 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 202) (rev := true) (d := 56) (i := 71) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 56 12 48 = [8, 9, 34, 35] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3004 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 203 → positive (val t A B rest) [52, 53, 78, 79] := by
  intro hv
  have hr : Selector.realizes t A B 56 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 203) (rev := false) (d := 56) (i := 69) (by decide) rfl).mp hv
  have h : rowsFast raw 44 125 58 12 48 = [52, 53, 78, 79] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3005 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 204 → positive (val t A B rest) [8, 9, 34, 35] := by
  intro hv
  have hr : Selector.realizes t B A 56 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 204) (rev := true) (d := 56) (i := 69) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 58 12 48 = [8, 9, 34, 35] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3042 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 205 → positive (val t A B rest) [53, 79] := by
  intro hv
  have hr : Selector.realizes t A B 56 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 205) (rev := false) (d := 56) (i := 67) (by decide) rfl).mp hv
  have h : rowsFast raw 44 123 60 48 12 = [53, 79] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3043 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 206 → positive (val t A B rest) [9, 35] := by
  intro hv
  have hr : Selector.realizes t B A 56 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 206) (rev := true) (d := 56) (i := 67) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 60 48 12 = [9, 35] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3088 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 207 → positive (val t A B rest) [53, 79] := by
  intro hv
  have hr : Selector.realizes t A B 56 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 207) (rev := false) (d := 56) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 44 121 62 48 12 = [53, 79] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3089 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 208 → positive (val t A B rest) [9, 35] := by
  intro hv
  have hr : Selector.realizes t B A 56 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 208) (rev := true) (d := 56) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 62 48 12 = [9, 35] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3170 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 209 → positive (val t A B rest) [53, 79] := by
  intro hv
  have hr : Selector.realizes t A B 56 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 209) (rev := false) (d := 56) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 44 63 120 12 48 = [53, 79] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3171 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 210 → positive (val t A B rest) [9, 35] := by
  intro hv
  have hr : Selector.realizes t B A 56 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 210) (rev := true) (d := 56) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 120 12 48 = [9, 35] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3204 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 211 → positive (val t A B rest) [53, 79] := by
  intro hv
  have hr : Selector.realizes t A B 56 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 211) (rev := false) (d := 56) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 44 61 122 12 48 = [53, 79] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3205 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 212 → positive (val t A B rest) [9, 35] := by
  intro hv
  have hr : Selector.realizes t B A 56 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 212) (rev := true) (d := 56) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 61 122 12 48 = [9, 35] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3248 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 213 → positive (val t A B rest) [52, 53, 78, 79] := by
  intro hv
  have hr : Selector.realizes t A B 56 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 213) (rev := false) (d := 56) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 44 59 124 48 12 = [52, 53, 78, 79] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3249 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 214 → positive (val t A B rest) [8, 9, 34, 35] := by
  intro hv
  have hr : Selector.realizes t B A 56 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 214) (rev := true) (d := 56) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 124 48 12 = [8, 9, 34, 35] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3294 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 215 → positive (val t A B rest) [52, 53, 78, 79] := by
  intro hv
  have hr : Selector.realizes t A B 56 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 215) (rev := false) (d := 56) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 44 57 126 48 12 = [52, 53, 78, 79] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3295 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 216 → positive (val t A B rest) [8, 9, 34, 35] := by
  intro hv
  have hr : Selector.realizes t B A 56 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 216) (rev := true) (d := 56) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 57 126 48 12 = [8, 9, 34, 35] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3330 (agree : Realizes G t 245720) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [201, 203, 205, 207, 209, 211, 213, 215] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 56, ∀ j ∉ Joint.decode 56, Census.bit 245720 i j = true →
      (64 : Nat).testBit i.val ≠ (64 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 56) :=
    ⟨by decide,fun i => (64 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 56).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 56 →
      (univ \ Joint.decode 56).min' (by decide) ∈ J →
      ∃ i ∈ ([71, 69, 67, 65, 7, 5, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 201) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 201) (rev := false) (d := 56) (i := 71) (by decide) rfl).mpr
      (show Selector.realizes t A B 56 71 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 203) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 203) (rev := false) (d := 56) (i := 69) (by decide) rfl).mpr
      (show Selector.realizes t A B 56 69 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 205) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 205) (rev := false) (d := 56) (i := 67) (by decide) rfl).mpr
      (show Selector.realizes t A B 56 67 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 207) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 207) (rev := false) (d := 56) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t A B 56 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 209) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 209) (rev := false) (d := 56) (i := 7) (by decide) rfl).mpr
      (show Selector.realizes t A B 56 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 211) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 211) (rev := false) (d := 56) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t A B 56 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 213) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 213) (rev := false) (d := 56) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t A B 56 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 215) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 215) (rev := false) (d := 56) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 56 1 from ⟨z,hi⟩)

theorem row3331 (agree : Realizes G t 245720) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [202, 204, 206, 208, 210, 212, 214, 216] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 56, ∀ j ∉ Joint.decode 56, Census.bit 245720 i j = true →
      (64 : Nat).testBit i.val ≠ (64 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 56) :=
    ⟨by decide,fun i => (64 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 56).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 56 →
      (univ \ Joint.decode 56).min' (by decide) ∈ J →
      ∃ i ∈ ([71, 69, 67, 65, 7, 5, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 202) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 202) (rev := true) (d := 56) (i := 71) (by decide) rfl).mpr
      (show Selector.realizes t B A 56 71 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 204) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 204) (rev := true) (d := 56) (i := 69) (by decide) rfl).mpr
      (show Selector.realizes t B A 56 69 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 206) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 206) (rev := true) (d := 56) (i := 67) (by decide) rfl).mpr
      (show Selector.realizes t B A 56 67 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 208) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 208) (rev := true) (d := 56) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t B A 56 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 210) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 210) (rev := true) (d := 56) (i := 7) (by decide) rfl).mpr
      (show Selector.realizes t B A 56 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 212) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 212) (rev := true) (d := 56) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t B A 56 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 214) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 214) (rev := true) (d := 56) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t B A 56 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 216) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 216) (rev := true) (d := 56) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 56 1 from ⟨z,hi⟩)

theorem row3332 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 217 → positive (val t A B rest) [45, 46, 47] := by
  intro hv
  have hr : Selector.realizes t A B 52 75 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 217) (rev := false) (d := 52) (i := 75) (by decide) rfl).mp hv
  have h : rowsFast raw 44 127 52 7 48 = [45, 46, 47] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3333 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 218 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 52 75 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 218) (rev := true) (d := 52) (i := 75) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 52 7 48 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3334 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 217 → positive (val t A B rest) [64, 65, 66] := by
  intro hv
  have hr : Selector.realizes t A B 52 75 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 217) (rev := false) (d := 52) (i := 75) (by decide) rfl).mp hv
  have h : rowsFast raw 44 127 52 5 48 = [64, 65, 66] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3335 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 218 → positive (val t A B rest) [20, 21, 22] := by
  intro hv
  have hr : Selector.realizes t B A 52 75 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 218) (rev := true) (d := 52) (i := 75) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 52 5 48 = [20, 21, 22] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3337 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 218 → positive (val t A B rest) [27, 28, 29] := by
  intro hv
  have hr : Selector.realizes t B A 52 75 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 218) (rev := true) (d := 52) (i := 75) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 52 6 48 = [27, 28, 29] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3338 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 217 → positive (val t A B rest) [48, 49, 50, 51] := by
  intro hv
  have hr : Selector.realizes t A B 52 75 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 217) (rev := false) (d := 52) (i := 75) (by decide) rfl).mp hv
  have h : rowsFast raw 44 127 52 7 32 = [48, 49, 50, 51] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3339 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 218 → positive (val t A B rest) [4, 5, 6, 7] := by
  intro hv
  have hr : Selector.realizes t B A 52 75 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 218) (rev := true) (d := 52) (i := 75) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 52 7 32 = [4, 5, 6, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3374 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 219 → positive (val t A B rest) [46, 72] := by
  intro hv
  have hr : Selector.realizes t A B 52 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 219) (rev := false) (d := 52) (i := 73) (by decide) rfl).mp hv
  have h : rowsFast raw 44 125 54 112 6 = [46, 72] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3375 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 220 → positive (val t A B rest) [2, 28] := by
  intro hv
  have hr : Selector.realizes t B A 52 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 220) (rev := true) (d := 52) (i := 73) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 54 112 6 = [2, 28] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3377 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 220 → positive (val t A B rest) [5, 31] := by
  intro hv
  have hr : Selector.realizes t B A 52 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 220) (rev := true) (d := 52) (i := 73) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 54 80 6 = [5, 31] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3378 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 219 → positive (val t A B rest) [50, 76] := by
  intro hv
  have hr : Selector.realizes t A B 52 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 219) (rev := false) (d := 52) (i := 73) (by decide) rfl).mp hv
  have h : rowsFast raw 44 125 54 96 6 = [50, 76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3379 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 220 → positive (val t A B rest) [6, 32] := by
  intro hv
  have hr : Selector.realizes t B A 52 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 220) (rev := true) (d := 52) (i := 73) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 54 96 6 = [6, 32] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3433 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 222 → positive (val t A B rest) [10, 36] := by
  intro hv
  have hr : Selector.realizes t B A 52 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 222) (rev := true) (d := 52) (i := 67) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 60 80 12 = [10, 36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3436 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 221 → positive (val t A B rest) [45, 46, 47] := by
  intro hv
  have hr : Selector.realizes t A B 52 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 221) (rev := false) (d := 52) (i := 67) (by decide) rfl).mp hv
  have h : rowsFast raw 44 119 60 7 48 = [45, 46, 47] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3437 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 222 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 52 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 222) (rev := true) (d := 52) (i := 67) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 60 7 48 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3438 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 221 → positive (val t A B rest) [64, 65, 66] := by
  intro hv
  have hr : Selector.realizes t A B 52 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 221) (rev := false) (d := 52) (i := 67) (by decide) rfl).mp hv
  have h : rowsFast raw 44 119 60 5 48 = [64, 65, 66] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3439 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 222 → positive (val t A B rest) [20, 21, 22] := by
  intro hv
  have hr : Selector.realizes t B A 52 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 222) (rev := true) (d := 52) (i := 67) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 60 5 48 = [20, 21, 22] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3441 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 222 → positive (val t A B rest) [27, 28, 29] := by
  intro hv
  have hr : Selector.realizes t B A 52 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 222) (rev := true) (d := 52) (i := 67) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 60 6 48 = [27, 28, 29] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3442 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 221 → positive (val t A B rest) [48, 49, 50, 51] := by
  intro hv
  have hr : Selector.realizes t A B 52 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 221) (rev := false) (d := 52) (i := 67) (by decide) rfl).mp hv
  have h : rowsFast raw 44 119 60 7 32 = [48, 49, 50, 51] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3443 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 222 → positive (val t A B rest) [4, 5, 6, 7] := by
  intro hv
  have hr : Selector.realizes t B A 52 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 222) (rev := true) (d := 52) (i := 67) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 60 7 32 = [4, 5, 6, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3470 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 223 → positive (val t A B rest) [46, 72] := by
  intro hv
  have hr : Selector.realizes t A B 52 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 223) (rev := false) (d := 52) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 44 117 62 112 6 = [46, 72] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3471 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 224 → positive (val t A B rest) [2, 28] := by
  intro hv
  have hr : Selector.realizes t B A 52 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 224) (rev := true) (d := 52) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 62 112 6 = [2, 28] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3473 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 224 → positive (val t A B rest) [5, 31] := by
  intro hv
  have hr : Selector.realizes t B A 52 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 224) (rev := true) (d := 52) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 62 80 6 = [5, 31] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3474 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 223 → positive (val t A B rest) [50, 76] := by
  intro hv
  have hr : Selector.realizes t A B 52 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 223) (rev := false) (d := 52) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 44 117 62 96 6 = [50, 76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3475 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 224 → positive (val t A B rest) [6, 32] := by
  intro hv
  have hr : Selector.realizes t B A 52 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 224) (rev := true) (d := 52) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 62 96 6 = [6, 32] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3512 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 225 → positive (val t A B rest) [49] := by
  intro hv
  have hr : Selector.realizes t A B 52 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 225) (rev := false) (d := 52) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 44 63 116 7 80 = [49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3513 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 226 → positive (val t A B rest) [5] := by
  intro hv
  have hr : Selector.realizes t B A 52 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 226) (rev := true) (d := 52) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 116 7 80 = [5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3515 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 226 → positive (val t A B rest) [6] := by
  intro hv
  have hr : Selector.realizes t B A 52 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 226) (rev := true) (d := 52) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 116 7 96 = [6] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3516 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 225 → positive (val t A B rest) [65] := by
  intro hv
  have hr : Selector.realizes t A B 52 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 225) (rev := false) (d := 52) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 44 63 116 5 112 = [65] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3522 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 225 → positive (val t A B rest) [72] := by
  intro hv
  have hr : Selector.realizes t A B 52 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 225) (rev := false) (d := 52) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 44 63 116 6 112 = [72] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3523 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 226 → positive (val t A B rest) [28] := by
  intro hv
  have hr : Selector.realizes t B A 52 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 226) (rev := true) (d := 52) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 116 6 112 = [28] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3527 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 226 → positive (val t A B rest) [32] := by
  intro hv
  have hr : Selector.realizes t B A 52 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 226) (rev := true) (d := 52) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 116 6 96 = [32] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3529 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 226 → positive (val t A B rest) [1, 3] := by
  intro hv
  have hr : Selector.realizes t B A 52 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 226) (rev := true) (d := 52) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 116 7 48 = [1, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3536 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 225 → positive (val t A B rest) [64, 66] := by
  intro hv
  have hr : Selector.realizes t A B 52 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 225) (rev := false) (d := 52) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 44 63 116 5 48 = [64, 66] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3562 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 227 → positive (val t A B rest) [46, 65] := by
  intro hv
  have hr : Selector.realizes t A B 52 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 227) (rev := false) (d := 52) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 44 61 118 5 112 = [46, 65] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3563 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 228 → positive (val t A B rest) [2, 21] := by
  intro hv
  have hr : Selector.realizes t B A 52 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 228) (rev := true) (d := 52) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 61 118 5 112 = [2, 21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3565 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 228 → positive (val t A B rest) [5, 24] := by
  intro hv
  have hr : Selector.realizes t B A 52 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 228) (rev := true) (d := 52) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 61 118 5 80 = [5, 24] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3566 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 227 → positive (val t A B rest) [50, 69] := by
  intro hv
  have hr : Selector.realizes t A B 52 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 227) (rev := false) (d := 52) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 44 61 118 5 96 = [50, 69] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3567 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 228 → positive (val t A B rest) [6, 25] := by
  intro hv
  have hr : Selector.realizes t B A 52 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 228) (rev := true) (d := 52) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 61 118 5 96 = [6, 25] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3604 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 229 → positive (val t A B rest) [49] := by
  intro hv
  have hr : Selector.realizes t A B 52 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 229) (rev := false) (d := 52) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 44 55 124 7 80 = [49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3605 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 230 → positive (val t A B rest) [5] := by
  intro hv
  have hr : Selector.realizes t B A 52 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 230) (rev := true) (d := 52) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 124 7 80 = [5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3607 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 230 → positive (val t A B rest) [6] := by
  intro hv
  have hr : Selector.realizes t B A 52 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 230) (rev := true) (d := 52) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 124 7 96 = [6] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3608 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 229 → positive (val t A B rest) [65] := by
  intro hv
  have hr : Selector.realizes t A B 52 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 229) (rev := false) (d := 52) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 44 55 124 5 112 = [65] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3614 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 229 → positive (val t A B rest) [72] := by
  intro hv
  have hr : Selector.realizes t A B 52 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 229) (rev := false) (d := 52) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 44 55 124 6 112 = [72] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3615 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 230 → positive (val t A B rest) [28] := by
  intro hv
  have hr : Selector.realizes t B A 52 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 230) (rev := true) (d := 52) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 124 6 112 = [28] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3619 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 230 → positive (val t A B rest) [32] := by
  intro hv
  have hr : Selector.realizes t B A 52 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 230) (rev := true) (d := 52) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 124 6 96 = [32] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3621 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 230 → positive (val t A B rest) [1, 3] := by
  intro hv
  have hr : Selector.realizes t B A 52 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 230) (rev := true) (d := 52) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 124 7 48 = [1, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3634 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 229 → positive (val t A B rest) [64, 66] := by
  intro hv
  have hr : Selector.realizes t A B 52 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 229) (rev := false) (d := 52) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 44 55 124 5 48 = [64, 66] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3668 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 231 → positive (val t A B rest) [46, 65] := by
  intro hv
  have hr : Selector.realizes t A B 52 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 231) (rev := false) (d := 52) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 44 53 126 5 112 = [46, 65] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3669 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 232 → positive (val t A B rest) [2, 21] := by
  intro hv
  have hr : Selector.realizes t B A 52 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 232) (rev := true) (d := 52) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 53 126 5 112 = [2, 21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3671 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 232 → positive (val t A B rest) [5, 24] := by
  intro hv
  have hr : Selector.realizes t B A 52 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 232) (rev := true) (d := 52) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 53 126 5 80 = [5, 24] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3672 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 231 → positive (val t A B rest) [50, 69] := by
  intro hv
  have hr : Selector.realizes t A B 52 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 231) (rev := false) (d := 52) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 44 53 126 5 96 = [50, 69] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3673 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 232 → positive (val t A B rest) [6, 25] := by
  intro hv
  have hr : Selector.realizes t B A 52 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 232) (rev := true) (d := 52) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 53 126 5 96 = [6, 25] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3722 (agree : Realizes G t 245720) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [217, 219, 221, 223, 225, 227, 229, 231] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 52, ∀ j ∉ Joint.decode 52, Census.bit 245720 i j = true →
      (72 : Nat).testBit i.val ≠ (72 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 52) :=
    ⟨by decide,fun i => (72 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 52).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 52 →
      (univ \ Joint.decode 52).min' (by decide) ∈ J →
      ∃ i ∈ ([75, 73, 67, 65, 11, 9, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 217) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 217) (rev := false) (d := 52) (i := 75) (by decide) rfl).mpr
      (show Selector.realizes t A B 52 75 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 219) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 219) (rev := false) (d := 52) (i := 73) (by decide) rfl).mpr
      (show Selector.realizes t A B 52 73 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 221) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 221) (rev := false) (d := 52) (i := 67) (by decide) rfl).mpr
      (show Selector.realizes t A B 52 67 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 223) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 223) (rev := false) (d := 52) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t A B 52 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 225) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 225) (rev := false) (d := 52) (i := 11) (by decide) rfl).mpr
      (show Selector.realizes t A B 52 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 227) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 227) (rev := false) (d := 52) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t A B 52 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 229) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 229) (rev := false) (d := 52) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t A B 52 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 231) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 231) (rev := false) (d := 52) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 52 1 from ⟨z,hi⟩)

theorem row3723 (agree : Realizes G t 245720) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [218, 220, 222, 224, 226, 228, 230, 232] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 52, ∀ j ∉ Joint.decode 52, Census.bit 245720 i j = true →
      (72 : Nat).testBit i.val ≠ (72 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 52) :=
    ⟨by decide,fun i => (72 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 52).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 52 →
      (univ \ Joint.decode 52).min' (by decide) ∈ J →
      ∃ i ∈ ([75, 73, 67, 65, 11, 9, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 218) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 218) (rev := true) (d := 52) (i := 75) (by decide) rfl).mpr
      (show Selector.realizes t B A 52 75 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 220) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 220) (rev := true) (d := 52) (i := 73) (by decide) rfl).mpr
      (show Selector.realizes t B A 52 73 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 222) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 222) (rev := true) (d := 52) (i := 67) (by decide) rfl).mpr
      (show Selector.realizes t B A 52 67 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 224) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 224) (rev := true) (d := 52) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t B A 52 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 226) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 226) (rev := true) (d := 52) (i := 11) (by decide) rfl).mpr
      (show Selector.realizes t B A 52 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 228) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 228) (rev := true) (d := 52) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t B A 52 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 230) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 230) (rev := true) (d := 52) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t B A 52 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 232) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 232) (rev := true) (d := 52) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 52 1 from ⟨z,hi⟩)

theorem row3724 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 233 → positive (val t A B rest) [45, 46, 47] := by
  intro hv
  have hr : Selector.realizes t A B 50 77 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 233) (rev := false) (d := 50) (i := 77) (by decide) rfl).mp hv
  have h : rowsFast raw 44 127 50 7 48 = [45, 46, 47] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3725 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 234 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 50 77 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 234) (rev := true) (d := 50) (i := 77) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 50 7 48 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3766 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 235 → positive (val t A B rest) [46, 72] := by
  intro hv
  have hr : Selector.realizes t A B 50 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 235) (rev := false) (d := 50) (i := 73) (by decide) rfl).mp hv
  have h : rowsFast raw 44 123 54 112 6 = [46, 72] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3767 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 236 → positive (val t A B rest) [2, 28] := by
  intro hv
  have hr : Selector.realizes t B A 50 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 236) (rev := true) (d := 50) (i := 73) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 54 112 6 = [2, 28] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3770 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 235 → positive (val t A B rest) [50, 76] := by
  intro hv
  have hr : Selector.realizes t A B 50 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 235) (rev := false) (d := 50) (i := 73) (by decide) rfl).mp hv
  have h : rowsFast raw 44 123 54 96 6 = [50, 76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3772 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 235 → positive (val t A B rest) [45, 47, 71, 73] := by
  intro hv
  have hr : Selector.realizes t A B 50 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 235) (rev := false) (d := 50) (i := 73) (by decide) rfl).mp hv
  have h : rowsFast raw 44 123 54 48 6 = [45, 47, 71, 73] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3773 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 236 → positive (val t A B rest) [1, 3, 27, 29] := by
  intro hv
  have hr : Selector.realizes t B A 50 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 236) (rev := true) (d := 50) (i := 73) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 54 48 6 = [1, 3, 27, 29] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3774 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 235 → positive (val t A B rest) [45, 48, 71, 74] := by
  intro hv
  have hr : Selector.realizes t A B 50 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 235) (rev := false) (d := 50) (i := 73) (by decide) rfl).mp hv
  have h : rowsFast raw 44 123 54 72 6 = [45, 48, 71, 74] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3814 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 237 → positive (val t A B rest) [45, 46, 47] := by
  intro hv
  have hr : Selector.realizes t A B 50 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 237) (rev := false) (d := 50) (i := 69) (by decide) rfl).mp hv
  have h : rowsFast raw 44 119 58 7 48 = [45, 46, 47] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3815 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 238 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 50 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 238) (rev := true) (d := 50) (i := 69) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 58 7 48 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3844 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 239 → positive (val t A B rest) [46, 72] := by
  intro hv
  have hr : Selector.realizes t A B 50 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 239) (rev := false) (d := 50) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 44 115 62 112 6 = [46, 72] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3845 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 240 → positive (val t A B rest) [2, 28] := by
  intro hv
  have hr : Selector.realizes t B A 50 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 240) (rev := true) (d := 50) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 62 112 6 = [2, 28] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3848 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 239 → positive (val t A B rest) [50, 76] := by
  intro hv
  have hr : Selector.realizes t A B 50 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 239) (rev := false) (d := 50) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 44 115 62 96 6 = [50, 76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3850 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 239 → positive (val t A B rest) [52, 78] := by
  intro hv
  have hr : Selector.realizes t A B 50 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 239) (rev := false) (d := 50) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 44 115 62 112 12 = [52, 78] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3865 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 240 → positive (val t A B rest) [1, 3, 27, 29] := by
  intro hv
  have hr : Selector.realizes t B A 50 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 240) (rev := true) (d := 50) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 62 48 6 = [1, 3, 27, 29] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3890 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 241 → positive (val t A B rest) [46] := by
  intro hv
  have hr : Selector.realizes t A B 50 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 241) (rev := false) (d := 50) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 44 63 114 7 112 = [46] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3903 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 242 → positive (val t A B rest) [28] := by
  intro hv
  have hr : Selector.realizes t B A 50 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 242) (rev := true) (d := 50) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 114 6 112 = [28] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3906 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 241 → positive (val t A B rest) [76] := by
  intro hv
  have hr : Selector.realizes t A B 50 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 241) (rev := false) (d := 50) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 44 63 114 6 96 = [76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3908 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 241 → positive (val t A B rest) [45, 47] := by
  intro hv
  have hr : Selector.realizes t A B 50 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 241) (rev := false) (d := 50) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 44 63 114 7 48 = [45, 47] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3909 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 242 → positive (val t A B rest) [1, 3] := by
  intro hv
  have hr : Selector.realizes t B A 50 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 242) (rev := true) (d := 50) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 114 7 48 = [1, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3910 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 241 → positive (val t A B rest) [52, 58] := by
  intro hv
  have hr : Selector.realizes t A B 50 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 241) (rev := false) (d := 50) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 44 63 114 3 112 = [52, 58] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3942 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 243 → positive (val t A B rest) [46, 52, 58] := by
  intro hv
  have hr : Selector.realizes t A B 50 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 243) (rev := false) (d := 50) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 44 59 118 3 112 = [46, 52, 58] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3943 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 244 → positive (val t A B rest) [2, 8, 14] := by
  intro hv
  have hr : Selector.realizes t B A 50 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 244) (rev := true) (d := 50) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 118 3 112 = [2, 8, 14] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3978 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 245 → positive (val t A B rest) [46] := by
  intro hv
  have hr : Selector.realizes t A B 50 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 245) (rev := false) (d := 50) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 44 55 122 7 112 = [46] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3991 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 246 → positive (val t A B rest) [28] := by
  intro hv
  have hr : Selector.realizes t B A 50 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 246) (rev := true) (d := 50) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 122 6 112 = [28] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3994 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 245 → positive (val t A B rest) [76] := by
  intro hv
  have hr : Selector.realizes t A B 50 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 245) (rev := false) (d := 50) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 44 55 122 6 96 = [76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3996 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 245 → positive (val t A B rest) [45, 47] := by
  intro hv
  have hr : Selector.realizes t A B 50 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 245) (rev := false) (d := 50) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 44 55 122 7 48 = [45, 47] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3997 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 246 → positive (val t A B rest) [1, 3] := by
  intro hv
  have hr : Selector.realizes t B A 50 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 246) (rev := true) (d := 50) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 122 7 48 = [1, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4002 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 245 → positive (val t A B rest) [52, 58] := by
  intro hv
  have hr : Selector.realizes t A B 50 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 245) (rev := false) (d := 50) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 44 55 122 3 112 = [52, 58] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4036 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 247 → positive (val t A B rest) [46, 52, 58] := by
  intro hv
  have hr : Selector.realizes t A B 50 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 247) (rev := false) (d := 50) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 44 51 126 3 112 = [46, 52, 58] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4037 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 248 → positive (val t A B rest) [2, 8, 14] := by
  intro hv
  have hr : Selector.realizes t B A 50 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 248) (rev := true) (d := 50) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 51 126 3 112 = [2, 8, 14] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4098 (agree : Realizes G t 245720) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [233, 235, 237, 239, 241, 243, 245, 247] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 50, ∀ j ∉ Joint.decode 50, Census.bit 245720 i j = true →
      (72 : Nat).testBit i.val ≠ (72 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 50) :=
    ⟨by decide,fun i => (72 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 50).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 50 →
      (univ \ Joint.decode 50).min' (by decide) ∈ J →
      ∃ i ∈ ([77, 73, 69, 65, 13, 9, 5, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 233) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 233) (rev := false) (d := 50) (i := 77) (by decide) rfl).mpr
      (show Selector.realizes t A B 50 77 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 235) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 235) (rev := false) (d := 50) (i := 73) (by decide) rfl).mpr
      (show Selector.realizes t A B 50 73 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 237) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 237) (rev := false) (d := 50) (i := 69) (by decide) rfl).mpr
      (show Selector.realizes t A B 50 69 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 239) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 239) (rev := false) (d := 50) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t A B 50 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 241) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 241) (rev := false) (d := 50) (i := 13) (by decide) rfl).mpr
      (show Selector.realizes t A B 50 13 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 243) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 243) (rev := false) (d := 50) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t A B 50 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 245) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 245) (rev := false) (d := 50) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t A B 50 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 247) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 247) (rev := false) (d := 50) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 50 1 from ⟨z,hi⟩)

theorem row4099 (agree : Realizes G t 245720) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [234, 236, 238, 240, 242, 244, 246, 248] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 50, ∀ j ∉ Joint.decode 50, Census.bit 245720 i j = true →
      (72 : Nat).testBit i.val ≠ (72 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 50) :=
    ⟨by decide,fun i => (72 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 50).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 50 →
      (univ \ Joint.decode 50).min' (by decide) ∈ J →
      ∃ i ∈ ([77, 73, 69, 65, 13, 9, 5, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 234) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 234) (rev := true) (d := 50) (i := 77) (by decide) rfl).mpr
      (show Selector.realizes t B A 50 77 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 236) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 236) (rev := true) (d := 50) (i := 73) (by decide) rfl).mpr
      (show Selector.realizes t B A 50 73 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 238) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 238) (rev := true) (d := 50) (i := 69) (by decide) rfl).mpr
      (show Selector.realizes t B A 50 69 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 240) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 240) (rev := true) (d := 50) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t B A 50 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 242) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 242) (rev := true) (d := 50) (i := 13) (by decide) rfl).mpr
      (show Selector.realizes t B A 50 13 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 244) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 244) (rev := true) (d := 50) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t B A 50 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 246) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 246) (rev := true) (d := 50) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t B A 50 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 248) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 248) (rev := true) (d := 50) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 50 1 from ⟨z,hi⟩)

theorem row4100 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 249 → positive (val t A B rest) [45, 46, 47] := by
  intro hv
  have hr : Selector.realizes t A B 49 78 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 249) (rev := false) (d := 49) (i := 78) (by decide) rfl).mp hv
  have h : rowsFast raw 44 127 49 7 48 = [45, 46, 47] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4101 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 250 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 49 78 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 250) (rev := true) (d := 49) (i := 78) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 49 7 48 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4142 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 251 → positive (val t A B rest) [46, 65] := by
  intro hv
  have hr : Selector.realizes t A B 49 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 251) (rev := false) (d := 49) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 44 123 53 112 5 = [46, 65] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4143 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 252 → positive (val t A B rest) [2, 21] := by
  intro hv
  have hr : Selector.realizes t B A 49 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 252) (rev := true) (d := 49) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 53 112 5 = [2, 21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4148 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 251 → positive (val t A B rest) [45, 47, 64, 66] := by
  intro hv
  have hr : Selector.realizes t A B 49 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 251) (rev := false) (d := 49) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 44 123 53 48 5 = [45, 47, 64, 66] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4150 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 251 → positive (val t A B rest) [45, 48, 64, 67] := by
  intro hv
  have hr : Selector.realizes t A B 49 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 251) (rev := false) (d := 49) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 44 123 53 72 5 = [45, 48, 64, 67] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4190 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 253 → positive (val t A B rest) [45, 46, 47] := by
  intro hv
  have hr : Selector.realizes t A B 49 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 253) (rev := false) (d := 49) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 44 119 57 7 48 = [45, 46, 47] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4191 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 254 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 49 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 254) (rev := true) (d := 49) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 57 7 48 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4220 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 255 → positive (val t A B rest) [46, 65] := by
  intro hv
  have hr : Selector.realizes t A B 49 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 255) (rev := false) (d := 49) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 44 115 61 112 5 = [46, 65] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4221 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 256 → positive (val t A B rest) [2, 21] := by
  intro hv
  have hr : Selector.realizes t B A 49 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 256) (rev := true) (d := 49) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 61 112 5 = [2, 21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4226 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 255 → positive (val t A B rest) [52, 78] := by
  intro hv
  have hr : Selector.realizes t A B 49 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 255) (rev := false) (d := 49) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 44 115 61 112 12 = [52, 78] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4272 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 257 → positive (val t A B rest) [65] := by
  intro hv
  have hr : Selector.realizes t A B 49 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 257) (rev := false) (d := 49) (i := 14) (by decide) rfl).mp hv
  have h : rowsFast raw 44 63 113 5 112 = [65] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4282 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 257 → positive (val t A B rest) [76] := by
  intro hv
  have hr : Selector.realizes t A B 49 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 257) (rev := false) (d := 49) (i := 14) (by decide) rfl).mp hv
  have h : rowsFast raw 44 63 113 6 96 = [76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4284 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 257 → positive (val t A B rest) [45, 47] := by
  intro hv
  have hr : Selector.realizes t A B 49 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 257) (rev := false) (d := 49) (i := 14) (by decide) rfl).mp hv
  have h : rowsFast raw 44 63 113 7 48 = [45, 47] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4285 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 258 → positive (val t A B rest) [1, 3] := by
  intro hv
  have hr : Selector.realizes t B A 49 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 258) (rev := true) (d := 49) (i := 14) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 113 7 48 = [1, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4286 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 257 → positive (val t A B rest) [52, 58] := by
  intro hv
  have hr : Selector.realizes t A B 49 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 257) (rev := false) (d := 49) (i := 14) (by decide) rfl).mp hv
  have h : rowsFast raw 44 63 113 3 112 = [52, 58] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4318 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 259 → positive (val t A B rest) [46, 52, 58] := by
  intro hv
  have hr : Selector.realizes t A B 49 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 259) (rev := false) (d := 49) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 44 59 117 3 112 = [46, 52, 58] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4319 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 260 → positive (val t A B rest) [2, 8, 14] := by
  intro hv
  have hr : Selector.realizes t B A 49 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 260) (rev := true) (d := 49) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 117 3 112 = [2, 8, 14] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4360 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 261 → positive (val t A B rest) [65] := by
  intro hv
  have hr : Selector.realizes t A B 49 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 261) (rev := false) (d := 49) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 44 55 121 5 112 = [65] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4370 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 261 → positive (val t A B rest) [76] := by
  intro hv
  have hr : Selector.realizes t A B 49 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 261) (rev := false) (d := 49) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 44 55 121 6 96 = [76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4372 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 261 → positive (val t A B rest) [45, 47] := by
  intro hv
  have hr : Selector.realizes t A B 49 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 261) (rev := false) (d := 49) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 44 55 121 7 48 = [45, 47] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4373 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 262 → positive (val t A B rest) [1, 3] := by
  intro hv
  have hr : Selector.realizes t B A 49 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 262) (rev := true) (d := 49) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 121 7 48 = [1, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4378 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 261 → positive (val t A B rest) [52, 58] := by
  intro hv
  have hr : Selector.realizes t A B 49 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 261) (rev := false) (d := 49) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 44 55 121 3 112 = [52, 58] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4412 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 263 → positive (val t A B rest) [46, 52, 58] := by
  intro hv
  have hr : Selector.realizes t A B 49 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 263) (rev := false) (d := 49) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 44 51 125 3 112 = [46, 52, 58] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4413 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 264 → positive (val t A B rest) [2, 8, 14] := by
  intro hv
  have hr : Selector.realizes t B A 49 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 264) (rev := true) (d := 49) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 51 125 3 112 = [2, 8, 14] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4474 (agree : Realizes G t 245720) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [249, 251, 253, 255, 257, 259, 261, 263] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 49, ∀ j ∉ Joint.decode 49, Census.bit 245720 i j = true →
      (72 : Nat).testBit i.val ≠ (72 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 49) :=
    ⟨by decide,fun i => (72 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 49).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 49 →
      (univ \ Joint.decode 49).min' (by decide) ∈ J →
      ∃ i ∈ ([78, 74, 70, 66, 14, 10, 6, 2] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 249) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 249) (rev := false) (d := 49) (i := 78) (by decide) rfl).mpr
      (show Selector.realizes t A B 49 78 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 251) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 251) (rev := false) (d := 49) (i := 74) (by decide) rfl).mpr
      (show Selector.realizes t A B 49 74 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 253) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 253) (rev := false) (d := 49) (i := 70) (by decide) rfl).mpr
      (show Selector.realizes t A B 49 70 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 255) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 255) (rev := false) (d := 49) (i := 66) (by decide) rfl).mpr
      (show Selector.realizes t A B 49 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 257) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 257) (rev := false) (d := 49) (i := 14) (by decide) rfl).mpr
      (show Selector.realizes t A B 49 14 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 259) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 259) (rev := false) (d := 49) (i := 10) (by decide) rfl).mpr
      (show Selector.realizes t A B 49 10 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 261) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 261) (rev := false) (d := 49) (i := 6) (by decide) rfl).mpr
      (show Selector.realizes t A B 49 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 263) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 263) (rev := false) (d := 49) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t A B 49 2 from ⟨z,hi⟩)

theorem row4475 (agree : Realizes G t 245720) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [250, 252, 254, 256, 258, 260, 262, 264] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 49, ∀ j ∉ Joint.decode 49, Census.bit 245720 i j = true →
      (72 : Nat).testBit i.val ≠ (72 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 49) :=
    ⟨by decide,fun i => (72 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 49).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 49 →
      (univ \ Joint.decode 49).min' (by decide) ∈ J →
      ∃ i ∈ ([78, 74, 70, 66, 14, 10, 6, 2] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 250) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 250) (rev := true) (d := 49) (i := 78) (by decide) rfl).mpr
      (show Selector.realizes t B A 49 78 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 252) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 252) (rev := true) (d := 49) (i := 74) (by decide) rfl).mpr
      (show Selector.realizes t B A 49 74 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 254) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 254) (rev := true) (d := 49) (i := 70) (by decide) rfl).mpr
      (show Selector.realizes t B A 49 70 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 256) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 256) (rev := true) (d := 49) (i := 66) (by decide) rfl).mpr
      (show Selector.realizes t B A 49 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 258) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 258) (rev := true) (d := 49) (i := 14) (by decide) rfl).mpr
      (show Selector.realizes t B A 49 14 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 260) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 260) (rev := true) (d := 49) (i := 10) (by decide) rfl).mpr
      (show Selector.realizes t B A 49 10 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 262) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 262) (rev := true) (d := 49) (i := 6) (by decide) rfl).mpr
      (show Selector.realizes t B A 49 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 264) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 264) (rev := true) (d := 49) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t B A 49 2 from ⟨z,hi⟩)

theorem row5570 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 313 → positive (val t A B rest) [46, 52, 58] := by
  intro hv
  have hr : Selector.realizes t A B 35 92 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 313) (rev := false) (d := 35) (i := 92) (by decide) rfl).mp hv
  have h : rowsFast raw 44 127 35 112 3 = [46, 52, 58] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5571 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 314 → positive (val t A B rest) [2, 8, 14] := by
  intro hv
  have hr : Selector.realizes t B A 35 92 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 314) (rev := true) (d := 35) (i := 92) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 35 112 3 = [2, 8, 14] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5612 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 315 → positive (val t A B rest) [46, 52, 58] := by
  intro hv
  have hr : Selector.realizes t A B 35 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 315) (rev := false) (d := 35) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 44 119 43 112 3 = [46, 52, 58] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5613 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 316 → positive (val t A B rest) [2, 8, 14] := by
  intro hv
  have hr : Selector.realizes t B A 35 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 316) (rev := true) (d := 35) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 43 112 3 = [2, 8, 14] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5642 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 317 → positive (val t A B rest) [45, 46, 47] := by
  intro hv
  have hr : Selector.realizes t A B 35 76 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 317) (rev := false) (d := 35) (i := 76) (by decide) rfl).mp hv
  have h : rowsFast raw 44 111 51 7 48 = [45, 46, 47] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5643 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 318 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 35 76 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 318) (rev := true) (d := 35) (i := 76) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 51 7 48 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5704 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 319 → positive (val t A B rest) [45, 46, 47] := by
  intro hv
  have hr : Selector.realizes t A B 35 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 319) (rev := false) (d := 35) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 44 103 59 7 48 = [45, 46, 47] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5705 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 320 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 35 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 320) (rev := true) (d := 35) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 0 103 59 7 48 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5740 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 321 → positive (val t A B rest) [46, 50] := by
  intro hv
  have hr : Selector.realizes t A B 35 28 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 321) (rev := false) (d := 35) (i := 28) (by decide) rfl).mp hv
  have h : rowsFast raw 44 63 99 7 96 = [46, 50] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5741 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 322 → positive (val t A B rest) [2, 6] := by
  intro hv
  have hr : Selector.realizes t B A 35 28 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 322) (rev := true) (d := 35) (i := 28) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 99 7 96 = [2, 6] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5746 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 321 → positive (val t A B rest) [52, 55, 58, 62] := by
  intro hv
  have hr : Selector.realizes t A B 35 28 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 321) (rev := false) (d := 35) (i := 28) (by decide) rfl).mp hv
  have h : rowsFast raw 44 63 99 3 96 = [52, 55, 58, 62] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5747 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 322 → positive (val t A B rest) [8, 11, 14, 18] := by
  intro hv
  have hr : Selector.realizes t B A 35 28 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 322) (rev := true) (d := 35) (i := 28) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 99 3 96 = [8, 11, 14, 18] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5748 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 321 → positive (val t A B rest) [52, 55, 78, 81] := by
  intro hv
  have hr : Selector.realizes t A B 35 28 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 321) (rev := false) (d := 35) (i := 28) (by decide) rfl).mp hv
  have h : rowsFast raw 44 63 99 12 96 = [52, 55, 78, 81] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5788 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 323 → positive (val t A B rest) [45, 48] := by
  intro hv
  have hr : Selector.realizes t A B 35 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 323) (rev := false) (d := 35) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 44 55 107 7 72 = [45, 48] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5789 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 324 → positive (val t A B rest) [1, 4] := by
  intro hv
  have hr : Selector.realizes t B A 35 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 324) (rev := true) (d := 35) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 107 7 72 = [1, 4] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5790 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 323 → positive (val t A B rest) [46, 50] := by
  intro hv
  have hr : Selector.realizes t A B 35 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 323) (rev := false) (d := 35) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 44 55 107 7 96 = [46, 50] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5791 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 324 → positive (val t A B rest) [2, 6] := by
  intro hv
  have hr : Selector.realizes t B A 35 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 324) (rev := true) (d := 35) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 107 7 96 = [2, 6] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5809 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 324 → positive (val t A B rest) [8, 11, 14, 18] := by
  intro hv
  have hr : Selector.realizes t B A 35 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 324) (rev := true) (d := 35) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 107 3 96 = [8, 11, 14, 18] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5838 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 325 → positive (val t A B rest) [50] := by
  intro hv
  have hr : Selector.realizes t A B 35 12 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 325) (rev := false) (d := 35) (i := 12) (by decide) rfl).mp hv
  have h : rowsFast raw 44 47 115 7 96 = [50] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5848 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 325 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t A B 35 12 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 325) (rev := false) (d := 35) (i := 12) (by decide) rfl).mp hv
  have h : rowsFast raw 44 47 115 6 80 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5850 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 325 → positive (val t A B rest) [76] := by
  intro hv
  have hr : Selector.realizes t A B 35 12 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 325) (rev := false) (d := 35) (i := 12) (by decide) rfl).mp hv
  have h : rowsFast raw 44 47 115 6 96 = [76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5852 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 325 → positive (val t A B rest) [45, 47] := by
  intro hv
  have hr : Selector.realizes t A B 35 12 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 325) (rev := false) (d := 35) (i := 12) (by decide) rfl).mp hv
  have h : rowsFast raw 44 47 115 7 48 = [45, 47] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5853 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 326 → positive (val t A B rest) [1, 3] := by
  intro hv
  have hr : Selector.realizes t B A 35 12 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 326) (rev := true) (d := 35) (i := 12) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 115 7 48 = [1, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5896 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 327 → positive (val t A B rest) [50] := by
  intro hv
  have hr : Selector.realizes t A B 35 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 327) (rev := false) (d := 35) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 44 39 123 7 96 = [50] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5906 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 327 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t A B 35 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 327) (rev := false) (d := 35) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 44 39 123 6 80 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5908 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 327 → positive (val t A B rest) [76] := by
  intro hv
  have hr : Selector.realizes t A B 35 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 327) (rev := false) (d := 35) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 44 39 123 6 96 = [76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5910 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 327 → positive (val t A B rest) [45, 47] := by
  intro hv
  have hr : Selector.realizes t A B 35 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 327) (rev := false) (d := 35) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 44 39 123 7 48 = [45, 47] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5911 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 328 → positive (val t A B rest) [1, 3] := by
  intro hv
  have hr : Selector.realizes t B A 35 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 328) (rev := true) (d := 35) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 0 39 123 7 48 = [1, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5944 (agree : Realizes G t 245720) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [313, 315, 317, 319, 321, 323, 325, 327] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 35, ∀ j ∉ Joint.decode 35, Census.bit 245720 i j = true →
      (80 : Nat).testBit i.val ≠ (80 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 35) :=
    ⟨by decide,fun i => (80 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 35).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 35 →
      (univ \ Joint.decode 35).min' (by decide) ∈ J →
      ∃ i ∈ ([92, 84, 76, 68, 28, 20, 12, 4] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 313) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 313) (rev := false) (d := 35) (i := 92) (by decide) rfl).mpr
      (show Selector.realizes t A B 35 92 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 315) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 315) (rev := false) (d := 35) (i := 84) (by decide) rfl).mpr
      (show Selector.realizes t A B 35 84 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 317) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 317) (rev := false) (d := 35) (i := 76) (by decide) rfl).mpr
      (show Selector.realizes t A B 35 76 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 319) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 319) (rev := false) (d := 35) (i := 68) (by decide) rfl).mpr
      (show Selector.realizes t A B 35 68 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 321) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 321) (rev := false) (d := 35) (i := 28) (by decide) rfl).mpr
      (show Selector.realizes t A B 35 28 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 323) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 323) (rev := false) (d := 35) (i := 20) (by decide) rfl).mpr
      (show Selector.realizes t A B 35 20 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 325) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 325) (rev := false) (d := 35) (i := 12) (by decide) rfl).mpr
      (show Selector.realizes t A B 35 12 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 327) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 327) (rev := false) (d := 35) (i := 4) (by decide) rfl).mpr
      (show Selector.realizes t A B 35 4 from ⟨z,hi⟩)

theorem row5945 (agree : Realizes G t 245720) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [314, 316, 318, 320, 322, 324, 326, 328] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 35, ∀ j ∉ Joint.decode 35, Census.bit 245720 i j = true →
      (80 : Nat).testBit i.val ≠ (80 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 35) :=
    ⟨by decide,fun i => (80 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 35).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 35 →
      (univ \ Joint.decode 35).min' (by decide) ∈ J →
      ∃ i ∈ ([92, 84, 76, 68, 28, 20, 12, 4] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 314) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 314) (rev := true) (d := 35) (i := 92) (by decide) rfl).mpr
      (show Selector.realizes t B A 35 92 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 316) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 316) (rev := true) (d := 35) (i := 84) (by decide) rfl).mpr
      (show Selector.realizes t B A 35 84 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 318) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 318) (rev := true) (d := 35) (i := 76) (by decide) rfl).mpr
      (show Selector.realizes t B A 35 76 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 320) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 320) (rev := true) (d := 35) (i := 68) (by decide) rfl).mpr
      (show Selector.realizes t B A 35 68 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 322) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 322) (rev := true) (d := 35) (i := 28) (by decide) rfl).mpr
      (show Selector.realizes t B A 35 28 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 324) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 324) (rev := true) (d := 35) (i := 20) (by decide) rfl).mpr
      (show Selector.realizes t B A 35 20 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 326) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 326) (rev := true) (d := 35) (i := 12) (by decide) rfl).mpr
      (show Selector.realizes t B A 35 12 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 328) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 328) (rev := true) (d := 35) (i := 4) (by decide) rfl).mpr
      (show Selector.realizes t B A 35 4 from ⟨z,hi⟩)

theorem row7040 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 377 → positive (val t A B rest) [46, 52, 58] := by
  intro hv
  have hr : Selector.realizes t A B 19 108 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 377) (rev := false) (d := 19) (i := 108) (by decide) rfl).mp hv
  have h : rowsFast raw 44 127 19 112 3 = [46, 52, 58] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7041 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 378 → positive (val t A B rest) [2, 8, 14] := by
  intro hv
  have hr : Selector.realizes t B A 19 108 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 378) (rev := true) (d := 19) (i := 108) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 19 112 3 = [2, 8, 14] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7082 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 379 → positive (val t A B rest) [46, 52, 58] := by
  intro hv
  have hr : Selector.realizes t A B 19 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 379) (rev := false) (d := 19) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 44 119 27 112 3 = [46, 52, 58] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7083 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 380 → positive (val t A B rest) [2, 8, 14] := by
  intro hv
  have hr : Selector.realizes t B A 19 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 380) (rev := true) (d := 19) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 27 112 3 = [2, 8, 14] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7112 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 381 → positive (val t A B rest) [45, 46, 47] := by
  intro hv
  have hr : Selector.realizes t A B 19 76 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 381) (rev := false) (d := 19) (i := 76) (by decide) rfl).mp hv
  have h : rowsFast raw 44 95 51 7 48 = [45, 46, 47] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7113 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 382 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 19 76 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 382) (rev := true) (d := 19) (i := 76) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 51 7 48 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7174 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 383 → positive (val t A B rest) [45, 46, 47] := by
  intro hv
  have hr : Selector.realizes t A B 19 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 383) (rev := false) (d := 19) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 44 87 59 7 48 = [45, 46, 47] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7175 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 384 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 19 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 384) (rev := true) (d := 19) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 59 7 48 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7210 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 385 → positive (val t A B rest) [46, 49] := by
  intro hv
  have hr : Selector.realizes t A B 19 44 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 385) (rev := false) (d := 19) (i := 44) (by decide) rfl).mp hv
  have h : rowsFast raw 44 63 83 7 80 = [46, 49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7211 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 386 → positive (val t A B rest) [2, 5] := by
  intro hv
  have hr : Selector.realizes t B A 19 44 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 386) (rev := true) (d := 19) (i := 44) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 83 7 80 = [2, 5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7216 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 385 → positive (val t A B rest) [52, 54, 58, 61] := by
  intro hv
  have hr : Selector.realizes t A B 19 44 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 385) (rev := false) (d := 19) (i := 44) (by decide) rfl).mp hv
  have h : rowsFast raw 44 63 83 3 80 = [52, 54, 58, 61] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7217 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 386 → positive (val t A B rest) [8, 10, 14, 17] := by
  intro hv
  have hr : Selector.realizes t B A 19 44 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 386) (rev := true) (d := 19) (i := 44) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 83 3 80 = [8, 10, 14, 17] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7218 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 385 → positive (val t A B rest) [52, 54, 78, 80] := by
  intro hv
  have hr : Selector.realizes t A B 19 44 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 385) (rev := false) (d := 19) (i := 44) (by decide) rfl).mp hv
  have h : rowsFast raw 44 63 83 12 80 = [52, 54, 78, 80] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7219 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 386 → positive (val t A B rest) [8, 10, 34, 36] := by
  intro hv
  have hr : Selector.realizes t B A 19 44 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 386) (rev := true) (d := 19) (i := 44) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 83 12 80 = [8, 10, 34, 36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7221 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 386 → positive (val t A B rest) [14, 17, 40, 43] := by
  intro hv
  have hr : Selector.realizes t B A 19 44 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 386) (rev := true) (d := 19) (i := 44) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 83 4 80 = [14, 17, 40, 43] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7258 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 387 → positive (val t A B rest) [45, 48] := by
  intro hv
  have hr : Selector.realizes t A B 19 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 387) (rev := false) (d := 19) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 44 55 91 7 72 = [45, 48] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7259 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 388 → positive (val t A B rest) [1, 4] := by
  intro hv
  have hr : Selector.realizes t B A 19 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 388) (rev := true) (d := 19) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 91 7 72 = [1, 4] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7260 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 387 → positive (val t A B rest) [46, 49] := by
  intro hv
  have hr : Selector.realizes t A B 19 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 387) (rev := false) (d := 19) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 44 55 91 7 80 = [46, 49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7261 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 388 → positive (val t A B rest) [2, 5] := by
  intro hv
  have hr : Selector.realizes t B A 19 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 388) (rev := true) (d := 19) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 91 7 80 = [2, 5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7278 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 387 → positive (val t A B rest) [52, 54, 58, 61] := by
  intro hv
  have hr : Selector.realizes t A B 19 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 387) (rev := false) (d := 19) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 44 55 91 3 80 = [52, 54, 58, 61] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7279 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 388 → positive (val t A B rest) [8, 10, 14, 17] := by
  intro hv
  have hr : Selector.realizes t B A 19 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 388) (rev := true) (d := 19) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 91 3 80 = [8, 10, 14, 17] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7322 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 389 → positive (val t A B rest) [45, 47] := by
  intro hv
  have hr : Selector.realizes t A B 19 12 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 389) (rev := false) (d := 19) (i := 12) (by decide) rfl).mp hv
  have h : rowsFast raw 44 31 115 7 48 = [45, 47] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7323 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 390 → positive (val t A B rest) [1, 3] := by
  intro hv
  have hr : Selector.realizes t B A 19 12 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 390) (rev := true) (d := 19) (i := 12) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 115 7 48 = [1, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7324 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 389 → positive (val t A B rest) [52, 58] := by
  intro hv
  have hr : Selector.realizes t A B 19 12 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 389) (rev := false) (d := 19) (i := 12) (by decide) rfl).mp hv
  have h : rowsFast raw 44 31 115 3 112 = [52, 58] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7326 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 389 → positive (val t A B rest) [54, 61] := by
  intro hv
  have hr : Selector.realizes t A B 19 12 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 389) (rev := false) (d := 19) (i := 12) (by decide) rfl).mp hv
  have h : rowsFast raw 44 31 115 3 80 = [54, 61] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7327 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 390 → positive (val t A B rest) [10, 17] := by
  intro hv
  have hr : Selector.realizes t B A 19 12 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 390) (rev := true) (d := 19) (i := 12) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 115 3 80 = [10, 17] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7380 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 391 → positive (val t A B rest) [45, 47] := by
  intro hv
  have hr : Selector.realizes t A B 19 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 391) (rev := false) (d := 19) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 44 23 123 7 48 = [45, 47] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7381 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 392 → positive (val t A B rest) [1, 3] := by
  intro hv
  have hr : Selector.realizes t B A 19 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 392) (rev := true) (d := 19) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 0 23 123 7 48 = [1, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7382 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 391 → positive (val t A B rest) [45, 48] := by
  intro hv
  have hr : Selector.realizes t A B 19 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 391) (rev := false) (d := 19) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 44 23 123 7 72 = [45, 48] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7386 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 391 → positive (val t A B rest) [52, 58] := by
  intro hv
  have hr : Selector.realizes t A B 19 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 391) (rev := false) (d := 19) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 44 23 123 3 112 = [52, 58] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7390 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 391 → positive (val t A B rest) [54, 61] := by
  intro hv
  have hr : Selector.realizes t A B 19 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 391) (rev := false) (d := 19) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 44 23 123 3 80 = [54, 61] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7391 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 392 → positive (val t A B rest) [10, 17] := by
  intro hv
  have hr : Selector.realizes t B A 19 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 392) (rev := true) (d := 19) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 0 23 123 3 80 = [10, 17] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7414 (agree : Realizes G t 245720) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [377, 379, 381, 383, 385, 387, 389, 391] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 19, ∀ j ∉ Joint.decode 19, Census.bit 245720 i j = true →
      (96 : Nat).testBit i.val ≠ (96 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 19) :=
    ⟨by decide,fun i => (96 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 19).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 19 →
      (univ \ Joint.decode 19).min' (by decide) ∈ J →
      ∃ i ∈ ([108, 100, 76, 68, 44, 36, 12, 4] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 377) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 377) (rev := false) (d := 19) (i := 108) (by decide) rfl).mpr
      (show Selector.realizes t A B 19 108 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 379) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 379) (rev := false) (d := 19) (i := 100) (by decide) rfl).mpr
      (show Selector.realizes t A B 19 100 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 381) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 381) (rev := false) (d := 19) (i := 76) (by decide) rfl).mpr
      (show Selector.realizes t A B 19 76 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 383) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 383) (rev := false) (d := 19) (i := 68) (by decide) rfl).mpr
      (show Selector.realizes t A B 19 68 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 385) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 385) (rev := false) (d := 19) (i := 44) (by decide) rfl).mpr
      (show Selector.realizes t A B 19 44 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 387) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 387) (rev := false) (d := 19) (i := 36) (by decide) rfl).mpr
      (show Selector.realizes t A B 19 36 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 389) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 389) (rev := false) (d := 19) (i := 12) (by decide) rfl).mpr
      (show Selector.realizes t A B 19 12 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 391) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 391) (rev := false) (d := 19) (i := 4) (by decide) rfl).mpr
      (show Selector.realizes t A B 19 4 from ⟨z,hi⟩)

theorem row7415 (agree : Realizes G t 245720) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [378, 380, 382, 384, 386, 388, 390, 392] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 19, ∀ j ∉ Joint.decode 19, Census.bit 245720 i j = true →
      (96 : Nat).testBit i.val ≠ (96 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 19) :=
    ⟨by decide,fun i => (96 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 19).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 19 →
      (univ \ Joint.decode 19).min' (by decide) ∈ J →
      ∃ i ∈ ([108, 100, 76, 68, 44, 36, 12, 4] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 378) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 378) (rev := true) (d := 19) (i := 108) (by decide) rfl).mpr
      (show Selector.realizes t B A 19 108 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 380) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 380) (rev := true) (d := 19) (i := 100) (by decide) rfl).mpr
      (show Selector.realizes t B A 19 100 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 382) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 382) (rev := true) (d := 19) (i := 76) (by decide) rfl).mpr
      (show Selector.realizes t B A 19 76 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 384) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 384) (rev := true) (d := 19) (i := 68) (by decide) rfl).mpr
      (show Selector.realizes t B A 19 68 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 386) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 386) (rev := true) (d := 19) (i := 44) (by decide) rfl).mpr
      (show Selector.realizes t B A 19 44 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 388) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 388) (rev := true) (d := 19) (i := 36) (by decide) rfl).mpr
      (show Selector.realizes t B A 19 36 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 390) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 390) (rev := true) (d := 19) (i := 12) (by decide) rfl).mpr
      (show Selector.realizes t B A 19 12 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 392) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 392) (rev := true) (d := 19) (i := 4) (by decide) rfl).mpr
      (show Selector.realizes t B A 19 4 from ⟨z,hi⟩)

theorem row8564 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 441 → positive (val t A B rest) [49] := by
  intro hv
  have hr : Selector.realizes t A B 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 441) (rev := false) (d := 7) (i := 120) (by decide) rfl).mp hv
  have h : rowsFast raw 44 127 7 80 7 = [49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8566 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 441 → positive (val t A B rest) [50] := by
  intro hv
  have hr : Selector.realizes t A B 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 441) (rev := false) (d := 7) (i := 120) (by decide) rfl).mp hv
  have h : rowsFast raw 44 127 7 96 7 = [50] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8579 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 442 → positive (val t A B rest) [32] := by
  intro hv
  have hr : Selector.realizes t B A 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 442) (rev := true) (d := 7) (i := 120) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 7 96 6 = [32] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8581 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 442 → positive (val t A B rest) [1, 3] := by
  intro hv
  have hr : Selector.realizes t B A 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 442) (rev := true) (d := 7) (i := 120) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 7 48 7 = [1, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8620 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 443 → positive (val t A B rest) [46, 50] := by
  intro hv
  have hr : Selector.realizes t A B 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 443) (rev := false) (d := 7) (i := 104) (by decide) rfl).mp hv
  have h : rowsFast raw 44 111 23 96 7 = [46, 50] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8621 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 444 → positive (val t A B rest) [2, 6] := by
  intro hv
  have hr : Selector.realizes t B A 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 444) (rev := true) (d := 7) (i := 104) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 23 96 7 = [2, 6] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8627 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 444 → positive (val t A B rest) [21, 25] := by
  intro hv
  have hr : Selector.realizes t B A 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 444) (rev := true) (d := 7) (i := 104) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 23 96 5 = [21, 25] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8631 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 444 → positive (val t A B rest) [28, 32] := by
  intro hv
  have hr : Selector.realizes t B A 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 444) (rev := true) (d := 7) (i := 104) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 23 96 6 = [28, 32] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8658 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 445 → positive (val t A B rest) [46, 49] := by
  intro hv
  have hr : Selector.realizes t A B 7 88 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 445) (rev := false) (d := 7) (i := 88) (by decide) rfl).mp hv
  have h : rowsFast raw 44 95 39 80 7 = [46, 49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8659 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 446 → positive (val t A B rest) [2, 5] := by
  intro hv
  have hr : Selector.realizes t B A 7 88 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 446) (rev := true) (d := 7) (i := 88) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 39 80 7 = [2, 5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8668 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 445 → positive (val t A B rest) [72, 75] := by
  intro hv
  have hr : Selector.realizes t A B 7 88 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 445) (rev := false) (d := 7) (i := 88) (by decide) rfl).mp hv
  have h : rowsFast raw 44 95 39 80 6 = [72, 75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8702 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 447 → positive (val t A B rest) [45, 46, 47] := by
  intro hv
  have hr : Selector.realizes t A B 7 72 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 447) (rev := false) (d := 7) (i := 72) (by decide) rfl).mp hv
  have h : rowsFast raw 44 79 55 7 48 = [45, 46, 47] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8703 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 448 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 7 72 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 448) (rev := true) (d := 7) (i := 72) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 55 7 48 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8754 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 449 → positive (val t A B rest) [45, 46, 47] := by
  intro hv
  have hr : Selector.realizes t A B 7 56 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 449) (rev := false) (d := 7) (i := 56) (by decide) rfl).mp hv
  have h : rowsFast raw 44 63 71 48 7 = [45, 46, 47] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8755 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 450 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 7 56 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 450) (rev := true) (d := 7) (i := 56) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 71 48 7 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8786 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 451 → positive (val t A B rest) [46, 49] := by
  intro hv
  have hr : Selector.realizes t A B 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 451) (rev := false) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 44 47 87 7 80 = [46, 49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8787 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 452 → positive (val t A B rest) [2, 5] := by
  intro hv
  have hr : Selector.realizes t B A 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 452) (rev := true) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 87 7 80 = [2, 5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8790 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 451 → positive (val t A B rest) [72, 75] := by
  intro hv
  have hr : Selector.realizes t A B 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 451) (rev := false) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 44 47 87 6 80 = [72, 75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8826 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 453 → positive (val t A B rest) [46, 50] := by
  intro hv
  have hr : Selector.realizes t A B 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 453) (rev := false) (d := 7) (i := 24) (by decide) rfl).mp hv
  have h : rowsFast raw 44 31 103 7 96 = [46, 50] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8827 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 454 → positive (val t A B rest) [2, 6] := by
  intro hv
  have hr : Selector.realizes t B A 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 454) (rev := true) (d := 7) (i := 24) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 103 7 96 = [2, 6] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8829 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 454 → positive (val t A B rest) [21, 25] := by
  intro hv
  have hr : Selector.realizes t B A 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 454) (rev := true) (d := 7) (i := 24) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 103 5 96 = [21, 25] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8831 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 454 → positive (val t A B rest) [28, 32] := by
  intro hv
  have hr : Selector.realizes t B A 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 454) (rev := true) (d := 7) (i := 24) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 103 6 96 = [28, 32] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8868 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 455 → positive (val t A B rest) [49] := by
  intro hv
  have hr : Selector.realizes t A B 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 455) (rev := false) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 44 15 119 7 80 = [49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8870 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 455 → positive (val t A B rest) [50] := by
  intro hv
  have hr : Selector.realizes t A B 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 455) (rev := false) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 44 15 119 7 96 = [50] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8883 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 456 → positive (val t A B rest) [32] := by
  intro hv
  have hr : Selector.realizes t B A 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 456) (rev := true) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 119 6 96 = [32] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8885 (agree : Realizes G t 245720) (rest : Nat → Prop) :
    val t A B rest 456 → positive (val t A B rest) [1, 3] := by
  intro hv
  have hr : Selector.realizes t B A 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 456) (rev := true) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 119 7 48 = [1, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8924 (agree : Realizes G t 245720) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [441, 443, 445, 447, 449, 451, 453, 455] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 7, ∀ j ∉ Joint.decode 7, Census.bit 245720 i j = true →
      (112 : Nat).testBit i.val ≠ (112 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 7) :=
    ⟨by decide,fun i => (112 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 7).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 7 →
      (univ \ Joint.decode 7).min' (by decide) ∈ J →
      ∃ i ∈ ([120, 104, 88, 72, 56, 40, 24, 8] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 441) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 441) (rev := false) (d := 7) (i := 120) (by decide) rfl).mpr
      (show Selector.realizes t A B 7 120 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 443) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 443) (rev := false) (d := 7) (i := 104) (by decide) rfl).mpr
      (show Selector.realizes t A B 7 104 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 445) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 445) (rev := false) (d := 7) (i := 88) (by decide) rfl).mpr
      (show Selector.realizes t A B 7 88 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 447) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 447) (rev := false) (d := 7) (i := 72) (by decide) rfl).mpr
      (show Selector.realizes t A B 7 72 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 449) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 449) (rev := false) (d := 7) (i := 56) (by decide) rfl).mpr
      (show Selector.realizes t A B 7 56 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 451) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 451) (rev := false) (d := 7) (i := 40) (by decide) rfl).mpr
      (show Selector.realizes t A B 7 40 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 453) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 453) (rev := false) (d := 7) (i := 24) (by decide) rfl).mpr
      (show Selector.realizes t A B 7 24 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 455) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 455) (rev := false) (d := 7) (i := 8) (by decide) rfl).mpr
      (show Selector.realizes t A B 7 8 from ⟨z,hi⟩)

theorem row8925 (agree : Realizes G t 245720) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [442, 444, 446, 448, 450, 452, 454, 456] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 7, ∀ j ∉ Joint.decode 7, Census.bit 245720 i j = true →
      (112 : Nat).testBit i.val ≠ (112 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 7) :=
    ⟨by decide,fun i => (112 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 7).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 7 →
      (univ \ Joint.decode 7).min' (by decide) ∈ J →
      ∃ i ∈ ([120, 104, 88, 72, 56, 40, 24, 8] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 442) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 442) (rev := true) (d := 7) (i := 120) (by decide) rfl).mpr
      (show Selector.realizes t B A 7 120 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 444) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 444) (rev := true) (d := 7) (i := 104) (by decide) rfl).mpr
      (show Selector.realizes t B A 7 104 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 446) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 446) (rev := true) (d := 7) (i := 88) (by decide) rfl).mpr
      (show Selector.realizes t B A 7 88 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 448) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 448) (rev := true) (d := 7) (i := 72) (by decide) rfl).mpr
      (show Selector.realizes t B A 7 72 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 450) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 450) (rev := true) (d := 7) (i := 56) (by decide) rfl).mpr
      (show Selector.realizes t B A 7 56 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 452) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 452) (rev := true) (d := 7) (i := 40) (by decide) rfl).mpr
      (show Selector.realizes t B A 7 40 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 454) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 454) (rev := true) (d := 7) (i := 24) (by decide) rfl).mpr
      (show Selector.realizes t B A 7 24 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 456) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 456) (rev := true) (d := 7) (i := 8) (by decide) rfl).mpr
      (show Selector.realizes t B A 7 8 from ⟨z,hi⟩)

#print axioms matched
end Section6Pilot.Attach245720
