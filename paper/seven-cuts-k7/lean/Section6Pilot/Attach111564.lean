import Section6Pilot.SlotCheckFast
import Section6Pilot.IndexBasic111564
namespace Section6Pilot.Attach111564
open C21 C21.Graph Finset Section6Pilot.Hub Section6Pilot.Route Section6Pilot.Joint
open Family Section6Pilot.Membership IndexBasic IndexBasic.Mask111564 SlotCheck SlotCheckFast
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
def raw : List Raw := [[35, 76, 16], [35, 12, 80], [35, 12, 16, 64], [3, 76, 48], [3, 12, 112], [3, 12, 48, 64], [3, 76, 16, 32], [3, 12, 80, 32], [3, 12, 16, 96], [3, 12, 16, 32, 64], [35, 68, 8, 16], [35, 4, 72, 16], [35, 4, 8, 80], [35, 4, 8, 16, 64], [3, 68, 8, 48], [3, 4, 72, 48], [3, 4, 8, 112], [3, 4, 8, 48, 64], [3, 68, 8, 16, 32], [3, 4, 72, 16, 32], [3, 4, 8, 80, 32], [3, 4, 8, 16, 96], [3, 4, 8, 16, 32, 64], [5, 10, 112], [5, 10, 48, 64], [5, 10, 80, 32], [5, 10, 16, 96], [5, 10, 16, 32, 64], [5, 34, 72, 16], [5, 34, 8, 80], [5, 34, 8, 16, 64], [5, 2, 72, 48], [5, 2, 8, 112], [5, 2, 8, 48, 64], [5, 2, 72, 16, 32], [5, 2, 8, 80, 32], [5, 2, 8, 16, 96], [5, 2, 8, 16, 32, 64], [33, 10, 68, 16], [33, 10, 4, 80], [33, 10, 4, 16, 64], [1, 10, 68, 48], [1, 10, 4, 112], [1, 10, 4, 48, 64], [1, 10, 68, 16, 32], [1, 10, 4, 80, 32], [1, 10, 4, 16, 96], [1, 10, 4, 16, 32, 64], [33, 2, 76, 16], [33, 2, 12, 80], [33, 2, 12, 16, 64], [1, 34, 76, 16], [1, 34, 12, 80], [1, 34, 12, 16, 64], [1, 2, 76, 48], [1, 2, 12, 112], [1, 2, 12, 48, 64], [1, 2, 76, 16, 32], [1, 2, 12, 80, 32], [1, 2, 12, 16, 96], [1, 2, 12, 16, 32, 64], [33, 2, 68, 8, 16], [33, 2, 4, 72, 16], [33, 2, 4, 8, 80], [33, 2, 4, 8, 16, 64], [1, 34, 68, 8, 16], [1, 34, 4, 72, 16], [1, 34, 4, 8, 80], [1, 34, 4, 8, 16, 64], [1, 2, 68, 8, 48], [1, 2, 4, 72, 48], [1, 2, 4, 8, 112], [1, 2, 4, 8, 48, 64], [1, 2, 68, 8, 16, 32], [1, 2, 4, 72, 16, 32], [1, 2, 4, 8, 80, 32], [1, 2, 4, 8, 16, 96]]
def lookup : Nat → Option Selector.Spec
  | 155 => some ⟨false,112,15⟩
  | 156 => some ⟨true,112,15⟩
  | 157 => some ⟨false,112,13⟩
  | 158 => some ⟨true,112,13⟩
  | 159 => some ⟨false,112,11⟩
  | 160 => some ⟨true,112,11⟩
  | 161 => some ⟨false,112,9⟩
  | 162 => some ⟨true,112,9⟩
  | 163 => some ⟨false,112,7⟩
  | 164 => some ⟨true,112,7⟩
  | 165 => some ⟨false,112,5⟩
  | 166 => some ⟨true,112,5⟩
  | 167 => some ⟨false,112,3⟩
  | 168 => some ⟨true,112,3⟩
  | 169 => some ⟨false,112,1⟩
  | 170 => some ⟨true,112,1⟩
  | 171 => some ⟨false,88,39⟩
  | 172 => some ⟨true,88,39⟩
  | 173 => some ⟨false,88,37⟩
  | 174 => some ⟨true,88,37⟩
  | 175 => some ⟨false,88,35⟩
  | 176 => some ⟨true,88,35⟩
  | 177 => some ⟨false,88,33⟩
  | 178 => some ⟨true,88,33⟩
  | 179 => some ⟨false,88,7⟩
  | 180 => some ⟨true,88,7⟩
  | 181 => some ⟨false,88,5⟩
  | 182 => some ⟨true,88,5⟩
  | 183 => some ⟨false,88,3⟩
  | 184 => some ⟨true,88,3⟩
  | 185 => some ⟨false,88,1⟩
  | 186 => some ⟨true,88,1⟩
  | 187 => some ⟨false,84,43⟩
  | 188 => some ⟨true,84,43⟩
  | 189 => some ⟨false,84,41⟩
  | 190 => some ⟨true,84,41⟩
  | 191 => some ⟨false,84,35⟩
  | 192 => some ⟨true,84,35⟩
  | 193 => some ⟨false,84,33⟩
  | 194 => some ⟨true,84,33⟩
  | 195 => some ⟨false,84,11⟩
  | 196 => some ⟨true,84,11⟩
  | 197 => some ⟨false,84,9⟩
  | 198 => some ⟨true,84,9⟩
  | 199 => some ⟨false,84,3⟩
  | 200 => some ⟨true,84,3⟩
  | 201 => some ⟨false,84,1⟩
  | 202 => some ⟨true,84,1⟩
  | 203 => some ⟨false,82,45⟩
  | 204 => some ⟨true,82,45⟩
  | 205 => some ⟨false,82,41⟩
  | 206 => some ⟨true,82,41⟩
  | 207 => some ⟨false,82,37⟩
  | 208 => some ⟨true,82,37⟩
  | 209 => some ⟨false,82,33⟩
  | 210 => some ⟨true,82,33⟩
  | 211 => some ⟨false,82,13⟩
  | 212 => some ⟨true,82,13⟩
  | 213 => some ⟨false,82,9⟩
  | 214 => some ⟨true,82,9⟩
  | 215 => some ⟨false,82,5⟩
  | 216 => some ⟨true,82,5⟩
  | 217 => some ⟨false,82,1⟩
  | 218 => some ⟨true,82,1⟩
  | 219 => some ⟨false,81,46⟩
  | 220 => some ⟨true,81,46⟩
  | 221 => some ⟨false,81,42⟩
  | 222 => some ⟨true,81,42⟩
  | 223 => some ⟨false,81,38⟩
  | 224 => some ⟨true,81,38⟩
  | 225 => some ⟨false,81,34⟩
  | 226 => some ⟨true,81,34⟩
  | 227 => some ⟨false,81,14⟩
  | 228 => some ⟨true,81,14⟩
  | 229 => some ⟨false,81,10⟩
  | 230 => some ⟨true,81,10⟩
  | 231 => some ⟨false,81,6⟩
  | 232 => some ⟨true,81,6⟩
  | 233 => some ⟨false,81,2⟩
  | 234 => some ⟨true,81,2⟩
  | 235 => some ⟨false,76,51⟩
  | 236 => some ⟨true,76,51⟩
  | 237 => some ⟨false,76,49⟩
  | 238 => some ⟨true,76,49⟩
  | 239 => some ⟨false,76,35⟩
  | 240 => some ⟨true,76,35⟩
  | 241 => some ⟨false,76,33⟩
  | 242 => some ⟨true,76,33⟩
  | 243 => some ⟨false,76,19⟩
  | 244 => some ⟨true,76,19⟩
  | 245 => some ⟨false,76,17⟩
  | 246 => some ⟨true,76,17⟩
  | 247 => some ⟨false,76,3⟩
  | 248 => some ⟨true,76,3⟩
  | 249 => some ⟨false,76,1⟩
  | 250 => some ⟨true,76,1⟩
  | 251 => some ⟨false,74,53⟩
  | 252 => some ⟨true,74,53⟩
  | 253 => some ⟨false,74,49⟩
  | 254 => some ⟨true,74,49⟩
  | 255 => some ⟨false,74,37⟩
  | 256 => some ⟨true,74,37⟩
  | 257 => some ⟨false,74,33⟩
  | 258 => some ⟨true,74,33⟩
  | 259 => some ⟨false,74,21⟩
  | 260 => some ⟨true,74,21⟩
  | 261 => some ⟨false,74,17⟩
  | 262 => some ⟨true,74,17⟩
  | 263 => some ⟨false,74,5⟩
  | 264 => some ⟨true,74,5⟩
  | 265 => some ⟨false,74,1⟩
  | 266 => some ⟨true,74,1⟩
  | 267 => some ⟨false,69,58⟩
  | 268 => some ⟨true,69,58⟩
  | 269 => some ⟨false,69,50⟩
  | 270 => some ⟨true,69,50⟩
  | 271 => some ⟨false,69,42⟩
  | 272 => some ⟨true,69,42⟩
  | 273 => some ⟨false,69,34⟩
  | 274 => some ⟨true,69,34⟩
  | 275 => some ⟨false,69,26⟩
  | 276 => some ⟨true,69,26⟩
  | 277 => some ⟨false,69,18⟩
  | 278 => some ⟨true,69,18⟩
  | 279 => some ⟨false,69,10⟩
  | 280 => some ⟨true,69,10⟩
  | 281 => some ⟨false,69,2⟩
  | 282 => some ⟨true,69,2⟩
  | 283 => some ⟨false,67,60⟩
  | 284 => some ⟨true,67,60⟩
  | 285 => some ⟨false,67,52⟩
  | 286 => some ⟨true,67,52⟩
  | 287 => some ⟨false,67,44⟩
  | 288 => some ⟨true,67,44⟩
  | 289 => some ⟨false,67,36⟩
  | 290 => some ⟨true,67,36⟩
  | 291 => some ⟨false,67,28⟩
  | 292 => some ⟨true,67,28⟩
  | 293 => some ⟨false,67,20⟩
  | 294 => some ⟨true,67,20⟩
  | 295 => some ⟨false,67,12⟩
  | 296 => some ⟨true,67,12⟩
  | 297 => some ⟨false,67,4⟩
  | 298 => some ⟨true,67,4⟩
  | 299 => some ⟨false,56,71⟩
  | 300 => some ⟨true,56,71⟩
  | 301 => some ⟨false,56,69⟩
  | 302 => some ⟨true,56,69⟩
  | 303 => some ⟨false,56,67⟩
  | 304 => some ⟨true,56,67⟩
  | 305 => some ⟨false,56,65⟩
  | 306 => some ⟨true,56,65⟩
  | 307 => some ⟨false,56,7⟩
  | 308 => some ⟨true,56,7⟩
  | 309 => some ⟨false,56,5⟩
  | 310 => some ⟨true,56,5⟩
  | 311 => some ⟨false,56,3⟩
  | 312 => some ⟨true,56,3⟩
  | 313 => some ⟨false,56,1⟩
  | 314 => some ⟨true,56,1⟩
  | 315 => some ⟨false,52,75⟩
  | 316 => some ⟨true,52,75⟩
  | 317 => some ⟨false,52,73⟩
  | 318 => some ⟨true,52,73⟩
  | 319 => some ⟨false,52,67⟩
  | 320 => some ⟨true,52,67⟩
  | 321 => some ⟨false,52,65⟩
  | 322 => some ⟨true,52,65⟩
  | 323 => some ⟨false,52,11⟩
  | 324 => some ⟨true,52,11⟩
  | 325 => some ⟨false,52,9⟩
  | 326 => some ⟨true,52,9⟩
  | 327 => some ⟨false,52,3⟩
  | 328 => some ⟨true,52,3⟩
  | 329 => some ⟨false,52,1⟩
  | 330 => some ⟨true,52,1⟩
  | 331 => some ⟨false,50,77⟩
  | 332 => some ⟨true,50,77⟩
  | 333 => some ⟨false,50,73⟩
  | 334 => some ⟨true,50,73⟩
  | 335 => some ⟨false,50,69⟩
  | 336 => some ⟨true,50,69⟩
  | 337 => some ⟨false,50,65⟩
  | 338 => some ⟨true,50,65⟩
  | 339 => some ⟨false,50,13⟩
  | 340 => some ⟨true,50,13⟩
  | 341 => some ⟨false,50,9⟩
  | 342 => some ⟨true,50,9⟩
  | 343 => some ⟨false,50,5⟩
  | 344 => some ⟨true,50,5⟩
  | 345 => some ⟨false,50,1⟩
  | 346 => some ⟨true,50,1⟩
  | 347 => some ⟨false,49,78⟩
  | 348 => some ⟨true,49,78⟩
  | 349 => some ⟨false,49,74⟩
  | 350 => some ⟨true,49,74⟩
  | 351 => some ⟨false,49,70⟩
  | 352 => some ⟨true,49,70⟩
  | 353 => some ⟨false,49,66⟩
  | 354 => some ⟨true,49,66⟩
  | 355 => some ⟨false,49,14⟩
  | 356 => some ⟨true,49,14⟩
  | 357 => some ⟨false,49,10⟩
  | 358 => some ⟨true,49,10⟩
  | 359 => some ⟨false,49,6⟩
  | 360 => some ⟨true,49,6⟩
  | 361 => some ⟨false,49,2⟩
  | 362 => some ⟨true,49,2⟩
  | 363 => some ⟨false,44,83⟩
  | 364 => some ⟨true,44,83⟩
  | 365 => some ⟨false,44,81⟩
  | 366 => some ⟨true,44,81⟩
  | 367 => some ⟨false,44,67⟩
  | 368 => some ⟨true,44,67⟩
  | 369 => some ⟨false,44,65⟩
  | 370 => some ⟨true,44,65⟩
  | 371 => some ⟨false,44,19⟩
  | 372 => some ⟨true,44,19⟩
  | 373 => some ⟨false,44,17⟩
  | 374 => some ⟨true,44,17⟩
  | 375 => some ⟨false,44,3⟩
  | 376 => some ⟨true,44,3⟩
  | 377 => some ⟨false,44,1⟩
  | 378 => some ⟨true,44,1⟩
  | 379 => some ⟨false,42,85⟩
  | 380 => some ⟨true,42,85⟩
  | 381 => some ⟨false,42,81⟩
  | 382 => some ⟨true,42,81⟩
  | 383 => some ⟨false,42,69⟩
  | 384 => some ⟨true,42,69⟩
  | 385 => some ⟨false,42,65⟩
  | 386 => some ⟨true,42,65⟩
  | 387 => some ⟨false,42,21⟩
  | 388 => some ⟨true,42,21⟩
  | 389 => some ⟨false,42,17⟩
  | 390 => some ⟨true,42,17⟩
  | 391 => some ⟨false,42,5⟩
  | 392 => some ⟨true,42,5⟩
  | 393 => some ⟨false,42,1⟩
  | 394 => some ⟨true,42,1⟩
  | 395 => some ⟨false,37,90⟩
  | 396 => some ⟨true,37,90⟩
  | 397 => some ⟨false,37,82⟩
  | 398 => some ⟨true,37,82⟩
  | 399 => some ⟨false,37,74⟩
  | 400 => some ⟨true,37,74⟩
  | 401 => some ⟨false,37,66⟩
  | 402 => some ⟨true,37,66⟩
  | 403 => some ⟨false,37,26⟩
  | 404 => some ⟨true,37,26⟩
  | 405 => some ⟨false,37,18⟩
  | 406 => some ⟨true,37,18⟩
  | 407 => some ⟨false,37,10⟩
  | 408 => some ⟨true,37,10⟩
  | 409 => some ⟨false,37,2⟩
  | 410 => some ⟨true,37,2⟩
  | 411 => some ⟨false,35,92⟩
  | 412 => some ⟨true,35,92⟩
  | 413 => some ⟨false,35,84⟩
  | 414 => some ⟨true,35,84⟩
  | 415 => some ⟨false,35,76⟩
  | 416 => some ⟨true,35,76⟩
  | 417 => some ⟨false,35,68⟩
  | 418 => some ⟨true,35,68⟩
  | 419 => some ⟨false,35,28⟩
  | 420 => some ⟨true,35,28⟩
  | 421 => some ⟨false,35,20⟩
  | 422 => some ⟨true,35,20⟩
  | 423 => some ⟨false,35,12⟩
  | 424 => some ⟨true,35,12⟩
  | 425 => some ⟨false,35,4⟩
  | 426 => some ⟨true,35,4⟩
  | 427 => some ⟨false,28,99⟩
  | 428 => some ⟨true,28,99⟩
  | 429 => some ⟨false,28,97⟩
  | 430 => some ⟨true,28,97⟩
  | 431 => some ⟨false,28,67⟩
  | 432 => some ⟨true,28,67⟩
  | 433 => some ⟨false,28,65⟩
  | 434 => some ⟨true,28,65⟩
  | 435 => some ⟨false,28,35⟩
  | 436 => some ⟨true,28,35⟩
  | 437 => some ⟨false,28,33⟩
  | 438 => some ⟨true,28,33⟩
  | 439 => some ⟨false,28,3⟩
  | 440 => some ⟨true,28,3⟩
  | 441 => some ⟨false,28,1⟩
  | 442 => some ⟨true,28,1⟩
  | 443 => some ⟨false,26,101⟩
  | 444 => some ⟨true,26,101⟩
  | 445 => some ⟨false,26,97⟩
  | 446 => some ⟨true,26,97⟩
  | 447 => some ⟨false,26,69⟩
  | 448 => some ⟨true,26,69⟩
  | 449 => some ⟨false,26,65⟩
  | 450 => some ⟨true,26,65⟩
  | 451 => some ⟨false,26,37⟩
  | 452 => some ⟨true,26,37⟩
  | 453 => some ⟨false,26,33⟩
  | 454 => some ⟨true,26,33⟩
  | 455 => some ⟨false,26,5⟩
  | 456 => some ⟨true,26,5⟩
  | 457 => some ⟨false,26,1⟩
  | 458 => some ⟨true,26,1⟩
  | 459 => some ⟨false,25,102⟩
  | 460 => some ⟨true,25,102⟩
  | 461 => some ⟨false,25,98⟩
  | 462 => some ⟨true,25,98⟩
  | 463 => some ⟨false,25,70⟩
  | 464 => some ⟨true,25,70⟩
  | 465 => some ⟨false,25,66⟩
  | 466 => some ⟨true,25,66⟩
  | 467 => some ⟨false,25,38⟩
  | 468 => some ⟨true,25,38⟩
  | 469 => some ⟨false,25,34⟩
  | 470 => some ⟨true,25,34⟩
  | 471 => some ⟨false,25,6⟩
  | 472 => some ⟨true,25,6⟩
  | 473 => some ⟨false,25,2⟩
  | 474 => some ⟨true,25,2⟩
  | 475 => some ⟨false,22,105⟩
  | 476 => some ⟨true,22,105⟩
  | 477 => some ⟨false,22,97⟩
  | 478 => some ⟨true,22,97⟩
  | 479 => some ⟨false,22,73⟩
  | 480 => some ⟨true,22,73⟩
  | 481 => some ⟨false,22,65⟩
  | 482 => some ⟨true,22,65⟩
  | 483 => some ⟨false,22,41⟩
  | 484 => some ⟨true,22,41⟩
  | 485 => some ⟨false,22,33⟩
  | 486 => some ⟨true,22,33⟩
  | 487 => some ⟨false,22,9⟩
  | 488 => some ⟨true,22,9⟩
  | 489 => some ⟨false,22,1⟩
  | 490 => some ⟨true,22,1⟩
  | 491 => some ⟨false,21,106⟩
  | 492 => some ⟨true,21,106⟩
  | 493 => some ⟨false,21,98⟩
  | 494 => some ⟨true,21,98⟩
  | 495 => some ⟨false,21,74⟩
  | 496 => some ⟨true,21,74⟩
  | 497 => some ⟨false,21,66⟩
  | 498 => some ⟨true,21,66⟩
  | 499 => some ⟨false,21,42⟩
  | 500 => some ⟨true,21,42⟩
  | 501 => some ⟨false,21,34⟩
  | 502 => some ⟨true,21,34⟩
  | 503 => some ⟨false,21,10⟩
  | 504 => some ⟨true,21,10⟩
  | 505 => some ⟨false,21,2⟩
  | 506 => some ⟨true,21,2⟩
  | 507 => some ⟨false,19,108⟩
  | 508 => some ⟨true,19,108⟩
  | 509 => some ⟨false,19,100⟩
  | 510 => some ⟨true,19,100⟩
  | 511 => some ⟨false,19,76⟩
  | 512 => some ⟨true,19,76⟩
  | 513 => some ⟨false,19,68⟩
  | 514 => some ⟨true,19,68⟩
  | 515 => some ⟨false,19,44⟩
  | 516 => some ⟨true,19,44⟩
  | 517 => some ⟨false,19,36⟩
  | 518 => some ⟨true,19,36⟩
  | 519 => some ⟨false,19,12⟩
  | 520 => some ⟨true,19,12⟩
  | 521 => some ⟨false,19,4⟩
  | 522 => some ⟨true,19,4⟩
  | 523 => some ⟨false,14,113⟩
  | 524 => some ⟨true,14,113⟩
  | 525 => some ⟨false,14,97⟩
  | 526 => some ⟨true,14,97⟩
  | 527 => some ⟨false,14,81⟩
  | 528 => some ⟨true,14,81⟩
  | 529 => some ⟨false,14,65⟩
  | 530 => some ⟨true,14,65⟩
  | 531 => some ⟨false,14,49⟩
  | 532 => some ⟨true,14,49⟩
  | 533 => some ⟨false,14,33⟩
  | 534 => some ⟨true,14,33⟩
  | 535 => some ⟨false,14,17⟩
  | 536 => some ⟨true,14,17⟩
  | 537 => some ⟨false,14,1⟩
  | 538 => some ⟨true,14,1⟩
  | 539 => some ⟨false,13,114⟩
  | 540 => some ⟨true,13,114⟩
  | 541 => some ⟨false,13,98⟩
  | 542 => some ⟨true,13,98⟩
  | 543 => some ⟨false,13,82⟩
  | 544 => some ⟨true,13,82⟩
  | 545 => some ⟨false,13,66⟩
  | 546 => some ⟨true,13,66⟩
  | 547 => some ⟨false,13,50⟩
  | 548 => some ⟨true,13,50⟩
  | 549 => some ⟨false,13,34⟩
  | 550 => some ⟨true,13,34⟩
  | 551 => some ⟨false,13,18⟩
  | 552 => some ⟨true,13,18⟩
  | 553 => some ⟨false,13,2⟩
  | 554 => some ⟨true,13,2⟩
  | 555 => some ⟨false,11,116⟩
  | 556 => some ⟨true,11,116⟩
  | 557 => some ⟨false,11,100⟩
  | 558 => some ⟨true,11,100⟩
  | 559 => some ⟨false,11,84⟩
  | 560 => some ⟨true,11,84⟩
  | 561 => some ⟨false,11,68⟩
  | 562 => some ⟨true,11,68⟩
  | 563 => some ⟨false,11,52⟩
  | 564 => some ⟨true,11,52⟩
  | 565 => some ⟨false,11,36⟩
  | 566 => some ⟨true,11,36⟩
  | 567 => some ⟨false,11,20⟩
  | 568 => some ⟨true,11,20⟩
  | 569 => some ⟨false,11,4⟩
  | 570 => some ⟨true,11,4⟩
  | 571 => some ⟨false,7,120⟩
  | 572 => some ⟨true,7,120⟩
  | 573 => some ⟨false,7,104⟩
  | 574 => some ⟨true,7,104⟩
  | 575 => some ⟨false,7,88⟩
  | 576 => some ⟨true,7,88⟩
  | 577 => some ⟨false,7,72⟩
  | 578 => some ⟨true,7,72⟩
  | 579 => some ⟨false,7,56⟩
  | 580 => some ⟨true,7,56⟩
  | 581 => some ⟨false,7,40⟩
  | 582 => some ⟨true,7,40⟩
  | 583 => some ⟨false,7,24⟩
  | 584 => some ⟨true,7,24⟩
  | 585 => some ⟨false,7,8⟩
  | 586 => some ⟨true,7,8⟩
  | _ => none

theorem matched : Matched raw ps := by
  have h : ∀ j : Fin 77, (parts (raw.get j)).Nodup ∧ (parts (raw.get j)).toFinset = ps.get j := by intro j; fin_cases j <;> decide +kernel
  exact ⟨rfl,fun j h1 h2 => h ⟨j,h1⟩⟩

theorem bounded : raw.all (fun w => w.all (fun u => u < 128)) = true := by decide +kernel

variable {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
abbrev val (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) (rest : Nat → Prop) :=
  Selector.valuation t A B ps lookup rest
theorem row1746 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 188 → positive (val t A B rest) [24, 26, 30, 33, 36] := by
  intro hv
  have hr : Selector.realizes t B A 84 43 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 188) (rev := true) (d := 84) (i := 43) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 84 5 80 = [24, 26, 30, 33, 36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1802 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 190 → positive (val t A B rest) [24, 26, 30, 33, 36] := by
  intro hv
  have hr : Selector.realizes t B A 84 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 190) (rev := true) (d := 84) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 86 5 80 = [24, 26, 30, 33, 36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1888 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 192 → positive (val t A B rest) [5, 56] := by
  intro hv
  have hr : Selector.realizes t B A 84 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 192) (rev := true) (d := 84) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 92 112 12 = [5, 56] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1962 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 194 → positive (val t A B rest) [5, 56] := by
  intro hv
  have hr : Selector.realizes t B A 84 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 194) (rev := true) (d := 84) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 94 112 12 = [5, 56] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2054 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 196 → positive (val t A B rest) [24, 33] := by
  intro hv
  have hr : Selector.realizes t B A 84 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 196) (rev := true) (d := 84) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 116 5 112 = [24, 33] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2152 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 198 → positive (val t A B rest) [24, 33] := by
  intro hv
  have hr : Selector.realizes t B A 84 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 198) (rev := true) (d := 84) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 93 118 5 112 = [24, 33] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2228 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 200 → positive (val t A B rest) [24, 33] := by
  intro hv
  have hr : Selector.realizes t B A 84 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 200) (rev := true) (d := 84) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 124 5 112 = [24, 33] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2294 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 202 → positive (val t A B rest) [24, 33] := by
  intro hv
  have hr : Selector.realizes t B A 84 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 202) (rev := true) (d := 84) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 85 126 5 112 = [24, 33] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2382 (agree : Realizes G t 111564) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [188, 190, 192, 194, 196, 198, 200, 202] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 84, ∀ j ∉ Joint.decode 84, Census.bit 111564 i j = true →
      (35 : Nat).testBit i.val ≠ (35 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 84) :=
    ⟨by decide,fun i => (35 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 84).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 84 →
      (univ \ Joint.decode 84).min' (by decide) ∈ J →
      ∃ i ∈ ([43, 41, 35, 33, 11, 9, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 188) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 188) (rev := true) (d := 84) (i := 43) (by decide) rfl).mpr
      (show Selector.realizes t B A 84 43 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 190) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 190) (rev := true) (d := 84) (i := 41) (by decide) rfl).mpr
      (show Selector.realizes t B A 84 41 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 192) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 192) (rev := true) (d := 84) (i := 35) (by decide) rfl).mpr
      (show Selector.realizes t B A 84 35 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 194) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 194) (rev := true) (d := 84) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t B A 84 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 196) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 196) (rev := true) (d := 84) (i := 11) (by decide) rfl).mpr
      (show Selector.realizes t B A 84 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 198) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 198) (rev := true) (d := 84) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t B A 84 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 200) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 200) (rev := true) (d := 84) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t B A 84 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 202) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 202) (rev := true) (d := 84) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 84 1 from ⟨z,hi⟩)

theorem row3047 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 219 → positive (val t A B rest) [101, 103, 107, 110, 113] := by
  intro hv
  have hr : Selector.realizes t A B 81 46 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 219) (rev := false) (d := 81) (i := 46) (by decide) rfl).mp hv
  have h : rowsFast raw 77 127 81 5 80 = [101, 103, 107, 110, 113] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3103 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 221 → positive (val t A B rest) [101, 110] := by
  intro hv
  have hr : Selector.realizes t A B 81 42 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 221) (rev := false) (d := 81) (i := 42) (by decide) rfl).mp hv
  have h : rowsFast raw 77 123 85 112 5 = [101, 110] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3211 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 223 → positive (val t A B rest) [101, 103, 107, 110, 113] := by
  intro hv
  have hr : Selector.realizes t A B 81 38 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 223) (rev := false) (d := 81) (i := 38) (by decide) rfl).mp hv
  have h : rowsFast raw 77 119 89 5 80 = [101, 103, 107, 110, 113] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3287 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 225 → positive (val t A B rest) [82, 133] := by
  intro hv
  have hr : Selector.realizes t A B 81 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 225) (rev := false) (d := 81) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 77 115 93 112 12 = [82, 133] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3351 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 227 → positive (val t A B rest) [82, 94] := by
  intro hv
  have hr : Selector.realizes t A B 81 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 227) (rev := false) (d := 81) (i := 14) (by decide) rfl).mp hv
  have h : rowsFast raw 77 95 113 3 112 = [82, 94] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3461 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 229 → positive (val t A B rest) [82, 94] := by
  intro hv
  have hr : Selector.realizes t A B 81 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 229) (rev := false) (d := 81) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 77 91 117 3 112 = [82, 94] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3553 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 231 → positive (val t A B rest) [82, 94] := by
  intro hv
  have hr : Selector.realizes t A B 81 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 231) (rev := false) (d := 81) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 77 87 121 3 112 = [82, 94] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3623 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 233 → positive (val t A B rest) [82, 94] := by
  intro hv
  have hr : Selector.realizes t A B 81 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 233) (rev := false) (d := 81) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 77 83 125 3 112 = [82, 94] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3689 (agree : Realizes G t 111564) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [219, 221, 223, 225, 227, 229, 231, 233] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 81, ∀ j ∉ Joint.decode 81, Census.bit 111564 i j = true →
      (34 : Nat).testBit i.val ≠ (34 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 81) :=
    ⟨by decide,fun i => (34 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 81).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 81 →
      (univ \ Joint.decode 81).min' (by decide) ∈ J →
      ∃ i ∈ ([46, 42, 38, 34, 14, 10, 6, 2] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 219) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 219) (rev := false) (d := 81) (i := 46) (by decide) rfl).mpr
      (show Selector.realizes t A B 81 46 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 221) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 221) (rev := false) (d := 81) (i := 42) (by decide) rfl).mpr
      (show Selector.realizes t A B 81 42 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 223) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 223) (rev := false) (d := 81) (i := 38) (by decide) rfl).mpr
      (show Selector.realizes t A B 81 38 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 225) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 225) (rev := false) (d := 81) (i := 34) (by decide) rfl).mpr
      (show Selector.realizes t A B 81 34 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 227) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 227) (rev := false) (d := 81) (i := 14) (by decide) rfl).mpr
      (show Selector.realizes t A B 81 14 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 229) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 229) (rev := false) (d := 81) (i := 10) (by decide) rfl).mpr
      (show Selector.realizes t A B 81 10 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 231) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 231) (rev := false) (d := 81) (i := 6) (by decide) rfl).mpr
      (show Selector.realizes t A B 81 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 233) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 233) (rev := false) (d := 81) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t A B 81 2 from ⟨z,hi⟩)

theorem row3699 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 235 → positive (val t A B rest) [129] := by
  intro hv
  have hr : Selector.realizes t A B 76 51 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 235) (rev := false) (d := 76) (i := 51) (by decide) rfl).mp hv
  have h : rowsFast raw 77 127 76 34 76 = [129] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3773 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 237 → positive (val t A B rest) [78, 126] := by
  intro hv
  have hr : Selector.realizes t A B 76 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 237) (rev := false) (d := 76) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 77 125 78 33 76 = [78, 126] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3861 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 239 → positive (val t A B rest) [129] := by
  intro hv
  have hr : Selector.realizes t A B 76 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 239) (rev := false) (d := 76) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 77 111 92 34 76 = [129] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3953 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 241 → positive (val t A B rest) [78, 126] := by
  intro hv
  have hr : Selector.realizes t A B 76 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 241) (rev := false) (d := 76) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 77 109 94 33 76 = [78, 126] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4039 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 243 → positive (val t A B rest) [78, 81, 84] := by
  intro hv
  have hr : Selector.realizes t A B 76 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 243) (rev := false) (d := 76) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 77 95 108 3 76 = [78, 81, 84] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4113 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 245 → positive (val t A B rest) [78, 129] := by
  intro hv
  have hr : Selector.realizes t A B 76 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 245) (rev := false) (d := 76) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 77 93 110 76 34 = [78, 129] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4219 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 247 → positive (val t A B rest) [78, 81, 84] := by
  intro hv
  have hr : Selector.realizes t A B 76 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 247) (rev := false) (d := 76) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 77 79 124 3 76 = [78, 81, 84] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4319 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 249 → positive (val t A B rest) [78, 129] := by
  intro hv
  have hr : Selector.realizes t A B 76 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 249) (rev := false) (d := 76) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 77 77 126 76 34 = [78, 129] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4399 (agree : Realizes G t 111564) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [235, 237, 239, 241, 243, 245, 247, 249] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 76, ∀ j ∉ Joint.decode 76, Census.bit 111564 i j = true →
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
  · refine positive_of_mem (i := 235) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 235) (rev := false) (d := 76) (i := 51) (by decide) rfl).mpr
      (show Selector.realizes t A B 76 51 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 237) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 237) (rev := false) (d := 76) (i := 49) (by decide) rfl).mpr
      (show Selector.realizes t A B 76 49 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 239) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 239) (rev := false) (d := 76) (i := 35) (by decide) rfl).mpr
      (show Selector.realizes t A B 76 35 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 241) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 241) (rev := false) (d := 76) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t A B 76 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 243) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 243) (rev := false) (d := 76) (i := 19) (by decide) rfl).mpr
      (show Selector.realizes t A B 76 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 245) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 245) (rev := false) (d := 76) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t A B 76 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 247) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 247) (rev := false) (d := 76) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t A B 76 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 249) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 249) (rev := false) (d := 76) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 76 1 from ⟨z,hi⟩)

theorem row4403 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 251 → positive (val t A B rest) [101, 120] := by
  intro hv
  have hr : Selector.realizes t A B 74 53 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 251) (rev := false) (d := 74) (i := 53) (by decide) rfl).mp hv
  have h : rowsFast raw 77 127 74 112 10 = [101, 120] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4404 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 252 → positive (val t A B rest) [24, 43] := by
  intro hv
  have hr : Selector.realizes t B A 74 53 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 252) (rev := true) (d := 74) (i := 53) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 74 112 10 = [24, 43] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4405 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 251 → positive (val t A B rest) [104, 124] := by
  intro hv
  have hr : Selector.realizes t A B 74 53 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 251) (rev := false) (d := 74) (i := 53) (by decide) rfl).mp hv
  have h : rowsFast raw 77 127 74 96 10 = [104, 124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4406 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 252 → positive (val t A B rest) [27, 47] := by
  intro hv
  have hr : Selector.realizes t B A 74 53 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 252) (rev := true) (d := 74) (i := 53) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 74 96 10 = [27, 47] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4497 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 253 → positive (val t A B rest) [104, 124] := by
  intro hv
  have hr : Selector.realizes t A B 74 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 253) (rev := false) (d := 74) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 77 123 78 96 10 = [104, 124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4498 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 254 → positive (val t A B rest) [27, 47] := by
  intro hv
  have hr : Selector.realizes t B A 74 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 254) (rev := true) (d := 74) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 78 96 10 = [27, 47] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4505 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 253 → positive (val t A B rest) [82, 133] := by
  intro hv
  have hr : Selector.realizes t A B 74 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 253) (rev := false) (d := 74) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 77 123 78 112 12 = [82, 133] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4506 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 254 → positive (val t A B rest) [5, 56] := by
  intro hv
  have hr : Selector.realizes t B A 74 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 254) (rev := true) (d := 74) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 78 112 12 = [5, 56] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4583 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 255 → positive (val t A B rest) [101, 104, 120, 124] := by
  intro hv
  have hr : Selector.realizes t A B 74 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 255) (rev := false) (d := 74) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 77 111 90 96 10 = [101, 104, 120, 124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4584 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 256 → positive (val t A B rest) [24, 27, 43, 47] := by
  intro hv
  have hr : Selector.realizes t B A 74 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 256) (rev := true) (d := 74) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 90 96 10 = [24, 27, 43, 47] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4707 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 257 → positive (val t A B rest) [101, 104, 120, 124] := by
  intro hv
  have hr : Selector.realizes t A B 74 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 257) (rev := false) (d := 74) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 77 107 94 96 10 = [101, 104, 120, 124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4708 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 258 → positive (val t A B rest) [24, 27, 43, 47] := by
  intro hv
  have hr : Selector.realizes t B A 74 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 258) (rev := true) (d := 74) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 94 96 10 = [24, 27, 43, 47] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4757 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 259 → positive (val t A B rest) [101, 104, 120, 124] := by
  intro hv
  have hr : Selector.realizes t A B 74 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 259) (rev := false) (d := 74) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 77 95 106 10 96 = [101, 104, 120, 124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4758 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 260 → positive (val t A B rest) [24, 27, 43, 47] := by
  intro hv
  have hr : Selector.realizes t B A 74 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 260) (rev := true) (d := 74) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 106 10 96 = [24, 27, 43, 47] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4853 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 261 → positive (val t A B rest) [101, 104, 120, 124] := by
  intro hv
  have hr : Selector.realizes t A B 74 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 261) (rev := false) (d := 74) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 77 91 110 10 96 = [101, 104, 120, 124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4854 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 262 → positive (val t A B rest) [24, 27, 43, 47] := by
  intro hv
  have hr : Selector.realizes t B A 74 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 262) (rev := true) (d := 74) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 91 110 10 96 = [24, 27, 43, 47] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4915 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 263 → positive (val t A B rest) [82, 94] := by
  intro hv
  have hr : Selector.realizes t A B 74 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 263) (rev := false) (d := 74) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 77 79 122 3 112 = [82, 94] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4916 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 264 → positive (val t A B rest) [5, 17] := by
  intro hv
  have hr : Selector.realizes t B A 74 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 264) (rev := true) (d := 74) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 122 3 112 = [5, 17] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4925 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 263 → positive (val t A B rest) [104, 124] := by
  intro hv
  have hr : Selector.realizes t A B 74 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 263) (rev := false) (d := 74) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 77 79 122 10 96 = [104, 124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4926 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 264 → positive (val t A B rest) [27, 47] := by
  intro hv
  have hr : Selector.realizes t B A 74 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 264) (rev := true) (d := 74) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 122 10 96 = [27, 47] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5055 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 265 → positive (val t A B rest) [82, 94] := by
  intro hv
  have hr : Selector.realizes t A B 74 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 265) (rev := false) (d := 74) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 77 75 126 3 112 = [82, 94] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5056 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 266 → positive (val t A B rest) [5, 17] := by
  intro hv
  have hr : Selector.realizes t B A 74 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 266) (rev := true) (d := 74) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 75 126 3 112 = [5, 17] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5061 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 265 → positive (val t A B rest) [104, 124] := by
  intro hv
  have hr : Selector.realizes t A B 74 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 265) (rev := false) (d := 74) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 77 75 126 10 96 = [104, 124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5062 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 266 → positive (val t A B rest) [27, 47] := by
  intro hv
  have hr : Selector.realizes t B A 74 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 266) (rev := true) (d := 74) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 75 126 10 96 = [27, 47] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5127 (agree : Realizes G t 111564) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [251, 253, 255, 257, 259, 261, 263, 265] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 74, ∀ j ∉ Joint.decode 74, Census.bit 111564 i j = true →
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
  · refine positive_of_mem (i := 251) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 251) (rev := false) (d := 74) (i := 53) (by decide) rfl).mpr
      (show Selector.realizes t A B 74 53 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 253) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 253) (rev := false) (d := 74) (i := 49) (by decide) rfl).mpr
      (show Selector.realizes t A B 74 49 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 255) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 255) (rev := false) (d := 74) (i := 37) (by decide) rfl).mpr
      (show Selector.realizes t A B 74 37 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 257) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 257) (rev := false) (d := 74) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t A B 74 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 259) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 259) (rev := false) (d := 74) (i := 21) (by decide) rfl).mpr
      (show Selector.realizes t A B 74 21 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 261) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 261) (rev := false) (d := 74) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t A B 74 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 263) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 263) (rev := false) (d := 74) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t A B 74 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 265) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 265) (rev := false) (d := 74) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 74 1 from ⟨z,hi⟩)

theorem row5128 (agree : Realizes G t 111564) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [252, 254, 256, 258, 260, 262, 264, 266] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 74, ∀ j ∉ Joint.decode 74, Census.bit 111564 i j = true →
      (48 : Nat).testBit i.val ≠ (48 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 74) :=
    ⟨by decide,fun i => (48 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 74).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 74 →
      (univ \ Joint.decode 74).min' (by decide) ∈ J →
      ∃ i ∈ ([53, 49, 37, 33, 21, 17, 5, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 252) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 252) (rev := true) (d := 74) (i := 53) (by decide) rfl).mpr
      (show Selector.realizes t B A 74 53 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 254) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 254) (rev := true) (d := 74) (i := 49) (by decide) rfl).mpr
      (show Selector.realizes t B A 74 49 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 256) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 256) (rev := true) (d := 74) (i := 37) (by decide) rfl).mpr
      (show Selector.realizes t B A 74 37 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 258) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 258) (rev := true) (d := 74) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t B A 74 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 260) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 260) (rev := true) (d := 74) (i := 21) (by decide) rfl).mpr
      (show Selector.realizes t B A 74 21 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 262) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 262) (rev := true) (d := 74) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t B A 74 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 264) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 264) (rev := true) (d := 74) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t B A 74 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 266) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 266) (rev := true) (d := 74) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 74 1 from ⟨z,hi⟩)

theorem row5131 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 267 → positive (val t A B rest) [101, 110] := by
  intro hv
  have hr : Selector.realizes t A B 69 58 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 267) (rev := false) (d := 69) (i := 58) (by decide) rfl).mp hv
  have h : rowsFast raw 77 127 69 112 5 = [101, 110] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5132 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 268 → positive (val t A B rest) [24, 33] := by
  intro hv
  have hr : Selector.realizes t B A 69 58 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 268) (rev := true) (d := 69) (i := 58) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 69 112 5 = [24, 33] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5133 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 267 → positive (val t A B rest) [104, 114] := by
  intro hv
  have hr : Selector.realizes t A B 69 58 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 267) (rev := false) (d := 69) (i := 58) (by decide) rfl).mp hv
  have h : rowsFast raw 77 127 69 96 5 = [104, 114] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5134 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 268 → positive (val t A B rest) [27, 37] := by
  intro hv
  have hr : Selector.realizes t B A 69 58 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 268) (rev := true) (d := 69) (i := 58) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 69 96 5 = [27, 37] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5163 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 267 → positive (val t A B rest) [82, 94, 120, 133, 149] := by
  intro hv
  have hr : Selector.realizes t A B 69 58 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 267) (rev := false) (d := 69) (i := 58) (by decide) rfl).mp hv
  have h : rowsFast raw 77 127 69 112 4 = [82, 94, 120, 133, 149] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5223 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 269 → positive (val t A B rest) [101, 110] := by
  intro hv
  have hr : Selector.realizes t A B 69 50 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 269) (rev := false) (d := 69) (i := 50) (by decide) rfl).mp hv
  have h : rowsFast raw 77 119 77 112 5 = [101, 110] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5224 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 270 → positive (val t A B rest) [24, 33] := by
  intro hv
  have hr : Selector.realizes t B A 69 50 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 270) (rev := true) (d := 69) (i := 50) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 77 112 5 = [24, 33] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5225 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 269 → positive (val t A B rest) [104, 114] := by
  intro hv
  have hr : Selector.realizes t A B 69 50 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 269) (rev := false) (d := 69) (i := 50) (by decide) rfl).mp hv
  have h : rowsFast raw 77 119 77 96 5 = [104, 114] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5226 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 270 → positive (val t A B rest) [27, 37] := by
  intro hv
  have hr : Selector.realizes t B A 69 50 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 270) (rev := true) (d := 69) (i := 50) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 77 96 5 = [27, 37] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5311 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 271 → positive (val t A B rest) [101, 104, 110, 114] := by
  intro hv
  have hr : Selector.realizes t A B 69 42 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 271) (rev := false) (d := 69) (i := 42) (by decide) rfl).mp hv
  have h : rowsFast raw 77 111 85 96 5 = [101, 104, 110, 114] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5312 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 272 → positive (val t A B rest) [24, 27, 33, 37] := by
  intro hv
  have hr : Selector.realizes t B A 69 42 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 272) (rev := true) (d := 69) (i := 42) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 85 96 5 = [24, 27, 33, 37] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5384 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 274 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 69 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 274) (rev := true) (d := 69) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 103 93 35 76 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5386 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 274 → positive (val t A B rest) [11] := by
  intro hv
  have hr : Selector.realizes t B A 69 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 274) (rev := true) (d := 69) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 103 93 35 68 = [11] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5390 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 274 → positive (val t A B rest) [49] := by
  intro hv
  have hr : Selector.realizes t B A 69 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 274) (rev := true) (d := 69) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 103 93 33 76 = [49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5392 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 274 → positive (val t A B rest) [52] := by
  intro hv
  have hr : Selector.realizes t B A 69 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 274) (rev := true) (d := 69) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 103 93 34 76 = [52] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5435 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 273 → positive (val t A B rest) [101, 104, 110, 114] := by
  intro hv
  have hr : Selector.realizes t A B 69 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 273) (rev := false) (d := 69) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 77 103 93 96 5 = [101, 104, 110, 114] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5436 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 274 → positive (val t A B rest) [24, 27, 33, 37] := by
  intro hv
  have hr : Selector.realizes t B A 69 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 274) (rev := true) (d := 69) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 103 93 96 5 = [24, 27, 33, 37] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5483 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 275 → positive (val t A B rest) [101, 104, 110, 114] := by
  intro hv
  have hr : Selector.realizes t A B 69 26 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 275) (rev := false) (d := 69) (i := 26) (by decide) rfl).mp hv
  have h : rowsFast raw 77 95 101 5 96 = [101, 104, 110, 114] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5484 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 276 → positive (val t A B rest) [24, 27, 33, 37] := by
  intro hv
  have hr : Selector.realizes t B A 69 26 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 276) (rev := true) (d := 69) (i := 26) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 101 5 96 = [24, 27, 33, 37] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5581 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 277 → positive (val t A B rest) [101, 104, 110, 114] := by
  intro hv
  have hr : Selector.realizes t A B 69 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 277) (rev := false) (d := 69) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 77 87 109 5 96 = [101, 104, 110, 114] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5582 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 278 → positive (val t A B rest) [24, 27, 33, 37] := by
  intro hv
  have hr : Selector.realizes t B A 69 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 278) (rev := true) (d := 69) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 109 5 96 = [24, 27, 33, 37] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5647 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 279 → positive (val t A B rest) [101, 110] := by
  intro hv
  have hr : Selector.realizes t A B 69 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 279) (rev := false) (d := 69) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 77 79 117 5 112 = [101, 110] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5648 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 280 → positive (val t A B rest) [24, 33] := by
  intro hv
  have hr : Selector.realizes t B A 69 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 280) (rev := true) (d := 69) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 117 5 112 = [24, 33] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5649 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 279 → positive (val t A B rest) [104, 114] := by
  intro hv
  have hr : Selector.realizes t A B 69 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 279) (rev := false) (d := 69) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 77 79 117 5 96 = [104, 114] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5650 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 280 → positive (val t A B rest) [27, 37] := by
  intro hv
  have hr : Selector.realizes t B A 69 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 280) (rev := true) (d := 69) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 117 5 96 = [27, 37] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5787 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 281 → positive (val t A B rest) [101, 110] := by
  intro hv
  have hr : Selector.realizes t A B 69 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 281) (rev := false) (d := 69) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 77 71 125 5 112 = [101, 110] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5788 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 282 → positive (val t A B rest) [24, 33] := by
  intro hv
  have hr : Selector.realizes t B A 69 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 282) (rev := true) (d := 69) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 71 125 5 112 = [24, 33] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5789 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 281 → positive (val t A B rest) [104, 114] := by
  intro hv
  have hr : Selector.realizes t A B 69 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 281) (rev := false) (d := 69) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 77 71 125 5 96 = [104, 114] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5790 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 282 → positive (val t A B rest) [27, 37] := by
  intro hv
  have hr : Selector.realizes t B A 69 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 282) (rev := true) (d := 69) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 71 125 5 96 = [27, 37] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5855 (agree : Realizes G t 111564) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [267, 269, 271, 273, 275, 277, 279, 281] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 69, ∀ j ∉ Joint.decode 69, Census.bit 111564 i j = true →
      (48 : Nat).testBit i.val ≠ (48 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 69) :=
    ⟨by decide,fun i => (48 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 69).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 69 →
      (univ \ Joint.decode 69).min' (by decide) ∈ J →
      ∃ i ∈ ([58, 50, 42, 34, 26, 18, 10, 2] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 267) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 267) (rev := false) (d := 69) (i := 58) (by decide) rfl).mpr
      (show Selector.realizes t A B 69 58 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 269) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 269) (rev := false) (d := 69) (i := 50) (by decide) rfl).mpr
      (show Selector.realizes t A B 69 50 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 271) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 271) (rev := false) (d := 69) (i := 42) (by decide) rfl).mpr
      (show Selector.realizes t A B 69 42 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 273) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 273) (rev := false) (d := 69) (i := 34) (by decide) rfl).mpr
      (show Selector.realizes t A B 69 34 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 275) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 275) (rev := false) (d := 69) (i := 26) (by decide) rfl).mpr
      (show Selector.realizes t A B 69 26 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 277) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 277) (rev := false) (d := 69) (i := 18) (by decide) rfl).mpr
      (show Selector.realizes t A B 69 18 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 279) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 279) (rev := false) (d := 69) (i := 10) (by decide) rfl).mpr
      (show Selector.realizes t A B 69 10 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 281) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 281) (rev := false) (d := 69) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t A B 69 2 from ⟨z,hi⟩)

theorem row5856 (agree : Realizes G t 111564) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [268, 270, 272, 274, 276, 278, 280, 282] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 69, ∀ j ∉ Joint.decode 69, Census.bit 111564 i j = true →
      (48 : Nat).testBit i.val ≠ (48 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 69) :=
    ⟨by decide,fun i => (48 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 69).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 69 →
      (univ \ Joint.decode 69).min' (by decide) ∈ J →
      ∃ i ∈ ([58, 50, 42, 34, 26, 18, 10, 2] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 268) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 268) (rev := true) (d := 69) (i := 58) (by decide) rfl).mpr
      (show Selector.realizes t B A 69 58 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 270) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 270) (rev := true) (d := 69) (i := 50) (by decide) rfl).mpr
      (show Selector.realizes t B A 69 50 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 272) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 272) (rev := true) (d := 69) (i := 42) (by decide) rfl).mpr
      (show Selector.realizes t B A 69 42 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 274) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 274) (rev := true) (d := 69) (i := 34) (by decide) rfl).mpr
      (show Selector.realizes t B A 69 34 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 276) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 276) (rev := true) (d := 69) (i := 26) (by decide) rfl).mpr
      (show Selector.realizes t B A 69 26 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 278) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 278) (rev := true) (d := 69) (i := 18) (by decide) rfl).mpr
      (show Selector.realizes t B A 69 18 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 280) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 280) (rev := true) (d := 69) (i := 10) (by decide) rfl).mpr
      (show Selector.realizes t B A 69 10 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 282) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 282) (rev := true) (d := 69) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t B A 69 2 from ⟨z,hi⟩)

theorem row6578 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 300 → positive (val t A B rest) [24, 25, 42, 43, 44] := by
  intro hv
  have hr : Selector.realizes t B A 56 71 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 300) (rev := true) (d := 56) (i := 71) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 56 10 48 = [24, 25, 42, 43, 44] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6630 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 302 → positive (val t A B rest) [24, 43] := by
  intro hv
  have hr : Selector.realizes t B A 56 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 302) (rev := true) (d := 56) (i := 69) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 58 112 10 = [24, 43] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6720 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 304 → positive (val t A B rest) [5, 56] := by
  intro hv
  have hr : Selector.realizes t B A 56 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 304) (rev := true) (d := 56) (i := 67) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 60 112 12 = [5, 56] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6786 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 306 → positive (val t A B rest) [24, 43] := by
  intro hv
  have hr : Selector.realizes t B A 56 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 306) (rev := true) (d := 56) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 62 112 10 = [24, 43] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6870 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 308 → positive (val t A B rest) [24, 43] := by
  intro hv
  have hr : Selector.realizes t B A 56 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 308) (rev := true) (d := 56) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 120 10 112 = [24, 43] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6984 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 310 → positive (val t A B rest) [17, 43, 72] := by
  intro hv
  have hr : Selector.realizes t B A 56 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 310) (rev := true) (d := 56) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 61 122 4 112 = [17, 43, 72] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7090 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 312 → positive (val t A B rest) [24, 43] := by
  intro hv
  have hr : Selector.realizes t B A 56 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 312) (rev := true) (d := 56) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 124 10 112 = [24, 43] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7180 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 314 → positive (val t A B rest) [24, 25, 42, 43, 44] := by
  intro hv
  have hr : Selector.realizes t B A 56 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 314) (rev := true) (d := 56) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 57 126 48 10 = [24, 25, 42, 43, 44] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7220 (agree : Realizes G t 111564) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [300, 302, 304, 306, 308, 310, 312, 314] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 56, ∀ j ∉ Joint.decode 56, Census.bit 111564 i j = true →
      (68 : Nat).testBit i.val ≠ (68 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 56) :=
    ⟨by decide,fun i => (68 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 56).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 56 →
      (univ \ Joint.decode 56).min' (by decide) ∈ J →
      ∃ i ∈ ([71, 69, 67, 65, 7, 5, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 300) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 300) (rev := true) (d := 56) (i := 71) (by decide) rfl).mpr
      (show Selector.realizes t B A 56 71 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 302) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 302) (rev := true) (d := 56) (i := 69) (by decide) rfl).mpr
      (show Selector.realizes t B A 56 69 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 304) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 304) (rev := true) (d := 56) (i := 67) (by decide) rfl).mpr
      (show Selector.realizes t B A 56 67 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 306) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 306) (rev := true) (d := 56) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t B A 56 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 308) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 308) (rev := true) (d := 56) (i := 7) (by decide) rfl).mpr
      (show Selector.realizes t B A 56 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 310) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 310) (rev := true) (d := 56) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t B A 56 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 312) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 312) (rev := true) (d := 56) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t B A 56 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 314) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 314) (rev := true) (d := 56) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 56 1 from ⟨z,hi⟩)

theorem row9195 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 363 → positive (val t A B rest) [82, 133] := by
  intro hv
  have hr : Selector.realizes t A B 44 83 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 363) (rev := false) (d := 44) (i := 83) (by decide) rfl).mp hv
  have h : rowsFast raw 77 127 44 112 12 = [82, 133] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9259 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 365 → positive (val t A B rest) [82, 133] := by
  intro hv
  have hr : Selector.realizes t A B 44 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 365) (rev := false) (d := 44) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 77 125 46 112 12 = [82, 133] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9343 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 367 → positive (val t A B rest) [78, 79, 80] := by
  intro hv
  have hr : Selector.realizes t A B 44 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 367) (rev := false) (d := 44) (i := 67) (by decide) rfl).mp hv
  have h : rowsFast raw 77 111 60 35 12 = [78, 79, 80] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9417 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 369 → positive (val t A B rest) [78, 129] := by
  intro hv
  have hr : Selector.realizes t A B 44 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 369) (rev := false) (d := 44) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 77 109 62 76 34 = [78, 129] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9505 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 371 → positive (val t A B rest) [78] := by
  intro hv
  have hr : Selector.realizes t A B 44 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 371) (rev := false) (d := 44) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 77 63 108 35 76 = [78] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9595 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 373 → positive (val t A B rest) [78, 126] := by
  intro hv
  have hr : Selector.realizes t A B 44 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 373) (rev := false) (d := 44) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 77 61 110 33 76 = [78, 126] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9705 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 375 → positive (val t A B rest) [82, 94] := by
  intro hv
  have hr : Selector.realizes t A B 44 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 375) (rev := false) (d := 44) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 77 47 124 3 112 = [82, 94] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9821 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 377 → positive (val t A B rest) [82, 133] := by
  intro hv
  have hr : Selector.realizes t A B 44 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 377) (rev := false) (d := 44) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 77 45 126 12 112 = [82, 133] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9903 (agree : Realizes G t 111564) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [363, 365, 367, 369, 371, 373, 375, 377] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 44, ∀ j ∉ Joint.decode 44, Census.bit 111564 i j = true →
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
  · refine positive_of_mem (i := 363) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 363) (rev := false) (d := 44) (i := 83) (by decide) rfl).mpr
      (show Selector.realizes t A B 44 83 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 365) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 365) (rev := false) (d := 44) (i := 81) (by decide) rfl).mpr
      (show Selector.realizes t A B 44 81 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 367) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 367) (rev := false) (d := 44) (i := 67) (by decide) rfl).mpr
      (show Selector.realizes t A B 44 67 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 369) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 369) (rev := false) (d := 44) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t A B 44 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 371) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 371) (rev := false) (d := 44) (i := 19) (by decide) rfl).mpr
      (show Selector.realizes t A B 44 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 373) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 373) (rev := false) (d := 44) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t A B 44 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 375) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 375) (rev := false) (d := 44) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t A B 44 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 377) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 377) (rev := false) (d := 44) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 44 1 from ⟨z,hi⟩)

theorem row10637 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 395 → positive (val t A B rest) [78, 126] := by
  intro hv
  have hr : Selector.realizes t A B 37 90 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 395) (rev := false) (d := 37) (i := 90) (by decide) rfl).mp hv
  have h : rowsFast raw 77 127 37 76 33 = [78, 126] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10713 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 397 → positive (val t A B rest) [78, 79, 80] := by
  intro hv
  have hr : Selector.realizes t A B 37 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 397) (rev := false) (d := 37) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 77 119 45 35 12 = [78, 79, 80] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10777 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 399 → positive (val t A B rest) [78, 126] := by
  intro hv
  have hr : Selector.realizes t A B 37 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 399) (rev := false) (d := 37) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 77 111 53 76 33 = [78, 126] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10873 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 401 → positive (val t A B rest) [78, 79, 80] := by
  intro hv
  have hr : Selector.realizes t A B 37 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 401) (rev := false) (d := 37) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 77 103 61 35 12 = [78, 79, 80] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10945 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 403 → positive (val t A B rest) [78, 88] := by
  intro hv
  have hr : Selector.realizes t A B 37 26 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 403) (rev := false) (d := 37) (i := 26) (by decide) rfl).mp hv
  have h : rowsFast raw 77 63 101 35 68 = [78, 88] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11047 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 405 → positive (val t A B rest) [78] := by
  intro hv
  have hr : Selector.realizes t A B 37 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 405) (rev := false) (d := 37) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 77 55 109 35 76 = [78] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11147 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 407 → positive (val t A B rest) [101, 120] := by
  intro hv
  have hr : Selector.realizes t A B 37 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 407) (rev := false) (d := 37) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 77 47 117 10 112 = [101, 120] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11273 (agree : Realizes G t 111564) (rest : Nat → Prop) :
    val t A B rest 409 → positive (val t A B rest) [78] := by
  intro hv
  have hr : Selector.realizes t A B 37 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 409) (rev := false) (d := 37) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 77 39 125 35 76 = [78] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11359 (agree : Realizes G t 111564) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [395, 397, 399, 401, 403, 405, 407, 409] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 37, ∀ j ∉ Joint.decode 37, Census.bit 111564 i j = true →
      (80 : Nat).testBit i.val ≠ (80 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 37) :=
    ⟨by decide,fun i => (80 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 37).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 37 →
      (univ \ Joint.decode 37).min' (by decide) ∈ J →
      ∃ i ∈ ([90, 82, 74, 66, 26, 18, 10, 2] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 395) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 395) (rev := false) (d := 37) (i := 90) (by decide) rfl).mpr
      (show Selector.realizes t A B 37 90 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 397) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 397) (rev := false) (d := 37) (i := 82) (by decide) rfl).mpr
      (show Selector.realizes t A B 37 82 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 399) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 399) (rev := false) (d := 37) (i := 74) (by decide) rfl).mpr
      (show Selector.realizes t A B 37 74 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 401) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 401) (rev := false) (d := 37) (i := 66) (by decide) rfl).mpr
      (show Selector.realizes t A B 37 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 403) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 403) (rev := false) (d := 37) (i := 26) (by decide) rfl).mpr
      (show Selector.realizes t A B 37 26 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 405) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 405) (rev := false) (d := 37) (i := 18) (by decide) rfl).mpr
      (show Selector.realizes t A B 37 18 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 407) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 407) (rev := false) (d := 37) (i := 10) (by decide) rfl).mpr
      (show Selector.realizes t A B 37 10 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 409) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 409) (rev := false) (d := 37) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t A B 37 2 from ⟨z,hi⟩)

#print axioms matched
end Section6Pilot.Attach111564
