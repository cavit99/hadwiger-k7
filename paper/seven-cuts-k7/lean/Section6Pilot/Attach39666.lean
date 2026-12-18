import Section6Pilot.SlotCheckFast
import Section6Pilot.IndexBasic39666
namespace Section6Pilot.Attach39666
open C21 C21.Graph Finset Section6Pilot.Hub Section6Pilot.Route Section6Pilot.Joint
open Family Section6Pilot.Membership IndexBasic IndexBasic.Mask39666 SlotCheck SlotCheckFast
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
def raw : List Raw := [[3, 84, 40], [3, 20, 104], [3, 20, 40, 64], [3, 84, 8, 32], [3, 20, 72, 32], [3, 20, 8, 96], [3, 20, 8, 32, 64], [3, 68, 40, 16], [3, 4, 104, 16], [3, 4, 40, 80], [3, 4, 40, 16, 64], [3, 68, 8, 48], [3, 4, 72, 48], [3, 4, 8, 112], [3, 4, 8, 48, 64], [3, 68, 8, 16, 32], [3, 4, 72, 16, 32], [3, 4, 8, 80, 32], [3, 4, 8, 16, 96], [3, 4, 8, 16, 32, 64], [41, 70, 16], [41, 6, 80], [41, 6, 16, 64], [9, 70, 48], [9, 6, 112], [9, 6, 48, 64], [9, 70, 16, 32], [9, 6, 80, 32], [9, 6, 16, 96], [9, 6, 16, 32, 64], [33, 70, 8, 16], [33, 6, 72, 16], [33, 6, 8, 80], [33, 6, 8, 16, 64], [1, 70, 40, 16], [1, 6, 104, 16], [1, 6, 40, 80], [1, 6, 40, 16, 64], [1, 70, 8, 48], [1, 6, 72, 48], [1, 6, 8, 112], [1, 6, 8, 48, 64], [1, 70, 8, 16, 32], [1, 6, 72, 16, 32], [1, 6, 8, 80, 32], [1, 6, 8, 16, 96], [1, 6, 8, 16, 32, 64], [41, 66, 20], [41, 2, 84], [41, 2, 20, 64], [9, 66, 20, 32], [9, 2, 84, 32], [9, 2, 20, 96], [9, 2, 20, 32, 64], [41, 66, 4, 16], [41, 2, 68, 16], [41, 2, 4, 80], [41, 2, 4, 16, 64], [9, 66, 4, 48], [9, 2, 68, 48], [9, 2, 4, 112], [9, 2, 4, 48, 64], [9, 66, 4, 16, 32], [9, 2, 68, 16, 32], [9, 2, 4, 80, 32], [9, 2, 4, 16, 96], [9, 2, 4, 16, 32, 64], [33, 66, 20, 8], [33, 2, 84, 8], [33, 2, 20, 72], [33, 2, 20, 8, 64], [1, 66, 20, 40], [1, 2, 84, 40], [1, 2, 20, 104], [1, 2, 20, 40, 64], [1, 66, 20, 8, 32], [1, 2, 84, 8, 32], [1, 2, 20, 72, 32], [1, 2, 20, 8, 96], [1, 2, 20, 8, 32, 64], [33, 66, 4, 8, 16], [33, 2, 68, 8, 16], [33, 2, 4, 72, 16], [33, 2, 4, 8, 80], [33, 2, 4, 8, 16, 64], [1, 66, 4, 40, 16], [1, 2, 68, 40, 16], [1, 2, 4, 104, 16], [1, 2, 4, 40, 80], [1, 2, 4, 40, 16, 64], [1, 66, 4, 8, 48], [1, 2, 68, 8, 48], [1, 2, 4, 72, 48], [1, 2, 4, 8, 112], [1, 2, 4, 8, 48, 64], [1, 66, 4, 8, 16, 32], [1, 2, 68, 8, 16, 32], [1, 2, 4, 72, 16, 32], [1, 2, 4, 8, 80, 32], [1, 2, 4, 8, 16, 96]]
def lookup : Nat → Option Selector.Spec
  | 201 => some ⟨false,112,15⟩
  | 202 => some ⟨true,112,15⟩
  | 203 => some ⟨false,112,13⟩
  | 204 => some ⟨true,112,13⟩
  | 205 => some ⟨false,112,11⟩
  | 206 => some ⟨true,112,11⟩
  | 207 => some ⟨false,112,9⟩
  | 208 => some ⟨true,112,9⟩
  | 209 => some ⟨false,112,7⟩
  | 210 => some ⟨true,112,7⟩
  | 211 => some ⟨false,112,5⟩
  | 212 => some ⟨true,112,5⟩
  | 213 => some ⟨false,112,3⟩
  | 214 => some ⟨true,112,3⟩
  | 215 => some ⟨false,112,1⟩
  | 216 => some ⟨true,112,1⟩
  | 217 => some ⟨false,104,23⟩
  | 218 => some ⟨true,104,23⟩
  | 219 => some ⟨false,104,21⟩
  | 220 => some ⟨true,104,21⟩
  | 221 => some ⟨false,104,19⟩
  | 222 => some ⟨true,104,19⟩
  | 223 => some ⟨false,104,17⟩
  | 224 => some ⟨true,104,17⟩
  | 225 => some ⟨false,104,7⟩
  | 226 => some ⟨true,104,7⟩
  | 227 => some ⟨false,104,5⟩
  | 228 => some ⟨true,104,5⟩
  | 229 => some ⟨false,104,3⟩
  | 230 => some ⟨true,104,3⟩
  | 231 => some ⟨false,104,1⟩
  | 232 => some ⟨true,104,1⟩
  | 233 => some ⟨false,98,29⟩
  | 234 => some ⟨true,98,29⟩
  | 235 => some ⟨false,98,25⟩
  | 236 => some ⟨true,98,25⟩
  | 237 => some ⟨false,98,21⟩
  | 238 => some ⟨true,98,21⟩
  | 239 => some ⟨false,98,17⟩
  | 240 => some ⟨true,98,17⟩
  | 241 => some ⟨false,98,13⟩
  | 242 => some ⟨true,98,13⟩
  | 243 => some ⟨false,98,9⟩
  | 244 => some ⟨true,98,9⟩
  | 245 => some ⟨false,98,5⟩
  | 246 => some ⟨true,98,5⟩
  | 247 => some ⟨false,98,1⟩
  | 248 => some ⟨true,98,1⟩
  | 249 => some ⟨false,88,39⟩
  | 250 => some ⟨true,88,39⟩
  | 251 => some ⟨false,88,37⟩
  | 252 => some ⟨true,88,37⟩
  | 253 => some ⟨false,88,35⟩
  | 254 => some ⟨true,88,35⟩
  | 255 => some ⟨false,88,33⟩
  | 256 => some ⟨true,88,33⟩
  | 257 => some ⟨false,88,7⟩
  | 258 => some ⟨true,88,7⟩
  | 259 => some ⟨false,88,5⟩
  | 260 => some ⟨true,88,5⟩
  | 261 => some ⟨false,88,3⟩
  | 262 => some ⟨true,88,3⟩
  | 263 => some ⟨false,88,1⟩
  | 264 => some ⟨true,88,1⟩
  | 265 => some ⟨false,84,43⟩
  | 266 => some ⟨true,84,43⟩
  | 267 => some ⟨false,84,41⟩
  | 268 => some ⟨true,84,41⟩
  | 269 => some ⟨false,84,35⟩
  | 270 => some ⟨true,84,35⟩
  | 271 => some ⟨false,84,33⟩
  | 272 => some ⟨true,84,33⟩
  | 273 => some ⟨false,84,11⟩
  | 274 => some ⟨true,84,11⟩
  | 275 => some ⟨false,84,9⟩
  | 276 => some ⟨true,84,9⟩
  | 277 => some ⟨false,84,3⟩
  | 278 => some ⟨true,84,3⟩
  | 279 => some ⟨false,84,1⟩
  | 280 => some ⟨true,84,1⟩
  | 281 => some ⟨false,82,45⟩
  | 282 => some ⟨true,82,45⟩
  | 283 => some ⟨false,82,41⟩
  | 284 => some ⟨true,82,41⟩
  | 285 => some ⟨false,82,37⟩
  | 286 => some ⟨true,82,37⟩
  | 287 => some ⟨false,82,33⟩
  | 288 => some ⟨true,82,33⟩
  | 289 => some ⟨false,82,13⟩
  | 290 => some ⟨true,82,13⟩
  | 291 => some ⟨false,82,9⟩
  | 292 => some ⟨true,82,9⟩
  | 293 => some ⟨false,82,5⟩
  | 294 => some ⟨true,82,5⟩
  | 295 => some ⟨false,82,1⟩
  | 296 => some ⟨true,82,1⟩
  | 297 => some ⟨false,81,46⟩
  | 298 => some ⟨true,81,46⟩
  | 299 => some ⟨false,81,42⟩
  | 300 => some ⟨true,81,42⟩
  | 301 => some ⟨false,81,38⟩
  | 302 => some ⟨true,81,38⟩
  | 303 => some ⟨false,81,34⟩
  | 304 => some ⟨true,81,34⟩
  | 305 => some ⟨false,81,14⟩
  | 306 => some ⟨true,81,14⟩
  | 307 => some ⟨false,81,10⟩
  | 308 => some ⟨true,81,10⟩
  | 309 => some ⟨false,81,6⟩
  | 310 => some ⟨true,81,6⟩
  | 311 => some ⟨false,81,2⟩
  | 312 => some ⟨true,81,2⟩
  | 313 => some ⟨false,76,51⟩
  | 314 => some ⟨true,76,51⟩
  | 315 => some ⟨false,76,49⟩
  | 316 => some ⟨true,76,49⟩
  | 317 => some ⟨false,76,35⟩
  | 318 => some ⟨true,76,35⟩
  | 319 => some ⟨false,76,33⟩
  | 320 => some ⟨true,76,33⟩
  | 321 => some ⟨false,76,19⟩
  | 322 => some ⟨true,76,19⟩
  | 323 => some ⟨false,76,17⟩
  | 324 => some ⟨true,76,17⟩
  | 325 => some ⟨false,76,3⟩
  | 326 => some ⟨true,76,3⟩
  | 327 => some ⟨false,76,1⟩
  | 328 => some ⟨true,76,1⟩
  | 329 => some ⟨false,74,53⟩
  | 330 => some ⟨true,74,53⟩
  | 331 => some ⟨false,74,49⟩
  | 332 => some ⟨true,74,49⟩
  | 333 => some ⟨false,74,37⟩
  | 334 => some ⟨true,74,37⟩
  | 335 => some ⟨false,74,33⟩
  | 336 => some ⟨true,74,33⟩
  | 337 => some ⟨false,74,21⟩
  | 338 => some ⟨true,74,21⟩
  | 339 => some ⟨false,74,17⟩
  | 340 => some ⟨true,74,17⟩
  | 341 => some ⟨false,74,5⟩
  | 342 => some ⟨true,74,5⟩
  | 343 => some ⟨false,74,1⟩
  | 344 => some ⟨true,74,1⟩
  | 345 => some ⟨false,73,54⟩
  | 346 => some ⟨true,73,54⟩
  | 347 => some ⟨false,73,50⟩
  | 348 => some ⟨true,73,50⟩
  | 349 => some ⟨false,73,38⟩
  | 350 => some ⟨true,73,38⟩
  | 351 => some ⟨false,73,34⟩
  | 352 => some ⟨true,73,34⟩
  | 353 => some ⟨false,73,22⟩
  | 354 => some ⟨true,73,22⟩
  | 355 => some ⟨false,73,18⟩
  | 356 => some ⟨true,73,18⟩
  | 357 => some ⟨false,73,6⟩
  | 358 => some ⟨true,73,6⟩
  | 359 => some ⟨false,73,2⟩
  | 360 => some ⟨true,73,2⟩
  | 361 => some ⟨false,70,57⟩
  | 362 => some ⟨true,70,57⟩
  | 363 => some ⟨false,70,49⟩
  | 364 => some ⟨true,70,49⟩
  | 365 => some ⟨false,70,41⟩
  | 366 => some ⟨true,70,41⟩
  | 367 => some ⟨false,70,33⟩
  | 368 => some ⟨true,70,33⟩
  | 369 => some ⟨false,70,25⟩
  | 370 => some ⟨true,70,25⟩
  | 371 => some ⟨false,70,17⟩
  | 372 => some ⟨true,70,17⟩
  | 373 => some ⟨false,70,9⟩
  | 374 => some ⟨true,70,9⟩
  | 375 => some ⟨false,70,1⟩
  | 376 => some ⟨true,70,1⟩
  | 377 => some ⟨false,67,60⟩
  | 378 => some ⟨true,67,60⟩
  | 379 => some ⟨false,67,52⟩
  | 380 => some ⟨true,67,52⟩
  | 381 => some ⟨false,67,44⟩
  | 382 => some ⟨true,67,44⟩
  | 383 => some ⟨false,67,36⟩
  | 384 => some ⟨true,67,36⟩
  | 385 => some ⟨false,67,28⟩
  | 386 => some ⟨true,67,28⟩
  | 387 => some ⟨false,67,20⟩
  | 388 => some ⟨true,67,20⟩
  | 389 => some ⟨false,67,12⟩
  | 390 => some ⟨true,67,12⟩
  | 391 => some ⟨false,67,4⟩
  | 392 => some ⟨true,67,4⟩
  | 393 => some ⟨false,56,71⟩
  | 394 => some ⟨true,56,71⟩
  | 395 => some ⟨false,56,69⟩
  | 396 => some ⟨true,56,69⟩
  | 397 => some ⟨false,56,67⟩
  | 398 => some ⟨true,56,67⟩
  | 399 => some ⟨false,56,65⟩
  | 400 => some ⟨true,56,65⟩
  | 401 => some ⟨false,56,7⟩
  | 402 => some ⟨true,56,7⟩
  | 403 => some ⟨false,56,5⟩
  | 404 => some ⟨true,56,5⟩
  | 405 => some ⟨false,56,3⟩
  | 406 => some ⟨true,56,3⟩
  | 407 => some ⟨false,56,1⟩
  | 408 => some ⟨true,56,1⟩
  | 409 => some ⟨false,52,75⟩
  | 410 => some ⟨true,52,75⟩
  | 411 => some ⟨false,52,73⟩
  | 412 => some ⟨true,52,73⟩
  | 413 => some ⟨false,52,67⟩
  | 414 => some ⟨true,52,67⟩
  | 415 => some ⟨false,52,65⟩
  | 416 => some ⟨true,52,65⟩
  | 417 => some ⟨false,52,11⟩
  | 418 => some ⟨true,52,11⟩
  | 419 => some ⟨false,52,9⟩
  | 420 => some ⟨true,52,9⟩
  | 421 => some ⟨false,52,3⟩
  | 422 => some ⟨true,52,3⟩
  | 423 => some ⟨false,52,1⟩
  | 424 => some ⟨true,52,1⟩
  | 425 => some ⟨false,50,77⟩
  | 426 => some ⟨true,50,77⟩
  | 427 => some ⟨false,50,73⟩
  | 428 => some ⟨true,50,73⟩
  | 429 => some ⟨false,50,69⟩
  | 430 => some ⟨true,50,69⟩
  | 431 => some ⟨false,50,65⟩
  | 432 => some ⟨true,50,65⟩
  | 433 => some ⟨false,50,13⟩
  | 434 => some ⟨true,50,13⟩
  | 435 => some ⟨false,50,9⟩
  | 436 => some ⟨true,50,9⟩
  | 437 => some ⟨false,50,5⟩
  | 438 => some ⟨true,50,5⟩
  | 439 => some ⟨false,50,1⟩
  | 440 => some ⟨true,50,1⟩
  | 441 => some ⟨false,49,78⟩
  | 442 => some ⟨true,49,78⟩
  | 443 => some ⟨false,49,74⟩
  | 444 => some ⟨true,49,74⟩
  | 445 => some ⟨false,49,70⟩
  | 446 => some ⟨true,49,70⟩
  | 447 => some ⟨false,49,66⟩
  | 448 => some ⟨true,49,66⟩
  | 449 => some ⟨false,49,14⟩
  | 450 => some ⟨true,49,14⟩
  | 451 => some ⟨false,49,10⟩
  | 452 => some ⟨true,49,10⟩
  | 453 => some ⟨false,49,6⟩
  | 454 => some ⟨true,49,6⟩
  | 455 => some ⟨false,49,2⟩
  | 456 => some ⟨true,49,2⟩
  | 457 => some ⟨false,44,83⟩
  | 458 => some ⟨true,44,83⟩
  | 459 => some ⟨false,44,81⟩
  | 460 => some ⟨true,44,81⟩
  | 461 => some ⟨false,44,67⟩
  | 462 => some ⟨true,44,67⟩
  | 463 => some ⟨false,44,65⟩
  | 464 => some ⟨true,44,65⟩
  | 465 => some ⟨false,44,19⟩
  | 466 => some ⟨true,44,19⟩
  | 467 => some ⟨false,44,17⟩
  | 468 => some ⟨true,44,17⟩
  | 469 => some ⟨false,44,3⟩
  | 470 => some ⟨true,44,3⟩
  | 471 => some ⟨false,44,1⟩
  | 472 => some ⟨true,44,1⟩
  | 473 => some ⟨false,42,85⟩
  | 474 => some ⟨true,42,85⟩
  | 475 => some ⟨false,42,81⟩
  | 476 => some ⟨true,42,81⟩
  | 477 => some ⟨false,42,69⟩
  | 478 => some ⟨true,42,69⟩
  | 479 => some ⟨false,42,65⟩
  | 480 => some ⟨true,42,65⟩
  | 481 => some ⟨false,42,21⟩
  | 482 => some ⟨true,42,21⟩
  | 483 => some ⟨false,42,17⟩
  | 484 => some ⟨true,42,17⟩
  | 485 => some ⟨false,42,5⟩
  | 486 => some ⟨true,42,5⟩
  | 487 => some ⟨false,42,1⟩
  | 488 => some ⟨true,42,1⟩
  | 489 => some ⟨false,41,86⟩
  | 490 => some ⟨true,41,86⟩
  | 491 => some ⟨false,41,82⟩
  | 492 => some ⟨true,41,82⟩
  | 493 => some ⟨false,41,70⟩
  | 494 => some ⟨true,41,70⟩
  | 495 => some ⟨false,41,66⟩
  | 496 => some ⟨true,41,66⟩
  | 497 => some ⟨false,41,22⟩
  | 498 => some ⟨true,41,22⟩
  | 499 => some ⟨false,41,18⟩
  | 500 => some ⟨true,41,18⟩
  | 501 => some ⟨false,41,6⟩
  | 502 => some ⟨true,41,6⟩
  | 503 => some ⟨false,41,2⟩
  | 504 => some ⟨true,41,2⟩
  | 505 => some ⟨false,38,89⟩
  | 506 => some ⟨true,38,89⟩
  | 507 => some ⟨false,38,81⟩
  | 508 => some ⟨true,38,81⟩
  | 509 => some ⟨false,38,73⟩
  | 510 => some ⟨true,38,73⟩
  | 511 => some ⟨false,38,65⟩
  | 512 => some ⟨true,38,65⟩
  | 513 => some ⟨false,38,25⟩
  | 514 => some ⟨true,38,25⟩
  | 515 => some ⟨false,38,17⟩
  | 516 => some ⟨true,38,17⟩
  | 517 => some ⟨false,38,9⟩
  | 518 => some ⟨true,38,9⟩
  | 519 => some ⟨false,38,1⟩
  | 520 => some ⟨true,38,1⟩
  | 521 => some ⟨false,35,92⟩
  | 522 => some ⟨true,35,92⟩
  | 523 => some ⟨false,35,84⟩
  | 524 => some ⟨true,35,84⟩
  | 525 => some ⟨false,35,76⟩
  | 526 => some ⟨true,35,76⟩
  | 527 => some ⟨false,35,68⟩
  | 528 => some ⟨true,35,68⟩
  | 529 => some ⟨false,35,28⟩
  | 530 => some ⟨true,35,28⟩
  | 531 => some ⟨false,35,20⟩
  | 532 => some ⟨true,35,20⟩
  | 533 => some ⟨false,35,12⟩
  | 534 => some ⟨true,35,12⟩
  | 535 => some ⟨false,35,4⟩
  | 536 => some ⟨true,35,4⟩
  | 537 => some ⟨false,28,99⟩
  | 538 => some ⟨true,28,99⟩
  | 539 => some ⟨false,28,97⟩
  | 540 => some ⟨true,28,97⟩
  | 541 => some ⟨false,28,67⟩
  | 542 => some ⟨true,28,67⟩
  | 543 => some ⟨false,28,65⟩
  | 544 => some ⟨true,28,65⟩
  | 545 => some ⟨false,28,35⟩
  | 546 => some ⟨true,28,35⟩
  | 547 => some ⟨false,28,33⟩
  | 548 => some ⟨true,28,33⟩
  | 549 => some ⟨false,28,3⟩
  | 550 => some ⟨true,28,3⟩
  | 551 => some ⟨false,28,1⟩
  | 552 => some ⟨true,28,1⟩
  | 553 => some ⟨false,26,101⟩
  | 554 => some ⟨true,26,101⟩
  | 555 => some ⟨false,26,97⟩
  | 556 => some ⟨true,26,97⟩
  | 557 => some ⟨false,26,69⟩
  | 558 => some ⟨true,26,69⟩
  | 559 => some ⟨false,26,65⟩
  | 560 => some ⟨true,26,65⟩
  | 561 => some ⟨false,26,37⟩
  | 562 => some ⟨true,26,37⟩
  | 563 => some ⟨false,26,33⟩
  | 564 => some ⟨true,26,33⟩
  | 565 => some ⟨false,26,5⟩
  | 566 => some ⟨true,26,5⟩
  | 567 => some ⟨false,26,1⟩
  | 568 => some ⟨true,26,1⟩
  | 569 => some ⟨false,25,102⟩
  | 570 => some ⟨true,25,102⟩
  | 571 => some ⟨false,25,98⟩
  | 572 => some ⟨true,25,98⟩
  | 573 => some ⟨false,25,70⟩
  | 574 => some ⟨true,25,70⟩
  | 575 => some ⟨false,25,66⟩
  | 576 => some ⟨true,25,66⟩
  | 577 => some ⟨false,25,38⟩
  | 578 => some ⟨true,25,38⟩
  | 579 => some ⟨false,25,34⟩
  | 580 => some ⟨true,25,34⟩
  | 581 => some ⟨false,25,6⟩
  | 582 => some ⟨true,25,6⟩
  | 583 => some ⟨false,25,2⟩
  | 584 => some ⟨true,25,2⟩
  | 585 => some ⟨false,22,105⟩
  | 586 => some ⟨true,22,105⟩
  | 587 => some ⟨false,22,97⟩
  | 588 => some ⟨true,22,97⟩
  | 589 => some ⟨false,22,73⟩
  | 590 => some ⟨true,22,73⟩
  | 591 => some ⟨false,22,65⟩
  | 592 => some ⟨true,22,65⟩
  | 593 => some ⟨false,22,41⟩
  | 594 => some ⟨true,22,41⟩
  | 595 => some ⟨false,22,33⟩
  | 596 => some ⟨true,22,33⟩
  | 597 => some ⟨false,22,9⟩
  | 598 => some ⟨true,22,9⟩
  | 599 => some ⟨false,22,1⟩
  | 600 => some ⟨true,22,1⟩
  | 601 => some ⟨false,21,106⟩
  | 602 => some ⟨true,21,106⟩
  | 603 => some ⟨false,21,98⟩
  | 604 => some ⟨true,21,98⟩
  | 605 => some ⟨false,21,74⟩
  | 606 => some ⟨true,21,74⟩
  | 607 => some ⟨false,21,66⟩
  | 608 => some ⟨true,21,66⟩
  | 609 => some ⟨false,21,42⟩
  | 610 => some ⟨true,21,42⟩
  | 611 => some ⟨false,21,34⟩
  | 612 => some ⟨true,21,34⟩
  | 613 => some ⟨false,21,10⟩
  | 614 => some ⟨true,21,10⟩
  | 615 => some ⟨false,21,2⟩
  | 616 => some ⟨true,21,2⟩
  | 617 => some ⟨false,19,108⟩
  | 618 => some ⟨true,19,108⟩
  | 619 => some ⟨false,19,100⟩
  | 620 => some ⟨true,19,100⟩
  | 621 => some ⟨false,19,76⟩
  | 622 => some ⟨true,19,76⟩
  | 623 => some ⟨false,19,68⟩
  | 624 => some ⟨true,19,68⟩
  | 625 => some ⟨false,19,44⟩
  | 626 => some ⟨true,19,44⟩
  | 627 => some ⟨false,19,36⟩
  | 628 => some ⟨true,19,36⟩
  | 629 => some ⟨false,19,12⟩
  | 630 => some ⟨true,19,12⟩
  | 631 => some ⟨false,19,4⟩
  | 632 => some ⟨true,19,4⟩
  | 633 => some ⟨false,14,113⟩
  | 634 => some ⟨true,14,113⟩
  | 635 => some ⟨false,14,97⟩
  | 636 => some ⟨true,14,97⟩
  | 637 => some ⟨false,14,81⟩
  | 638 => some ⟨true,14,81⟩
  | 639 => some ⟨false,14,65⟩
  | 640 => some ⟨true,14,65⟩
  | 641 => some ⟨false,14,49⟩
  | 642 => some ⟨true,14,49⟩
  | 643 => some ⟨false,14,33⟩
  | 644 => some ⟨true,14,33⟩
  | 645 => some ⟨false,14,17⟩
  | 646 => some ⟨true,14,17⟩
  | 647 => some ⟨false,14,1⟩
  | 648 => some ⟨true,14,1⟩
  | 649 => some ⟨false,13,114⟩
  | 650 => some ⟨true,13,114⟩
  | 651 => some ⟨false,13,98⟩
  | 652 => some ⟨true,13,98⟩
  | 653 => some ⟨false,13,82⟩
  | 654 => some ⟨true,13,82⟩
  | 655 => some ⟨false,13,66⟩
  | 656 => some ⟨true,13,66⟩
  | 657 => some ⟨false,13,50⟩
  | 658 => some ⟨true,13,50⟩
  | 659 => some ⟨false,13,34⟩
  | 660 => some ⟨true,13,34⟩
  | 661 => some ⟨false,13,18⟩
  | 662 => some ⟨true,13,18⟩
  | 663 => some ⟨false,13,2⟩
  | 664 => some ⟨true,13,2⟩
  | 665 => some ⟨false,11,116⟩
  | 666 => some ⟨true,11,116⟩
  | 667 => some ⟨false,11,100⟩
  | 668 => some ⟨true,11,100⟩
  | 669 => some ⟨false,11,84⟩
  | 670 => some ⟨true,11,84⟩
  | 671 => some ⟨false,11,68⟩
  | 672 => some ⟨true,11,68⟩
  | 673 => some ⟨false,11,52⟩
  | 674 => some ⟨true,11,52⟩
  | 675 => some ⟨false,11,36⟩
  | 676 => some ⟨true,11,36⟩
  | 677 => some ⟨false,11,20⟩
  | 678 => some ⟨true,11,20⟩
  | 679 => some ⟨false,11,4⟩
  | 680 => some ⟨true,11,4⟩
  | 681 => some ⟨false,7,120⟩
  | 682 => some ⟨true,7,120⟩
  | 683 => some ⟨false,7,104⟩
  | 684 => some ⟨true,7,104⟩
  | 685 => some ⟨false,7,88⟩
  | 686 => some ⟨true,7,88⟩
  | 687 => some ⟨false,7,72⟩
  | 688 => some ⟨true,7,72⟩
  | 689 => some ⟨false,7,56⟩
  | 690 => some ⟨true,7,56⟩
  | 691 => some ⟨false,7,40⟩
  | 692 => some ⟨true,7,40⟩
  | 693 => some ⟨false,7,24⟩
  | 694 => some ⟨true,7,24⟩
  | 695 => some ⟨false,7,8⟩
  | 696 => some ⟨true,7,8⟩
  | _ => none

theorem matched : Matched raw ps := by
  have h : ∀ j : Fin 100, (parts (raw.get j)).Nodup ∧ (parts (raw.get j)).toFinset = ps.get j := by intro j; fin_cases j <;> decide +kernel
  exact ⟨rfl,fun j h1 h2 => h ⟨j,h1⟩⟩

theorem bounded : raw.all (fun w => w.all (fun u => u < 128)) = true := by decide +kernel

variable {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
abbrev val (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) (rest : Nat → Prop) :=
  Selector.valuation t A B ps lookup rest

theorem row480 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 201 → positive (val t A B rest) [114] := by
  intro hv
  have hr : Selector.realizes t A B 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 201) (rev := false) (d := 112) (i := 15) (by decide) rfl).mp hv
  have h : rowsFast raw 100 127 112 3 112 = [114] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row501 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 202 → positive (val t A B rest) [22, 49, 57] := by
  intro hv
  have hr : Selector.realizes t B A 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 202) (rev := true) (d := 112) (i := 15) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 112 41 80 = [22, 49, 57] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row574 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 203 → positive (val t A B rest) [122, 149, 157] := by
  intro hv
  have hr : Selector.realizes t A B 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 203) (rev := false) (d := 112) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 100 125 114 41 80 = [122, 149, 157] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row575 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 204 → positive (val t A B rest) [22, 49, 57] := by
  intro hv
  have hr : Selector.realizes t B A 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 204) (rev := true) (d := 112) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 114 41 80 = [22, 49, 57] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row653 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 206 → positive (val t A B rest) [14] := by
  intro hv
  have hr : Selector.realizes t B A 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 206) (rev := true) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 116 3 112 = [14] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row654 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 205 → positive (val t A B rest) [149] := by
  intro hv
  have hr : Selector.realizes t A B 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 205) (rev := false) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 100 123 116 41 84 = [149] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row794 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 207 → positive (val t A B rest) [149] := by
  intro hv
  have hr : Selector.realizes t A B 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 207) (rev := false) (d := 112) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 100 121 118 41 84 = [149] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row795 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 208 → positive (val t A B rest) [49] := by
  intro hv
  have hr : Selector.realizes t B A 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 208) (rev := true) (d := 112) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 118 41 84 = [49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row936 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 209 → positive (val t A B rest) [114] := by
  intro hv
  have hr : Selector.realizes t A B 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 209) (rev := false) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 100 119 120 3 112 = [114] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row938 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 209 → positive (val t A B rest) [136] := by
  intro hv
  have hr : Selector.realizes t A B 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 209) (rev := false) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 100 119 120 6 104 = [136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row939 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 210 → positive (val t A B rest) [36] := by
  intro hv
  have hr : Selector.realizes t B A 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 210) (rev := true) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 120 6 104 = [36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row944 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 209 → positive (val t A B rest) [121, 135] := by
  intro hv
  have hr : Selector.realizes t A B 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 209) (rev := false) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 100 119 120 70 40 = [121, 135] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row945 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 210 → positive (val t A B rest) [21, 35] := by
  intro hv
  have hr : Selector.realizes t B A 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 210) (rev := true) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 120 70 40 = [21, 35] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row972 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 209 → positive (val t A B rest) [101, 149, 173] := by
  intro hv
  have hr : Selector.realizes t A B 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 209) (rev := false) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 100 119 120 84 40 = [101, 149, 173] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1070 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 211 → positive (val t A B rest) [101, 149, 173] := by
  intro hv
  have hr : Selector.realizes t A B 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 211) (rev := false) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 100 117 122 84 40 = [101, 149, 173] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1071 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 212 → positive (val t A B rest) [1, 49, 73] := by
  intro hv
  have hr : Selector.realizes t B A 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 212) (rev := true) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 122 84 40 = [1, 49, 73] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1149 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 214 → positive (val t A B rest) [14] := by
  intro hv
  have hr : Selector.realizes t B A 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 214) (rev := true) (d := 112) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 124 3 112 = [14] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1158 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 213 → positive (val t A B rest) [149, 169] := by
  intro hv
  have hr : Selector.realizes t A B 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 213) (rev := false) (d := 112) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 100 115 124 33 84 = [149, 169] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1278 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 215 → positive (val t A B rest) [149, 169] := by
  intro hv
  have hr : Selector.realizes t A B 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 215) (rev := false) (d := 112) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 100 113 126 33 84 = [149, 169] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1279 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 216 → positive (val t A B rest) [49, 69] := by
  intro hv
  have hr : Selector.realizes t B A 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 216) (rev := true) (d := 112) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 113 126 33 84 = [49, 69] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1358 (agree : Realizes G t 39666) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [201, 203, 205, 207, 209, 211, 213, 215] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 112, ∀ j ∉ Joint.decode 112, Census.bit 39666 i j = true →
      (9 : Nat).testBit i.val ≠ (9 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 112) :=
    ⟨by decide,fun i => (9 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 112).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 112 →
      (univ \ Joint.decode 112).min' (by decide) ∈ J →
      ∃ i ∈ ([15, 13, 11, 9, 7, 5, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 201) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 201) (rev := false) (d := 112) (i := 15) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 15 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 203) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 203) (rev := false) (d := 112) (i := 13) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 13 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 205) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 205) (rev := false) (d := 112) (i := 11) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 207) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 207) (rev := false) (d := 112) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 209) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 209) (rev := false) (d := 112) (i := 7) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 211) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 211) (rev := false) (d := 112) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 213) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 213) (rev := false) (d := 112) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 215) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 215) (rev := false) (d := 112) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 1 from ⟨z,hi⟩)

theorem row1359 (agree : Realizes G t 39666) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [202, 204, 206, 208, 210, 212, 214, 216] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 112, ∀ j ∉ Joint.decode 112, Census.bit 39666 i j = true →
      (9 : Nat).testBit i.val ≠ (9 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 112) :=
    ⟨by decide,fun i => (9 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 112).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 112 →
      (univ \ Joint.decode 112).min' (by decide) ∈ J →
      ∃ i ∈ ([15, 13, 11, 9, 7, 5, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 202) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 202) (rev := true) (d := 112) (i := 15) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 15 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 204) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 204) (rev := true) (d := 112) (i := 13) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 13 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 206) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 206) (rev := true) (d := 112) (i := 11) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 208) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 208) (rev := true) (d := 112) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 210) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 210) (rev := true) (d := 112) (i := 7) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 212) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 212) (rev := true) (d := 112) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 214) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 214) (rev := true) (d := 112) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 216) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 216) (rev := true) (d := 112) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 1 from ⟨z,hi⟩)

theorem row1360 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 217 → positive (val t A B rest) [136] := by
  intro hv
  have hr : Selector.realizes t A B 104 23 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 217) (rev := false) (d := 104) (i := 23) (by decide) rfl).mp hv
  have h : rowsFast raw 100 127 104 6 104 = [136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1361 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 218 → positive (val t A B rest) [36] := by
  intro hv
  have hr : Selector.realizes t B A 104 23 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 218) (rev := true) (d := 104) (i := 23) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 104 6 104 = [36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1364 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 217 → positive (val t A B rest) [121, 135] := by
  intro hv
  have hr : Selector.realizes t A B 104 23 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 217) (rev := false) (d := 104) (i := 23) (by decide) rfl).mp hv
  have h : rowsFast raw 100 127 104 70 40 = [121, 135] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1365 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 218 → positive (val t A B rest) [21, 35] := by
  intro hv
  have hr : Selector.realizes t B A 104 23 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 218) (rev := true) (d := 104) (i := 23) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 104 70 40 = [21, 35] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1379 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 218 → positive (val t A B rest) [1, 49, 73] := by
  intro hv
  have hr : Selector.realizes t B A 104 23 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 218) (rev := true) (d := 104) (i := 23) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 104 84 40 = [1, 49, 73] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1396 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 217 → positive (val t A B rest) [148, 155, 172, 186] := by
  intro hv
  have hr : Selector.realizes t A B 104 23 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 217) (rev := false) (d := 104) (i := 23) (by decide) rfl).mp hv
  have h : rowsFast raw 100 127 104 66 40 = [148, 155, 172, 186] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1456 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 219 → positive (val t A B rest) [121, 148, 155] := by
  intro hv
  have hr : Selector.realizes t A B 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 219) (rev := false) (d := 104) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 100 125 106 41 66 = [121, 148, 155] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1457 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 220 → positive (val t A B rest) [21, 48, 55] := by
  intro hv
  have hr : Selector.realizes t B A 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 220) (rev := true) (d := 104) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 106 41 66 = [21, 48, 55] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1458 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 219 → positive (val t A B rest) [101, 149, 173] := by
  intro hv
  have hr : Selector.realizes t A B 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 219) (rev := false) (d := 104) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 100 125 106 84 40 = [101, 149, 173] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1459 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 220 → positive (val t A B rest) [1, 49, 73] := by
  intro hv
  have hr : Selector.realizes t B A 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 220) (rev := true) (d := 104) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 106 84 40 = [1, 49, 73] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1468 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 219 → positive (val t A B rest) [135, 172, 186] := by
  intro hv
  have hr : Selector.realizes t A B 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 219) (rev := false) (d := 104) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 100 125 106 40 66 = [135, 172, 186] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1540 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 221 → positive (val t A B rest) [121, 149, 156] := by
  intro hv
  have hr : Selector.realizes t A B 104 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 221) (rev := false) (d := 104) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 100 123 108 41 68 = [121, 149, 156] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1541 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 222 → positive (val t A B rest) [21, 49, 56] := by
  intro hv
  have hr : Selector.realizes t B A 104 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 222) (rev := true) (d := 104) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 108 41 68 = [21, 49, 56] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1570 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 221 → positive (val t A B rest) [121, 135, 148, 155, 172, 186] := by
  intro hv
  have hr : Selector.realizes t A B 104 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 221) (rev := false) (d := 104) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 100 123 108 66 40 = [121, 135, 148, 155, 172, 186] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1571 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 222 → positive (val t A B rest) [21, 35, 48, 55, 72, 86] := by
  intro hv
  have hr : Selector.realizes t B A 104 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 222) (rev := true) (d := 104) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 108 66 40 = [21, 35, 48, 55, 72, 86] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1626 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 223 → positive (val t A B rest) [121] := by
  intro hv
  have hr : Selector.realizes t A B 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 223) (rev := false) (d := 104) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 100 121 110 41 70 = [121] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1630 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 223 → positive (val t A B rest) [135] := by
  intro hv
  have hr : Selector.realizes t A B 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 223) (rev := false) (d := 104) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 100 121 110 40 70 = [135] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1631 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 224 → positive (val t A B rest) [35] := by
  intro hv
  have hr : Selector.realizes t B A 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 224) (rev := true) (d := 104) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 110 40 70 = [35] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1632 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 223 → positive (val t A B rest) [136] := by
  intro hv
  have hr : Selector.realizes t A B 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 223) (rev := false) (d := 104) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 100 121 110 104 6 = [136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1648 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 223 → positive (val t A B rest) [148, 155] := by
  intro hv
  have hr : Selector.realizes t A B 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 223) (rev := false) (d := 104) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 100 121 110 41 66 = [148, 155] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1649 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 224 → positive (val t A B rest) [48, 55] := by
  intro hv
  have hr : Selector.realizes t B A 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 224) (rev := true) (d := 104) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 110 41 66 = [48, 55] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1651 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 224 → positive (val t A B rest) [49, 56] := by
  intro hv
  have hr : Selector.realizes t B A 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 224) (rev := true) (d := 104) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 110 41 68 = [49, 56] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1729 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 226 → positive (val t A B rest) [14] := by
  intro hv
  have hr : Selector.realizes t B A 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 226) (rev := true) (d := 104) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 120 3 112 = [14] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1730 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 225 → positive (val t A B rest) [136] := by
  intro hv
  have hr : Selector.realizes t A B 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 225) (rev := false) (d := 104) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 100 111 120 6 104 = [136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1731 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 226 → positive (val t A B rest) [36] := by
  intro hv
  have hr : Selector.realizes t B A 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 226) (rev := true) (d := 104) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 120 6 104 = [36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1736 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 225 → positive (val t A B rest) [121, 135] := by
  intro hv
  have hr : Selector.realizes t A B 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 225) (rev := false) (d := 104) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 100 111 120 70 40 = [121, 135] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1737 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 226 → positive (val t A B rest) [21, 35] := by
  intro hv
  have hr : Selector.realizes t B A 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 226) (rev := true) (d := 104) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 120 70 40 = [21, 35] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1764 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 225 → positive (val t A B rest) [122, 149, 157] := by
  intro hv
  have hr : Selector.realizes t A B 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 225) (rev := false) (d := 104) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 100 111 120 41 80 = [122, 149, 157] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1765 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 226 → positive (val t A B rest) [22, 49, 57] := by
  intro hv
  have hr : Selector.realizes t B A 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 226) (rev := true) (d := 104) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 120 41 80 = [22, 49, 57] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1784 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 225 → positive (val t A B rest) [148, 155, 172, 186] := by
  intro hv
  have hr : Selector.realizes t A B 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 225) (rev := false) (d := 104) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 100 111 120 66 40 = [148, 155, 172, 186] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1858 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 227 → positive (val t A B rest) [121, 148, 155] := by
  intro hv
  have hr : Selector.realizes t A B 104 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 227) (rev := false) (d := 104) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 100 109 122 41 66 = [121, 148, 155] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1859 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 228 → positive (val t A B rest) [21, 48, 55] := by
  intro hv
  have hr : Selector.realizes t B A 104 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 228) (rev := true) (d := 104) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 122 41 66 = [21, 48, 55] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1860 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 227 → positive (val t A B rest) [122, 149, 157] := by
  intro hv
  have hr : Selector.realizes t A B 104 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 227) (rev := false) (d := 104) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 100 109 122 41 80 = [122, 149, 157] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1861 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 228 → positive (val t A B rest) [22, 49, 57] := by
  intro hv
  have hr : Selector.realizes t B A 104 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 228) (rev := true) (d := 104) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 122 41 80 = [22, 49, 57] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1872 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 227 → positive (val t A B rest) [135, 172, 186] := by
  intro hv
  have hr : Selector.realizes t A B 104 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 227) (rev := false) (d := 104) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 100 109 122 40 66 = [135, 172, 186] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1932 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 229 → positive (val t A B rest) [114] := by
  intro hv
  have hr : Selector.realizes t A B 104 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 229) (rev := false) (d := 104) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 100 107 124 3 112 = [114] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1934 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 229 → positive (val t A B rest) [149] := by
  intro hv
  have hr : Selector.realizes t A B 104 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 229) (rev := false) (d := 104) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 100 107 124 41 84 = [149] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1935 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 230 → positive (val t A B rest) [49] := by
  intro hv
  have hr : Selector.realizes t B A 104 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 230) (rev := true) (d := 104) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 124 41 84 = [49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1936 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 229 → positive (val t A B rest) [152] := by
  intro hv
  have hr : Selector.realizes t A B 104 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 229) (rev := false) (d := 104) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 100 107 124 9 84 = [152] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1938 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 229 → positive (val t A B rest) [169] := by
  intro hv
  have hr : Selector.realizes t A B 104 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 229) (rev := false) (d := 104) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 100 107 124 33 84 = [169] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1939 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 230 → positive (val t A B rest) [69] := by
  intro hv
  have hr : Selector.realizes t B A 104 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 230) (rev := true) (d := 104) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 124 33 84 = [69] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1949 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 230 → positive (val t A B rest) [48, 50] := by
  intro hv
  have hr : Selector.realizes t B A 104 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 230) (rev := true) (d := 104) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 124 41 20 = [48, 50] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1951 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 230 → positive (val t A B rest) [21, 56] := by
  intro hv
  have hr : Selector.realizes t B A 104 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 230) (rev := true) (d := 104) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 124 41 68 = [21, 56] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2027 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 230 → positive (val t A B rest) [21, 35, 48, 55, 72, 86] := by
  intro hv
  have hr : Selector.realizes t B A 104 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 230) (rev := true) (d := 104) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 124 66 40 = [21, 35, 48, 55, 72, 86] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2082 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 231 → positive (val t A B rest) [121] := by
  intro hv
  have hr : Selector.realizes t A B 104 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 231) (rev := false) (d := 104) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 100 105 126 41 70 = [121] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2087 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 232 → positive (val t A B rest) [35] := by
  intro hv
  have hr : Selector.realizes t B A 104 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 232) (rev := true) (d := 104) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 105 126 40 70 = [35] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2090 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 231 → positive (val t A B rest) [149] := by
  intro hv
  have hr : Selector.realizes t A B 104 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 231) (rev := false) (d := 104) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 100 105 126 41 84 = [149] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2092 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 231 → positive (val t A B rest) [152] := by
  intro hv
  have hr : Selector.realizes t A B 104 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 231) (rev := false) (d := 104) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 100 105 126 9 84 = [152] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2095 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 232 → positive (val t A B rest) [56] := by
  intro hv
  have hr : Selector.realizes t B A 104 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 232) (rev := true) (d := 104) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 105 126 41 68 = [56] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2096 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 231 → positive (val t A B rest) [169] := by
  intro hv
  have hr : Selector.realizes t A B 104 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 231) (rev := false) (d := 104) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 100 105 126 33 84 = [169] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2108 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 231 → positive (val t A B rest) [148, 155] := by
  intro hv
  have hr : Selector.realizes t A B 104 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 231) (rev := false) (d := 104) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 100 105 126 41 66 = [148, 155] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2109 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 232 → positive (val t A B rest) [48, 55] := by
  intro hv
  have hr : Selector.realizes t B A 104 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 232) (rev := true) (d := 104) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 105 126 41 66 = [48, 55] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2212 (agree : Realizes G t 39666) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [217, 219, 221, 223, 225, 227, 229, 231] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 104, ∀ j ∉ Joint.decode 104, Census.bit 39666 i j = true →
      (20 : Nat).testBit i.val ≠ (20 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 104) :=
    ⟨by decide,fun i => (20 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 104).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 104 →
      (univ \ Joint.decode 104).min' (by decide) ∈ J →
      ∃ i ∈ ([23, 21, 19, 17, 7, 5, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 217) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 217) (rev := false) (d := 104) (i := 23) (by decide) rfl).mpr
      (show Selector.realizes t A B 104 23 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 219) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 219) (rev := false) (d := 104) (i := 21) (by decide) rfl).mpr
      (show Selector.realizes t A B 104 21 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 221) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 221) (rev := false) (d := 104) (i := 19) (by decide) rfl).mpr
      (show Selector.realizes t A B 104 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 223) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 223) (rev := false) (d := 104) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t A B 104 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 225) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 225) (rev := false) (d := 104) (i := 7) (by decide) rfl).mpr
      (show Selector.realizes t A B 104 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 227) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 227) (rev := false) (d := 104) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t A B 104 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 229) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 229) (rev := false) (d := 104) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t A B 104 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 231) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 231) (rev := false) (d := 104) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 104 1 from ⟨z,hi⟩)

theorem row2213 (agree : Realizes G t 39666) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [218, 220, 222, 224, 226, 228, 230, 232] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 104, ∀ j ∉ Joint.decode 104, Census.bit 39666 i j = true →
      (20 : Nat).testBit i.val ≠ (20 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 104) :=
    ⟨by decide,fun i => (20 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 104).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 104 →
      (univ \ Joint.decode 104).min' (by decide) ∈ J →
      ∃ i ∈ ([23, 21, 19, 17, 7, 5, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 218) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 218) (rev := true) (d := 104) (i := 23) (by decide) rfl).mpr
      (show Selector.realizes t B A 104 23 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 220) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 220) (rev := true) (d := 104) (i := 21) (by decide) rfl).mpr
      (show Selector.realizes t B A 104 21 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 222) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 222) (rev := true) (d := 104) (i := 19) (by decide) rfl).mpr
      (show Selector.realizes t B A 104 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 224) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 224) (rev := true) (d := 104) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t B A 104 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 226) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 226) (rev := true) (d := 104) (i := 7) (by decide) rfl).mpr
      (show Selector.realizes t B A 104 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 228) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 228) (rev := true) (d := 104) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t B A 104 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 230) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 230) (rev := true) (d := 104) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t B A 104 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 232) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 232) (rev := true) (d := 104) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 104 1 from ⟨z,hi⟩)

theorem row2214 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 233 → positive (val t A B rest) [121, 148, 155] := by
  intro hv
  have hr : Selector.realizes t A B 98 29 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 233) (rev := false) (d := 98) (i := 29) (by decide) rfl).mp hv
  have h : rowsFast raw 100 127 98 41 66 = [121, 148, 155] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2296 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 235 → positive (val t A B rest) [121] := by
  intro hv
  have hr : Selector.realizes t A B 98 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 235) (rev := false) (d := 98) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 100 123 102 41 70 = [121] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2318 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 235 → positive (val t A B rest) [148, 155] := by
  intro hv
  have hr : Selector.realizes t A B 98 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 235) (rev := false) (d := 98) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 100 123 102 41 66 = [148, 155] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2394 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 237 → positive (val t A B rest) [136] := by
  intro hv
  have hr : Selector.realizes t A B 98 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 237) (rev := false) (d := 98) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 100 119 106 6 104 = [136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2398 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 237 → positive (val t A B rest) [121, 135] := by
  intro hv
  have hr : Selector.realizes t A B 98 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 237) (rev := false) (d := 98) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 100 119 106 70 40 = [121, 135] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2430 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 237 → positive (val t A B rest) [148, 155, 172, 186] := by
  intro hv
  have hr : Selector.realizes t A B 98 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 237) (rev := false) (d := 98) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 100 119 106 66 40 = [148, 155, 172, 186] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2502 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 239 → positive (val t A B rest) [121, 131] := by
  intro hv
  have hr : Selector.realizes t A B 98 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 239) (rev := false) (d := 98) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 100 115 110 33 70 = [121, 131] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2530 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 239 → positive (val t A B rest) [148, 155, 168, 181] := by
  intro hv
  have hr : Selector.realizes t A B 98 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 239) (rev := false) (d := 98) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 100 115 110 33 66 = [148, 155, 168, 181] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2594 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 241 → positive (val t A B rest) [114] := by
  intro hv
  have hr : Selector.realizes t A B 98 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 241) (rev := false) (d := 98) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 100 111 114 3 112 = [114] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2614 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 241 → positive (val t A B rest) [121, 148, 155] := by
  intro hv
  have hr : Selector.realizes t A B 98 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 241) (rev := false) (d := 98) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 100 111 114 41 66 = [121, 148, 155] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2694 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 243 → positive (val t A B rest) [114] := by
  intro hv
  have hr : Selector.realizes t A B 98 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 243) (rev := false) (d := 98) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 100 107 118 3 112 = [114] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2696 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 243 → positive (val t A B rest) [121] := by
  intro hv
  have hr : Selector.realizes t A B 98 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 243) (rev := false) (d := 98) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 100 107 118 41 70 = [121] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2726 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 243 → positive (val t A B rest) [148, 155] := by
  intro hv
  have hr : Selector.realizes t A B 98 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 243) (rev := false) (d := 98) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 100 107 118 41 66 = [148, 155] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2864 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 245 → positive (val t A B rest) [114] := by
  intro hv
  have hr : Selector.realizes t A B 98 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 245) (rev := false) (d := 98) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 100 103 122 3 112 = [114] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2866 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 245 → positive (val t A B rest) [136] := by
  intro hv
  have hr : Selector.realizes t A B 98 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 245) (rev := false) (d := 98) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 100 103 122 6 104 = [136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2872 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 245 → positive (val t A B rest) [121, 135] := by
  intro hv
  have hr : Selector.realizes t A B 98 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 245) (rev := false) (d := 98) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 100 103 122 70 40 = [121, 135] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2970 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 247 → positive (val t A B rest) [114] := by
  intro hv
  have hr : Selector.realizes t A B 98 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 247) (rev := false) (d := 98) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 100 99 126 3 112 = [114] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2980 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 247 → positive (val t A B rest) [121, 131] := by
  intro hv
  have hr : Selector.realizes t A B 98 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 247) (rev := false) (d := 98) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 100 99 126 33 70 = [121, 131] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2998 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 247 → positive (val t A B rest) [148, 155, 168, 181] := by
  intro hv
  have hr : Selector.realizes t A B 98 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 247) (rev := false) (d := 98) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 100 99 126 33 66 = [148, 155, 168, 181] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3084 (agree : Realizes G t 39666) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [233, 235, 237, 239, 241, 243, 245, 247] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 98, ∀ j ∉ Joint.decode 98, Census.bit 39666 i j = true →
      (20 : Nat).testBit i.val ≠ (20 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 98) :=
    ⟨by decide,fun i => (20 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 98).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 98 →
      (univ \ Joint.decode 98).min' (by decide) ∈ J →
      ∃ i ∈ ([29, 25, 21, 17, 13, 9, 5, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 233) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 233) (rev := false) (d := 98) (i := 29) (by decide) rfl).mpr
      (show Selector.realizes t A B 98 29 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 235) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 235) (rev := false) (d := 98) (i := 25) (by decide) rfl).mpr
      (show Selector.realizes t A B 98 25 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 237) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 237) (rev := false) (d := 98) (i := 21) (by decide) rfl).mpr
      (show Selector.realizes t A B 98 21 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 239) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 239) (rev := false) (d := 98) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t A B 98 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 241) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 241) (rev := false) (d := 98) (i := 13) (by decide) rfl).mpr
      (show Selector.realizes t A B 98 13 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 243) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 243) (rev := false) (d := 98) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t A B 98 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 245) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 245) (rev := false) (d := 98) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t A B 98 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 247) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 247) (rev := false) (d := 98) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 98 1 from ⟨z,hi⟩)

theorem row3086 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 249 → positive (val t A B rest) [122, 149, 157] := by
  intro hv
  have hr : Selector.realizes t A B 88 39 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 249) (rev := false) (d := 88) (i := 39) (by decide) rfl).mp hv
  have h : rowsFast raw 100 127 88 41 80 = [122, 149, 157] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3087 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 250 → positive (val t A B rest) [22, 49, 57] := by
  intro hv
  have hr : Selector.realizes t B A 88 39 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 250) (rev := true) (d := 88) (i := 39) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 88 41 80 = [22, 49, 57] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3172 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 251 → positive (val t A B rest) [122, 149, 157] := by
  intro hv
  have hr : Selector.realizes t A B 88 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 251) (rev := false) (d := 88) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 100 125 90 41 80 = [122, 149, 157] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3173 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 252 → positive (val t A B rest) [22, 49, 57] := by
  intro hv
  have hr : Selector.realizes t B A 88 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 252) (rev := true) (d := 88) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 90 41 80 = [22, 49, 57] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3244 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 253 → positive (val t A B rest) [149] := by
  intro hv
  have hr : Selector.realizes t A B 88 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 253) (rev := false) (d := 88) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 100 123 92 41 84 = [149] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3245 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 254 → positive (val t A B rest) [49] := by
  intro hv
  have hr : Selector.realizes t B A 88 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 254) (rev := true) (d := 88) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 92 41 84 = [49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3256 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 253 → positive (val t A B rest) [122, 157] := by
  intro hv
  have hr : Selector.realizes t A B 88 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 253) (rev := false) (d := 88) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 100 123 92 41 80 = [122, 157] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3257 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 254 → positive (val t A B rest) [22, 57] := by
  intro hv
  have hr : Selector.realizes t B A 88 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 254) (rev := true) (d := 88) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 92 41 80 = [22, 57] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3354 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 255 → positive (val t A B rest) [135] := by
  intro hv
  have hr : Selector.realizes t A B 88 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 255) (rev := false) (d := 88) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 100 121 94 40 70 = [135] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3358 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 255 → positive (val t A B rest) [149] := by
  intro hv
  have hr : Selector.realizes t A B 88 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 255) (rev := false) (d := 88) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 100 121 94 41 84 = [149] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3359 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 256 → positive (val t A B rest) [49] := by
  intro hv
  have hr : Selector.realizes t B A 88 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 256) (rev := true) (d := 88) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 94 41 84 = [49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3386 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 255 → positive (val t A B rest) [122, 157] := by
  intro hv
  have hr : Selector.realizes t A B 88 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 255) (rev := false) (d := 88) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 100 121 94 41 80 = [122, 157] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3387 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 256 → positive (val t A B rest) [22, 57] := by
  intro hv
  have hr : Selector.realizes t B A 88 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 256) (rev := true) (d := 88) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 94 41 80 = [22, 57] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3492 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 257 → positive (val t A B rest) [136] := by
  intro hv
  have hr : Selector.realizes t A B 88 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 257) (rev := false) (d := 88) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 100 95 120 6 104 = [136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3493 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 258 → positive (val t A B rest) [36] := by
  intro hv
  have hr : Selector.realizes t B A 88 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 258) (rev := true) (d := 88) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 120 6 104 = [36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3499 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 258 → positive (val t A B rest) [21, 35] := by
  intro hv
  have hr : Selector.realizes t B A 88 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 258) (rev := true) (d := 88) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 120 70 40 = [21, 35] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3532 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 257 → positive (val t A B rest) [101, 149, 173] := by
  intro hv
  have hr : Selector.realizes t A B 88 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 257) (rev := false) (d := 88) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 100 95 120 84 40 = [101, 149, 173] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3632 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 259 → positive (val t A B rest) [101, 149, 173] := by
  intro hv
  have hr : Selector.realizes t A B 88 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 259) (rev := false) (d := 88) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 100 93 122 84 40 = [101, 149, 173] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3633 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 260 → positive (val t A B rest) [1, 49, 73] := by
  intro hv
  have hr : Selector.realizes t B A 88 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 260) (rev := true) (d := 88) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 93 122 84 40 = [1, 49, 73] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3704 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 261 → positive (val t A B rest) [114] := by
  intro hv
  have hr : Selector.realizes t A B 88 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 261) (rev := false) (d := 88) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 100 91 124 3 112 = [114] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3705 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 262 → positive (val t A B rest) [14] := by
  intro hv
  have hr : Selector.realizes t B A 88 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 262) (rev := true) (d := 88) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 91 124 3 112 = [14] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3714 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 261 → positive (val t A B rest) [149, 152] := by
  intro hv
  have hr : Selector.realizes t A B 88 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 261) (rev := false) (d := 88) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 100 91 124 9 84 = [149, 152] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3715 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 262 → positive (val t A B rest) [49, 52] := by
  intro hv
  have hr : Selector.realizes t B A 88 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 262) (rev := true) (d := 88) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 91 124 9 84 = [49, 52] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3837 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 264 → positive (val t A B rest) [49, 52] := by
  intro hv
  have hr : Selector.realizes t B A 88 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 264) (rev := true) (d := 88) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 89 126 9 84 = [49, 52] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3840 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 263 → positive (val t A B rest) [121, 124, 127] := by
  intro hv
  have hr : Selector.realizes t A B 88 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 263) (rev := false) (d := 88) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 100 89 126 9 70 = [121, 124, 127] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3928 (agree : Realizes G t 39666) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [249, 251, 253, 255, 257, 259, 261, 263] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 88, ∀ j ∉ Joint.decode 88, Census.bit 39666 i j = true →
      (33 : Nat).testBit i.val ≠ (33 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 88) :=
    ⟨by decide,fun i => (33 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 88).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 88 →
      (univ \ Joint.decode 88).min' (by decide) ∈ J →
      ∃ i ∈ ([39, 37, 35, 33, 7, 5, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 249) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 249) (rev := false) (d := 88) (i := 39) (by decide) rfl).mpr
      (show Selector.realizes t A B 88 39 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 251) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 251) (rev := false) (d := 88) (i := 37) (by decide) rfl).mpr
      (show Selector.realizes t A B 88 37 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 253) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 253) (rev := false) (d := 88) (i := 35) (by decide) rfl).mpr
      (show Selector.realizes t A B 88 35 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 255) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 255) (rev := false) (d := 88) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t A B 88 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 257) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 257) (rev := false) (d := 88) (i := 7) (by decide) rfl).mpr
      (show Selector.realizes t A B 88 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 259) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 259) (rev := false) (d := 88) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t A B 88 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 261) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 261) (rev := false) (d := 88) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t A B 88 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 263) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 263) (rev := false) (d := 88) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 88 1 from ⟨z,hi⟩)

theorem row3929 (agree : Realizes G t 39666) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [250, 252, 254, 256, 258, 260, 262, 264] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 88, ∀ j ∉ Joint.decode 88, Census.bit 39666 i j = true →
      (33 : Nat).testBit i.val ≠ (33 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 88) :=
    ⟨by decide,fun i => (33 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 88).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 88 →
      (univ \ Joint.decode 88).min' (by decide) ∈ J →
      ∃ i ∈ ([39, 37, 35, 33, 7, 5, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 250) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 250) (rev := true) (d := 88) (i := 39) (by decide) rfl).mpr
      (show Selector.realizes t B A 88 39 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 252) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 252) (rev := true) (d := 88) (i := 37) (by decide) rfl).mpr
      (show Selector.realizes t B A 88 37 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 254) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 254) (rev := true) (d := 88) (i := 35) (by decide) rfl).mpr
      (show Selector.realizes t B A 88 35 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 256) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 256) (rev := true) (d := 88) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t B A 88 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 258) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 258) (rev := true) (d := 88) (i := 7) (by decide) rfl).mpr
      (show Selector.realizes t B A 88 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 260) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 260) (rev := true) (d := 88) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t B A 88 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 262) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 262) (rev := true) (d := 88) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t B A 88 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 264) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 264) (rev := true) (d := 88) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 88 1 from ⟨z,hi⟩)

theorem row3930 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 265 → positive (val t A B rest) [149] := by
  intro hv
  have hr : Selector.realizes t A B 84 43 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 265) (rev := false) (d := 84) (i := 43) (by decide) rfl).mp hv
  have h : rowsFast raw 100 127 84 41 84 = [149] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3931 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 266 → positive (val t A B rest) [49] := by
  intro hv
  have hr : Selector.realizes t B A 84 43 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 266) (rev := true) (d := 84) (i := 43) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 84 41 84 = [49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3935 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 266 → positive (val t A B rest) [69] := by
  intro hv
  have hr : Selector.realizes t B A 84 43 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 266) (rev := true) (d := 84) (i := 43) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 84 33 84 = [69] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3941 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 266 → positive (val t A B rest) [21, 56] := by
  intro hv
  have hr : Selector.realizes t B A 84 43 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 266) (rev := true) (d := 84) (i := 43) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 84 41 68 = [21, 56] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4025 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 268 → positive (val t A B rest) [21] := by
  intro hv
  have hr : Selector.realizes t B A 84 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 268) (rev := true) (d := 84) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 86 41 70 = [21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4029 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 268 → positive (val t A B rest) [35] := by
  intro hv
  have hr : Selector.realizes t B A 84 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 268) (rev := true) (d := 84) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 86 40 70 = [35] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4031 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 268 → positive (val t A B rest) [36] := by
  intro hv
  have hr : Selector.realizes t B A 84 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 268) (rev := true) (d := 84) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 86 104 6 = [36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4032 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 267 → positive (val t A B rest) [149] := by
  intro hv
  have hr : Selector.realizes t A B 84 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 267) (rev := false) (d := 84) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 100 125 86 41 84 = [149] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4033 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 268 → positive (val t A B rest) [49] := by
  intro hv
  have hr : Selector.realizes t B A 84 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 268) (rev := true) (d := 84) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 86 41 84 = [49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4037 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 268 → positive (val t A B rest) [56] := by
  intro hv
  have hr : Selector.realizes t B A 84 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 268) (rev := true) (d := 84) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 86 41 68 = [56] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4045 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 268 → positive (val t A B rest) [24, 27] := by
  intro hv
  have hr : Selector.realizes t B A 84 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 268) (rev := true) (d := 84) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 86 9 70 = [24, 27] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4058 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 267 → positive (val t A B rest) [148, 155] := by
  intro hv
  have hr : Selector.realizes t A B 84 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 267) (rev := false) (d := 84) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 100 125 86 41 66 = [148, 155] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4061 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 268 → positive (val t A B rest) [22, 57] := by
  intro hv
  have hr : Selector.realizes t B A 84 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 268) (rev := true) (d := 84) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 86 41 80 = [22, 57] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4065 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 268 → positive (val t A B rest) [1, 73] := by
  intro hv
  have hr : Selector.realizes t B A 84 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 268) (rev := true) (d := 84) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 86 40 84 = [1, 73] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4166 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 269 → positive (val t A B rest) [149, 169] := by
  intro hv
  have hr : Selector.realizes t A B 84 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 269) (rev := false) (d := 84) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 100 119 92 33 84 = [149, 169] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4167 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 270 → positive (val t A B rest) [49, 69] := by
  intro hv
  have hr : Selector.realizes t B A 84 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 270) (rev := true) (d := 84) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 92 33 84 = [49, 69] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4270 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 271 → positive (val t A B rest) [149, 169] := by
  intro hv
  have hr : Selector.realizes t A B 84 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 271) (rev := false) (d := 84) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 100 117 94 33 84 = [149, 169] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4271 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 272 → positive (val t A B rest) [49, 69] := by
  intro hv
  have hr : Selector.realizes t B A 84 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 272) (rev := true) (d := 84) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 94 33 84 = [49, 69] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4355 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 274 → positive (val t A B rest) [14] := by
  intro hv
  have hr : Selector.realizes t B A 84 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 274) (rev := true) (d := 84) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 116 3 112 = [14] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4364 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 273 → positive (val t A B rest) [149, 152] := by
  intro hv
  have hr : Selector.realizes t A B 84 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 273) (rev := false) (d := 84) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 100 95 116 9 84 = [149, 152] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4365 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 274 → positive (val t A B rest) [49, 52] := by
  intro hv
  have hr : Selector.realizes t B A 84 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 274) (rev := true) (d := 84) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 116 9 84 = [49, 52] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4482 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 275 → positive (val t A B rest) [149, 152] := by
  intro hv
  have hr : Selector.realizes t A B 84 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 275) (rev := false) (d := 84) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 100 93 118 9 84 = [149, 152] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4483 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 276 → positive (val t A B rest) [49, 52] := by
  intro hv
  have hr : Selector.realizes t B A 84 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 276) (rev := true) (d := 84) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 93 118 9 84 = [49, 52] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4487 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 276 → positive (val t A B rest) [21, 24, 27] := by
  intro hv
  have hr : Selector.realizes t B A 84 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 276) (rev := true) (d := 84) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 93 118 9 70 = [21, 24, 27] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4582 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 277 → positive (val t A B rest) [136] := by
  intro hv
  have hr : Selector.realizes t A B 84 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 277) (rev := false) (d := 84) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 100 87 124 6 104 = [136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4592 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 277 → positive (val t A B rest) [121, 135] := by
  intro hv
  have hr : Selector.realizes t A B 84 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 277) (rev := false) (d := 84) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 100 87 124 70 40 = [121, 135] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4622 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 277 → positive (val t A B rest) [101, 149, 173] := by
  intro hv
  have hr : Selector.realizes t A B 84 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 277) (rev := false) (d := 84) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 100 87 124 84 40 = [101, 149, 173] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4623 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 278 → positive (val t A B rest) [1, 49, 73] := by
  intro hv
  have hr : Selector.realizes t B A 84 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 278) (rev := true) (d := 84) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 124 84 40 = [1, 49, 73] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4708 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 279 → positive (val t A B rest) [101, 149, 173] := by
  intro hv
  have hr : Selector.realizes t A B 84 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 279) (rev := false) (d := 84) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 100 85 126 84 40 = [101, 149, 173] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4709 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 280 → positive (val t A B rest) [1, 49, 73] := by
  intro hv
  have hr : Selector.realizes t B A 84 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 280) (rev := true) (d := 84) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 85 126 84 40 = [1, 49, 73] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4764 (agree : Realizes G t 39666) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [265, 267, 269, 271, 273, 275, 277, 279] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 84, ∀ j ∉ Joint.decode 84, Census.bit 39666 i j = true →
      (41 : Nat).testBit i.val ≠ (41 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 84) :=
    ⟨by decide,fun i => (41 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 84).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 84 →
      (univ \ Joint.decode 84).min' (by decide) ∈ J →
      ∃ i ∈ ([43, 41, 35, 33, 11, 9, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 265) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 265) (rev := false) (d := 84) (i := 43) (by decide) rfl).mpr
      (show Selector.realizes t A B 84 43 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 267) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 267) (rev := false) (d := 84) (i := 41) (by decide) rfl).mpr
      (show Selector.realizes t A B 84 41 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 269) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 269) (rev := false) (d := 84) (i := 35) (by decide) rfl).mpr
      (show Selector.realizes t A B 84 35 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 271) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 271) (rev := false) (d := 84) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t A B 84 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 273) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 273) (rev := false) (d := 84) (i := 11) (by decide) rfl).mpr
      (show Selector.realizes t A B 84 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 275) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 275) (rev := false) (d := 84) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t A B 84 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 277) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 277) (rev := false) (d := 84) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t A B 84 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 279) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 279) (rev := false) (d := 84) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 84 1 from ⟨z,hi⟩)

theorem row4765 (agree : Realizes G t 39666) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [266, 268, 270, 272, 274, 276, 278, 280] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 84, ∀ j ∉ Joint.decode 84, Census.bit 39666 i j = true →
      (41 : Nat).testBit i.val ≠ (41 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 84) :=
    ⟨by decide,fun i => (41 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 84).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 84 →
      (univ \ Joint.decode 84).min' (by decide) ∈ J →
      ∃ i ∈ ([43, 41, 35, 33, 11, 9, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 266) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 266) (rev := true) (d := 84) (i := 43) (by decide) rfl).mpr
      (show Selector.realizes t B A 84 43 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 268) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 268) (rev := true) (d := 84) (i := 41) (by decide) rfl).mpr
      (show Selector.realizes t B A 84 41 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 270) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 270) (rev := true) (d := 84) (i := 35) (by decide) rfl).mpr
      (show Selector.realizes t B A 84 35 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 272) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 272) (rev := true) (d := 84) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t B A 84 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 274) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 274) (rev := true) (d := 84) (i := 11) (by decide) rfl).mpr
      (show Selector.realizes t B A 84 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 276) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 276) (rev := true) (d := 84) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t B A 84 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 278) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 278) (rev := true) (d := 84) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t B A 84 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 280) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 280) (rev := true) (d := 84) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 84 1 from ⟨z,hi⟩)

theorem row5624 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 297 → positive (val t A B rest) [122, 149, 157] := by
  intro hv
  have hr : Selector.realizes t A B 81 46 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 297) (rev := false) (d := 81) (i := 46) (by decide) rfl).mp hv
  have h : rowsFast raw 100 127 81 41 80 = [122, 149, 157] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5704 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 299 → positive (val t A B rest) [122, 157] := by
  intro hv
  have hr : Selector.realizes t A B 81 42 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 299) (rev := false) (d := 81) (i := 42) (by decide) rfl).mp hv
  have h : rowsFast raw 100 123 85 41 80 = [122, 157] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5800 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 301 → positive (val t A B rest) [122, 128, 157, 165] := by
  intro hv
  have hr : Selector.realizes t A B 81 38 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 301) (rev := false) (d := 81) (i := 38) (by decide) rfl).mp hv
  have h : rowsFast raw 100 119 89 80 9 = [122, 128, 157, 165] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5904 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 303 → positive (val t A B rest) [122, 133, 157, 184] := by
  intro hv
  have hr : Selector.realizes t A B 81 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 303) (rev := false) (d := 81) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 100 115 93 33 80 = [122, 133, 157, 184] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6018 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 305 → positive (val t A B rest) [122, 133, 157, 184] := by
  intro hv
  have hr : Selector.realizes t A B 81 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 305) (rev := false) (d := 81) (i := 14) (by decide) rfl).mp hv
  have h : rowsFast raw 100 95 113 80 33 = [122, 133, 157, 184] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6110 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 307 → positive (val t A B rest) [122, 128, 157, 165] := by
  intro hv
  have hr : Selector.realizes t A B 81 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 307) (rev := false) (d := 81) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 100 91 117 9 80 = [122, 128, 157, 165] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6244 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 309 → positive (val t A B rest) [122, 157] := by
  intro hv
  have hr : Selector.realizes t A B 81 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 309) (rev := false) (d := 81) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 100 87 121 80 41 = [122, 157] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6376 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 311 → positive (val t A B rest) [122, 149, 157] := by
  intro hv
  have hr : Selector.realizes t A B 81 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 311) (rev := false) (d := 81) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 100 83 125 80 41 = [122, 149, 157] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6452 (agree : Realizes G t 39666) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [297, 299, 301, 303, 305, 307, 309, 311] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 81, ∀ j ∉ Joint.decode 81, Census.bit 39666 i j = true →
      (40 : Nat).testBit i.val ≠ (40 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 81) :=
    ⟨by decide,fun i => (40 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 81).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 81 →
      (univ \ Joint.decode 81).min' (by decide) ∈ J →
      ∃ i ∈ ([46, 42, 38, 34, 14, 10, 6, 2] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 297) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 297) (rev := false) (d := 81) (i := 46) (by decide) rfl).mpr
      (show Selector.realizes t A B 81 46 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 299) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 299) (rev := false) (d := 81) (i := 42) (by decide) rfl).mpr
      (show Selector.realizes t A B 81 42 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 301) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 301) (rev := false) (d := 81) (i := 38) (by decide) rfl).mpr
      (show Selector.realizes t A B 81 38 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 303) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 303) (rev := false) (d := 81) (i := 34) (by decide) rfl).mpr
      (show Selector.realizes t A B 81 34 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 305) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 305) (rev := false) (d := 81) (i := 14) (by decide) rfl).mpr
      (show Selector.realizes t A B 81 14 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 307) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 307) (rev := false) (d := 81) (i := 10) (by decide) rfl).mpr
      (show Selector.realizes t A B 81 10 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 309) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 309) (rev := false) (d := 81) (i := 6) (by decide) rfl).mpr
      (show Selector.realizes t A B 81 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 311) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 311) (rev := false) (d := 81) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t A B 81 2 from ⟨z,hi⟩)

theorem row6454 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 313 → positive (val t A B rest) [121, 149, 156] := by
  intro hv
  have hr : Selector.realizes t A B 76 51 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 313) (rev := false) (d := 76) (i := 51) (by decide) rfl).mp hv
  have h : rowsFast raw 100 127 76 41 68 = [121, 149, 156] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6455 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 314 → positive (val t A B rest) [21, 49, 56] := by
  intro hv
  have hr : Selector.realizes t B A 76 51 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 314) (rev := true) (d := 76) (i := 51) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 76 41 68 = [21, 49, 56] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6538 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 315 → positive (val t A B rest) [121] := by
  intro hv
  have hr : Selector.realizes t A B 76 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 315) (rev := false) (d := 76) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 100 125 78 41 70 = [121] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6539 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 316 → positive (val t A B rest) [21] := by
  intro hv
  have hr : Selector.realizes t B A 76 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 316) (rev := true) (d := 76) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 78 41 70 = [21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6540 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 315 → positive (val t A B rest) [131] := by
  intro hv
  have hr : Selector.realizes t A B 76 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 315) (rev := false) (d := 76) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 100 125 78 33 70 = [131] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6542 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 315 → positive (val t A B rest) [135] := by
  intro hv
  have hr : Selector.realizes t A B 76 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 315) (rev := false) (d := 76) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 100 125 78 40 70 = [135] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6543 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 316 → positive (val t A B rest) [35] := by
  intro hv
  have hr : Selector.realizes t B A 76 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 316) (rev := true) (d := 76) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 78 40 70 = [35] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6544 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 315 → positive (val t A B rest) [136] := by
  intro hv
  have hr : Selector.realizes t A B 76 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 315) (rev := false) (d := 76) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 100 125 78 104 6 = [136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6548 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 315 → positive (val t A B rest) [124, 127] := by
  intro hv
  have hr : Selector.realizes t A B 76 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 315) (rev := false) (d := 76) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 100 125 78 9 70 = [124, 127] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6549 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 316 → positive (val t A B rest) [24, 27] := by
  intro hv
  have hr : Selector.realizes t B A 76 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 316) (rev := true) (d := 76) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 78 9 70 = [24, 27] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6563 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 316 → positive (val t A B rest) [49, 56] := by
  intro hv
  have hr : Selector.realizes t B A 76 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 316) (rev := true) (d := 76) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 78 41 68 = [49, 56] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6638 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 317 → positive (val t A B rest) [149] := by
  intro hv
  have hr : Selector.realizes t A B 76 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 317) (rev := false) (d := 76) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 100 111 92 41 84 = [149] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6639 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 318 → positive (val t A B rest) [49] := by
  intro hv
  have hr : Selector.realizes t B A 76 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 318) (rev := true) (d := 76) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 92 41 84 = [49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6646 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 317 → positive (val t A B rest) [148, 150] := by
  intro hv
  have hr : Selector.realizes t A B 76 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 317) (rev := false) (d := 76) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 100 111 92 41 20 = [148, 150] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6647 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 318 → positive (val t A B rest) [48, 50] := by
  intro hv
  have hr : Selector.realizes t B A 76 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 318) (rev := true) (d := 76) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 92 41 20 = [48, 50] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6649 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 318 → positive (val t A B rest) [21, 56] := by
  intro hv
  have hr : Selector.realizes t B A 76 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 318) (rev := true) (d := 76) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 92 41 68 = [21, 56] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6650 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 317 → positive (val t A B rest) [122, 157] := by
  intro hv
  have hr : Selector.realizes t A B 76 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 317) (rev := false) (d := 76) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 100 111 92 41 80 = [122, 157] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6653 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 318 → positive (val t A B rest) [1, 73] := by
  intro hv
  have hr : Selector.realizes t B A 76 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 318) (rev := true) (d := 76) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 92 40 84 = [1, 73] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6748 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 319 → positive (val t A B rest) [121] := by
  intro hv
  have hr : Selector.realizes t A B 76 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 319) (rev := false) (d := 76) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 100 109 94 41 70 = [121] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6749 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 320 → positive (val t A B rest) [21] := by
  intro hv
  have hr : Selector.realizes t B A 76 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 320) (rev := true) (d := 76) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 94 41 70 = [21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6752 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 319 → positive (val t A B rest) [135] := by
  intro hv
  have hr : Selector.realizes t A B 76 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 319) (rev := false) (d := 76) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 100 109 94 40 70 = [135] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6753 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 320 → positive (val t A B rest) [35] := by
  intro hv
  have hr : Selector.realizes t B A 76 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 320) (rev := true) (d := 76) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 94 40 70 = [35] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6754 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 319 → positive (val t A B rest) [136] := by
  intro hv
  have hr : Selector.realizes t A B 76 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 319) (rev := false) (d := 76) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 100 109 94 104 6 = [136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6756 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 319 → positive (val t A B rest) [149] := by
  intro hv
  have hr : Selector.realizes t A B 76 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 319) (rev := false) (d := 76) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 100 109 94 41 84 = [149] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6757 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 320 → positive (val t A B rest) [49] := by
  intro hv
  have hr : Selector.realizes t B A 76 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 320) (rev := true) (d := 76) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 94 41 84 = [49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6761 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 320 → positive (val t A B rest) [56] := by
  intro hv
  have hr : Selector.realizes t B A 76 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 320) (rev := true) (d := 76) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 94 41 68 = [56] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6768 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 319 → positive (val t A B rest) [124, 127] := by
  intro hv
  have hr : Selector.realizes t A B 76 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 319) (rev := false) (d := 76) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 100 109 94 9 70 = [124, 127] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6769 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 320 → positive (val t A B rest) [24, 27] := by
  intro hv
  have hr : Selector.realizes t B A 76 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 320) (rev := true) (d := 76) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 94 9 70 = [24, 27] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6776 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 319 → positive (val t A B rest) [122, 157] := by
  intro hv
  have hr : Selector.realizes t A B 76 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 319) (rev := false) (d := 76) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 100 109 94 41 80 = [122, 157] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6781 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 320 → positive (val t A B rest) [1, 73] := by
  intro hv
  have hr : Selector.realizes t B A 76 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 320) (rev := true) (d := 76) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 94 40 84 = [1, 73] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6868 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 321 → positive (val t A B rest) [136] := by
  intro hv
  have hr : Selector.realizes t A B 76 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 321) (rev := false) (d := 76) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 100 95 108 6 104 = [136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6869 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 322 → positive (val t A B rest) [36] := by
  intro hv
  have hr : Selector.realizes t B A 76 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 322) (rev := true) (d := 76) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 108 6 104 = [36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6872 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 321 → positive (val t A B rest) [121, 135] := by
  intro hv
  have hr : Selector.realizes t A B 76 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 321) (rev := false) (d := 76) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 100 95 108 70 40 = [121, 135] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6873 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 322 → positive (val t A B rest) [21, 35] := by
  intro hv
  have hr : Selector.realizes t B A 76 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 322) (rev := true) (d := 76) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 108 70 40 = [21, 35] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6886 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 321 → positive (val t A B rest) [101, 149, 173] := by
  intro hv
  have hr : Selector.realizes t A B 76 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 321) (rev := false) (d := 76) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 100 95 108 84 40 = [101, 149, 173] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6887 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 322 → positive (val t A B rest) [1, 49, 73] := by
  intro hv
  have hr : Selector.realizes t B A 76 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 322) (rev := true) (d := 76) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 108 84 40 = [1, 49, 73] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6968 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 323 → positive (val t A B rest) [121, 124, 127] := by
  intro hv
  have hr : Selector.realizes t A B 76 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 323) (rev := false) (d := 76) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 100 93 110 9 70 = [121, 124, 127] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6969 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 324 → positive (val t A B rest) [21, 24, 27] := by
  intro hv
  have hr : Selector.realizes t B A 76 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 324) (rev := true) (d := 76) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 93 110 9 70 = [21, 24, 27] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6970 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 323 → positive (val t A B rest) [101, 149, 173] := by
  intro hv
  have hr : Selector.realizes t A B 76 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 323) (rev := false) (d := 76) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 100 93 110 84 40 = [101, 149, 173] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6971 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 324 → positive (val t A B rest) [1, 49, 73] := by
  intro hv
  have hr : Selector.realizes t B A 76 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 324) (rev := true) (d := 76) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 93 110 84 40 = [1, 49, 73] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7049 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 326 → positive (val t A B rest) [14] := by
  intro hv
  have hr : Selector.realizes t B A 76 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 326) (rev := true) (d := 76) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 124 3 112 = [14] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7050 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 325 → positive (val t A B rest) [136] := by
  intro hv
  have hr : Selector.realizes t A B 76 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 325) (rev := false) (d := 76) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 100 79 124 6 104 = [136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7051 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 326 → positive (val t A B rest) [36] := by
  intro hv
  have hr : Selector.realizes t B A 76 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 326) (rev := true) (d := 76) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 124 6 104 = [36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7060 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 325 → positive (val t A B rest) [121, 135] := by
  intro hv
  have hr : Selector.realizes t A B 76 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 325) (rev := false) (d := 76) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 100 79 124 70 40 = [121, 135] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7061 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 326 → positive (val t A B rest) [21, 35] := by
  intro hv
  have hr : Selector.realizes t B A 76 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 326) (rev := true) (d := 76) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 124 70 40 = [21, 35] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7069 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 326 → positive (val t A B rest) [49, 52] := by
  intro hv
  have hr : Selector.realizes t B A 76 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 326) (rev := true) (d := 76) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 124 9 84 = [49, 52] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7200 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 327 → positive (val t A B rest) [149, 152] := by
  intro hv
  have hr : Selector.realizes t A B 76 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 327) (rev := false) (d := 76) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 100 77 126 9 84 = [149, 152] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7201 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 328 → positive (val t A B rest) [49, 52] := by
  intro hv
  have hr : Selector.realizes t B A 76 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 328) (rev := true) (d := 76) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 77 126 9 84 = [49, 52] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7204 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 327 → positive (val t A B rest) [121, 124, 127] := by
  intro hv
  have hr : Selector.realizes t A B 76 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 327) (rev := false) (d := 76) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 100 77 126 9 70 = [121, 124, 127] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7205 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 328 → positive (val t A B rest) [21, 24, 27] := by
  intro hv
  have hr : Selector.realizes t B A 76 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 328) (rev := true) (d := 76) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 77 126 9 70 = [21, 24, 27] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7294 (agree : Realizes G t 39666) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [313, 315, 317, 319, 321, 323, 325, 327] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 76, ∀ j ∉ Joint.decode 76, Census.bit 39666 i j = true →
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
  · refine positive_of_mem (i := 313) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 313) (rev := false) (d := 76) (i := 51) (by decide) rfl).mpr
      (show Selector.realizes t A B 76 51 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 315) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 315) (rev := false) (d := 76) (i := 49) (by decide) rfl).mpr
      (show Selector.realizes t A B 76 49 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 317) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 317) (rev := false) (d := 76) (i := 35) (by decide) rfl).mpr
      (show Selector.realizes t A B 76 35 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 319) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 319) (rev := false) (d := 76) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t A B 76 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 321) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 321) (rev := false) (d := 76) (i := 19) (by decide) rfl).mpr
      (show Selector.realizes t A B 76 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 323) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 323) (rev := false) (d := 76) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t A B 76 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 325) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 325) (rev := false) (d := 76) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t A B 76 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 327) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 327) (rev := false) (d := 76) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 76 1 from ⟨z,hi⟩)

theorem row7295 (agree : Realizes G t 39666) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [314, 316, 318, 320, 322, 324, 326, 328] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 76, ∀ j ∉ Joint.decode 76, Census.bit 39666 i j = true →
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
  · refine positive_of_mem (i := 314) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 314) (rev := true) (d := 76) (i := 51) (by decide) rfl).mpr
      (show Selector.realizes t B A 76 51 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 316) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 316) (rev := true) (d := 76) (i := 49) (by decide) rfl).mpr
      (show Selector.realizes t B A 76 49 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 318) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 318) (rev := true) (d := 76) (i := 35) (by decide) rfl).mpr
      (show Selector.realizes t B A 76 35 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 320) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 320) (rev := true) (d := 76) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t B A 76 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 322) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 322) (rev := true) (d := 76) (i := 19) (by decide) rfl).mpr
      (show Selector.realizes t B A 76 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 324) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 324) (rev := true) (d := 76) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t B A 76 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 326) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 326) (rev := true) (d := 76) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t B A 76 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 328) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 328) (rev := true) (d := 76) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 76 1 from ⟨z,hi⟩)

theorem row7296 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 329 → positive (val t A B rest) [121, 148, 155] := by
  intro hv
  have hr : Selector.realizes t A B 74 53 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 329) (rev := false) (d := 74) (i := 53) (by decide) rfl).mp hv
  have h : rowsFast raw 100 127 74 41 66 = [121, 148, 155] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7297 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 330 → positive (val t A B rest) [21, 48, 55] := by
  intro hv
  have hr : Selector.realizes t B A 74 53 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 330) (rev := true) (d := 74) (i := 53) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 74 41 66 = [21, 48, 55] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7376 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 331 → positive (val t A B rest) [121] := by
  intro hv
  have hr : Selector.realizes t A B 74 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 331) (rev := false) (d := 74) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 100 123 78 41 70 = [121] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7380 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 331 → positive (val t A B rest) [135] := by
  intro hv
  have hr : Selector.realizes t A B 74 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 331) (rev := false) (d := 74) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 100 123 78 40 70 = [135] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7381 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 332 → positive (val t A B rest) [35] := by
  intro hv
  have hr : Selector.realizes t B A 74 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 332) (rev := true) (d := 74) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 78 40 70 = [35] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7385 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 332 → positive (val t A B rest) [22, 23] := by
  intro hv
  have hr : Selector.realizes t B A 74 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 332) (rev := true) (d := 74) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 78 41 6 = [22, 23] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7386 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 331 → positive (val t A B rest) [124, 127] := by
  intro hv
  have hr : Selector.realizes t A B 74 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 331) (rev := false) (d := 74) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 100 123 78 9 70 = [124, 127] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7387 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 332 → positive (val t A B rest) [24, 27] := by
  intro hv
  have hr : Selector.realizes t B A 74 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 332) (rev := true) (d := 74) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 78 9 70 = [24, 27] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7398 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 331 → positive (val t A B rest) [148, 155] := by
  intro hv
  have hr : Selector.realizes t A B 74 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 331) (rev := false) (d := 74) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 100 123 78 41 66 = [148, 155] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7476 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 333 → positive (val t A B rest) [121, 148, 155] := by
  intro hv
  have hr : Selector.realizes t A B 74 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 333) (rev := false) (d := 74) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 100 111 90 41 66 = [121, 148, 155] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7477 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 334 → positive (val t A B rest) [21, 48, 55] := by
  intro hv
  have hr : Selector.realizes t B A 74 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 334) (rev := true) (d := 74) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 90 41 66 = [21, 48, 55] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7478 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 333 → positive (val t A B rest) [122, 149, 157] := by
  intro hv
  have hr : Selector.realizes t A B 74 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 333) (rev := false) (d := 74) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 100 111 90 41 80 = [122, 149, 157] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7479 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 334 → positive (val t A B rest) [22, 49, 57] := by
  intro hv
  have hr : Selector.realizes t B A 74 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 334) (rev := true) (d := 74) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 90 41 80 = [22, 49, 57] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7552 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 335 → positive (val t A B rest) [121] := by
  intro hv
  have hr : Selector.realizes t A B 74 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 335) (rev := false) (d := 74) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 100 107 94 41 70 = [121] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7556 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 335 → positive (val t A B rest) [135] := by
  intro hv
  have hr : Selector.realizes t A B 74 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 335) (rev := false) (d := 74) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 100 107 94 40 70 = [135] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7557 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 336 → positive (val t A B rest) [35] := by
  intro hv
  have hr : Selector.realizes t B A 74 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 336) (rev := true) (d := 74) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 94 40 70 = [35] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7560 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 335 → positive (val t A B rest) [149] := by
  intro hv
  have hr : Selector.realizes t A B 74 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 335) (rev := false) (d := 74) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 100 107 94 41 84 = [149] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7561 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 336 → positive (val t A B rest) [49] := by
  intro hv
  have hr : Selector.realizes t B A 74 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 336) (rev := true) (d := 74) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 94 41 84 = [49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7573 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 336 → positive (val t A B rest) [22, 23] := by
  intro hv
  have hr : Selector.realizes t B A 74 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 336) (rev := true) (d := 74) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 94 41 6 = [22, 23] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7580 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 335 → positive (val t A B rest) [148, 155] := by
  intro hv
  have hr : Selector.realizes t A B 74 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 335) (rev := false) (d := 74) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 100 107 94 41 66 = [148, 155] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7582 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 335 → positive (val t A B rest) [122, 157] := by
  intro hv
  have hr : Selector.realizes t A B 74 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 335) (rev := false) (d := 74) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 100 107 94 41 80 = [122, 157] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7702 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 337 → positive (val t A B rest) [136] := by
  intro hv
  have hr : Selector.realizes t A B 74 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 337) (rev := false) (d := 74) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 100 95 106 6 104 = [136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7703 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 338 → positive (val t A B rest) [36] := by
  intro hv
  have hr : Selector.realizes t B A 74 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 338) (rev := true) (d := 74) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 106 6 104 = [36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7706 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 337 → positive (val t A B rest) [121, 135] := by
  intro hv
  have hr : Selector.realizes t A B 74 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 337) (rev := false) (d := 74) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 100 95 106 70 40 = [121, 135] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7707 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 338 → positive (val t A B rest) [21, 35] := by
  intro hv
  have hr : Selector.realizes t B A 74 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 338) (rev := true) (d := 74) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 106 70 40 = [21, 35] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7804 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 339 → positive (val t A B rest) [121, 124, 127] := by
  intro hv
  have hr : Selector.realizes t A B 74 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 339) (rev := false) (d := 74) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 100 91 110 9 70 = [121, 124, 127] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7805 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 340 → positive (val t A B rest) [21, 24, 27] := by
  intro hv
  have hr : Selector.realizes t B A 74 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 340) (rev := true) (d := 74) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 91 110 9 70 = [21, 24, 27] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7884 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 341 → positive (val t A B rest) [136] := by
  intro hv
  have hr : Selector.realizes t A B 74 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 341) (rev := false) (d := 74) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 100 79 122 6 104 = [136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7885 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 342 → positive (val t A B rest) [36] := by
  intro hv
  have hr : Selector.realizes t B A 74 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 342) (rev := true) (d := 74) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 122 6 104 = [36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7890 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 341 → positive (val t A B rest) [121, 135] := by
  intro hv
  have hr : Selector.realizes t A B 74 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 341) (rev := false) (d := 74) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 100 79 122 70 40 = [121, 135] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7891 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 342 → positive (val t A B rest) [21, 35] := by
  intro hv
  have hr : Selector.realizes t B A 74 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 342) (rev := true) (d := 74) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 122 70 40 = [21, 35] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8015 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 344 → positive (val t A B rest) [49, 52] := by
  intro hv
  have hr : Selector.realizes t B A 74 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 344) (rev := true) (d := 74) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 75 126 9 84 = [49, 52] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8026 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 343 → positive (val t A B rest) [121, 124, 127] := by
  intro hv
  have hr : Selector.realizes t A B 74 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 343) (rev := false) (d := 74) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 100 75 126 9 70 = [121, 124, 127] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8027 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 344 → positive (val t A B rest) [21, 24, 27] := by
  intro hv
  have hr : Selector.realizes t B A 74 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 344) (rev := true) (d := 74) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 75 126 9 70 = [21, 24, 27] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8144 (agree : Realizes G t 39666) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [329, 331, 333, 335, 337, 339, 341, 343] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 74, ∀ j ∉ Joint.decode 74, Census.bit 39666 i j = true →
      (33 : Nat).testBit i.val ≠ (33 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 74) :=
    ⟨by decide,fun i => (33 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 74).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 74 →
      (univ \ Joint.decode 74).min' (by decide) ∈ J →
      ∃ i ∈ ([53, 49, 37, 33, 21, 17, 5, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 329) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 329) (rev := false) (d := 74) (i := 53) (by decide) rfl).mpr
      (show Selector.realizes t A B 74 53 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 331) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 331) (rev := false) (d := 74) (i := 49) (by decide) rfl).mpr
      (show Selector.realizes t A B 74 49 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 333) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 333) (rev := false) (d := 74) (i := 37) (by decide) rfl).mpr
      (show Selector.realizes t A B 74 37 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 335) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 335) (rev := false) (d := 74) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t A B 74 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 337) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 337) (rev := false) (d := 74) (i := 21) (by decide) rfl).mpr
      (show Selector.realizes t A B 74 21 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 339) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 339) (rev := false) (d := 74) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t A B 74 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 341) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 341) (rev := false) (d := 74) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t A B 74 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 343) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 343) (rev := false) (d := 74) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 74 1 from ⟨z,hi⟩)

theorem row8145 (agree : Realizes G t 39666) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [330, 332, 334, 336, 338, 340, 342, 344] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 74, ∀ j ∉ Joint.decode 74, Census.bit 39666 i j = true →
      (33 : Nat).testBit i.val ≠ (33 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 74) :=
    ⟨by decide,fun i => (33 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 74).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 74 →
      (univ \ Joint.decode 74).min' (by decide) ∈ J →
      ∃ i ∈ ([53, 49, 37, 33, 21, 17, 5, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 330) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 330) (rev := true) (d := 74) (i := 53) (by decide) rfl).mpr
      (show Selector.realizes t B A 74 53 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 332) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 332) (rev := true) (d := 74) (i := 49) (by decide) rfl).mpr
      (show Selector.realizes t B A 74 49 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 334) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 334) (rev := true) (d := 74) (i := 37) (by decide) rfl).mpr
      (show Selector.realizes t B A 74 37 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 336) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 336) (rev := true) (d := 74) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t B A 74 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 338) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 338) (rev := true) (d := 74) (i := 21) (by decide) rfl).mpr
      (show Selector.realizes t B A 74 21 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 340) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 340) (rev := true) (d := 74) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t B A 74 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 342) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 342) (rev := true) (d := 74) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t B A 74 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 344) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 344) (rev := true) (d := 74) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 74 1 from ⟨z,hi⟩)

theorem row8146 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 345 → positive (val t A B rest) [149, 152] := by
  intro hv
  have hr : Selector.realizes t A B 73 54 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 345) (rev := false) (d := 73) (i := 54) (by decide) rfl).mp hv
  have h : rowsFast raw 100 127 73 84 9 = [149, 152] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8150 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 345 → positive (val t A B rest) [121, 124, 127] := by
  intro hv
  have hr : Selector.realizes t A B 73 54 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 345) (rev := false) (d := 73) (i := 54) (by decide) rfl).mp hv
  have h : rowsFast raw 100 127 73 70 9 = [121, 124, 127] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8151 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 346 → positive (val t A B rest) [21, 24, 27] := by
  intro hv
  have hr : Selector.realizes t B A 73 54 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 346) (rev := true) (d := 73) (i := 54) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 73 70 9 = [21, 24, 27] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8238 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 347 → positive (val t A B rest) [121, 149, 156] := by
  intro hv
  have hr : Selector.realizes t A B 73 50 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 347) (rev := false) (d := 73) (i := 50) (by decide) rfl).mp hv
  have h : rowsFast raw 100 123 77 41 68 = [121, 149, 156] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8239 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 348 → positive (val t A B rest) [21, 49, 56] := by
  intro hv
  have hr : Selector.realizes t B A 73 50 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 348) (rev := true) (d := 73) (i := 50) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 77 41 68 = [21, 49, 56] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8322 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 349 → positive (val t A B rest) [121, 124, 127] := by
  intro hv
  have hr : Selector.realizes t A B 73 38 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 349) (rev := false) (d := 73) (i := 38) (by decide) rfl).mp hv
  have h : rowsFast raw 100 111 89 70 9 = [121, 124, 127] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8324 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 349 → positive (val t A B rest) [122, 149, 157] := by
  intro hv
  have hr : Selector.realizes t A B 73 38 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 349) (rev := false) (d := 73) (i := 38) (by decide) rfl).mp hv
  have h : rowsFast raw 100 111 89 41 80 = [122, 149, 157] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8325 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 350 → positive (val t A B rest) [22, 49, 57] := by
  intro hv
  have hr : Selector.realizes t B A 73 38 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 350) (rev := true) (d := 73) (i := 38) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 89 41 80 = [22, 49, 57] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8414 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 351 → positive (val t A B rest) [149] := by
  intro hv
  have hr : Selector.realizes t A B 73 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 351) (rev := false) (d := 73) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 100 107 93 41 84 = [149] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8415 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 352 → positive (val t A B rest) [49] := by
  intro hv
  have hr : Selector.realizes t B A 73 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 352) (rev := true) (d := 73) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 93 41 84 = [49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8416 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 351 → positive (val t A B rest) [152] := by
  intro hv
  have hr : Selector.realizes t A B 73 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 351) (rev := false) (d := 73) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 100 107 93 9 84 = [152] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8522 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 353 → positive (val t A B rest) [121] := by
  intro hv
  have hr : Selector.realizes t A B 73 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 353) (rev := false) (d := 73) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 100 95 105 70 41 = [121] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8530 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 353 → positive (val t A B rest) [149] := by
  intro hv
  have hr : Selector.realizes t A B 73 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 353) (rev := false) (d := 73) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 100 95 105 84 41 = [149] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8531 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 354 → positive (val t A B rest) [49] := by
  intro hv
  have hr : Selector.realizes t B A 73 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 354) (rev := true) (d := 73) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 105 84 41 = [49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8532 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 353 → positive (val t A B rest) [152] := by
  intro hv
  have hr : Selector.realizes t A B 73 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 353) (rev := false) (d := 73) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 100 95 105 84 9 = [152] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8664 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 355 → positive (val t A B rest) [121, 148, 155] := by
  intro hv
  have hr : Selector.realizes t A B 73 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 355) (rev := false) (d := 73) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 100 91 109 66 41 = [121, 148, 155] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8666 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 355 → positive (val t A B rest) [122, 149, 157] := by
  intro hv
  have hr : Selector.realizes t A B 73 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 355) (rev := false) (d := 73) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 100 91 109 80 41 = [122, 149, 157] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8667 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 356 → positive (val t A B rest) [22, 49, 57] := by
  intro hv
  have hr : Selector.realizes t B A 73 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 356) (rev := true) (d := 73) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 91 109 80 41 = [22, 49, 57] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8740 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 357 → positive (val t A B rest) [114] := by
  intro hv
  have hr : Selector.realizes t A B 73 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 357) (rev := false) (d := 73) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 100 79 121 3 112 = [114] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8742 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 357 → positive (val t A B rest) [121] := by
  intro hv
  have hr : Selector.realizes t A B 73 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 357) (rev := false) (d := 73) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 100 79 121 70 41 = [121] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8743 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 358 → positive (val t A B rest) [21] := by
  intro hv
  have hr : Selector.realizes t B A 73 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 358) (rev := true) (d := 73) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 121 70 41 = [21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8748 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 357 → positive (val t A B rest) [136] := by
  intro hv
  have hr : Selector.realizes t A B 73 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 357) (rev := false) (d := 73) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 100 79 121 6 104 = [136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8880 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 359 → positive (val t A B rest) [114] := by
  intro hv
  have hr : Selector.realizes t A B 73 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 359) (rev := false) (d := 73) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 100 75 125 3 112 = [114] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8890 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 359 → positive (val t A B rest) [149, 152] := by
  intro hv
  have hr : Selector.realizes t A B 73 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 359) (rev := false) (d := 73) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 100 75 125 9 84 = [149, 152] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8902 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 359 → positive (val t A B rest) [121, 148, 155] := by
  intro hv
  have hr : Selector.realizes t A B 73 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 359) (rev := false) (d := 73) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 100 75 125 66 41 = [121, 148, 155] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8903 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 360 → positive (val t A B rest) [21, 48, 55] := by
  intro hv
  have hr : Selector.realizes t B A 73 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 360) (rev := true) (d := 73) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 75 125 66 41 = [21, 48, 55] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9012 (agree : Realizes G t 39666) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [345, 347, 349, 351, 353, 355, 357, 359] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 73, ∀ j ∉ Joint.decode 73, Census.bit 39666 i j = true →
      (48 : Nat).testBit i.val ≠ (48 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 73) :=
    ⟨by decide,fun i => (48 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 73).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 73 →
      (univ \ Joint.decode 73).min' (by decide) ∈ J →
      ∃ i ∈ ([54, 50, 38, 34, 22, 18, 6, 2] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 345) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 345) (rev := false) (d := 73) (i := 54) (by decide) rfl).mpr
      (show Selector.realizes t A B 73 54 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 347) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 347) (rev := false) (d := 73) (i := 50) (by decide) rfl).mpr
      (show Selector.realizes t A B 73 50 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 349) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 349) (rev := false) (d := 73) (i := 38) (by decide) rfl).mpr
      (show Selector.realizes t A B 73 38 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 351) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 351) (rev := false) (d := 73) (i := 34) (by decide) rfl).mpr
      (show Selector.realizes t A B 73 34 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 353) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 353) (rev := false) (d := 73) (i := 22) (by decide) rfl).mpr
      (show Selector.realizes t A B 73 22 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 355) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 355) (rev := false) (d := 73) (i := 18) (by decide) rfl).mpr
      (show Selector.realizes t A B 73 18 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 357) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 357) (rev := false) (d := 73) (i := 6) (by decide) rfl).mpr
      (show Selector.realizes t A B 73 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 359) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 359) (rev := false) (d := 73) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t A B 73 2 from ⟨z,hi⟩)

theorem row9013 (agree : Realizes G t 39666) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [346, 348, 350, 352, 354, 356, 358, 360] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 73, ∀ j ∉ Joint.decode 73, Census.bit 39666 i j = true →
      (48 : Nat).testBit i.val ≠ (48 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 73) :=
    ⟨by decide,fun i => (48 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 73).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 73 →
      (univ \ Joint.decode 73).min' (by decide) ∈ J →
      ∃ i ∈ ([54, 50, 38, 34, 22, 18, 6, 2] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 346) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 346) (rev := true) (d := 73) (i := 54) (by decide) rfl).mpr
      (show Selector.realizes t B A 73 54 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 348) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 348) (rev := true) (d := 73) (i := 50) (by decide) rfl).mpr
      (show Selector.realizes t B A 73 50 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 350) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 350) (rev := true) (d := 73) (i := 38) (by decide) rfl).mpr
      (show Selector.realizes t B A 73 38 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 352) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 352) (rev := true) (d := 73) (i := 34) (by decide) rfl).mpr
      (show Selector.realizes t B A 73 34 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 354) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 354) (rev := true) (d := 73) (i := 22) (by decide) rfl).mpr
      (show Selector.realizes t B A 73 22 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 356) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 356) (rev := true) (d := 73) (i := 18) (by decide) rfl).mpr
      (show Selector.realizes t B A 73 18 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 358) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 358) (rev := true) (d := 73) (i := 6) (by decide) rfl).mpr
      (show Selector.realizes t B A 73 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 360) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 360) (rev := true) (d := 73) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t B A 73 2 from ⟨z,hi⟩)

theorem row9014 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 361 → positive (val t A B rest) [121] := by
  intro hv
  have hr : Selector.realizes t A B 70 57 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 361) (rev := false) (d := 70) (i := 57) (by decide) rfl).mp hv
  have h : rowsFast raw 100 127 70 41 70 = [121] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9015 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 362 → positive (val t A B rest) [21] := by
  intro hv
  have hr : Selector.realizes t B A 70 57 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 362) (rev := true) (d := 70) (i := 57) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 70 41 70 = [21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9017 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 362 → positive (val t A B rest) [31] := by
  intro hv
  have hr : Selector.realizes t B A 70 57 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 362) (rev := true) (d := 70) (i := 57) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 70 33 70 = [31] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9106 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 363 → positive (val t A B rest) [121, 131] := by
  intro hv
  have hr : Selector.realizes t A B 70 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 363) (rev := false) (d := 70) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 100 119 78 33 70 = [121, 131] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9107 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 364 → positive (val t A B rest) [21, 31] := by
  intro hv
  have hr : Selector.realizes t B A 70 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 364) (rev := true) (d := 70) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 78 33 70 = [21, 31] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9198 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 365 → positive (val t A B rest) [121] := by
  intro hv
  have hr : Selector.realizes t A B 70 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 365) (rev := false) (d := 70) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 100 111 86 41 70 = [121] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9199 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 366 → positive (val t A B rest) [21] := by
  intro hv
  have hr : Selector.realizes t B A 70 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 366) (rev := true) (d := 70) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 86 41 70 = [21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9201 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 366 → positive (val t A B rest) [31] := by
  intro hv
  have hr : Selector.realizes t B A 70 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 366) (rev := true) (d := 70) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 86 33 70 = [31] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9202 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 365 → positive (val t A B rest) [135] := by
  intro hv
  have hr : Selector.realizes t A B 70 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 365) (rev := false) (d := 70) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 100 111 86 40 70 = [135] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9204 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 365 → positive (val t A B rest) [136] := by
  intro hv
  have hr : Selector.realizes t A B 70 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 365) (rev := false) (d := 70) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 100 111 86 104 6 = [136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9206 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 365 → positive (val t A B rest) [149] := by
  intro hv
  have hr : Selector.realizes t A B 70 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 365) (rev := false) (d := 70) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 100 111 86 41 84 = [149] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9208 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 365 → positive (val t A B rest) [152] := by
  intro hv
  have hr : Selector.realizes t A B 70 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 365) (rev := false) (d := 70) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 100 111 86 9 84 = [152] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9212 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 365 → positive (val t A B rest) [169] := by
  intro hv
  have hr : Selector.realizes t A B 70 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 365) (rev := false) (d := 70) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 100 111 86 33 84 = [169] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9346 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 367 → positive (val t A B rest) [121, 131] := by
  intro hv
  have hr : Selector.realizes t A B 70 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 367) (rev := false) (d := 70) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 100 103 94 33 70 = [121, 131] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9347 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 368 → positive (val t A B rest) [21, 31] := by
  intro hv
  have hr : Selector.realizes t B A 70 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 368) (rev := true) (d := 70) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 103 94 33 70 = [21, 31] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9448 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 369 → positive (val t A B rest) [121, 124, 127] := by
  intro hv
  have hr : Selector.realizes t A B 70 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 369) (rev := false) (d := 70) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 100 95 102 9 70 = [121, 124, 127] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9449 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 370 → positive (val t A B rest) [21, 24, 27] := by
  intro hv
  have hr : Selector.realizes t B A 70 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 370) (rev := true) (d := 70) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 102 9 70 = [21, 24, 27] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9540 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 371 → positive (val t A B rest) [121, 135] := by
  intro hv
  have hr : Selector.realizes t A B 70 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 371) (rev := false) (d := 70) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 100 87 110 70 40 = [121, 135] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9541 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 372 → positive (val t A B rest) [21, 35] := by
  intro hv
  have hr : Selector.realizes t B A 70 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 372) (rev := true) (d := 70) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 110 70 40 = [21, 35] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9654 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 373 → positive (val t A B rest) [121, 124, 127] := by
  intro hv
  have hr : Selector.realizes t A B 70 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 373) (rev := false) (d := 70) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 100 79 118 9 70 = [121, 124, 127] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9655 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 374 → positive (val t A B rest) [21, 24, 27] := by
  intro hv
  have hr : Selector.realizes t B A 70 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 374) (rev := true) (d := 70) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 118 9 70 = [21, 24, 27] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9782 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 375 → positive (val t A B rest) [121, 135] := by
  intro hv
  have hr : Selector.realizes t A B 70 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 375) (rev := false) (d := 70) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 100 71 126 70 40 = [121, 135] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9783 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 376 → positive (val t A B rest) [21, 35] := by
  intro hv
  have hr : Selector.realizes t B A 70 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 376) (rev := true) (d := 70) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 71 126 70 40 = [21, 35] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9870 (agree : Realizes G t 39666) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [361, 363, 365, 367, 369, 371, 373, 375] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 70, ∀ j ∉ Joint.decode 70, Census.bit 39666 i j = true →
      (48 : Nat).testBit i.val ≠ (48 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 70) :=
    ⟨by decide,fun i => (48 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 70).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 70 →
      (univ \ Joint.decode 70).min' (by decide) ∈ J →
      ∃ i ∈ ([57, 49, 41, 33, 25, 17, 9, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 361) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 361) (rev := false) (d := 70) (i := 57) (by decide) rfl).mpr
      (show Selector.realizes t A B 70 57 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 363) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 363) (rev := false) (d := 70) (i := 49) (by decide) rfl).mpr
      (show Selector.realizes t A B 70 49 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 365) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 365) (rev := false) (d := 70) (i := 41) (by decide) rfl).mpr
      (show Selector.realizes t A B 70 41 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 367) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 367) (rev := false) (d := 70) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t A B 70 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 369) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 369) (rev := false) (d := 70) (i := 25) (by decide) rfl).mpr
      (show Selector.realizes t A B 70 25 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 371) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 371) (rev := false) (d := 70) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t A B 70 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 373) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 373) (rev := false) (d := 70) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t A B 70 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 375) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 375) (rev := false) (d := 70) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 70 1 from ⟨z,hi⟩)

theorem row9871 (agree : Realizes G t 39666) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [362, 364, 366, 368, 370, 372, 374, 376] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 70, ∀ j ∉ Joint.decode 70, Census.bit 39666 i j = true →
      (48 : Nat).testBit i.val ≠ (48 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 70) :=
    ⟨by decide,fun i => (48 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 70).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 70 →
      (univ \ Joint.decode 70).min' (by decide) ∈ J →
      ∃ i ∈ ([57, 49, 41, 33, 25, 17, 9, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 362) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 362) (rev := true) (d := 70) (i := 57) (by decide) rfl).mpr
      (show Selector.realizes t B A 70 57 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 364) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 364) (rev := true) (d := 70) (i := 49) (by decide) rfl).mpr
      (show Selector.realizes t B A 70 49 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 366) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 366) (rev := true) (d := 70) (i := 41) (by decide) rfl).mpr
      (show Selector.realizes t B A 70 41 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 368) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 368) (rev := true) (d := 70) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t B A 70 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 370) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 370) (rev := true) (d := 70) (i := 25) (by decide) rfl).mpr
      (show Selector.realizes t B A 70 25 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 372) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 372) (rev := true) (d := 70) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t B A 70 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 374) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 374) (rev := true) (d := 70) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t B A 70 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 376) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 376) (rev := true) (d := 70) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 70 1 from ⟨z,hi⟩)

theorem row10764 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 393 → positive (val t A B rest) [121, 135] := by
  intro hv
  have hr : Selector.realizes t A B 56 71 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 393) (rev := false) (d := 56) (i := 71) (by decide) rfl).mp hv
  have h : rowsFast raw 100 127 56 70 40 = [121, 135] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10765 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 394 → positive (val t A B rest) [21, 35] := by
  intro hv
  have hr : Selector.realizes t B A 56 71 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 394) (rev := true) (d := 56) (i := 71) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 56 70 40 = [21, 35] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10772 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 393 → positive (val t A B rest) [101, 149, 173] := by
  intro hv
  have hr : Selector.realizes t A B 56 71 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 393) (rev := false) (d := 56) (i := 71) (by decide) rfl).mp hv
  have h : rowsFast raw 100 127 56 84 40 = [101, 149, 173] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10854 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 395 → positive (val t A B rest) [101, 149, 173] := by
  intro hv
  have hr : Selector.realizes t A B 56 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 395) (rev := false) (d := 56) (i := 69) (by decide) rfl).mp hv
  have h : rowsFast raw 100 125 58 84 40 = [101, 149, 173] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10855 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 396 → positive (val t A B rest) [1, 49, 73] := by
  intro hv
  have hr : Selector.realizes t B A 56 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 396) (rev := true) (d := 56) (i := 69) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 58 84 40 = [1, 49, 73] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10916 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 397 → positive (val t A B rest) [148, 149, 150] := by
  intro hv
  have hr : Selector.realizes t A B 56 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 397) (rev := false) (d := 56) (i := 67) (by decide) rfl).mp hv
  have h : rowsFast raw 100 123 60 41 20 = [148, 149, 150] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10917 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 398 → positive (val t A B rest) [48, 49, 50] := by
  intro hv
  have hr : Selector.realizes t B A 56 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 398) (rev := true) (d := 56) (i := 67) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 60 41 20 = [48, 49, 50] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11036 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 399 → positive (val t A B rest) [148, 149, 150] := by
  intro hv
  have hr : Selector.realizes t A B 56 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 399) (rev := false) (d := 56) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 100 121 62 41 20 = [148, 149, 150] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11037 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 400 → positive (val t A B rest) [48, 49, 50] := by
  intro hv
  have hr : Selector.realizes t B A 56 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 400) (rev := true) (d := 56) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 62 41 20 = [48, 49, 50] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11152 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 401 → positive (val t A B rest) [122, 149, 157] := by
  intro hv
  have hr : Selector.realizes t A B 56 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 401) (rev := false) (d := 56) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 100 63 120 41 80 = [122, 149, 157] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11153 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 402 → positive (val t A B rest) [22, 49, 57] := by
  intro hv
  have hr : Selector.realizes t B A 56 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 402) (rev := true) (d := 56) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 120 41 80 = [22, 49, 57] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11254 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 403 → positive (val t A B rest) [122, 149, 157] := by
  intro hv
  have hr : Selector.realizes t A B 56 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 403) (rev := false) (d := 56) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 100 61 122 41 80 = [122, 149, 157] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11255 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 404 → positive (val t A B rest) [22, 49, 57] := by
  intro hv
  have hr : Selector.realizes t B A 56 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 404) (rev := true) (d := 56) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 61 122 41 80 = [22, 49, 57] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11332 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 405 → positive (val t A B rest) [149] := by
  intro hv
  have hr : Selector.realizes t A B 56 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 405) (rev := false) (d := 56) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 100 59 124 41 84 = [149] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11350 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 405 → positive (val t A B rest) [122, 157] := by
  intro hv
  have hr : Selector.realizes t A B 56 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 405) (rev := false) (d := 56) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 100 59 124 41 80 = [122, 157] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11351 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 406 → positive (val t A B rest) [22, 57] := by
  intro hv
  have hr : Selector.realizes t B A 56 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 406) (rev := true) (d := 56) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 124 41 80 = [22, 57] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11452 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 407 → positive (val t A B rest) [135] := by
  intro hv
  have hr : Selector.realizes t A B 56 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 407) (rev := false) (d := 56) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 100 57 126 40 70 = [135] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11453 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 408 → positive (val t A B rest) [35] := by
  intro hv
  have hr : Selector.realizes t B A 56 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 408) (rev := true) (d := 56) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 57 126 40 70 = [35] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11476 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 407 → positive (val t A B rest) [122, 157] := by
  intro hv
  have hr : Selector.realizes t A B 56 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 407) (rev := false) (d := 56) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 100 57 126 41 80 = [122, 157] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11564 (agree : Realizes G t 39666) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [393, 395, 397, 399, 401, 403, 405, 407] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 56, ∀ j ∉ Joint.decode 56, Census.bit 39666 i j = true →
      (70 : Nat).testBit i.val ≠ (70 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 56) :=
    ⟨by decide,fun i => (70 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 56).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 56 →
      (univ \ Joint.decode 56).min' (by decide) ∈ J →
      ∃ i ∈ ([71, 69, 67, 65, 7, 5, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 393) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 393) (rev := false) (d := 56) (i := 71) (by decide) rfl).mpr
      (show Selector.realizes t A B 56 71 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 395) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 395) (rev := false) (d := 56) (i := 69) (by decide) rfl).mpr
      (show Selector.realizes t A B 56 69 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 397) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 397) (rev := false) (d := 56) (i := 67) (by decide) rfl).mpr
      (show Selector.realizes t A B 56 67 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 399) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 399) (rev := false) (d := 56) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t A B 56 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 401) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 401) (rev := false) (d := 56) (i := 7) (by decide) rfl).mpr
      (show Selector.realizes t A B 56 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 403) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 403) (rev := false) (d := 56) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t A B 56 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 405) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 405) (rev := false) (d := 56) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t A B 56 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 407) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 407) (rev := false) (d := 56) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 56 1 from ⟨z,hi⟩)

theorem row11565 (agree : Realizes G t 39666) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [394, 396, 398, 400, 402, 404, 406, 408] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 56, ∀ j ∉ Joint.decode 56, Census.bit 39666 i j = true →
      (70 : Nat).testBit i.val ≠ (70 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 56) :=
    ⟨by decide,fun i => (70 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 56).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 56 →
      (univ \ Joint.decode 56).min' (by decide) ∈ J →
      ∃ i ∈ ([71, 69, 67, 65, 7, 5, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 394) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 394) (rev := true) (d := 56) (i := 71) (by decide) rfl).mpr
      (show Selector.realizes t B A 56 71 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 396) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 396) (rev := true) (d := 56) (i := 69) (by decide) rfl).mpr
      (show Selector.realizes t B A 56 69 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 398) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 398) (rev := true) (d := 56) (i := 67) (by decide) rfl).mpr
      (show Selector.realizes t B A 56 67 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 400) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 400) (rev := true) (d := 56) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t B A 56 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 402) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 402) (rev := true) (d := 56) (i := 7) (by decide) rfl).mpr
      (show Selector.realizes t B A 56 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 404) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 404) (rev := true) (d := 56) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t B A 56 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 406) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 406) (rev := true) (d := 56) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t B A 56 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 408) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 408) (rev := true) (d := 56) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 56 1 from ⟨z,hi⟩)

theorem row11572 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 409 → positive (val t A B rest) [148, 149, 150] := by
  intro hv
  have hr : Selector.realizes t A B 52 75 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 409) (rev := false) (d := 52) (i := 75) (by decide) rfl).mp hv
  have h : rowsFast raw 100 127 52 41 20 = [148, 149, 150] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11672 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 411 → positive (val t A B rest) [148, 149, 150] := by
  intro hv
  have hr : Selector.realizes t A B 52 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 411) (rev := false) (d := 52) (i := 73) (by decide) rfl).mp hv
  have h : rowsFast raw 100 125 54 41 20 = [148, 149, 150] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11756 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 413 → positive (val t A B rest) [121, 135] := by
  intro hv
  have hr : Selector.realizes t A B 52 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 413) (rev := false) (d := 52) (i := 67) (by decide) rfl).mp hv
  have h : rowsFast raw 100 119 60 70 40 = [121, 135] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11764 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 413 → positive (val t A B rest) [101, 149, 173] := by
  intro hv
  have hr : Selector.realizes t A B 52 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 413) (rev := false) (d := 52) (i := 67) (by decide) rfl).mp hv
  have h : rowsFast raw 100 119 60 84 40 = [101, 149, 173] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11866 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 415 → positive (val t A B rest) [101, 149, 173] := by
  intro hv
  have hr : Selector.realizes t A B 52 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 415) (rev := false) (d := 52) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 100 117 62 84 40 = [101, 149, 173] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11948 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 417 → positive (val t A B rest) [169] := by
  intro hv
  have hr : Selector.realizes t A B 52 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 417) (rev := false) (d := 52) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 100 63 116 33 84 = [169] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12078 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 419 → positive (val t A B rest) [169] := by
  intro hv
  have hr : Selector.realizes t A B 52 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 419) (rev := false) (d := 52) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 100 61 118 33 84 = [169] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12206 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 421 → positive (val t A B rest) [149, 169] := by
  intro hv
  have hr : Selector.realizes t A B 52 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 421) (rev := false) (d := 52) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 100 55 124 33 84 = [149, 169] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12330 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 423 → positive (val t A B rest) [149, 169] := by
  intro hv
  have hr : Selector.realizes t A B 52 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 423) (rev := false) (d := 52) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 100 53 126 33 84 = [149, 169] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12410 (agree : Realizes G t 39666) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [409, 411, 413, 415, 417, 419, 421, 423] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 52, ∀ j ∉ Joint.decode 52, Census.bit 39666 i j = true →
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
  · refine positive_of_mem (i := 409) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 409) (rev := false) (d := 52) (i := 75) (by decide) rfl).mpr
      (show Selector.realizes t A B 52 75 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 411) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 411) (rev := false) (d := 52) (i := 73) (by decide) rfl).mpr
      (show Selector.realizes t A B 52 73 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 413) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 413) (rev := false) (d := 52) (i := 67) (by decide) rfl).mpr
      (show Selector.realizes t A B 52 67 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 415) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 415) (rev := false) (d := 52) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t A B 52 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 417) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 417) (rev := false) (d := 52) (i := 11) (by decide) rfl).mpr
      (show Selector.realizes t A B 52 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 419) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 419) (rev := false) (d := 52) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t A B 52 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 421) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 421) (rev := false) (d := 52) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t A B 52 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 423) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 423) (rev := false) (d := 52) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 52 1 from ⟨z,hi⟩)

theorem row13241 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 442 → positive (val t A B rest) [22, 33, 57, 84] := by
  intro hv
  have hr : Selector.realizes t B A 49 78 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 442) (rev := true) (d := 49) (i := 78) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 49 80 33 = [22, 33, 57, 84] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13305 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 444 → positive (val t A B rest) [48, 49, 50] := by
  intro hv
  have hr : Selector.realizes t B A 49 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 444) (rev := true) (d := 49) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 53 41 20 = [48, 49, 50] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13413 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 446 → positive (val t A B rest) [49] := by
  intro hv
  have hr : Selector.realizes t B A 49 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 446) (rev := true) (d := 49) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 57 84 41 = [49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13535 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 448 → positive (val t A B rest) [22, 49, 57] := by
  intro hv
  have hr : Selector.realizes t B A 49 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 448) (rev := true) (d := 49) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 61 80 41 = [22, 49, 57] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13643 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 450 → positive (val t A B rest) [22, 49, 57] := by
  intro hv
  have hr : Selector.realizes t B A 49 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 450) (rev := true) (d := 49) (i := 14) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 113 41 80 = [22, 49, 57] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13721 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 452 → positive (val t A B rest) [49] := by
  intro hv
  have hr : Selector.realizes t B A 49 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 452) (rev := true) (d := 49) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 117 41 84 = [49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13821 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 454 → positive (val t A B rest) [36] := by
  intro hv
  have hr : Selector.realizes t B A 49 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 454) (rev := true) (d := 49) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 121 6 104 = [36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13985 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 456 → positive (val t A B rest) [22, 33, 57, 84] := by
  intro hv
  have hr : Selector.realizes t B A 49 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 456) (rev := true) (d := 49) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 51 125 33 80 = [22, 33, 57, 84] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14049 (agree : Realizes G t 39666) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [442, 444, 446, 448, 450, 452, 454, 456] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 49, ∀ j ∉ Joint.decode 49, Census.bit 39666 i j = true →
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
  · refine positive_of_mem (i := 442) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 442) (rev := true) (d := 49) (i := 78) (by decide) rfl).mpr
      (show Selector.realizes t B A 49 78 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 444) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 444) (rev := true) (d := 49) (i := 74) (by decide) rfl).mpr
      (show Selector.realizes t B A 49 74 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 446) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 446) (rev := true) (d := 49) (i := 70) (by decide) rfl).mpr
      (show Selector.realizes t B A 49 70 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 448) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 448) (rev := true) (d := 49) (i := 66) (by decide) rfl).mpr
      (show Selector.realizes t B A 49 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 450) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 450) (rev := true) (d := 49) (i := 14) (by decide) rfl).mpr
      (show Selector.realizes t B A 49 14 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 452) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 452) (rev := true) (d := 49) (i := 10) (by decide) rfl).mpr
      (show Selector.realizes t B A 49 10 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 454) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 454) (rev := true) (d := 49) (i := 6) (by decide) rfl).mpr
      (show Selector.realizes t B A 49 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 456) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 456) (rev := true) (d := 49) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t B A 49 2 from ⟨z,hi⟩)

theorem row14050 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 457 → positive (val t A B rest) [121, 135] := by
  intro hv
  have hr : Selector.realizes t A B 44 83 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 457) (rev := false) (d := 44) (i := 83) (by decide) rfl).mp hv
  have h : rowsFast raw 100 127 44 70 40 = [121, 135] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14051 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 458 → positive (val t A B rest) [21, 35] := by
  intro hv
  have hr : Selector.realizes t B A 44 83 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 458) (rev := true) (d := 44) (i := 83) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 44 70 40 = [21, 35] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14052 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 457 → positive (val t A B rest) [101, 149, 173] := by
  intro hv
  have hr : Selector.realizes t A B 44 83 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 457) (rev := false) (d := 44) (i := 83) (by decide) rfl).mp hv
  have h : rowsFast raw 100 127 44 84 40 = [101, 149, 173] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14053 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 458 → positive (val t A B rest) [1, 49, 73] := by
  intro hv
  have hr : Selector.realizes t B A 44 83 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 458) (rev := true) (d := 44) (i := 83) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 44 84 40 = [1, 49, 73] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14058 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 457 → positive (val t A B rest) [148, 155, 172, 186] := by
  intro hv
  have hr : Selector.realizes t A B 44 83 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 457) (rev := false) (d := 44) (i := 83) (by decide) rfl).mp hv
  have h : rowsFast raw 100 127 44 66 40 = [148, 155, 172, 186] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14060 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 457 → positive (val t A B rest) [122, 123, 136, 137, 138] := by
  intro hv
  have hr : Selector.realizes t A B 44 83 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 457) (rev := false) (d := 44) (i := 83) (by decide) rfl).mp hv
  have h : rowsFast raw 100 127 44 6 40 = [122, 123, 136, 137, 138] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14061 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 458 → positive (val t A B rest) [22, 23, 36, 37, 38] := by
  intro hv
  have hr : Selector.realizes t B A 44 83 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 458) (rev := true) (d := 44) (i := 83) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 44 6 40 = [22, 23, 36, 37, 38] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14122 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 459 → positive (val t A B rest) [136] := by
  intro hv
  have hr : Selector.realizes t A B 44 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 459) (rev := false) (d := 44) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 100 125 46 104 6 = [136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14123 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 460 → positive (val t A B rest) [36] := by
  intro hv
  have hr : Selector.realizes t B A 44 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 460) (rev := true) (d := 44) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 46 104 6 = [36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14128 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 459 → positive (val t A B rest) [121, 122, 123] := by
  intro hv
  have hr : Selector.realizes t A B 44 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 459) (rev := false) (d := 44) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 100 125 46 41 6 = [121, 122, 123] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14129 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 460 → positive (val t A B rest) [21, 22, 23] := by
  intro hv
  have hr : Selector.realizes t B A 44 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 460) (rev := true) (d := 44) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 46 41 6 = [21, 22, 23] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14131 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 460 → positive (val t A B rest) [35, 37, 38] := by
  intro hv
  have hr : Selector.realizes t B A 44 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 460) (rev := true) (d := 44) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 46 40 6 = [35, 37, 38] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14134 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 459 → positive (val t A B rest) [101, 149, 173] := by
  intro hv
  have hr : Selector.realizes t A B 44 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 459) (rev := false) (d := 44) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 100 125 46 84 40 = [101, 149, 173] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14135 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 460 → positive (val t A B rest) [1, 49, 73] := by
  intro hv
  have hr : Selector.realizes t B A 44 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 460) (rev := true) (d := 44) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 46 84 40 = [1, 49, 73] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14202 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 461 → positive (val t A B rest) [121, 135] := by
  intro hv
  have hr : Selector.realizes t A B 44 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 461) (rev := false) (d := 44) (i := 67) (by decide) rfl).mp hv
  have h : rowsFast raw 100 111 60 70 40 = [121, 135] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14203 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 462 → positive (val t A B rest) [21, 35] := by
  intro hv
  have hr : Selector.realizes t B A 44 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 462) (rev := true) (d := 44) (i := 67) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 60 70 40 = [21, 35] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14212 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 461 → positive (val t A B rest) [148, 149, 150] := by
  intro hv
  have hr : Selector.realizes t A B 44 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 461) (rev := false) (d := 44) (i := 67) (by decide) rfl).mp hv
  have h : rowsFast raw 100 111 60 41 20 = [148, 149, 150] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14213 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 462 → positive (val t A B rest) [48, 49, 50] := by
  intro hv
  have hr : Selector.realizes t B A 44 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 462) (rev := true) (d := 44) (i := 67) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 60 41 20 = [48, 49, 50] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14230 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 461 → positive (val t A B rest) [148, 155, 172, 186] := by
  intro hv
  have hr : Selector.realizes t A B 44 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 461) (rev := false) (d := 44) (i := 67) (by decide) rfl).mp hv
  have h : rowsFast raw 100 111 60 66 40 = [148, 155, 172, 186] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14232 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 461 → positive (val t A B rest) [122, 123, 136, 137, 138] := by
  intro hv
  have hr : Selector.realizes t A B 44 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 461) (rev := false) (d := 44) (i := 67) (by decide) rfl).mp hv
  have h : rowsFast raw 100 111 60 6 40 = [122, 123, 136, 137, 138] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14233 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 462 → positive (val t A B rest) [22, 23, 36, 37, 38] := by
  intro hv
  have hr : Selector.realizes t B A 44 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 462) (rev := true) (d := 44) (i := 67) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 60 6 40 = [22, 23, 36, 37, 38] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14314 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 463 → positive (val t A B rest) [136] := by
  intro hv
  have hr : Selector.realizes t A B 44 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 463) (rev := false) (d := 44) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 100 109 62 104 6 = [136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14315 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 464 → positive (val t A B rest) [36] := by
  intro hv
  have hr : Selector.realizes t B A 44 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 464) (rev := true) (d := 44) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 62 104 6 = [36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14320 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 463 → positive (val t A B rest) [121, 122, 123] := by
  intro hv
  have hr : Selector.realizes t A B 44 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 463) (rev := false) (d := 44) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 100 109 62 41 6 = [121, 122, 123] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14321 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 464 → positive (val t A B rest) [21, 22, 23] := by
  intro hv
  have hr : Selector.realizes t B A 44 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 464) (rev := true) (d := 44) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 62 41 6 = [21, 22, 23] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14323 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 464 → positive (val t A B rest) [35, 37, 38] := by
  intro hv
  have hr : Selector.realizes t B A 44 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 464) (rev := true) (d := 44) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 62 40 6 = [35, 37, 38] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14326 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 463 → positive (val t A B rest) [148, 149, 150] := by
  intro hv
  have hr : Selector.realizes t A B 44 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 463) (rev := false) (d := 44) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 100 109 62 41 20 = [148, 149, 150] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14327 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 464 → positive (val t A B rest) [48, 49, 50] := by
  intro hv
  have hr : Selector.realizes t B A 44 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 464) (rev := true) (d := 44) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 62 41 20 = [48, 49, 50] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14414 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 465 → positive (val t A B rest) [136] := by
  intro hv
  have hr : Selector.realizes t A B 44 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 465) (rev := false) (d := 44) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 100 63 108 6 104 = [136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14415 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 466 → positive (val t A B rest) [36] := by
  intro hv
  have hr : Selector.realizes t B A 44 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 466) (rev := true) (d := 44) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 108 6 104 = [36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14430 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 465 → positive (val t A B rest) [121, 149, 156] := by
  intro hv
  have hr : Selector.realizes t A B 44 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 465) (rev := false) (d := 44) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 100 63 108 41 68 = [121, 149, 156] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14431 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 466 → positive (val t A B rest) [21, 49, 56] := by
  intro hv
  have hr : Selector.realizes t B A 44 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 466) (rev := true) (d := 44) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 108 41 68 = [21, 49, 56] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14470 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 465 → positive (val t A B rest) [121, 122, 123, 135, 137, 138] := by
  intro hv
  have hr : Selector.realizes t A B 44 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 465) (rev := false) (d := 44) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 100 63 108 6 40 = [121, 122, 123, 135, 137, 138] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14471 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 466 → positive (val t A B rest) [21, 22, 23, 35, 37, 38] := by
  intro hv
  have hr : Selector.realizes t B A 44 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 466) (rev := true) (d := 44) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 108 6 40 = [21, 22, 23, 35, 37, 38] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14518 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 467 → positive (val t A B rest) [121] := by
  intro hv
  have hr : Selector.realizes t A B 44 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 467) (rev := false) (d := 44) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 100 61 110 41 70 = [121] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14519 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 468 → positive (val t A B rest) [21] := by
  intro hv
  have hr : Selector.realizes t B A 44 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 468) (rev := true) (d := 44) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 61 110 41 70 = [21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14520 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 467 → positive (val t A B rest) [131] := by
  intro hv
  have hr : Selector.realizes t A B 44 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 467) (rev := false) (d := 44) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 100 61 110 33 70 = [131] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14522 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 467 → positive (val t A B rest) [135] := by
  intro hv
  have hr : Selector.realizes t A B 44 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 467) (rev := false) (d := 44) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 100 61 110 40 70 = [135] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14523 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 468 → positive (val t A B rest) [35] := by
  intro hv
  have hr : Selector.realizes t B A 44 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 468) (rev := true) (d := 44) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 61 110 40 70 = [35] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14524 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 467 → positive (val t A B rest) [122, 123] := by
  intro hv
  have hr : Selector.realizes t A B 44 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 467) (rev := false) (d := 44) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 100 61 110 41 6 = [122, 123] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14526 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 467 → positive (val t A B rest) [124, 127] := by
  intro hv
  have hr : Selector.realizes t A B 44 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 467) (rev := false) (d := 44) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 100 61 110 9 70 = [124, 127] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14527 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 468 → positive (val t A B rest) [24, 27] := by
  intro hv
  have hr : Selector.realizes t B A 44 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 468) (rev := true) (d := 44) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 61 110 9 70 = [24, 27] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14532 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 467 → positive (val t A B rest) [148, 155] := by
  intro hv
  have hr : Selector.realizes t A B 44 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 467) (rev := false) (d := 44) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 100 61 110 41 66 = [148, 155] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14534 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 467 → positive (val t A B rest) [149, 156] := by
  intro hv
  have hr : Selector.realizes t A B 44 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 467) (rev := false) (d := 44) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 100 61 110 41 68 = [149, 156] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14535 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 468 → positive (val t A B rest) [49, 56] := by
  intro hv
  have hr : Selector.realizes t B A 44 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 468) (rev := true) (d := 44) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 61 110 41 68 = [49, 56] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14614 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 469 → positive (val t A B rest) [136] := by
  intro hv
  have hr : Selector.realizes t A B 44 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 469) (rev := false) (d := 44) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 100 47 124 6 104 = [136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14615 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 470 → positive (val t A B rest) [36] := by
  intro hv
  have hr : Selector.realizes t B A 44 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 470) (rev := true) (d := 44) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 124 6 104 = [36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14616 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 469 → positive (val t A B rest) [149] := by
  intro hv
  have hr : Selector.realizes t A B 44 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 469) (rev := false) (d := 44) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 100 47 124 41 84 = [149] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14617 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 470 → positive (val t A B rest) [49] := by
  intro hv
  have hr : Selector.realizes t B A 44 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 470) (rev := true) (d := 44) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 124 41 84 = [49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14618 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 469 → positive (val t A B rest) [152] := by
  intro hv
  have hr : Selector.realizes t A B 44 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 469) (rev := false) (d := 44) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 100 47 124 9 84 = [152] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14620 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 469 → positive (val t A B rest) [169] := by
  intro hv
  have hr : Selector.realizes t A B 44 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 469) (rev := false) (d := 44) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 100 47 124 33 84 = [169] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14621 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 470 → positive (val t A B rest) [69] := by
  intro hv
  have hr : Selector.realizes t B A 44 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 470) (rev := true) (d := 44) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 124 33 84 = [69] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14635 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 470 → positive (val t A B rest) [48, 50] := by
  intro hv
  have hr : Selector.realizes t B A 44 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 470) (rev := true) (d := 44) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 124 41 20 = [48, 50] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14636 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 469 → positive (val t A B rest) [121, 156] := by
  intro hv
  have hr : Selector.realizes t A B 44 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 469) (rev := false) (d := 44) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 100 47 124 41 68 = [121, 156] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14637 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 470 → positive (val t A B rest) [21, 56] := by
  intro hv
  have hr : Selector.realizes t B A 44 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 470) (rev := true) (d := 44) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 124 41 68 = [21, 56] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14638 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 469 → positive (val t A B rest) [122, 157] := by
  intro hv
  have hr : Selector.realizes t A B 44 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 469) (rev := false) (d := 44) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 100 47 124 41 80 = [122, 157] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14644 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 469 → positive (val t A B rest) [101, 173] := by
  intro hv
  have hr : Selector.realizes t A B 44 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 469) (rev := false) (d := 44) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 100 47 124 40 84 = [101, 173] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14645 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 470 → positive (val t A B rest) [1, 73] := by
  intro hv
  have hr : Selector.realizes t B A 44 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 470) (rev := true) (d := 44) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 124 40 84 = [1, 73] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14709 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 470 → positive (val t A B rest) [21, 22, 23, 35, 37, 38] := by
  intro hv
  have hr : Selector.realizes t B A 44 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 470) (rev := true) (d := 44) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 124 6 40 = [21, 22, 23, 35, 37, 38] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14744 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 471 → positive (val t A B rest) [121] := by
  intro hv
  have hr : Selector.realizes t A B 44 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 471) (rev := false) (d := 44) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 100 45 126 41 70 = [121] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14745 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 472 → positive (val t A B rest) [21] := by
  intro hv
  have hr : Selector.realizes t B A 44 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 472) (rev := true) (d := 44) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 45 126 41 70 = [21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14748 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 471 → positive (val t A B rest) [135] := by
  intro hv
  have hr : Selector.realizes t A B 44 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 471) (rev := false) (d := 44) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 100 45 126 40 70 = [135] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14749 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 472 → positive (val t A B rest) [35] := by
  intro hv
  have hr : Selector.realizes t B A 44 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 472) (rev := true) (d := 44) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 45 126 40 70 = [35] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14750 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 471 → positive (val t A B rest) [149] := by
  intro hv
  have hr : Selector.realizes t A B 44 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 471) (rev := false) (d := 44) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 100 45 126 41 84 = [149] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14751 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 472 → positive (val t A B rest) [49] := by
  intro hv
  have hr : Selector.realizes t B A 44 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 472) (rev := true) (d := 44) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 45 126 41 84 = [49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14752 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 471 → positive (val t A B rest) [152] := by
  intro hv
  have hr : Selector.realizes t A B 44 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 471) (rev := false) (d := 44) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 100 45 126 9 84 = [152] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14755 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 472 → positive (val t A B rest) [56] := by
  intro hv
  have hr : Selector.realizes t B A 44 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 472) (rev := true) (d := 44) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 45 126 41 68 = [56] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14756 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 471 → positive (val t A B rest) [169] := by
  intro hv
  have hr : Selector.realizes t A B 44 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 471) (rev := false) (d := 44) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 100 45 126 33 84 = [169] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14768 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 471 → positive (val t A B rest) [122, 157] := by
  intro hv
  have hr : Selector.realizes t A B 44 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 471) (rev := false) (d := 44) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 100 45 126 41 80 = [122, 157] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14776 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 471 → positive (val t A B rest) [101, 173] := by
  intro hv
  have hr : Selector.realizes t A B 44 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 471) (rev := false) (d := 44) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 100 45 126 40 84 = [101, 173] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14840 (agree : Realizes G t 39666) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [457, 459, 461, 463, 465, 467, 469, 471] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 44, ∀ j ∉ Joint.decode 44, Census.bit 39666 i j = true →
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
  · refine positive_of_mem (i := 457) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 457) (rev := false) (d := 44) (i := 83) (by decide) rfl).mpr
      (show Selector.realizes t A B 44 83 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 459) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 459) (rev := false) (d := 44) (i := 81) (by decide) rfl).mpr
      (show Selector.realizes t A B 44 81 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 461) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 461) (rev := false) (d := 44) (i := 67) (by decide) rfl).mpr
      (show Selector.realizes t A B 44 67 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 463) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 463) (rev := false) (d := 44) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t A B 44 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 465) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 465) (rev := false) (d := 44) (i := 19) (by decide) rfl).mpr
      (show Selector.realizes t A B 44 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 467) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 467) (rev := false) (d := 44) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t A B 44 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 469) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 469) (rev := false) (d := 44) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t A B 44 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 471) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 471) (rev := false) (d := 44) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 44 1 from ⟨z,hi⟩)

theorem row14841 (agree : Realizes G t 39666) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [458, 460, 462, 464, 466, 468, 470, 472] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 44, ∀ j ∉ Joint.decode 44, Census.bit 39666 i j = true →
      (80 : Nat).testBit i.val ≠ (80 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 44) :=
    ⟨by decide,fun i => (80 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 44).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 44 →
      (univ \ Joint.decode 44).min' (by decide) ∈ J →
      ∃ i ∈ ([83, 81, 67, 65, 19, 17, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 458) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 458) (rev := true) (d := 44) (i := 83) (by decide) rfl).mpr
      (show Selector.realizes t B A 44 83 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 460) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 460) (rev := true) (d := 44) (i := 81) (by decide) rfl).mpr
      (show Selector.realizes t B A 44 81 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 462) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 462) (rev := true) (d := 44) (i := 67) (by decide) rfl).mpr
      (show Selector.realizes t B A 44 67 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 464) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 464) (rev := true) (d := 44) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t B A 44 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 466) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 466) (rev := true) (d := 44) (i := 19) (by decide) rfl).mpr
      (show Selector.realizes t B A 44 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 468) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 468) (rev := true) (d := 44) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t B A 44 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 470) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 470) (rev := true) (d := 44) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t B A 44 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 472) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 472) (rev := true) (d := 44) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 44 1 from ⟨z,hi⟩)

theorem row14842 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 473 → positive (val t A B rest) [121, 135] := by
  intro hv
  have hr : Selector.realizes t A B 42 85 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 473) (rev := false) (d := 42) (i := 85) (by decide) rfl).mp hv
  have h : rowsFast raw 100 127 42 70 40 = [121, 135] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14914 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 475 → positive (val t A B rest) [136] := by
  intro hv
  have hr : Selector.realizes t A B 42 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 475) (rev := false) (d := 42) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 100 123 46 104 6 = [136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14992 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 477 → positive (val t A B rest) [121, 135] := by
  intro hv
  have hr : Selector.realizes t A B 42 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 477) (rev := false) (d := 42) (i := 69) (by decide) rfl).mp hv
  have h : rowsFast raw 100 111 58 70 40 = [121, 135] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15082 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 479 → positive (val t A B rest) [148, 149, 150] := by
  intro hv
  have hr : Selector.realizes t A B 42 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 479) (rev := false) (d := 42) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 100 107 62 41 20 = [148, 149, 150] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15208 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 481 → positive (val t A B rest) [121, 148, 155] := by
  intro hv
  have hr : Selector.realizes t A B 42 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 481) (rev := false) (d := 42) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 100 63 106 41 66 = [121, 148, 155] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15304 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 483 → positive (val t A B rest) [148, 155] := by
  intro hv
  have hr : Selector.realizes t A B 42 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 483) (rev := false) (d := 42) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 100 59 110 41 66 = [148, 155] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15410 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 485 → positive (val t A B rest) [121, 148, 155] := by
  intro hv
  have hr : Selector.realizes t A B 42 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 485) (rev := false) (d := 42) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 100 47 122 41 66 = [121, 148, 155] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15524 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 487 → positive (val t A B rest) [148, 155] := by
  intro hv
  have hr : Selector.realizes t A B 42 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 487) (rev := false) (d := 42) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 100 43 126 41 66 = [148, 155] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15624 (agree : Realizes G t 39666) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [473, 475, 477, 479, 481, 483, 485, 487] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 42, ∀ j ∉ Joint.decode 42, Census.bit 39666 i j = true →
      (84 : Nat).testBit i.val ≠ (84 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 42) :=
    ⟨by decide,fun i => (84 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 42).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 42 →
      (univ \ Joint.decode 42).min' (by decide) ∈ J →
      ∃ i ∈ ([85, 81, 69, 65, 21, 17, 5, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 473) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 473) (rev := false) (d := 42) (i := 85) (by decide) rfl).mpr
      (show Selector.realizes t A B 42 85 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 475) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 475) (rev := false) (d := 42) (i := 81) (by decide) rfl).mpr
      (show Selector.realizes t A B 42 81 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 477) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 477) (rev := false) (d := 42) (i := 69) (by decide) rfl).mpr
      (show Selector.realizes t A B 42 69 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 479) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 479) (rev := false) (d := 42) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t A B 42 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 481) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 481) (rev := false) (d := 42) (i := 21) (by decide) rfl).mpr
      (show Selector.realizes t A B 42 21 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 483) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 483) (rev := false) (d := 42) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t A B 42 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 485) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 485) (rev := false) (d := 42) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t A B 42 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 487) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 487) (rev := false) (d := 42) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 42 1 from ⟨z,hi⟩)

theorem row15626 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 489 → positive (val t A B rest) [121] := by
  intro hv
  have hr : Selector.realizes t A B 41 86 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 489) (rev := false) (d := 41) (i := 86) (by decide) rfl).mp hv
  have h : rowsFast raw 100 127 41 70 41 = [121] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15632 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 489 → positive (val t A B rest) [149] := by
  intro hv
  have hr : Selector.realizes t A B 41 86 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 489) (rev := false) (d := 41) (i := 86) (by decide) rfl).mp hv
  have h : rowsFast raw 100 127 41 84 41 = [149] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15732 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 491 → positive (val t A B rest) [122, 149, 157] := by
  intro hv
  have hr : Selector.realizes t A B 41 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 491) (rev := false) (d := 41) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 100 123 45 80 41 = [122, 149, 157] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15790 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 493 → positive (val t A B rest) [121] := by
  intro hv
  have hr : Selector.realizes t A B 41 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 493) (rev := false) (d := 41) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 100 111 57 70 41 = [121] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15792 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 493 → positive (val t A B rest) [131] := by
  intro hv
  have hr : Selector.realizes t A B 41 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 493) (rev := false) (d := 41) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 100 111 57 70 33 = [131] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15894 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 495 → positive (val t A B rest) [148, 149, 150] := by
  intro hv
  have hr : Selector.realizes t A B 41 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 495) (rev := false) (d := 41) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 100 107 61 41 20 = [148, 149, 150] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16030 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 497 → positive (val t A B rest) [148, 149, 150] := by
  intro hv
  have hr : Selector.realizes t A B 41 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 497) (rev := false) (d := 41) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 100 63 105 20 41 = [148, 149, 150] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16136 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 499 → positive (val t A B rest) [121, 149, 156] := by
  intro hv
  have hr : Selector.realizes t A B 41 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 499) (rev := false) (d := 41) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 100 59 109 41 68 = [121, 149, 156] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16210 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 501 → positive (val t A B rest) [136] := by
  intro hv
  have hr : Selector.realizes t A B 41 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 501) (rev := false) (d := 41) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 100 47 121 6 104 = [136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16238 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 501 → positive (val t A B rest) [122, 149, 157] := by
  intro hv
  have hr : Selector.realizes t A B 41 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 501) (rev := false) (d := 41) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 100 47 121 41 80 = [122, 149, 157] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16322 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 503 → positive (val t A B rest) [149] := by
  intro hv
  have hr : Selector.realizes t A B 41 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 503) (rev := false) (d := 41) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 100 43 125 41 84 = [149] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16426 (agree : Realizes G t 39666) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [489, 491, 493, 495, 497, 499, 501, 503] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 41, ∀ j ∉ Joint.decode 41, Census.bit 39666 i j = true →
      (84 : Nat).testBit i.val ≠ (84 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 41) :=
    ⟨by decide,fun i => (84 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 41).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 41 →
      (univ \ Joint.decode 41).min' (by decide) ∈ J →
      ∃ i ∈ ([86, 82, 70, 66, 22, 18, 6, 2] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 489) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 489) (rev := false) (d := 41) (i := 86) (by decide) rfl).mpr
      (show Selector.realizes t A B 41 86 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 491) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 491) (rev := false) (d := 41) (i := 82) (by decide) rfl).mpr
      (show Selector.realizes t A B 41 82 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 493) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 493) (rev := false) (d := 41) (i := 70) (by decide) rfl).mpr
      (show Selector.realizes t A B 41 70 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 495) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 495) (rev := false) (d := 41) (i := 66) (by decide) rfl).mpr
      (show Selector.realizes t A B 41 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 497) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 497) (rev := false) (d := 41) (i := 22) (by decide) rfl).mpr
      (show Selector.realizes t A B 41 22 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 499) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 499) (rev := false) (d := 41) (i := 18) (by decide) rfl).mpr
      (show Selector.realizes t A B 41 18 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 501) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 501) (rev := false) (d := 41) (i := 6) (by decide) rfl).mpr
      (show Selector.realizes t A B 41 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 503) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 503) (rev := false) (d := 41) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t A B 41 2 from ⟨z,hi⟩)

theorem row17004 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 517 → positive (val t A B rest) [149] := by
  intro hv
  have hr : Selector.realizes t A B 38 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 517) (rev := false) (d := 38) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 100 47 118 41 84 = [149] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18103 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 538 → positive (val t A B rest) [48, 49, 50] := by
  intro hv
  have hr : Selector.realizes t B A 28 99 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 538) (rev := true) (d := 28) (i := 99) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 28 41 20 = [48, 49, 50] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18181 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 540 → positive (val t A B rest) [21, 22, 23] := by
  intro hv
  have hr : Selector.realizes t B A 28 97 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 540) (rev := true) (d := 28) (i := 97) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 30 41 6 = [21, 22, 23] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18187 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 540 → positive (val t A B rest) [48, 49, 50] := by
  intro hv
  have hr : Selector.realizes t B A 28 97 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 540) (rev := true) (d := 28) (i := 97) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 30 41 20 = [48, 49, 50] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18251 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 542 → positive (val t A B rest) [21, 35] := by
  intro hv
  have hr : Selector.realizes t B A 28 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 542) (rev := true) (d := 28) (i := 67) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 60 70 40 = [21, 35] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18259 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 542 → positive (val t A B rest) [1, 49, 73] := by
  intro hv
  have hr : Selector.realizes t B A 28 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 542) (rev := true) (d := 28) (i := 67) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 60 84 40 = [1, 49, 73] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18359 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 544 → positive (val t A B rest) [1, 49, 73] := by
  intro hv
  have hr : Selector.realizes t B A 28 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 544) (rev := true) (d := 28) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 0 93 62 84 40 = [1, 49, 73] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18441 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 546 → positive (val t A B rest) [49] := by
  intro hv
  have hr : Selector.realizes t B A 28 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 546) (rev := true) (d := 28) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 92 41 84 = [49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18443 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 546 → positive (val t A B rest) [52] := by
  intro hv
  have hr : Selector.realizes t B A 28 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 546) (rev := true) (d := 28) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 92 9 84 = [52] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18545 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 548 → positive (val t A B rest) [35] := by
  intro hv
  have hr : Selector.realizes t B A 28 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 548) (rev := true) (d := 28) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 61 94 40 70 = [35] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18557 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 548 → positive (val t A B rest) [22, 23] := by
  intro hv
  have hr : Selector.realizes t B A 28 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 548) (rev := true) (d := 28) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 61 94 41 6 = [22, 23] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18657 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 550 → positive (val t A B rest) [14] := by
  intro hv
  have hr : Selector.realizes t B A 28 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 550) (rev := true) (d := 28) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 124 3 112 = [14] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18659 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 550 → positive (val t A B rest) [36] := by
  intro hv
  have hr : Selector.realizes t B A 28 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 550) (rev := true) (d := 28) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 124 6 104 = [36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18673 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 550 → positive (val t A B rest) [49, 52] := by
  intro hv
  have hr : Selector.realizes t B A 28 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 550) (rev := true) (d := 28) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 124 9 84 = [49, 52] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18785 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 552 → positive (val t A B rest) [49, 52] := by
  intro hv
  have hr : Selector.realizes t B A 28 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 552) (rev := true) (d := 28) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 29 126 9 84 = [49, 52] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18791 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 552 → positive (val t A B rest) [21, 24, 27] := by
  intro hv
  have hr : Selector.realizes t B A 28 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 552) (rev := true) (d := 28) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 29 126 9 70 = [21, 24, 27] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18867 (agree : Realizes G t 39666) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [538, 540, 542, 544, 546, 548, 550, 552] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 28, ∀ j ∉ Joint.decode 28, Census.bit 39666 i j = true →
      (96 : Nat).testBit i.val ≠ (96 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 28) :=
    ⟨by decide,fun i => (96 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 28).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 28 →
      (univ \ Joint.decode 28).min' (by decide) ∈ J →
      ∃ i ∈ ([99, 97, 67, 65, 35, 33, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 538) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 538) (rev := true) (d := 28) (i := 99) (by decide) rfl).mpr
      (show Selector.realizes t B A 28 99 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 540) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 540) (rev := true) (d := 28) (i := 97) (by decide) rfl).mpr
      (show Selector.realizes t B A 28 97 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 542) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 542) (rev := true) (d := 28) (i := 67) (by decide) rfl).mpr
      (show Selector.realizes t B A 28 67 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 544) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 544) (rev := true) (d := 28) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t B A 28 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 546) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 546) (rev := true) (d := 28) (i := 35) (by decide) rfl).mpr
      (show Selector.realizes t B A 28 35 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 548) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 548) (rev := true) (d := 28) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t B A 28 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 550) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 550) (rev := true) (d := 28) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t B A 28 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 552) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 552) (rev := true) (d := 28) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 28 1 from ⟨z,hi⟩)

theorem row19598 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 569 → positive (val t A B rest) [149, 152] := by
  intro hv
  have hr : Selector.realizes t A B 25 102 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 569) (rev := false) (d := 25) (i := 102) (by decide) rfl).mp hv
  have h : rowsFast raw 100 127 25 84 9 = [149, 152] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19602 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 569 → positive (val t A B rest) [121, 124, 127] := by
  intro hv
  have hr : Selector.realizes t A B 25 102 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 569) (rev := false) (d := 25) (i := 102) (by decide) rfl).mp hv
  have h : rowsFast raw 100 127 25 70 9 = [121, 124, 127] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19603 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 570 → positive (val t A B rest) [21, 24, 27] := by
  intro hv
  have hr : Selector.realizes t B A 25 102 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 570) (rev := true) (d := 25) (i := 102) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 25 70 9 = [21, 24, 27] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19674 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 571 → positive (val t A B rest) [148, 149, 150] := by
  intro hv
  have hr : Selector.realizes t A B 25 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 571) (rev := false) (d := 25) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 100 123 29 41 20 = [148, 149, 150] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19675 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 572 → positive (val t A B rest) [48, 49, 50] := by
  intro hv
  have hr : Selector.realizes t B A 25 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 572) (rev := true) (d := 25) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 29 41 20 = [48, 49, 50] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19754 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 573 → positive (val t A B rest) [121] := by
  intro hv
  have hr : Selector.realizes t A B 25 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 573) (rev := false) (d := 25) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 100 95 57 70 41 = [121] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19759 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 574 → positive (val t A B rest) [35] := by
  intro hv
  have hr : Selector.realizes t B A 25 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 574) (rev := true) (d := 25) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 57 70 40 = [35] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19761 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 574 → positive (val t A B rest) [49] := by
  intro hv
  have hr : Selector.realizes t B A 25 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 574) (rev := true) (d := 25) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 57 84 41 = [49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19782 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 573 → positive (val t A B rest) [122, 157] := by
  intro hv
  have hr : Selector.realizes t A B 25 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 573) (rev := false) (d := 25) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 100 95 57 80 41 = [122, 157] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19878 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 575 → positive (val t A B rest) [122, 149, 157] := by
  intro hv
  have hr : Selector.realizes t A B 25 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 575) (rev := false) (d := 25) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 100 91 61 80 41 = [122, 149, 157] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19879 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 576 → positive (val t A B rest) [22, 49, 57] := by
  intro hv
  have hr : Selector.realizes t B A 25 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 576) (rev := true) (d := 25) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 91 61 80 41 = [22, 49, 57] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19980 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 577 → positive (val t A B rest) [122, 149, 157] := by
  intro hv
  have hr : Selector.realizes t A B 25 38 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 577) (rev := false) (d := 25) (i := 38) (by decide) rfl).mp hv
  have h : rowsFast raw 100 63 89 41 80 = [122, 149, 157] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19981 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 578 → positive (val t A B rest) [22, 49, 57] := by
  intro hv
  have hr : Selector.realizes t B A 25 38 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 578) (rev := true) (d := 25) (i := 38) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 89 41 80 = [22, 49, 57] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20072 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 579 → positive (val t A B rest) [149] := by
  intro hv
  have hr : Selector.realizes t A B 25 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 579) (rev := false) (d := 25) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 100 59 93 41 84 = [149] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20073 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 580 → positive (val t A B rest) [49] := by
  intro hv
  have hr : Selector.realizes t B A 25 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 580) (rev := true) (d := 25) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 93 41 84 = [49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20084 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 579 → positive (val t A B rest) [122, 157] := by
  intro hv
  have hr : Selector.realizes t A B 25 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 579) (rev := false) (d := 25) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 100 59 93 41 80 = [122, 157] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20085 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 580 → positive (val t A B rest) [22, 57] := by
  intro hv
  have hr : Selector.realizes t B A 25 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 580) (rev := true) (d := 25) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 93 41 80 = [22, 57] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20163 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 582 → positive (val t A B rest) [36] := by
  intro hv
  have hr : Selector.realizes t B A 25 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 582) (rev := true) (d := 25) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 121 6 104 = [36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20189 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 582 → positive (val t A B rest) [21, 22, 23] := by
  intro hv
  have hr : Selector.realizes t B A 25 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 582) (rev := true) (d := 25) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 121 6 41 = [21, 22, 23] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20194 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 581 → positive (val t A B rest) [148, 149, 150] := by
  intro hv
  have hr : Selector.realizes t A B 25 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 581) (rev := false) (d := 25) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 100 31 121 20 41 = [148, 149, 150] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20195 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 582 → positive (val t A B rest) [48, 49, 50] := by
  intro hv
  have hr : Selector.realizes t B A 25 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 582) (rev := true) (d := 25) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 121 20 41 = [48, 49, 50] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20286 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 583 → positive (val t A B rest) [114] := by
  intro hv
  have hr : Selector.realizes t A B 25 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 583) (rev := false) (d := 25) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 100 27 125 3 112 = [114] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20296 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 583 → positive (val t A B rest) [149, 152] := by
  intro hv
  have hr : Selector.realizes t A B 25 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 583) (rev := false) (d := 25) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 100 27 125 9 84 = [149, 152] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20297 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 584 → positive (val t A B rest) [49, 52] := by
  intro hv
  have hr : Selector.realizes t B A 25 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 584) (rev := true) (d := 25) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 27 125 9 84 = [49, 52] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20368 (agree : Realizes G t 39666) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [569, 571, 573, 575, 577, 579, 581, 583] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 25, ∀ j ∉ Joint.decode 25, Census.bit 39666 i j = true →
      (96 : Nat).testBit i.val ≠ (96 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 25) :=
    ⟨by decide,fun i => (96 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 25).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 25 →
      (univ \ Joint.decode 25).min' (by decide) ∈ J →
      ∃ i ∈ ([102, 98, 70, 66, 38, 34, 6, 2] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 569) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 569) (rev := false) (d := 25) (i := 102) (by decide) rfl).mpr
      (show Selector.realizes t A B 25 102 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 571) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 571) (rev := false) (d := 25) (i := 98) (by decide) rfl).mpr
      (show Selector.realizes t A B 25 98 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 573) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 573) (rev := false) (d := 25) (i := 70) (by decide) rfl).mpr
      (show Selector.realizes t A B 25 70 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 575) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 575) (rev := false) (d := 25) (i := 66) (by decide) rfl).mpr
      (show Selector.realizes t A B 25 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 577) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 577) (rev := false) (d := 25) (i := 38) (by decide) rfl).mpr
      (show Selector.realizes t A B 25 38 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 579) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 579) (rev := false) (d := 25) (i := 34) (by decide) rfl).mpr
      (show Selector.realizes t A B 25 34 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 581) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 581) (rev := false) (d := 25) (i := 6) (by decide) rfl).mpr
      (show Selector.realizes t A B 25 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 583) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 583) (rev := false) (d := 25) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t A B 25 2 from ⟨z,hi⟩)

theorem row20369 (agree : Realizes G t 39666) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [570, 572, 574, 576, 578, 580, 582, 584] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 25, ∀ j ∉ Joint.decode 25, Census.bit 39666 i j = true →
      (96 : Nat).testBit i.val ≠ (96 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 25) :=
    ⟨by decide,fun i => (96 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 25).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 25 →
      (univ \ Joint.decode 25).min' (by decide) ∈ J →
      ∃ i ∈ ([102, 98, 70, 66, 38, 34, 6, 2] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 570) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 570) (rev := true) (d := 25) (i := 102) (by decide) rfl).mpr
      (show Selector.realizes t B A 25 102 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 572) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 572) (rev := true) (d := 25) (i := 98) (by decide) rfl).mpr
      (show Selector.realizes t B A 25 98 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 574) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 574) (rev := true) (d := 25) (i := 70) (by decide) rfl).mpr
      (show Selector.realizes t B A 25 70 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 576) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 576) (rev := true) (d := 25) (i := 66) (by decide) rfl).mpr
      (show Selector.realizes t B A 25 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 578) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 578) (rev := true) (d := 25) (i := 38) (by decide) rfl).mpr
      (show Selector.realizes t B A 25 38 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 580) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 580) (rev := true) (d := 25) (i := 34) (by decide) rfl).mpr
      (show Selector.realizes t B A 25 34 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 582) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 582) (rev := true) (d := 25) (i := 6) (by decide) rfl).mpr
      (show Selector.realizes t B A 25 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 584) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 584) (rev := true) (d := 25) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t B A 25 2 from ⟨z,hi⟩)

theorem row21178 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 601 → positive (val t A B rest) [148, 149, 150] := by
  intro hv
  have hr : Selector.realizes t A B 21 106 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 601) (rev := false) (d := 21) (i := 106) (by decide) rfl).mp hv
  have h : rowsFast raw 100 127 21 41 20 = [148, 149, 150] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row21246 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 603 → positive (val t A B rest) [149, 152] := by
  intro hv
  have hr : Selector.realizes t A B 21 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 603) (rev := false) (d := 21) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 100 119 29 84 9 = [149, 152] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row21338 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 605 → positive (val t A B rest) [149, 169] := by
  intro hv
  have hr : Selector.realizes t A B 21 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 605) (rev := false) (d := 21) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 100 95 53 84 33 = [149, 169] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row21434 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 607 → positive (val t A B rest) [121] := by
  intro hv
  have hr : Selector.realizes t A B 21 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 607) (rev := false) (d := 21) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 100 87 61 70 41 = [121] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row21446 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 607 → positive (val t A B rest) [169] := by
  intro hv
  have hr : Selector.realizes t A B 21 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 607) (rev := false) (d := 21) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 100 87 61 84 33 = [169] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row21554 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 609 → positive (val t A B rest) [149] := by
  intro hv
  have hr : Selector.realizes t A B 21 42 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 609) (rev := false) (d := 21) (i := 42) (by decide) rfl).mp hv
  have h : rowsFast raw 100 63 85 41 84 = [149] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row21558 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 609 → positive (val t A B rest) [169] := by
  intro hv
  have hr : Selector.realizes t A B 21 42 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 609) (rev := false) (d := 21) (i := 42) (by decide) rfl).mp hv
  have h : rowsFast raw 100 63 85 33 84 = [169] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row21632 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 611 → positive (val t A B rest) [149, 169] := by
  intro hv
  have hr : Selector.realizes t A B 21 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 611) (rev := false) (d := 21) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 100 55 93 33 84 = [149, 169] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row21732 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 613 → positive (val t A B rest) [114] := by
  intro hv
  have hr : Selector.realizes t A B 21 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 613) (rev := false) (d := 21) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 100 31 117 3 112 = [114] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row21740 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 613 → positive (val t A B rest) [149, 152] := by
  intro hv
  have hr : Selector.realizes t A B 21 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 613) (rev := false) (d := 21) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 100 31 117 9 84 = [149, 152] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row21876 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 615 → positive (val t A B rest) [148, 149, 150] := by
  intro hv
  have hr : Selector.realizes t A B 21 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 615) (rev := false) (d := 21) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 100 23 125 20 41 = [148, 149, 150] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row21958 (agree : Realizes G t 39666) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [601, 603, 605, 607, 609, 611, 613, 615] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 21, ∀ j ∉ Joint.decode 21, Census.bit 39666 i j = true →
      (104 : Nat).testBit i.val ≠ (104 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 21) :=
    ⟨by decide,fun i => (104 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 21).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 21 →
      (univ \ Joint.decode 21).min' (by decide) ∈ J →
      ∃ i ∈ ([106, 98, 74, 66, 42, 34, 10, 2] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 601) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 601) (rev := false) (d := 21) (i := 106) (by decide) rfl).mpr
      (show Selector.realizes t A B 21 106 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 603) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 603) (rev := false) (d := 21) (i := 98) (by decide) rfl).mpr
      (show Selector.realizes t A B 21 98 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 605) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 605) (rev := false) (d := 21) (i := 74) (by decide) rfl).mpr
      (show Selector.realizes t A B 21 74 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 607) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 607) (rev := false) (d := 21) (i := 66) (by decide) rfl).mpr
      (show Selector.realizes t A B 21 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 609) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 609) (rev := false) (d := 21) (i := 42) (by decide) rfl).mpr
      (show Selector.realizes t A B 21 42 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 611) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 611) (rev := false) (d := 21) (i := 34) (by decide) rfl).mpr
      (show Selector.realizes t A B 21 34 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 613) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 613) (rev := false) (d := 21) (i := 10) (by decide) rfl).mpr
      (show Selector.realizes t A B 21 10 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 615) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 615) (rev := false) (d := 21) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t A B 21 2 from ⟨z,hi⟩)

theorem row22756 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 633 → positive (val t A B rest) [136] := by
  intro hv
  have hr : Selector.realizes t A B 14 113 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 633) (rev := false) (d := 14) (i := 113) (by decide) rfl).mp hv
  have h : rowsFast raw 100 127 14 104 6 = [136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row22762 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 633 → positive (val t A B rest) [121, 122, 123] := by
  intro hv
  have hr : Selector.realizes t A B 14 113 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 633) (rev := false) (d := 14) (i := 113) (by decide) rfl).mp hv
  have h : rowsFast raw 100 127 14 41 6 = [121, 122, 123] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row22763 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 634 → positive (val t A B rest) [21, 22, 23] := by
  intro hv
  have hr : Selector.realizes t B A 14 113 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 634) (rev := true) (d := 14) (i := 113) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 14 41 6 = [21, 22, 23] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row22826 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 635 → positive (val t A B rest) [136] := by
  intro hv
  have hr : Selector.realizes t A B 14 97 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 635) (rev := false) (d := 14) (i := 97) (by decide) rfl).mp hv
  have h : rowsFast raw 100 111 30 104 6 = [136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row22832 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 635 → positive (val t A B rest) [121, 122, 123] := by
  intro hv
  have hr : Selector.realizes t A B 14 97 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 635) (rev := false) (d := 14) (i := 97) (by decide) rfl).mp hv
  have h : rowsFast raw 100 111 30 41 6 = [121, 122, 123] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row22833 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 636 → positive (val t A B rest) [21, 22, 23] := by
  intro hv
  have hr : Selector.realizes t B A 14 97 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 636) (rev := true) (d := 14) (i := 97) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 30 41 6 = [21, 22, 23] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row22838 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 635 → positive (val t A B rest) [148, 149, 150] := by
  intro hv
  have hr : Selector.realizes t A B 14 97 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 635) (rev := false) (d := 14) (i := 97) (by decide) rfl).mp hv
  have h : rowsFast raw 100 111 30 41 20 = [148, 149, 150] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row22912 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 637 → positive (val t A B rest) [121, 135] := by
  intro hv
  have hr : Selector.realizes t A B 14 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 637) (rev := false) (d := 14) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 100 95 46 70 40 = [121, 135] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row22913 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 638 → positive (val t A B rest) [21, 35] := by
  intro hv
  have hr : Selector.realizes t B A 14 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 638) (rev := true) (d := 14) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 46 70 40 = [21, 35] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row22914 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 637 → positive (val t A B rest) [101, 149, 173] := by
  intro hv
  have hr : Selector.realizes t A B 14 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 637) (rev := false) (d := 14) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 100 95 46 84 40 = [101, 149, 173] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row22990 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 639 → positive (val t A B rest) [121, 135] := by
  intro hv
  have hr : Selector.realizes t A B 14 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 639) (rev := false) (d := 14) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 100 79 62 70 40 = [121, 135] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row22991 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 640 → positive (val t A B rest) [21, 35] := by
  intro hv
  have hr : Selector.realizes t B A 14 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 640) (rev := true) (d := 14) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 62 70 40 = [21, 35] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23008 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 639 → positive (val t A B rest) [122, 123, 136, 137, 138] := by
  intro hv
  have hr : Selector.realizes t A B 14 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 639) (rev := false) (d := 14) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 100 79 62 6 40 = [122, 123, 136, 137, 138] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23102 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 641 → positive (val t A B rest) [121] := by
  intro hv
  have hr : Selector.realizes t A B 14 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 641) (rev := false) (d := 14) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 100 63 78 41 70 = [121] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23104 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 641 → positive (val t A B rest) [131] := by
  intro hv
  have hr : Selector.realizes t A B 14 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 641) (rev := false) (d := 14) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 100 63 78 33 70 = [131] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23106 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 641 → positive (val t A B rest) [135] := by
  intro hv
  have hr : Selector.realizes t A B 14 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 641) (rev := false) (d := 14) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 100 63 78 40 70 = [135] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23107 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 642 → positive (val t A B rest) [35] := by
  intro hv
  have hr : Selector.realizes t B A 14 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 642) (rev := true) (d := 14) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 78 40 70 = [35] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23110 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 641 → positive (val t A B rest) [124, 127] := by
  intro hv
  have hr : Selector.realizes t A B 14 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 641) (rev := false) (d := 14) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 100 63 78 9 70 = [124, 127] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23111 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 642 → positive (val t A B rest) [24, 27] := by
  intro hv
  have hr : Selector.realizes t B A 14 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 642) (rev := true) (d := 14) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 78 9 70 = [24, 27] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23200 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 643 → positive (val t A B rest) [121] := by
  intro hv
  have hr : Selector.realizes t A B 14 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 643) (rev := false) (d := 14) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 100 47 94 41 70 = [121] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23204 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 643 → positive (val t A B rest) [135] := by
  intro hv
  have hr : Selector.realizes t A B 14 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 643) (rev := false) (d := 14) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 100 47 94 40 70 = [135] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23205 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 644 → positive (val t A B rest) [35] := by
  intro hv
  have hr : Selector.realizes t B A 14 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 644) (rev := true) (d := 14) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 94 40 70 = [35] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23206 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 643 → positive (val t A B rest) [149] := by
  intro hv
  have hr : Selector.realizes t A B 14 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 643) (rev := false) (d := 14) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 100 47 94 41 84 = [149] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23221 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 644 → positive (val t A B rest) [24, 27] := by
  intro hv
  have hr : Selector.realizes t B A 14 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 644) (rev := true) (d := 14) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 94 9 70 = [24, 27] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23320 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 645 → positive (val t A B rest) [136] := by
  intro hv
  have hr : Selector.realizes t A B 14 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 645) (rev := false) (d := 14) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 100 31 110 6 104 = [136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23334 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 645 → positive (val t A B rest) [121, 124, 127] := by
  intro hv
  have hr : Selector.realizes t A B 14 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 645) (rev := false) (d := 14) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 100 31 110 9 70 = [121, 124, 127] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23335 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 646 → positive (val t A B rest) [21, 24, 27] := by
  intro hv
  have hr : Selector.realizes t B A 14 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 646) (rev := true) (d := 14) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 110 9 70 = [21, 24, 27] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23412 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 647 → positive (val t A B rest) [114] := by
  intro hv
  have hr : Selector.realizes t A B 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 647) (rev := false) (d := 14) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 100 15 126 3 112 = [114] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23414 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 647 → positive (val t A B rest) [136] := by
  intro hv
  have hr : Selector.realizes t A B 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 647) (rev := false) (d := 14) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 100 15 126 6 104 = [136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23444 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 647 → positive (val t A B rest) [121, 124, 127] := by
  intro hv
  have hr : Selector.realizes t A B 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 647) (rev := false) (d := 14) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 100 15 126 9 70 = [121, 124, 127] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23445 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 648 → positive (val t A B rest) [21, 24, 27] := by
  intro hv
  have hr : Selector.realizes t B A 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 648) (rev := true) (d := 14) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 126 9 70 = [21, 24, 27] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23530 (agree : Realizes G t 39666) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [633, 635, 637, 639, 641, 643, 645, 647] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 14, ∀ j ∉ Joint.decode 14, Census.bit 39666 i j = true →
      (112 : Nat).testBit i.val ≠ (112 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 14) :=
    ⟨by decide,fun i => (112 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 14).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 14 →
      (univ \ Joint.decode 14).min' (by decide) ∈ J →
      ∃ i ∈ ([113, 97, 81, 65, 49, 33, 17, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 633) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 633) (rev := false) (d := 14) (i := 113) (by decide) rfl).mpr
      (show Selector.realizes t A B 14 113 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 635) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 635) (rev := false) (d := 14) (i := 97) (by decide) rfl).mpr
      (show Selector.realizes t A B 14 97 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 637) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 637) (rev := false) (d := 14) (i := 81) (by decide) rfl).mpr
      (show Selector.realizes t A B 14 81 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 639) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 639) (rev := false) (d := 14) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t A B 14 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 641) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 641) (rev := false) (d := 14) (i := 49) (by decide) rfl).mpr
      (show Selector.realizes t A B 14 49 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 643) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 643) (rev := false) (d := 14) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t A B 14 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 645) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 645) (rev := false) (d := 14) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t A B 14 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 647) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 647) (rev := false) (d := 14) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 14 1 from ⟨z,hi⟩)

theorem row23531 (agree : Realizes G t 39666) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [634, 636, 638, 640, 642, 644, 646, 648] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 14, ∀ j ∉ Joint.decode 14, Census.bit 39666 i j = true →
      (112 : Nat).testBit i.val ≠ (112 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 14) :=
    ⟨by decide,fun i => (112 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 14).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 14 →
      (univ \ Joint.decode 14).min' (by decide) ∈ J →
      ∃ i ∈ ([113, 97, 81, 65, 49, 33, 17, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 634) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 634) (rev := true) (d := 14) (i := 113) (by decide) rfl).mpr
      (show Selector.realizes t B A 14 113 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 636) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 636) (rev := true) (d := 14) (i := 97) (by decide) rfl).mpr
      (show Selector.realizes t B A 14 97 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 638) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 638) (rev := true) (d := 14) (i := 81) (by decide) rfl).mpr
      (show Selector.realizes t B A 14 81 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 640) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 640) (rev := true) (d := 14) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t B A 14 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 642) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 642) (rev := true) (d := 14) (i := 49) (by decide) rfl).mpr
      (show Selector.realizes t B A 14 49 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 644) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 644) (rev := true) (d := 14) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t B A 14 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 646) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 646) (rev := true) (d := 14) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t B A 14 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 648) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 648) (rev := true) (d := 14) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 14 1 from ⟨z,hi⟩)

theorem row23532 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 649 → positive (val t A B rest) [149, 152] := by
  intro hv
  have hr : Selector.realizes t A B 13 114 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 649) (rev := false) (d := 13) (i := 114) (by decide) rfl).mp hv
  have h : rowsFast raw 100 127 13 84 9 = [149, 152] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23533 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 650 → positive (val t A B rest) [49, 52] := by
  intro hv
  have hr : Selector.realizes t B A 13 114 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 650) (rev := true) (d := 13) (i := 114) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 13 84 9 = [49, 52] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23536 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 649 → positive (val t A B rest) [121, 124, 127] := by
  intro hv
  have hr : Selector.realizes t A B 13 114 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 649) (rev := false) (d := 13) (i := 114) (by decide) rfl).mp hv
  have h : rowsFast raw 100 127 13 70 9 = [121, 124, 127] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23537 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 650 → positive (val t A B rest) [21, 24, 27] := by
  intro hv
  have hr : Selector.realizes t B A 13 114 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 650) (rev := true) (d := 13) (i := 114) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 13 70 9 = [21, 24, 27] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23606 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 651 → positive (val t A B rest) [121, 124, 127] := by
  intro hv
  have hr : Selector.realizes t A B 13 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 651) (rev := false) (d := 13) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 100 111 29 70 9 = [121, 124, 127] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23607 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 652 → positive (val t A B rest) [21, 24, 27] := by
  intro hv
  have hr : Selector.realizes t B A 13 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 652) (rev := true) (d := 13) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 29 70 9 = [21, 24, 27] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23608 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 651 → positive (val t A B rest) [148, 149, 150] := by
  intro hv
  have hr : Selector.realizes t A B 13 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 651) (rev := false) (d := 13) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 100 111 29 41 20 = [148, 149, 150] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23609 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 652 → positive (val t A B rest) [48, 49, 50] := by
  intro hv
  have hr : Selector.realizes t B A 13 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 652) (rev := true) (d := 13) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 29 41 20 = [48, 49, 50] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23692 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 653 → positive (val t A B rest) [121] := by
  intro hv
  have hr : Selector.realizes t A B 13 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 653) (rev := false) (d := 13) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 100 95 45 70 41 = [121] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23693 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 654 → positive (val t A B rest) [21] := by
  intro hv
  have hr : Selector.realizes t B A 13 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 654) (rev := true) (d := 13) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 45 70 41 = [21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23697 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 654 → positive (val t A B rest) [35] := by
  intro hv
  have hr : Selector.realizes t B A 13 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 654) (rev := true) (d := 13) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 45 70 40 = [35] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23698 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 653 → positive (val t A B rest) [149] := by
  intro hv
  have hr : Selector.realizes t A B 13 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 653) (rev := false) (d := 13) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 100 95 45 84 41 = [149] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23699 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 654 → positive (val t A B rest) [49] := by
  intro hv
  have hr : Selector.realizes t B A 13 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 654) (rev := true) (d := 13) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 45 84 41 = [49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23709 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 654 → positive (val t A B rest) [22, 23] := by
  intro hv
  have hr : Selector.realizes t B A 13 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 654) (rev := true) (d := 13) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 45 6 41 = [22, 23] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23721 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 654 → positive (val t A B rest) [1, 73] := by
  intro hv
  have hr : Selector.realizes t B A 13 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 654) (rev := true) (d := 13) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 45 84 40 = [1, 73] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23784 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 655 → positive (val t A B rest) [121] := by
  intro hv
  have hr : Selector.realizes t A B 13 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 655) (rev := false) (d := 13) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 100 79 61 70 41 = [121] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23785 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 656 → positive (val t A B rest) [21] := by
  intro hv
  have hr : Selector.realizes t B A 13 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 656) (rev := true) (d := 13) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 61 70 41 = [21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23786 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 655 → positive (val t A B rest) [131] := by
  intro hv
  have hr : Selector.realizes t A B 13 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 655) (rev := false) (d := 13) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 100 79 61 70 33 = [131] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23789 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 656 → positive (val t A B rest) [35] := by
  intro hv
  have hr : Selector.realizes t B A 13 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 656) (rev := true) (d := 13) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 61 70 40 = [35] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23791 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 656 → positive (val t A B rest) [22, 23] := by
  intro hv
  have hr : Selector.realizes t B A 13 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 656) (rev := true) (d := 13) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 61 6 41 = [22, 23] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23800 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 655 → positive (val t A B rest) [149, 156] := by
  intro hv
  have hr : Selector.realizes t A B 13 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 655) (rev := false) (d := 13) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 100 79 61 68 41 = [149, 156] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23801 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 656 → positive (val t A B rest) [49, 56] := by
  intro hv
  have hr : Selector.realizes t B A 13 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 656) (rev := true) (d := 13) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 61 68 41 = [49, 56] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23898 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 657 → positive (val t A B rest) [121, 149, 156] := by
  intro hv
  have hr : Selector.realizes t A B 13 50 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 657) (rev := false) (d := 13) (i := 50) (by decide) rfl).mp hv
  have h : rowsFast raw 100 63 77 41 68 = [121, 149, 156] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23899 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 658 → positive (val t A B rest) [21, 49, 56] := by
  intro hv
  have hr : Selector.realizes t B A 13 50 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 658) (rev := true) (d := 13) (i := 50) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 77 41 68 = [21, 49, 56] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23990 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 659 → positive (val t A B rest) [149] := by
  intro hv
  have hr : Selector.realizes t A B 13 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 659) (rev := false) (d := 13) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 100 47 93 41 84 = [149] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23991 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 660 → positive (val t A B rest) [49] := by
  intro hv
  have hr : Selector.realizes t B A 13 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 660) (rev := true) (d := 13) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 93 41 84 = [49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23993 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 660 → positive (val t A B rest) [52] := by
  intro hv
  have hr : Selector.realizes t B A 13 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 660) (rev := true) (d := 13) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 93 9 84 = [52] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24001 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 660 → positive (val t A B rest) [21, 56] := by
  intro hv
  have hr : Selector.realizes t B A 13 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 660) (rev := true) (d := 13) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 93 41 68 = [21, 56] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24005 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 660 → positive (val t A B rest) [1, 73] := by
  intro hv
  have hr : Selector.realizes t B A 13 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 660) (rev := true) (d := 13) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 93 40 84 = [1, 73] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24080 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 661 → positive (val t A B rest) [136] := by
  intro hv
  have hr : Selector.realizes t A B 13 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 661) (rev := false) (d := 13) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 100 31 109 6 104 = [136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row24081 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 662 → positive (val t A B rest) [36] := by
  intro hv
  have hr : Selector.realizes t B A 13 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 662) (rev := true) (d := 13) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 109 6 104 = [36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24094 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 661 → positive (val t A B rest) [121, 122, 123] := by
  intro hv
  have hr : Selector.realizes t A B 13 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 661) (rev := false) (d := 13) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 100 31 109 6 41 = [121, 122, 123] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row24095 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 662 → positive (val t A B rest) [21, 22, 23] := by
  intro hv
  have hr : Selector.realizes t B A 13 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 662) (rev := true) (d := 13) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 109 6 41 = [21, 22, 23] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24100 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 661 → positive (val t A B rest) [148, 149, 150] := by
  intro hv
  have hr : Selector.realizes t A B 13 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 661) (rev := false) (d := 13) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 100 31 109 20 41 = [148, 149, 150] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row24101 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 662 → positive (val t A B rest) [48, 49, 50] := by
  intro hv
  have hr : Selector.realizes t B A 13 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 662) (rev := true) (d := 13) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 109 20 41 = [48, 49, 50] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24192 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 663 → positive (val t A B rest) [114] := by
  intro hv
  have hr : Selector.realizes t A B 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 663) (rev := false) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 100 15 125 3 112 = [114] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row24193 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 664 → positive (val t A B rest) [14] := by
  intro hv
  have hr : Selector.realizes t B A 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 664) (rev := true) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 125 3 112 = [14] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24194 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 663 → positive (val t A B rest) [136] := by
  intro hv
  have hr : Selector.realizes t A B 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 663) (rev := false) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 100 15 125 6 104 = [136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row24195 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 664 → positive (val t A B rest) [36] := by
  intro hv
  have hr : Selector.realizes t B A 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 664) (rev := true) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 125 6 104 = [36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24209 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 664 → positive (val t A B rest) [49, 52] := by
  intro hv
  have hr : Selector.realizes t B A 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 664) (rev := true) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 125 9 84 = [49, 52] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24224 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 663 → positive (val t A B rest) [121, 122, 123] := by
  intro hv
  have hr : Selector.realizes t A B 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 663) (rev := false) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 100 15 125 6 41 = [121, 122, 123] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row24225 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 664 → positive (val t A B rest) [21, 22, 23] := by
  intro hv
  have hr : Selector.realizes t B A 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 664) (rev := true) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 125 6 41 = [21, 22, 23] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24312 (agree : Realizes G t 39666) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [649, 651, 653, 655, 657, 659, 661, 663] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 13, ∀ j ∉ Joint.decode 13, Census.bit 39666 i j = true →
      (112 : Nat).testBit i.val ≠ (112 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 13) :=
    ⟨by decide,fun i => (112 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 13).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 13 →
      (univ \ Joint.decode 13).min' (by decide) ∈ J →
      ∃ i ∈ ([114, 98, 82, 66, 50, 34, 18, 2] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 649) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 649) (rev := false) (d := 13) (i := 114) (by decide) rfl).mpr
      (show Selector.realizes t A B 13 114 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 651) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 651) (rev := false) (d := 13) (i := 98) (by decide) rfl).mpr
      (show Selector.realizes t A B 13 98 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 653) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 653) (rev := false) (d := 13) (i := 82) (by decide) rfl).mpr
      (show Selector.realizes t A B 13 82 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 655) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 655) (rev := false) (d := 13) (i := 66) (by decide) rfl).mpr
      (show Selector.realizes t A B 13 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 657) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 657) (rev := false) (d := 13) (i := 50) (by decide) rfl).mpr
      (show Selector.realizes t A B 13 50 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 659) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 659) (rev := false) (d := 13) (i := 34) (by decide) rfl).mpr
      (show Selector.realizes t A B 13 34 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 661) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 661) (rev := false) (d := 13) (i := 18) (by decide) rfl).mpr
      (show Selector.realizes t A B 13 18 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 663) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 663) (rev := false) (d := 13) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t A B 13 2 from ⟨z,hi⟩)

theorem row24313 (agree : Realizes G t 39666) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [650, 652, 654, 656, 658, 660, 662, 664] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 13, ∀ j ∉ Joint.decode 13, Census.bit 39666 i j = true →
      (112 : Nat).testBit i.val ≠ (112 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 13) :=
    ⟨by decide,fun i => (112 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 13).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 13 →
      (univ \ Joint.decode 13).min' (by decide) ∈ J →
      ∃ i ∈ ([114, 98, 82, 66, 50, 34, 18, 2] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 650) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 650) (rev := true) (d := 13) (i := 114) (by decide) rfl).mpr
      (show Selector.realizes t B A 13 114 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 652) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 652) (rev := true) (d := 13) (i := 98) (by decide) rfl).mpr
      (show Selector.realizes t B A 13 98 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 654) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 654) (rev := true) (d := 13) (i := 82) (by decide) rfl).mpr
      (show Selector.realizes t B A 13 82 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 656) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 656) (rev := true) (d := 13) (i := 66) (by decide) rfl).mpr
      (show Selector.realizes t B A 13 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 658) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 658) (rev := true) (d := 13) (i := 50) (by decide) rfl).mpr
      (show Selector.realizes t B A 13 50 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 660) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 660) (rev := true) (d := 13) (i := 34) (by decide) rfl).mpr
      (show Selector.realizes t B A 13 34 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 662) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 662) (rev := true) (d := 13) (i := 18) (by decide) rfl).mpr
      (show Selector.realizes t B A 13 18 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 664) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 664) (rev := true) (d := 13) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t B A 13 2 from ⟨z,hi⟩)

theorem row24337 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 666 → positive (val t A B rest) [21, 24, 27] := by
  intro hv
  have hr : Selector.realizes t B A 11 116 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 666) (rev := true) (d := 11) (i := 116) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 11 70 9 = [21, 24, 27] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24413 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 668 → positive (val t A B rest) [21, 24, 27] := by
  intro hv
  have hr : Selector.realizes t B A 11 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 668) (rev := true) (d := 11) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 27 70 9 = [21, 24, 27] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24473 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 670 → positive (val t A B rest) [49] := by
  intro hv
  have hr : Selector.realizes t B A 11 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 670) (rev := true) (d := 11) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 43 84 41 = [49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24593 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 672 → positive (val t A B rest) [24, 27] := by
  intro hv
  have hr : Selector.realizes t B A 11 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 672) (rev := true) (d := 11) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 59 70 9 = [24, 27] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24689 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 674 → positive (val t A B rest) [21, 48, 55] := by
  intro hv
  have hr : Selector.realizes t B A 11 52 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 674) (rev := true) (d := 11) (i := 52) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 75 41 66 = [21, 48, 55] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24813 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 676 → positive (val t A B rest) [22, 49, 57] := by
  intro hv
  have hr : Selector.realizes t B A 11 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 676) (rev := true) (d := 11) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 91 41 80 = [22, 49, 57] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24909 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 678 → positive (val t A B rest) [21, 22, 23] := by
  intro hv
  have hr : Selector.realizes t B A 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 678) (rev := true) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 107 6 41 = [21, 22, 23] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row25039 (agree : Realizes G t 39666) (rest : Nat → Prop) :
    val t A B rest 680 → positive (val t A B rest) [21, 22, 23] := by
  intro hv
  have hr : Selector.realizes t B A 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 680) (rev := true) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 123 6 41 = [21, 22, 23] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row25121 (agree : Realizes G t 39666) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [666, 668, 670, 672, 674, 676, 678, 680] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 11, ∀ j ∉ Joint.decode 11, Census.bit 39666 i j = true →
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
  · refine positive_of_mem (i := 666) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 666) (rev := true) (d := 11) (i := 116) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 116 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 668) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 668) (rev := true) (d := 11) (i := 100) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 100 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 670) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 670) (rev := true) (d := 11) (i := 84) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 84 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 672) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 672) (rev := true) (d := 11) (i := 68) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 68 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 674) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 674) (rev := true) (d := 11) (i := 52) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 52 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 676) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 676) (rev := true) (d := 11) (i := 36) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 36 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 678) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 678) (rev := true) (d := 11) (i := 20) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 20 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 680) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 680) (rev := true) (d := 11) (i := 4) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 4 from ⟨z,hi⟩)

#print axioms matched
end Section6Pilot.Attach39666
