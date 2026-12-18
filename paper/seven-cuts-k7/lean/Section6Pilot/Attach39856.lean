import Section6Pilot.SlotCheckFast
import Section6Pilot.IndexBasic39856
namespace Section6Pilot.Attach39856
open C21 C21.Graph Finset Section6Pilot.Hub Section6Pilot.Route Section6Pilot.Joint
open Family Section6Pilot.Membership IndexBasic IndexBasic.Mask39856 SlotCheck SlotCheckFast
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
def raw : List Raw := [[7, 104, 16], [7, 40, 80], [7, 40, 16, 64], [7, 72, 48], [7, 8, 112], [7, 8, 48, 64], [7, 72, 16, 32], [7, 8, 80, 32], [7, 8, 16, 96], [7, 8, 16, 32, 64], [3, 68, 40, 16], [3, 4, 104, 16], [3, 4, 40, 80], [3, 4, 40, 16, 64], [3, 68, 8, 48], [3, 4, 72, 48], [3, 4, 8, 112], [3, 4, 8, 48, 64], [3, 68, 8, 16, 32], [3, 4, 72, 16, 32], [3, 4, 8, 80, 32], [3, 4, 8, 16, 96], [3, 4, 8, 16, 32, 64], [5, 66, 40, 16], [5, 2, 104, 16], [5, 2, 40, 80], [5, 2, 40, 16, 64], [5, 66, 8, 48], [5, 2, 72, 48], [5, 2, 8, 112], [5, 2, 8, 48, 64], [5, 66, 8, 16, 32], [5, 2, 72, 16, 32], [5, 2, 8, 80, 32], [5, 2, 8, 16, 96], [5, 2, 8, 16, 32, 64], [41, 70, 16], [41, 6, 80], [41, 6, 16, 64], [9, 70, 48], [9, 6, 112], [9, 6, 48, 64], [9, 70, 16, 32], [9, 6, 80, 32], [9, 6, 16, 96], [9, 6, 16, 32, 64], [49, 70, 8], [49, 6, 72], [49, 6, 8, 64], [17, 70, 40], [17, 6, 104], [17, 6, 40, 64], [17, 70, 8, 32], [17, 6, 72, 32], [17, 6, 8, 96], [17, 6, 8, 32, 64], [33, 70, 8, 16], [33, 6, 72, 16], [33, 6, 8, 80], [33, 6, 8, 16, 64], [1, 70, 40, 16], [1, 6, 104, 16], [1, 6, 40, 80], [1, 6, 40, 16, 64], [1, 70, 8, 48], [1, 6, 72, 48], [1, 6, 8, 112], [1, 6, 8, 48, 64], [1, 70, 8, 16, 32], [1, 6, 72, 16, 32], [1, 6, 8, 80, 32], [1, 6, 8, 16, 96], [1, 6, 8, 16, 32, 64], [41, 66, 4, 16], [41, 2, 68, 16], [41, 2, 4, 80], [41, 2, 4, 16, 64], [9, 66, 4, 48], [9, 2, 68, 48], [9, 2, 4, 112], [9, 2, 4, 48, 64], [9, 66, 4, 16, 32], [9, 2, 68, 16, 32], [9, 2, 4, 80, 32], [9, 2, 4, 16, 96], [9, 2, 4, 16, 32, 64], [49, 66, 4, 8], [49, 2, 68, 8], [49, 2, 4, 72], [49, 2, 4, 8, 64], [17, 66, 4, 40], [17, 2, 68, 40], [17, 2, 4, 104], [17, 2, 4, 40, 64], [17, 66, 4, 8, 32], [17, 2, 68, 8, 32], [17, 2, 4, 72, 32], [17, 2, 4, 8, 96], [17, 2, 4, 8, 32, 64], [33, 66, 4, 8, 16], [33, 2, 68, 8, 16], [33, 2, 4, 72, 16], [33, 2, 4, 8, 80], [33, 2, 4, 8, 16, 64], [1, 66, 4, 40, 16], [1, 2, 68, 40, 16], [1, 2, 4, 104, 16], [1, 2, 4, 40, 80], [1, 2, 4, 40, 16, 64], [1, 66, 4, 8, 48], [1, 2, 68, 8, 48], [1, 2, 4, 72, 48], [1, 2, 4, 8, 112], [1, 2, 4, 8, 48, 64], [1, 66, 4, 8, 16, 32], [1, 2, 68, 8, 16, 32], [1, 2, 4, 72, 16, 32], [1, 2, 4, 8, 80, 32], [1, 2, 4, 8, 16, 96]]
def lookup : Nat → Option Selector.Spec
  | 239 => some ⟨false,112,15⟩
  | 240 => some ⟨true,112,15⟩
  | 241 => some ⟨false,112,13⟩
  | 242 => some ⟨true,112,13⟩
  | 243 => some ⟨false,112,11⟩
  | 244 => some ⟨true,112,11⟩
  | 245 => some ⟨false,112,9⟩
  | 246 => some ⟨true,112,9⟩
  | 247 => some ⟨false,112,7⟩
  | 248 => some ⟨true,112,7⟩
  | 249 => some ⟨false,112,5⟩
  | 250 => some ⟨true,112,5⟩
  | 251 => some ⟨false,112,3⟩
  | 252 => some ⟨true,112,3⟩
  | 253 => some ⟨false,112,1⟩
  | 254 => some ⟨true,112,1⟩
  | 255 => some ⟨false,104,23⟩
  | 256 => some ⟨true,104,23⟩
  | 257 => some ⟨false,104,21⟩
  | 258 => some ⟨true,104,21⟩
  | 259 => some ⟨false,104,19⟩
  | 260 => some ⟨true,104,19⟩
  | 261 => some ⟨false,104,17⟩
  | 262 => some ⟨true,104,17⟩
  | 263 => some ⟨false,104,7⟩
  | 264 => some ⟨true,104,7⟩
  | 265 => some ⟨false,104,5⟩
  | 266 => some ⟨true,104,5⟩
  | 267 => some ⟨false,104,3⟩
  | 268 => some ⟨true,104,3⟩
  | 269 => some ⟨false,104,1⟩
  | 270 => some ⟨true,104,1⟩
  | 271 => some ⟨false,88,39⟩
  | 272 => some ⟨true,88,39⟩
  | 273 => some ⟨false,88,37⟩
  | 274 => some ⟨true,88,37⟩
  | 275 => some ⟨false,88,35⟩
  | 276 => some ⟨true,88,35⟩
  | 277 => some ⟨false,88,33⟩
  | 278 => some ⟨true,88,33⟩
  | 279 => some ⟨false,88,7⟩
  | 280 => some ⟨true,88,7⟩
  | 281 => some ⟨false,88,5⟩
  | 282 => some ⟨true,88,5⟩
  | 283 => some ⟨false,88,3⟩
  | 284 => some ⟨true,88,3⟩
  | 285 => some ⟨false,88,1⟩
  | 286 => some ⟨true,88,1⟩
  | 287 => some ⟨false,84,43⟩
  | 288 => some ⟨true,84,43⟩
  | 289 => some ⟨false,84,41⟩
  | 290 => some ⟨true,84,41⟩
  | 291 => some ⟨false,84,35⟩
  | 292 => some ⟨true,84,35⟩
  | 293 => some ⟨false,84,33⟩
  | 294 => some ⟨true,84,33⟩
  | 295 => some ⟨false,84,11⟩
  | 296 => some ⟨true,84,11⟩
  | 297 => some ⟨false,84,9⟩
  | 298 => some ⟨true,84,9⟩
  | 299 => some ⟨false,84,3⟩
  | 300 => some ⟨true,84,3⟩
  | 301 => some ⟨false,84,1⟩
  | 302 => some ⟨true,84,1⟩
  | 303 => some ⟨false,82,45⟩
  | 304 => some ⟨true,82,45⟩
  | 305 => some ⟨false,82,41⟩
  | 306 => some ⟨true,82,41⟩
  | 307 => some ⟨false,82,37⟩
  | 308 => some ⟨true,82,37⟩
  | 309 => some ⟨false,82,33⟩
  | 310 => some ⟨true,82,33⟩
  | 311 => some ⟨false,82,13⟩
  | 312 => some ⟨true,82,13⟩
  | 313 => some ⟨false,82,9⟩
  | 314 => some ⟨true,82,9⟩
  | 315 => some ⟨false,82,5⟩
  | 316 => some ⟨true,82,5⟩
  | 317 => some ⟨false,82,1⟩
  | 318 => some ⟨true,82,1⟩
  | 319 => some ⟨false,81,46⟩
  | 320 => some ⟨true,81,46⟩
  | 321 => some ⟨false,81,42⟩
  | 322 => some ⟨true,81,42⟩
  | 323 => some ⟨false,81,38⟩
  | 324 => some ⟨true,81,38⟩
  | 325 => some ⟨false,81,34⟩
  | 326 => some ⟨true,81,34⟩
  | 327 => some ⟨false,81,14⟩
  | 328 => some ⟨true,81,14⟩
  | 329 => some ⟨false,81,10⟩
  | 330 => some ⟨true,81,10⟩
  | 331 => some ⟨false,81,6⟩
  | 332 => some ⟨true,81,6⟩
  | 333 => some ⟨false,81,2⟩
  | 334 => some ⟨true,81,2⟩
  | 335 => some ⟨false,76,51⟩
  | 336 => some ⟨true,76,51⟩
  | 337 => some ⟨false,76,49⟩
  | 338 => some ⟨true,76,49⟩
  | 339 => some ⟨false,76,35⟩
  | 340 => some ⟨true,76,35⟩
  | 341 => some ⟨false,76,33⟩
  | 342 => some ⟨true,76,33⟩
  | 343 => some ⟨false,76,19⟩
  | 344 => some ⟨true,76,19⟩
  | 345 => some ⟨false,76,17⟩
  | 346 => some ⟨true,76,17⟩
  | 347 => some ⟨false,76,3⟩
  | 348 => some ⟨true,76,3⟩
  | 349 => some ⟨false,76,1⟩
  | 350 => some ⟨true,76,1⟩
  | 351 => some ⟨false,74,53⟩
  | 352 => some ⟨true,74,53⟩
  | 353 => some ⟨false,74,49⟩
  | 354 => some ⟨true,74,49⟩
  | 355 => some ⟨false,74,37⟩
  | 356 => some ⟨true,74,37⟩
  | 357 => some ⟨false,74,33⟩
  | 358 => some ⟨true,74,33⟩
  | 359 => some ⟨false,74,21⟩
  | 360 => some ⟨true,74,21⟩
  | 361 => some ⟨false,74,17⟩
  | 362 => some ⟨true,74,17⟩
  | 363 => some ⟨false,74,5⟩
  | 364 => some ⟨true,74,5⟩
  | 365 => some ⟨false,74,1⟩
  | 366 => some ⟨true,74,1⟩
  | 367 => some ⟨false,73,54⟩
  | 368 => some ⟨true,73,54⟩
  | 369 => some ⟨false,73,50⟩
  | 370 => some ⟨true,73,50⟩
  | 371 => some ⟨false,73,38⟩
  | 372 => some ⟨true,73,38⟩
  | 373 => some ⟨false,73,34⟩
  | 374 => some ⟨true,73,34⟩
  | 375 => some ⟨false,73,22⟩
  | 376 => some ⟨true,73,22⟩
  | 377 => some ⟨false,73,18⟩
  | 378 => some ⟨true,73,18⟩
  | 379 => some ⟨false,73,6⟩
  | 380 => some ⟨true,73,6⟩
  | 381 => some ⟨false,73,2⟩
  | 382 => some ⟨true,73,2⟩
  | 383 => some ⟨false,70,57⟩
  | 384 => some ⟨true,70,57⟩
  | 385 => some ⟨false,70,49⟩
  | 386 => some ⟨true,70,49⟩
  | 387 => some ⟨false,70,41⟩
  | 388 => some ⟨true,70,41⟩
  | 389 => some ⟨false,70,33⟩
  | 390 => some ⟨true,70,33⟩
  | 391 => some ⟨false,70,25⟩
  | 392 => some ⟨true,70,25⟩
  | 393 => some ⟨false,70,17⟩
  | 394 => some ⟨true,70,17⟩
  | 395 => some ⟨false,70,9⟩
  | 396 => some ⟨true,70,9⟩
  | 397 => some ⟨false,70,1⟩
  | 398 => some ⟨true,70,1⟩
  | 399 => some ⟨false,56,71⟩
  | 400 => some ⟨true,56,71⟩
  | 401 => some ⟨false,56,69⟩
  | 402 => some ⟨true,56,69⟩
  | 403 => some ⟨false,56,67⟩
  | 404 => some ⟨true,56,67⟩
  | 405 => some ⟨false,56,65⟩
  | 406 => some ⟨true,56,65⟩
  | 407 => some ⟨false,56,7⟩
  | 408 => some ⟨true,56,7⟩
  | 409 => some ⟨false,56,5⟩
  | 410 => some ⟨true,56,5⟩
  | 411 => some ⟨false,56,3⟩
  | 412 => some ⟨true,56,3⟩
  | 413 => some ⟨false,56,1⟩
  | 414 => some ⟨true,56,1⟩
  | 415 => some ⟨false,52,75⟩
  | 416 => some ⟨true,52,75⟩
  | 417 => some ⟨false,52,73⟩
  | 418 => some ⟨true,52,73⟩
  | 419 => some ⟨false,52,67⟩
  | 420 => some ⟨true,52,67⟩
  | 421 => some ⟨false,52,65⟩
  | 422 => some ⟨true,52,65⟩
  | 423 => some ⟨false,52,11⟩
  | 424 => some ⟨true,52,11⟩
  | 425 => some ⟨false,52,9⟩
  | 426 => some ⟨true,52,9⟩
  | 427 => some ⟨false,52,3⟩
  | 428 => some ⟨true,52,3⟩
  | 429 => some ⟨false,52,1⟩
  | 430 => some ⟨true,52,1⟩
  | 431 => some ⟨false,50,77⟩
  | 432 => some ⟨true,50,77⟩
  | 433 => some ⟨false,50,73⟩
  | 434 => some ⟨true,50,73⟩
  | 435 => some ⟨false,50,69⟩
  | 436 => some ⟨true,50,69⟩
  | 437 => some ⟨false,50,65⟩
  | 438 => some ⟨true,50,65⟩
  | 439 => some ⟨false,50,13⟩
  | 440 => some ⟨true,50,13⟩
  | 441 => some ⟨false,50,9⟩
  | 442 => some ⟨true,50,9⟩
  | 443 => some ⟨false,50,5⟩
  | 444 => some ⟨true,50,5⟩
  | 445 => some ⟨false,50,1⟩
  | 446 => some ⟨true,50,1⟩
  | 447 => some ⟨false,49,78⟩
  | 448 => some ⟨true,49,78⟩
  | 449 => some ⟨false,49,74⟩
  | 450 => some ⟨true,49,74⟩
  | 451 => some ⟨false,49,70⟩
  | 452 => some ⟨true,49,70⟩
  | 453 => some ⟨false,49,66⟩
  | 454 => some ⟨true,49,66⟩
  | 455 => some ⟨false,49,14⟩
  | 456 => some ⟨true,49,14⟩
  | 457 => some ⟨false,49,10⟩
  | 458 => some ⟨true,49,10⟩
  | 459 => some ⟨false,49,6⟩
  | 460 => some ⟨true,49,6⟩
  | 461 => some ⟨false,49,2⟩
  | 462 => some ⟨true,49,2⟩
  | 463 => some ⟨false,44,83⟩
  | 464 => some ⟨true,44,83⟩
  | 465 => some ⟨false,44,81⟩
  | 466 => some ⟨true,44,81⟩
  | 467 => some ⟨false,44,67⟩
  | 468 => some ⟨true,44,67⟩
  | 469 => some ⟨false,44,65⟩
  | 470 => some ⟨true,44,65⟩
  | 471 => some ⟨false,44,19⟩
  | 472 => some ⟨true,44,19⟩
  | 473 => some ⟨false,44,17⟩
  | 474 => some ⟨true,44,17⟩
  | 475 => some ⟨false,44,3⟩
  | 476 => some ⟨true,44,3⟩
  | 477 => some ⟨false,44,1⟩
  | 478 => some ⟨true,44,1⟩
  | 479 => some ⟨false,42,85⟩
  | 480 => some ⟨true,42,85⟩
  | 481 => some ⟨false,42,81⟩
  | 482 => some ⟨true,42,81⟩
  | 483 => some ⟨false,42,69⟩
  | 484 => some ⟨true,42,69⟩
  | 485 => some ⟨false,42,65⟩
  | 486 => some ⟨true,42,65⟩
  | 487 => some ⟨false,42,21⟩
  | 488 => some ⟨true,42,21⟩
  | 489 => some ⟨false,42,17⟩
  | 490 => some ⟨true,42,17⟩
  | 491 => some ⟨false,42,5⟩
  | 492 => some ⟨true,42,5⟩
  | 493 => some ⟨false,42,1⟩
  | 494 => some ⟨true,42,1⟩
  | 495 => some ⟨false,41,86⟩
  | 496 => some ⟨true,41,86⟩
  | 497 => some ⟨false,41,82⟩
  | 498 => some ⟨true,41,82⟩
  | 499 => some ⟨false,41,70⟩
  | 500 => some ⟨true,41,70⟩
  | 501 => some ⟨false,41,66⟩
  | 502 => some ⟨true,41,66⟩
  | 503 => some ⟨false,41,22⟩
  | 504 => some ⟨true,41,22⟩
  | 505 => some ⟨false,41,18⟩
  | 506 => some ⟨true,41,18⟩
  | 507 => some ⟨false,41,6⟩
  | 508 => some ⟨true,41,6⟩
  | 509 => some ⟨false,41,2⟩
  | 510 => some ⟨true,41,2⟩
  | 511 => some ⟨false,38,89⟩
  | 512 => some ⟨true,38,89⟩
  | 513 => some ⟨false,38,81⟩
  | 514 => some ⟨true,38,81⟩
  | 515 => some ⟨false,38,73⟩
  | 516 => some ⟨true,38,73⟩
  | 517 => some ⟨false,38,65⟩
  | 518 => some ⟨true,38,65⟩
  | 519 => some ⟨false,38,25⟩
  | 520 => some ⟨true,38,25⟩
  | 521 => some ⟨false,38,17⟩
  | 522 => some ⟨true,38,17⟩
  | 523 => some ⟨false,38,9⟩
  | 524 => some ⟨true,38,9⟩
  | 525 => some ⟨false,38,1⟩
  | 526 => some ⟨true,38,1⟩
  | 527 => some ⟨false,28,99⟩
  | 528 => some ⟨true,28,99⟩
  | 529 => some ⟨false,28,97⟩
  | 530 => some ⟨true,28,97⟩
  | 531 => some ⟨false,28,67⟩
  | 532 => some ⟨true,28,67⟩
  | 533 => some ⟨false,28,65⟩
  | 534 => some ⟨true,28,65⟩
  | 535 => some ⟨false,28,35⟩
  | 536 => some ⟨true,28,35⟩
  | 537 => some ⟨false,28,33⟩
  | 538 => some ⟨true,28,33⟩
  | 539 => some ⟨false,28,3⟩
  | 540 => some ⟨true,28,3⟩
  | 541 => some ⟨false,28,1⟩
  | 542 => some ⟨true,28,1⟩
  | 543 => some ⟨false,26,101⟩
  | 544 => some ⟨true,26,101⟩
  | 545 => some ⟨false,26,97⟩
  | 546 => some ⟨true,26,97⟩
  | 547 => some ⟨false,26,69⟩
  | 548 => some ⟨true,26,69⟩
  | 549 => some ⟨false,26,65⟩
  | 550 => some ⟨true,26,65⟩
  | 551 => some ⟨false,26,37⟩
  | 552 => some ⟨true,26,37⟩
  | 553 => some ⟨false,26,33⟩
  | 554 => some ⟨true,26,33⟩
  | 555 => some ⟨false,26,5⟩
  | 556 => some ⟨true,26,5⟩
  | 557 => some ⟨false,26,1⟩
  | 558 => some ⟨true,26,1⟩
  | 559 => some ⟨false,25,102⟩
  | 560 => some ⟨true,25,102⟩
  | 561 => some ⟨false,25,98⟩
  | 562 => some ⟨true,25,98⟩
  | 563 => some ⟨false,25,70⟩
  | 564 => some ⟨true,25,70⟩
  | 565 => some ⟨false,25,66⟩
  | 566 => some ⟨true,25,66⟩
  | 567 => some ⟨false,25,38⟩
  | 568 => some ⟨true,25,38⟩
  | 569 => some ⟨false,25,34⟩
  | 570 => some ⟨true,25,34⟩
  | 571 => some ⟨false,25,6⟩
  | 572 => some ⟨true,25,6⟩
  | 573 => some ⟨false,25,2⟩
  | 574 => some ⟨true,25,2⟩
  | 575 => some ⟨false,22,105⟩
  | 576 => some ⟨true,22,105⟩
  | 577 => some ⟨false,22,97⟩
  | 578 => some ⟨true,22,97⟩
  | 579 => some ⟨false,22,73⟩
  | 580 => some ⟨true,22,73⟩
  | 581 => some ⟨false,22,65⟩
  | 582 => some ⟨true,22,65⟩
  | 583 => some ⟨false,22,41⟩
  | 584 => some ⟨true,22,41⟩
  | 585 => some ⟨false,22,33⟩
  | 586 => some ⟨true,22,33⟩
  | 587 => some ⟨false,22,9⟩
  | 588 => some ⟨true,22,9⟩
  | 589 => some ⟨false,22,1⟩
  | 590 => some ⟨true,22,1⟩
  | 591 => some ⟨false,21,106⟩
  | 592 => some ⟨true,21,106⟩
  | 593 => some ⟨false,21,98⟩
  | 594 => some ⟨true,21,98⟩
  | 595 => some ⟨false,21,74⟩
  | 596 => some ⟨true,21,74⟩
  | 597 => some ⟨false,21,66⟩
  | 598 => some ⟨true,21,66⟩
  | 599 => some ⟨false,21,42⟩
  | 600 => some ⟨true,21,42⟩
  | 601 => some ⟨false,21,34⟩
  | 602 => some ⟨true,21,34⟩
  | 603 => some ⟨false,21,10⟩
  | 604 => some ⟨true,21,10⟩
  | 605 => some ⟨false,21,2⟩
  | 606 => some ⟨true,21,2⟩
  | 607 => some ⟨false,19,108⟩
  | 608 => some ⟨true,19,108⟩
  | 609 => some ⟨false,19,100⟩
  | 610 => some ⟨true,19,100⟩
  | 611 => some ⟨false,19,76⟩
  | 612 => some ⟨true,19,76⟩
  | 613 => some ⟨false,19,68⟩
  | 614 => some ⟨true,19,68⟩
  | 615 => some ⟨false,19,44⟩
  | 616 => some ⟨true,19,44⟩
  | 617 => some ⟨false,19,36⟩
  | 618 => some ⟨true,19,36⟩
  | 619 => some ⟨false,19,12⟩
  | 620 => some ⟨true,19,12⟩
  | 621 => some ⟨false,19,4⟩
  | 622 => some ⟨true,19,4⟩
  | 623 => some ⟨false,14,113⟩
  | 624 => some ⟨true,14,113⟩
  | 625 => some ⟨false,14,97⟩
  | 626 => some ⟨true,14,97⟩
  | 627 => some ⟨false,14,81⟩
  | 628 => some ⟨true,14,81⟩
  | 629 => some ⟨false,14,65⟩
  | 630 => some ⟨true,14,65⟩
  | 631 => some ⟨false,14,49⟩
  | 632 => some ⟨true,14,49⟩
  | 633 => some ⟨false,14,33⟩
  | 634 => some ⟨true,14,33⟩
  | 635 => some ⟨false,14,17⟩
  | 636 => some ⟨true,14,17⟩
  | 637 => some ⟨false,14,1⟩
  | 638 => some ⟨true,14,1⟩
  | 639 => some ⟨false,13,114⟩
  | 640 => some ⟨true,13,114⟩
  | 641 => some ⟨false,13,98⟩
  | 642 => some ⟨true,13,98⟩
  | 643 => some ⟨false,13,82⟩
  | 644 => some ⟨true,13,82⟩
  | 645 => some ⟨false,13,66⟩
  | 646 => some ⟨true,13,66⟩
  | 647 => some ⟨false,13,50⟩
  | 648 => some ⟨true,13,50⟩
  | 649 => some ⟨false,13,34⟩
  | 650 => some ⟨true,13,34⟩
  | 651 => some ⟨false,13,18⟩
  | 652 => some ⟨true,13,18⟩
  | 653 => some ⟨false,13,2⟩
  | 654 => some ⟨true,13,2⟩
  | 655 => some ⟨false,11,116⟩
  | 656 => some ⟨true,11,116⟩
  | 657 => some ⟨false,11,100⟩
  | 658 => some ⟨true,11,100⟩
  | 659 => some ⟨false,11,84⟩
  | 660 => some ⟨true,11,84⟩
  | 661 => some ⟨false,11,68⟩
  | 662 => some ⟨true,11,68⟩
  | 663 => some ⟨false,11,52⟩
  | 664 => some ⟨true,11,52⟩
  | 665 => some ⟨false,11,36⟩
  | 666 => some ⟨true,11,36⟩
  | 667 => some ⟨false,11,20⟩
  | 668 => some ⟨true,11,20⟩
  | 669 => some ⟨false,11,4⟩
  | 670 => some ⟨true,11,4⟩
  | 671 => some ⟨false,7,120⟩
  | 672 => some ⟨true,7,120⟩
  | 673 => some ⟨false,7,104⟩
  | 674 => some ⟨true,7,104⟩
  | 675 => some ⟨false,7,88⟩
  | 676 => some ⟨true,7,88⟩
  | 677 => some ⟨false,7,72⟩
  | 678 => some ⟨true,7,72⟩
  | 679 => some ⟨false,7,56⟩
  | 680 => some ⟨true,7,56⟩
  | 681 => some ⟨false,7,40⟩
  | 682 => some ⟨true,7,40⟩
  | 683 => some ⟨false,7,24⟩
  | 684 => some ⟨true,7,24⟩
  | 685 => some ⟨false,7,8⟩
  | 686 => some ⟨true,7,8⟩
  | _ => none

theorem matched : Matched raw ps := by
  have h : ∀ j : Fin 119, (parts (raw.get j)).Nodup ∧ (parts (raw.get j)).toFinset = ps.get j := by intro j; fin_cases j <;> decide +kernel
  exact ⟨rfl,fun j h1 h2 => h ⟨j,h1⟩⟩

theorem bounded : raw.all (fun w => w.all (fun u => u < 128)) = true := by decide +kernel

variable {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
abbrev val (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) (rest : Nat → Prop) :=
  Selector.valuation t A B ps lookup rest

theorem row553 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 239 → positive (val t A B rest) [124] := by
  intro hv
  have hr : Selector.realizes t A B 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 239) (rev := false) (d := 112) (i := 15) (by decide) rfl).mp hv
  have h : rowsFast raw 119 127 112 7 112 = [124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row554 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 240 → positive (val t A B rest) [5] := by
  intro hv
  have hr : Selector.realizes t B A 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 240) (rev := true) (d := 112) (i := 15) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 112 7 112 = [5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row556 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 240 → positive (val t A B rest) [17] := by
  intro hv
  have hr : Selector.realizes t B A 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 240) (rev := true) (d := 112) (i := 15) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 112 3 112 = [17] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row558 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 240 → positive (val t A B rest) [30] := by
  intro hv
  have hr : Selector.realizes t B A 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 240) (rev := true) (d := 112) (i := 15) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 112 5 112 = [30] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row559 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 239 → positive (val t A B rest) [123, 125] := by
  intro hv
  have hr : Selector.realizes t A B 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 239) (rev := false) (d := 112) (i := 15) (by decide) rfl).mp hv
  have h : rowsFast raw 119 127 112 7 48 = [123, 125] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row564 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 240 → positive (val t A B rest) [1, 9] := by
  intro hv
  have hr : Selector.realizes t B A 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 240) (rev := true) (d := 112) (i := 15) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 112 7 96 = [1, 9] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row591 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 239 → positive (val t A B rest) [159, 166, 184] := by
  intro hv
  have hr : Selector.realizes t A B 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 239) (rev := false) (d := 112) (i := 15) (by decide) rfl).mp hv
  have h : rowsFast raw 119 127 112 70 48 = [159, 166, 184] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row651 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 241 → positive (val t A B rest) [124, 149] := by
  intro hv
  have hr : Selector.realizes t A B 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 241) (rev := false) (d := 112) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 119 125 114 5 112 = [124, 149] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row652 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 242 → positive (val t A B rest) [5, 30] := by
  intro hv
  have hr : Selector.realizes t B A 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 242) (rev := true) (d := 112) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 114 5 112 = [5, 30] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row654 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 242 → positive (val t A B rest) [37, 74] := by
  intro hv
  have hr : Selector.realizes t B A 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 242) (rev := true) (d := 112) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 114 41 66 = [37, 74] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row663 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 241 → positive (val t A B rest) [166, 206] := by
  intro hv
  have hr : Selector.realizes t A B 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 241) (rev := false) (d := 112) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 119 125 114 49 66 = [166, 206] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row664 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 242 → positive (val t A B rest) [47, 87] := by
  intro hv
  have hr : Selector.realizes t B A 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 242) (rev := true) (d := 112) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 114 49 66 = [47, 87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row675 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 241 → positive (val t A B rest) [121, 127, 145, 153] := by
  intro hv
  have hr : Selector.realizes t A B 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 241) (rev := false) (d := 112) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 119 125 114 5 80 = [121, 127, 145, 153] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row678 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 242 → positive (val t A B rest) [1, 9, 25, 35] := by
  intro hv
  have hr : Selector.realizes t B A 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 242) (rev := true) (d := 112) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 114 5 96 = [1, 9, 25, 35] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row681 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 241 → positive (val t A B rest) [169, 172, 210, 214] := by
  intro hv
  have hr : Selector.realizes t A B 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 241) (rev := false) (d := 112) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 119 125 114 17 66 = [169, 172, 210, 214] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row682 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 242 → positive (val t A B rest) [50, 53, 91, 95] := by
  intro hv
  have hr : Selector.realizes t B A 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 242) (rev := true) (d := 112) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 114 17 66 = [50, 53, 91, 95] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row757 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 243 → positive (val t A B rest) [124, 136] := by
  intro hv
  have hr : Selector.realizes t A B 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 243) (rev := false) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 119 123 116 3 112 = [124, 136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row758 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 244 → positive (val t A B rest) [5, 17] := by
  intro hv
  have hr : Selector.realizes t B A 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 244) (rev := true) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 116 3 112 = [5, 17] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row759 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 243 → positive (val t A B rest) [156, 194] := by
  intro hv
  have hr : Selector.realizes t A B 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 243) (rev := false) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 119 123 116 41 68 = [156, 194] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row760 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 244 → positive (val t A B rest) [37, 75] := by
  intro hv
  have hr : Selector.realizes t B A 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 244) (rev := true) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 116 41 68 = [37, 75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row769 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 243 → positive (val t A B rest) [166, 207] := by
  intro hv
  have hr : Selector.realizes t A B 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 243) (rev := false) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 119 123 116 49 68 = [166, 207] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row770 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 244 → positive (val t A B rest) [47, 88] := by
  intro hv
  have hr : Selector.realizes t B A 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 244) (rev := true) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 116 49 68 = [47, 88] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row781 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 243 → positive (val t A B rest) [121, 127, 132, 140] := by
  intro hv
  have hr : Selector.realizes t A B 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 243) (rev := false) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 119 123 116 3 80 = [121, 127, 132, 140] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row788 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 244 → positive (val t A B rest) [50, 53, 92, 96] := by
  intro hv
  have hr : Selector.realizes t B A 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 244) (rev := true) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 116 17 68 = [50, 53, 92, 96] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row863 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 245 → positive (val t A B rest) [156] := by
  intro hv
  have hr : Selector.realizes t A B 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 245) (rev := false) (d := 112) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 119 121 118 41 70 = [156] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row865 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 245 → positive (val t A B rest) [166] := by
  intro hv
  have hr : Selector.realizes t A B 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 245) (rev := false) (d := 112) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 119 121 118 49 70 = [166] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row866 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 246 → positive (val t A B rest) [47] := by
  intro hv
  have hr : Selector.realizes t B A 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 246) (rev := true) (d := 112) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 118 49 70 = [47] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row867 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 245 → positive (val t A B rest) [176] := by
  intro hv
  have hr : Selector.realizes t A B 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 245) (rev := false) (d := 112) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 119 121 118 33 70 = [176] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row868 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 246 → positive (val t A B rest) [57] := by
  intro hv
  have hr : Selector.realizes t B A 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 246) (rev := true) (d := 112) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 118 33 70 = [57] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row869 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 245 → positive (val t A B rest) [193] := by
  intro hv
  have hr : Selector.realizes t A B 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 245) (rev := false) (d := 112) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 119 121 118 41 66 = [193] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row871 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 245 → positive (val t A B rest) [194] := by
  intro hv
  have hr : Selector.realizes t A B 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 245) (rev := false) (d := 112) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 119 121 118 41 68 = [194] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row873 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 245 → positive (val t A B rest) [206] := by
  intro hv
  have hr : Selector.realizes t A B 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 245) (rev := false) (d := 112) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 119 121 118 49 66 = [206] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row875 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 245 → positive (val t A B rest) [207] := by
  intro hv
  have hr : Selector.realizes t A B 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 245) (rev := false) (d := 112) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 119 121 118 49 68 = [207] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row881 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 245 → positive (val t A B rest) [157, 158] := by
  intro hv
  have hr : Selector.realizes t A B 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 245) (rev := false) (d := 112) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 119 121 118 41 6 = [157, 158] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row885 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 245 → positive (val t A B rest) [167, 168] := by
  intro hv
  have hr : Selector.realizes t A B 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 245) (rev := false) (d := 112) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 119 121 118 49 6 = [167, 168] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row892 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 246 → positive (val t A B rest) [40, 65] := by
  intro hv
  have hr : Selector.realizes t B A 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 246) (rev := true) (d := 112) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 118 48 70 = [40, 65] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row918 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 246 → positive (val t A B rest) [5, 41, 67] := by
  intro hv
  have hr : Selector.realizes t B A 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 246) (rev := true) (d := 112) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 118 112 6 = [5, 41, 67] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1009 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 247 → positive (val t A B rest) [120] := by
  intro hv
  have hr : Selector.realizes t A B 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 247) (rev := false) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 119 119 120 7 104 = [120] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1010 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 248 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 248) (rev := true) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 120 7 104 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1011 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 247 → positive (val t A B rest) [124] := by
  intro hv
  have hr : Selector.realizes t A B 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 247) (rev := false) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 119 119 120 7 112 = [124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1012 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 248 → positive (val t A B rest) [5] := by
  intro hv
  have hr : Selector.realizes t B A 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 248) (rev := true) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 120 7 112 = [5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1018 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 248 → positive (val t A B rest) [17] := by
  intro hv
  have hr : Selector.realizes t B A 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 248) (rev := true) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 120 3 112 = [17] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1024 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 248 → positive (val t A B rest) [30] := by
  intro hv
  have hr : Selector.realizes t B A 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 248) (rev := true) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 120 5 112 = [30] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1072 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 248 → positive (val t A B rest) [37, 50, 61] := by
  intro hv
  have hr : Selector.realizes t B A 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 248) (rev := true) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 120 70 40 = [37, 50, 61] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1073 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 247 → positive (val t A B rest) [159, 166, 184] := by
  intro hv
  have hr : Selector.realizes t A B 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 247) (rev := false) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 119 119 120 70 48 = [159, 166, 184] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1170 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 250 → positive (val t A B rest) [1, 25] := by
  intro hv
  have hr : Selector.realizes t B A 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 250) (rev := true) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 122 5 104 = [1, 25] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1171 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 249 → positive (val t A B rest) [124, 149] := by
  intro hv
  have hr : Selector.realizes t A B 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 249) (rev := false) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 119 117 122 5 112 = [124, 149] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1172 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 250 → positive (val t A B rest) [5, 30] := by
  intro hv
  have hr : Selector.realizes t B A 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 250) (rev := true) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 122 5 112 = [5, 30] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1175 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 249 → positive (val t A B rest) [166, 206] := by
  intro hv
  have hr : Selector.realizes t A B 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 249) (rev := false) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 119 117 122 49 66 = [166, 206] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1176 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 250 → positive (val t A B rest) [47, 87] := by
  intro hv
  have hr : Selector.realizes t B A 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 250) (rev := true) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 122 49 66 = [47, 87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1195 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 249 → positive (val t A B rest) [121, 127, 145, 153] := by
  intro hv
  have hr : Selector.realizes t A B 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 249) (rev := false) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 119 117 122 5 80 = [121, 127, 145, 153] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1197 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 249 → positive (val t A B rest) [169, 172, 210, 214] := by
  intro hv
  have hr : Selector.realizes t A B 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 249) (rev := false) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 119 117 122 17 66 = [169, 172, 210, 214] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1198 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 250 → positive (val t A B rest) [50, 53, 91, 95] := by
  intro hv
  have hr : Selector.realizes t B A 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 250) (rev := true) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 122 17 66 = [50, 53, 91, 95] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1278 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 252 → positive (val t A B rest) [1, 12] := by
  intro hv
  have hr : Selector.realizes t B A 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 252) (rev := true) (d := 112) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 124 3 104 = [1, 12] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1279 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 251 → positive (val t A B rest) [124, 136] := by
  intro hv
  have hr : Selector.realizes t A B 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 251) (rev := false) (d := 112) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 119 115 124 3 112 = [124, 136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1280 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 252 → positive (val t A B rest) [5, 17] := by
  intro hv
  have hr : Selector.realizes t B A 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 252) (rev := true) (d := 112) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 124 3 112 = [5, 17] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1283 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 251 → positive (val t A B rest) [166, 207] := by
  intro hv
  have hr : Selector.realizes t A B 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 251) (rev := false) (d := 112) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 119 115 124 49 68 = [166, 207] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1284 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 252 → positive (val t A B rest) [47, 88] := by
  intro hv
  have hr : Selector.realizes t B A 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 252) (rev := true) (d := 112) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 124 49 68 = [47, 88] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1303 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 251 → positive (val t A B rest) [121, 127, 132, 140] := by
  intro hv
  have hr : Selector.realizes t A B 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 251) (rev := false) (d := 112) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 119 115 124 3 80 = [121, 127, 132, 140] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1306 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 252 → positive (val t A B rest) [50, 53, 92, 96] := by
  intro hv
  have hr : Selector.realizes t B A 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 252) (rev := true) (d := 112) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 124 17 68 = [50, 53, 92, 96] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1385 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 253 → positive (val t A B rest) [166] := by
  intro hv
  have hr : Selector.realizes t A B 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 253) (rev := false) (d := 112) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 119 113 126 49 70 = [166] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1386 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 254 → positive (val t A B rest) [47] := by
  intro hv
  have hr : Selector.realizes t B A 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 254) (rev := true) (d := 112) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 113 126 49 70 = [47] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1387 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 253 → positive (val t A B rest) [206] := by
  intro hv
  have hr : Selector.realizes t A B 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 253) (rev := false) (d := 112) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 119 113 126 49 66 = [206] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1389 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 253 → positive (val t A B rest) [207] := by
  intro hv
  have hr : Selector.realizes t A B 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 253) (rev := false) (d := 112) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 119 113 126 49 68 = [207] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1390 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 254 → positive (val t A B rest) [88] := by
  intro hv
  have hr : Selector.realizes t B A 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 254) (rev := true) (d := 112) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 113 126 49 68 = [88] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1391 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 253 → positive (val t A B rest) [167, 168] := by
  intro hv
  have hr : Selector.realizes t A B 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 253) (rev := false) (d := 112) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 119 113 126 49 6 = [167, 168] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1395 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 253 → positive (val t A B rest) [156, 176] := by
  intro hv
  have hr : Selector.realizes t A B 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 253) (rev := false) (d := 112) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 119 113 126 33 70 = [156, 176] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1398 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 254 → positive (val t A B rest) [40, 65] := by
  intro hv
  have hr : Selector.realizes t B A 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 254) (rev := true) (d := 112) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 113 126 48 70 = [40, 65] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1419 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 253 → positive (val t A B rest) [124, 160, 186] := by
  intro hv
  have hr : Selector.realizes t A B 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 253) (rev := false) (d := 112) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 119 113 126 112 6 = [124, 160, 186] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1420 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 254 → positive (val t A B rest) [5, 41, 67] := by
  intro hv
  have hr : Selector.realizes t B A 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 254) (rev := true) (d := 112) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 113 126 112 6 = [5, 41, 67] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1485 (agree : Realizes G t 39856) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [239, 241, 243, 245, 247, 249, 251, 253] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 112, ∀ j ∉ Joint.decode 112, Census.bit 39856 i j = true →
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
  · refine positive_of_mem (i := 239) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 239) (rev := false) (d := 112) (i := 15) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 15 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 241) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 241) (rev := false) (d := 112) (i := 13) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 13 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 243) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 243) (rev := false) (d := 112) (i := 11) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 245) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 245) (rev := false) (d := 112) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 247) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 247) (rev := false) (d := 112) (i := 7) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 249) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 249) (rev := false) (d := 112) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 251) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 251) (rev := false) (d := 112) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 253) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 253) (rev := false) (d := 112) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 1 from ⟨z,hi⟩)

theorem row1486 (agree : Realizes G t 39856) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [240, 242, 244, 246, 248, 250, 252, 254] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 112, ∀ j ∉ Joint.decode 112, Census.bit 39856 i j = true →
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
  · refine positive_of_mem (i := 240) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 240) (rev := true) (d := 112) (i := 15) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 15 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 242) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 242) (rev := true) (d := 112) (i := 13) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 13 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 244) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 244) (rev := true) (d := 112) (i := 11) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 246) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 246) (rev := true) (d := 112) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 248) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 248) (rev := true) (d := 112) (i := 7) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 250) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 250) (rev := true) (d := 112) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 252) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 252) (rev := true) (d := 112) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 254) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 254) (rev := true) (d := 112) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 1 from ⟨z,hi⟩)

theorem row1487 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 255 → positive (val t A B rest) [120] := by
  intro hv
  have hr : Selector.realizes t A B 104 23 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 255) (rev := false) (d := 104) (i := 23) (by decide) rfl).mp hv
  have h : rowsFast raw 119 127 104 7 104 = [120] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1488 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 256 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 104 23 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 256) (rev := true) (d := 104) (i := 23) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 104 7 104 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1489 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 255 → positive (val t A B rest) [131] := by
  intro hv
  have hr : Selector.realizes t A B 104 23 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 255) (rev := false) (d := 104) (i := 23) (by decide) rfl).mp hv
  have h : rowsFast raw 119 127 104 3 104 = [131] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1490 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 256 → positive (val t A B rest) [12] := by
  intro hv
  have hr : Selector.realizes t B A 104 23 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 256) (rev := true) (d := 104) (i := 23) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 104 3 104 = [12] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1491 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 255 → positive (val t A B rest) [144] := by
  intro hv
  have hr : Selector.realizes t A B 104 23 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 255) (rev := false) (d := 104) (i := 23) (by decide) rfl).mp hv
  have h : rowsFast raw 119 127 104 5 104 = [144] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1492 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 256 → positive (val t A B rest) [25] := by
  intro hv
  have hr : Selector.realizes t B A 104 23 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 256) (rev := true) (d := 104) (i := 23) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 104 5 104 = [25] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1495 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 255 → positive (val t A B rest) [123, 126] := by
  intro hv
  have hr : Selector.realizes t A B 104 23 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 255) (rev := false) (d := 104) (i := 23) (by decide) rfl).mp hv
  have h : rowsFast raw 119 127 104 7 72 = [123, 126] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1496 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 256 → positive (val t A B rest) [4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 104 23 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 256) (rev := true) (d := 104) (i := 23) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 104 7 72 = [4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1526 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 256 → positive (val t A B rest) [37, 50, 61] := by
  intro hv
  have hr : Selector.realizes t B A 104 23 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 256) (rev := true) (d := 104) (i := 23) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 104 70 40 = [37, 50, 61] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1585 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 257 → positive (val t A B rest) [120, 144] := by
  intro hv
  have hr : Selector.realizes t A B 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 257) (rev := false) (d := 104) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 119 125 106 5 104 = [120, 144] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1586 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 258 → positive (val t A B rest) [1, 25] := by
  intro hv
  have hr : Selector.realizes t B A 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 258) (rev := true) (d := 104) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 106 5 104 = [1, 25] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1587 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 257 → positive (val t A B rest) [156, 193] := by
  intro hv
  have hr : Selector.realizes t A B 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 257) (rev := false) (d := 104) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 119 125 106 41 66 = [156, 193] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1588 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 258 → positive (val t A B rest) [37, 74] := by
  intro hv
  have hr : Selector.realizes t B A 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 258) (rev := true) (d := 104) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 106 41 66 = [37, 74] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1590 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 258 → positive (val t A B rest) [47, 87] := by
  intro hv
  have hr : Selector.realizes t B A 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 258) (rev := true) (d := 104) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 106 49 66 = [47, 87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1609 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 257 → positive (val t A B rest) [123, 126, 148, 152] := by
  intro hv
  have hr : Selector.realizes t A B 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 257) (rev := false) (d := 104) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 119 125 106 5 72 = [123, 126, 148, 152] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1610 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 258 → positive (val t A B rest) [4, 7, 29, 33] := by
  intro hv
  have hr : Selector.realizes t B A 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 258) (rev := true) (d := 104) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 106 5 72 = [4, 7, 29, 33] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1691 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 259 → positive (val t A B rest) [120, 131] := by
  intro hv
  have hr : Selector.realizes t A B 104 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 259) (rev := false) (d := 104) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 119 123 108 3 104 = [120, 131] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1692 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 260 → positive (val t A B rest) [1, 12] := by
  intro hv
  have hr : Selector.realizes t B A 104 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 260) (rev := true) (d := 104) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 108 3 104 = [1, 12] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1693 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 259 → positive (val t A B rest) [156, 194] := by
  intro hv
  have hr : Selector.realizes t A B 104 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 259) (rev := false) (d := 104) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 119 123 108 41 68 = [156, 194] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1694 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 260 → positive (val t A B rest) [37, 75] := by
  intro hv
  have hr : Selector.realizes t B A 104 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 260) (rev := true) (d := 104) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 108 41 68 = [37, 75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1696 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 260 → positive (val t A B rest) [47, 88] := by
  intro hv
  have hr : Selector.realizes t B A 104 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 260) (rev := true) (d := 104) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 108 49 68 = [47, 88] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1706 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 260 → positive (val t A B rest) [57, 101] := by
  intro hv
  have hr : Selector.realizes t B A 104 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 260) (rev := true) (d := 104) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 108 33 68 = [57, 101] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1715 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 259 → positive (val t A B rest) [123, 126, 135, 139] := by
  intro hv
  have hr : Selector.realizes t A B 104 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 259) (rev := false) (d := 104) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 119 123 108 3 72 = [123, 126, 135, 139] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1716 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 260 → positive (val t A B rest) [4, 7, 16, 20] := by
  intro hv
  have hr : Selector.realizes t B A 104 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 260) (rev := true) (d := 104) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 108 3 72 = [4, 7, 16, 20] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1720 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 260 → positive (val t A B rest) [40, 43, 79, 83] := by
  intro hv
  have hr : Selector.realizes t B A 104 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 260) (rev := true) (d := 104) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 108 9 68 = [40, 43, 79, 83] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1798 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 262 → positive (val t A B rest) [37] := by
  intro hv
  have hr : Selector.realizes t B A 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 262) (rev := true) (d := 104) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 110 41 70 = [37] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1800 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 262 → positive (val t A B rest) [47] := by
  intro hv
  have hr : Selector.realizes t B A 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 262) (rev := true) (d := 104) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 110 49 70 = [47] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1801 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 261 → positive (val t A B rest) [176] := by
  intro hv
  have hr : Selector.realizes t A B 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 261) (rev := false) (d := 104) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 119 121 110 33 70 = [176] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1802 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 262 → positive (val t A B rest) [57] := by
  intro hv
  have hr : Selector.realizes t B A 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 262) (rev := true) (d := 104) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 110 33 70 = [57] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1803 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 261 → positive (val t A B rest) [193] := by
  intro hv
  have hr : Selector.realizes t A B 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 261) (rev := false) (d := 104) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 119 121 110 41 66 = [193] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1804 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 262 → positive (val t A B rest) [74] := by
  intro hv
  have hr : Selector.realizes t B A 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 262) (rev := true) (d := 104) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 110 41 66 = [74] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1807 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 261 → positive (val t A B rest) [206] := by
  intro hv
  have hr : Selector.realizes t A B 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 261) (rev := false) (d := 104) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 119 121 110 49 66 = [206] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1809 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 261 → positive (val t A B rest) [207] := by
  intro hv
  have hr : Selector.realizes t A B 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 261) (rev := false) (d := 104) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 119 121 110 49 68 = [207] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1815 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 261 → positive (val t A B rest) [157, 158] := by
  intro hv
  have hr : Selector.realizes t A B 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 261) (rev := false) (d := 104) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 119 121 110 41 6 = [157, 158] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1818 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 262 → positive (val t A B rest) [40, 43] := by
  intro hv
  have hr : Selector.realizes t B A 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 262) (rev := true) (d := 104) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 110 9 70 = [40, 43] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1819 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 261 → positive (val t A B rest) [167, 168] := by
  intro hv
  have hr : Selector.realizes t A B 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 261) (rev := false) (d := 104) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 119 121 110 49 6 = [167, 168] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1849 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 261 → positive (val t A B rest) [120, 170, 181] := by
  intro hv
  have hr : Selector.realizes t A B 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 261) (rev := false) (d := 104) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 119 121 110 104 6 = [120, 170, 181] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1850 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 262 → positive (val t A B rest) [1, 51, 62] := by
  intro hv
  have hr : Selector.realizes t B A 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 262) (rev := true) (d := 104) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 110 104 6 = [1, 51, 62] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1943 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 263 → positive (val t A B rest) [120] := by
  intro hv
  have hr : Selector.realizes t A B 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 263) (rev := false) (d := 104) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 119 111 120 7 104 = [120] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1944 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 264 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 264) (rev := true) (d := 104) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 120 7 104 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1945 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 263 → positive (val t A B rest) [124] := by
  intro hv
  have hr : Selector.realizes t A B 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 263) (rev := false) (d := 104) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 119 111 120 7 112 = [124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1946 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 264 → positive (val t A B rest) [5] := by
  intro hv
  have hr : Selector.realizes t B A 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 264) (rev := true) (d := 104) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 120 7 112 = [5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1949 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 263 → positive (val t A B rest) [131] := by
  intro hv
  have hr : Selector.realizes t A B 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 263) (rev := false) (d := 104) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 119 111 120 3 104 = [131] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1950 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 264 → positive (val t A B rest) [12] := by
  intro hv
  have hr : Selector.realizes t B A 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 264) (rev := true) (d := 104) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 120 3 104 = [12] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1951 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 263 → positive (val t A B rest) [136] := by
  intro hv
  have hr : Selector.realizes t A B 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 263) (rev := false) (d := 104) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 119 111 120 3 112 = [136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1955 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 263 → positive (val t A B rest) [144] := by
  intro hv
  have hr : Selector.realizes t A B 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 263) (rev := false) (d := 104) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 119 111 120 5 104 = [144] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1956 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 264 → positive (val t A B rest) [25] := by
  intro hv
  have hr : Selector.realizes t B A 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 264) (rev := true) (d := 104) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 120 5 104 = [25] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1958 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 264 → positive (val t A B rest) [30] := by
  intro hv
  have hr : Selector.realizes t B A 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 264) (rev := true) (d := 104) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 120 5 112 = [30] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1965 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 263 → positive (val t A B rest) [123, 126] := by
  intro hv
  have hr : Selector.realizes t A B 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 263) (rev := false) (d := 104) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 119 111 120 7 72 = [123, 126] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1966 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 264 → positive (val t A B rest) [4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 264) (rev := true) (d := 104) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 120 7 72 = [4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2006 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 264 → positive (val t A B rest) [37, 50, 61] := by
  intro hv
  have hr : Selector.realizes t B A 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 264) (rev := true) (d := 104) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 120 70 40 = [37, 50, 61] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2103 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 265 → positive (val t A B rest) [120, 144] := by
  intro hv
  have hr : Selector.realizes t A B 104 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 265) (rev := false) (d := 104) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 119 109 122 5 104 = [120, 144] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2104 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 266 → positive (val t A B rest) [1, 25] := by
  intro hv
  have hr : Selector.realizes t B A 104 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 266) (rev := true) (d := 104) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 122 5 104 = [1, 25] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2109 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 265 → positive (val t A B rest) [156, 193] := by
  intro hv
  have hr : Selector.realizes t A B 104 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 265) (rev := false) (d := 104) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 119 109 122 41 66 = [156, 193] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2110 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 266 → positive (val t A B rest) [37, 74] := by
  intro hv
  have hr : Selector.realizes t B A 104 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 266) (rev := true) (d := 104) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 122 41 66 = [37, 74] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2127 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 265 → positive (val t A B rest) [123, 126, 148, 152] := by
  intro hv
  have hr : Selector.realizes t A B 104 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 265) (rev := false) (d := 104) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 119 109 122 5 72 = [123, 126, 148, 152] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2128 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 266 → positive (val t A B rest) [4, 7, 29, 33] := by
  intro hv
  have hr : Selector.realizes t B A 104 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 266) (rev := true) (d := 104) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 122 5 72 = [4, 7, 29, 33] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2132 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 266 → positive (val t A B rest) [40, 43, 78, 82] := by
  intro hv
  have hr : Selector.realizes t B A 104 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 266) (rev := true) (d := 104) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 122 9 66 = [40, 43, 78, 82] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2211 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 267 → positive (val t A B rest) [120, 131] := by
  intro hv
  have hr : Selector.realizes t A B 104 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 267) (rev := false) (d := 104) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 119 107 124 3 104 = [120, 131] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2212 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 268 → positive (val t A B rest) [1, 12] := by
  intro hv
  have hr : Selector.realizes t B A 104 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 268) (rev := true) (d := 104) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 124 3 104 = [1, 12] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2214 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 268 → positive (val t A B rest) [5, 17] := by
  intro hv
  have hr : Selector.realizes t B A 104 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 268) (rev := true) (d := 104) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 124 3 112 = [5, 17] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2216 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 268 → positive (val t A B rest) [9, 22] := by
  intro hv
  have hr : Selector.realizes t B A 104 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 268) (rev := true) (d := 104) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 124 3 96 = [9, 22] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2217 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 267 → positive (val t A B rest) [156, 194] := by
  intro hv
  have hr : Selector.realizes t A B 104 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 267) (rev := false) (d := 104) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 119 107 124 41 68 = [156, 194] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2218 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 268 → positive (val t A B rest) [37, 75] := by
  intro hv
  have hr : Selector.realizes t B A 104 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 268) (rev := true) (d := 104) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 124 41 68 = [37, 75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2234 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 268 → positive (val t A B rest) [30, 67, 113] := by
  intro hv
  have hr : Selector.realizes t B A 104 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 268) (rev := true) (d := 104) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 124 1 112 = [30, 67, 113] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2235 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 267 → positive (val t A B rest) [123, 126, 135, 139] := by
  intro hv
  have hr : Selector.realizes t A B 104 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 267) (rev := false) (d := 104) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 119 107 124 3 72 = [123, 126, 135, 139] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2236 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 268 → positive (val t A B rest) [4, 7, 16, 20] := by
  intro hv
  have hr : Selector.realizes t B A 104 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 268) (rev := true) (d := 104) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 124 3 72 = [4, 7, 16, 20] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2240 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 268 → positive (val t A B rest) [40, 43, 79, 83] := by
  intro hv
  have hr : Selector.realizes t B A 104 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 268) (rev := true) (d := 104) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 124 9 68 = [40, 43, 79, 83] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2319 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 269 → positive (val t A B rest) [156] := by
  intro hv
  have hr : Selector.realizes t A B 104 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 269) (rev := false) (d := 104) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 119 105 126 41 70 = [156] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2320 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 270 → positive (val t A B rest) [37] := by
  intro hv
  have hr : Selector.realizes t B A 104 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 270) (rev := true) (d := 104) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 105 126 41 70 = [37] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2321 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 269 → positive (val t A B rest) [193] := by
  intro hv
  have hr : Selector.realizes t A B 104 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 269) (rev := false) (d := 104) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 119 105 126 41 66 = [193] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2322 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 270 → positive (val t A B rest) [74] := by
  intro hv
  have hr : Selector.realizes t B A 104 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 270) (rev := true) (d := 104) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 105 126 41 66 = [74] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2323 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 269 → positive (val t A B rest) [194] := by
  intro hv
  have hr : Selector.realizes t A B 104 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 269) (rev := false) (d := 104) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 119 105 126 41 68 = [194] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2324 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 270 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t B A 104 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 270) (rev := true) (d := 104) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 105 126 41 68 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2328 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 270 → positive (val t A B rest) [40, 43] := by
  intro hv
  have hr : Selector.realizes t B A 104 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 270) (rev := true) (d := 104) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 105 126 9 70 = [40, 43] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2330 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 270 → positive (val t A B rest) [47, 57] := by
  intro hv
  have hr : Selector.realizes t B A 104 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 270) (rev := true) (d := 104) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 105 126 33 70 = [47, 57] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2353 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 269 → positive (val t A B rest) [120, 170, 181] := by
  intro hv
  have hr : Selector.realizes t A B 104 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 269) (rev := false) (d := 104) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 119 105 126 104 6 = [120, 170, 181] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2354 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 270 → positive (val t A B rest) [1, 51, 62] := by
  intro hv
  have hr : Selector.realizes t B A 104 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 270) (rev := true) (d := 104) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 105 126 104 6 = [1, 51, 62] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2419 (agree : Realizes G t 39856) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [255, 257, 259, 261, 263, 265, 267, 269] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 104, ∀ j ∉ Joint.decode 104, Census.bit 39856 i j = true →
      (17 : Nat).testBit i.val ≠ (17 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 104) :=
    ⟨by decide,fun i => (17 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 104).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 104 →
      (univ \ Joint.decode 104).min' (by decide) ∈ J →
      ∃ i ∈ ([23, 21, 19, 17, 7, 5, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 255) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 255) (rev := false) (d := 104) (i := 23) (by decide) rfl).mpr
      (show Selector.realizes t A B 104 23 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 257) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 257) (rev := false) (d := 104) (i := 21) (by decide) rfl).mpr
      (show Selector.realizes t A B 104 21 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 259) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 259) (rev := false) (d := 104) (i := 19) (by decide) rfl).mpr
      (show Selector.realizes t A B 104 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 261) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 261) (rev := false) (d := 104) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t A B 104 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 263) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 263) (rev := false) (d := 104) (i := 7) (by decide) rfl).mpr
      (show Selector.realizes t A B 104 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 265) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 265) (rev := false) (d := 104) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t A B 104 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 267) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 267) (rev := false) (d := 104) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t A B 104 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 269) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 269) (rev := false) (d := 104) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 104 1 from ⟨z,hi⟩)

theorem row2420 (agree : Realizes G t 39856) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [256, 258, 260, 262, 264, 266, 268, 270] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 104, ∀ j ∉ Joint.decode 104, Census.bit 39856 i j = true →
      (17 : Nat).testBit i.val ≠ (17 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 104) :=
    ⟨by decide,fun i => (17 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 104).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 104 →
      (univ \ Joint.decode 104).min' (by decide) ∈ J →
      ∃ i ∈ ([23, 21, 19, 17, 7, 5, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 256) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 256) (rev := true) (d := 104) (i := 23) (by decide) rfl).mpr
      (show Selector.realizes t B A 104 23 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 258) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 258) (rev := true) (d := 104) (i := 21) (by decide) rfl).mpr
      (show Selector.realizes t B A 104 21 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 260) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 260) (rev := true) (d := 104) (i := 19) (by decide) rfl).mpr
      (show Selector.realizes t B A 104 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 262) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 262) (rev := true) (d := 104) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t B A 104 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 264) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 264) (rev := true) (d := 104) (i := 7) (by decide) rfl).mpr
      (show Selector.realizes t B A 104 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 266) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 266) (rev := true) (d := 104) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t B A 104 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 268) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 268) (rev := true) (d := 104) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t B A 104 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 270) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 270) (rev := true) (d := 104) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 104 1 from ⟨z,hi⟩)

theorem row3319 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 287 → positive (val t A B rest) [156, 194] := by
  intro hv
  have hr : Selector.realizes t A B 84 43 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 287) (rev := false) (d := 84) (i := 43) (by decide) rfl).mp hv
  have h : rowsFast raw 119 127 84 41 68 = [156, 194] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3323 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 287 → positive (val t A B rest) [166, 207] := by
  intro hv
  have hr : Selector.realizes t A B 84 43 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 287) (rev := false) (d := 84) (i := 43) (by decide) rfl).mp hv
  have h : rowsFast raw 119 127 84 49 68 = [166, 207] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3324 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 288 → positive (val t A B rest) [47, 88] := by
  intro hv
  have hr : Selector.realizes t B A 84 43 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 288) (rev := true) (d := 84) (i := 43) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 84 49 68 = [47, 88] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3326 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 288 → positive (val t A B rest) [57, 101] := by
  intro hv
  have hr : Selector.realizes t B A 84 43 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 288) (rev := true) (d := 84) (i := 43) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 84 33 68 = [57, 101] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3405 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 289 → positive (val t A B rest) [156] := by
  intro hv
  have hr : Selector.realizes t A B 84 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 289) (rev := false) (d := 84) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 119 125 86 41 70 = [156] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3408 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 290 → positive (val t A B rest) [47] := by
  intro hv
  have hr : Selector.realizes t B A 84 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 290) (rev := true) (d := 84) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 86 49 70 = [47] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3429 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 289 → positive (val t A B rest) [169, 172] := by
  intro hv
  have hr : Selector.realizes t A B 84 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 289) (rev := false) (d := 84) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 119 125 86 17 70 = [169, 172] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3543 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 291 → positive (val t A B rest) [166, 207] := by
  intro hv
  have hr : Selector.realizes t A B 84 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 291) (rev := false) (d := 84) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 119 119 92 49 68 = [166, 207] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3544 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 292 → positive (val t A B rest) [47, 88] := by
  intro hv
  have hr : Selector.realizes t B A 84 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 292) (rev := true) (d := 84) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 92 49 68 = [47, 88] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3562 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 292 → positive (val t A B rest) [26, 30, 34] := by
  intro hv
  have hr : Selector.realizes t B A 84 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 292) (rev := true) (d := 84) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 92 5 80 = [26, 30, 34] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3630 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 294 → positive (val t A B rest) [47] := by
  intro hv
  have hr : Selector.realizes t B A 84 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 294) (rev := true) (d := 84) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 94 49 70 = [47] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3633 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 293 → positive (val t A B rest) [207] := by
  intro hv
  have hr : Selector.realizes t A B 84 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 293) (rev := false) (d := 84) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 119 117 94 49 68 = [207] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3637 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 293 → positive (val t A B rest) [169, 172] := by
  intro hv
  have hr : Selector.realizes t A B 84 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 293) (rev := false) (d := 84) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 119 117 94 17 70 = [169, 172] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3735 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 295 → positive (val t A B rest) [124] := by
  intro hv
  have hr : Selector.realizes t A B 84 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 295) (rev := false) (d := 84) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 119 95 116 7 112 = [124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3736 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 296 → positive (val t A B rest) [5] := by
  intro hv
  have hr : Selector.realizes t B A 84 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 296) (rev := true) (d := 84) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 116 7 112 = [5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3741 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 295 → positive (val t A B rest) [123, 125] := by
  intro hv
  have hr : Selector.realizes t A B 84 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 295) (rev := false) (d := 84) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 119 95 116 7 48 = [123, 125] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3746 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 296 → positive (val t A B rest) [1, 9] := by
  intro hv
  have hr : Selector.realizes t B A 84 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 296) (rev := true) (d := 84) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 116 7 96 = [1, 9] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3846 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 298 → positive (val t A B rest) [5, 30] := by
  intro hv
  have hr : Selector.realizes t B A 84 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 298) (rev := true) (d := 84) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 93 118 5 112 = [5, 30] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3853 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 297 → positive (val t A B rest) [156, 159, 162] := by
  intro hv
  have hr : Selector.realizes t A B 84 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 297) (rev := false) (d := 84) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 119 93 118 9 70 = [156, 159, 162] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3855 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 297 → positive (val t A B rest) [166, 169, 172] := by
  intro hv
  have hr : Selector.realizes t A B 84 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 297) (rev := false) (d := 84) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 119 93 118 17 70 = [166, 169, 172] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3856 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 298 → positive (val t A B rest) [47, 50, 53] := by
  intro hv
  have hr : Selector.realizes t B A 84 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 298) (rev := true) (d := 84) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 93 118 17 70 = [47, 50, 53] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3957 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 299 → positive (val t A B rest) [120] := by
  intro hv
  have hr : Selector.realizes t A B 84 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 299) (rev := false) (d := 84) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 119 87 124 7 104 = [120] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3959 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 299 → positive (val t A B rest) [124] := by
  intro hv
  have hr : Selector.realizes t A B 84 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 299) (rev := false) (d := 84) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 119 87 124 7 112 = [124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3960 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 300 → positive (val t A B rest) [5] := by
  intro hv
  have hr : Selector.realizes t B A 84 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 300) (rev := true) (d := 84) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 124 7 112 = [5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3962 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 300 → positive (val t A B rest) [9] := by
  intro hv
  have hr : Selector.realizes t B A 84 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 300) (rev := true) (d := 84) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 124 7 96 = [9] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4110 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 302 → positive (val t A B rest) [1, 25] := by
  intro hv
  have hr : Selector.realizes t B A 84 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 302) (rev := true) (d := 84) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 85 126 5 104 = [1, 25] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4113 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 301 → positive (val t A B rest) [128, 154] := by
  intro hv
  have hr : Selector.realizes t A B 84 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 301) (rev := false) (d := 84) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 119 85 126 5 96 = [128, 154] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4121 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 301 → positive (val t A B rest) [166, 169, 172] := by
  intro hv
  have hr : Selector.realizes t A B 84 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 301) (rev := false) (d := 84) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 119 85 126 17 70 = [166, 169, 172] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4122 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 302 → positive (val t A B rest) [47, 50, 53] := by
  intro hv
  have hr : Selector.realizes t B A 84 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 302) (rev := true) (d := 84) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 85 126 17 70 = [47, 50, 53] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4215 (agree : Realizes G t 39856) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [287, 289, 291, 293, 295, 297, 299, 301] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 84, ∀ j ∉ Joint.decode 84, Census.bit 39856 i j = true →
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
  · refine positive_of_mem (i := 287) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 287) (rev := false) (d := 84) (i := 43) (by decide) rfl).mpr
      (show Selector.realizes t A B 84 43 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 289) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 289) (rev := false) (d := 84) (i := 41) (by decide) rfl).mpr
      (show Selector.realizes t A B 84 41 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 291) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 291) (rev := false) (d := 84) (i := 35) (by decide) rfl).mpr
      (show Selector.realizes t A B 84 35 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 293) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 293) (rev := false) (d := 84) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t A B 84 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 295) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 295) (rev := false) (d := 84) (i := 11) (by decide) rfl).mpr
      (show Selector.realizes t A B 84 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 297) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 297) (rev := false) (d := 84) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t A B 84 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 299) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 299) (rev := false) (d := 84) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t A B 84 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 301) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 301) (rev := false) (d := 84) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 84 1 from ⟨z,hi⟩)

theorem row4216 (agree : Realizes G t 39856) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [288, 290, 292, 294, 296, 298, 300, 302] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 84, ∀ j ∉ Joint.decode 84, Census.bit 39856 i j = true →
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
  · refine positive_of_mem (i := 288) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 288) (rev := true) (d := 84) (i := 43) (by decide) rfl).mpr
      (show Selector.realizes t B A 84 43 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 290) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 290) (rev := true) (d := 84) (i := 41) (by decide) rfl).mpr
      (show Selector.realizes t B A 84 41 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 292) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 292) (rev := true) (d := 84) (i := 35) (by decide) rfl).mpr
      (show Selector.realizes t B A 84 35 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 294) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 294) (rev := true) (d := 84) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t B A 84 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 296) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 296) (rev := true) (d := 84) (i := 11) (by decide) rfl).mpr
      (show Selector.realizes t B A 84 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 298) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 298) (rev := true) (d := 84) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t B A 84 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 300) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 300) (rev := true) (d := 84) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t B A 84 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 302) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 302) (rev := true) (d := 84) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 84 1 from ⟨z,hi⟩)

theorem row4221 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 303 → positive (val t A B rest) [166, 206] := by
  intro hv
  have hr : Selector.realizes t A B 82 45 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 303) (rev := false) (d := 82) (i := 45) (by decide) rfl).mp hv
  have h : rowsFast raw 119 127 82 49 66 = [166, 206] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4222 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 304 → positive (val t A B rest) [47, 87] := by
  intro hv
  have hr : Selector.realizes t B A 82 45 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 304) (rev := true) (d := 82) (i := 45) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 82 49 66 = [47, 87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4223 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 303 → positive (val t A B rest) [176, 219] := by
  intro hv
  have hr : Selector.realizes t A B 82 45 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 303) (rev := false) (d := 82) (i := 45) (by decide) rfl).mp hv
  have h : rowsFast raw 119 127 82 33 66 = [176, 219] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4306 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 306 → positive (val t A B rest) [47] := by
  intro hv
  have hr : Selector.realizes t B A 82 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 306) (rev := true) (d := 82) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 86 49 70 = [47] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4307 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 305 → positive (val t A B rest) [176] := by
  intro hv
  have hr : Selector.realizes t A B 82 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 305) (rev := false) (d := 82) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 119 123 86 33 70 = [176] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4313 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 305 → positive (val t A B rest) [206] := by
  intro hv
  have hr : Selector.realizes t A B 82 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 305) (rev := false) (d := 82) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 119 123 86 49 66 = [206] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4315 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 305 → positive (val t A B rest) [207] := by
  intro hv
  have hr : Selector.realizes t A B 82 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 305) (rev := false) (d := 82) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 119 123 86 49 68 = [207] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4332 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 306 → positive (val t A B rest) [40, 65] := by
  intro hv
  have hr : Selector.realizes t B A 82 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 306) (rev := true) (d := 82) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 86 48 70 = [40, 65] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4441 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 307 → positive (val t A B rest) [166, 206] := by
  intro hv
  have hr : Selector.realizes t A B 82 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 307) (rev := false) (d := 82) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 119 119 90 49 66 = [166, 206] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4442 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 308 → positive (val t A B rest) [47, 87] := by
  intro hv
  have hr : Selector.realizes t B A 82 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 308) (rev := true) (d := 82) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 90 49 66 = [47, 87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4447 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 307 → positive (val t A B rest) [120, 123, 126] := by
  intro hv
  have hr : Selector.realizes t A B 82 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 307) (rev := false) (d := 82) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 119 119 90 7 72 = [120, 123, 126] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4449 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 307 → positive (val t A B rest) [121, 124, 127] := by
  intro hv
  have hr : Selector.realizes t A B 82 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 307) (rev := false) (d := 82) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 119 119 90 7 80 = [121, 124, 127] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4528 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 310 → positive (val t A B rest) [47] := by
  intro hv
  have hr : Selector.realizes t B A 82 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 310) (rev := true) (d := 82) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 94 49 70 = [47] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4529 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 309 → positive (val t A B rest) [206] := by
  intro hv
  have hr : Selector.realizes t A B 82 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 309) (rev := false) (d := 82) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 119 115 94 49 66 = [206] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4531 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 309 → positive (val t A B rest) [207] := by
  intro hv
  have hr : Selector.realizes t A B 82 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 309) (rev := false) (d := 82) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 119 115 94 49 68 = [207] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4537 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 309 → positive (val t A B rest) [156, 176] := by
  intro hv
  have hr : Selector.realizes t A B 82 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 309) (rev := false) (d := 82) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 119 115 94 33 70 = [156, 176] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4540 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 310 → positive (val t A B rest) [40, 65] := by
  intro hv
  have hr : Selector.realizes t B A 82 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 310) (rev := true) (d := 82) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 94 48 70 = [40, 65] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4633 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 311 → positive (val t A B rest) [124] := by
  intro hv
  have hr : Selector.realizes t A B 82 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 311) (rev := false) (d := 82) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 119 95 114 7 112 = [124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4634 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 312 → positive (val t A B rest) [5] := by
  intro hv
  have hr : Selector.realizes t B A 82 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 312) (rev := true) (d := 82) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 114 7 112 = [5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4638 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 312 → positive (val t A B rest) [30] := by
  intro hv
  have hr : Selector.realizes t B A 82 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 312) (rev := true) (d := 82) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 114 5 112 = [30] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4743 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 313 → positive (val t A B rest) [124, 136] := by
  intro hv
  have hr : Selector.realizes t A B 82 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 313) (rev := false) (d := 82) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 119 91 118 3 112 = [124, 136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4752 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 314 → positive (val t A B rest) [37, 40, 43] := by
  intro hv
  have hr : Selector.realizes t B A 82 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 314) (rev := true) (d := 82) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 91 118 9 70 = [37, 40, 43] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4753 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 313 → positive (val t A B rest) [166, 169, 172] := by
  intro hv
  have hr : Selector.realizes t A B 82 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 313) (rev := false) (d := 82) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 119 91 118 17 70 = [166, 169, 172] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4754 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 314 → positive (val t A B rest) [47, 50, 53] := by
  intro hv
  have hr : Selector.realizes t B A 82 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 314) (rev := true) (d := 82) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 91 118 17 70 = [47, 50, 53] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4856 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 316 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 82 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 316) (rev := true) (d := 82) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 122 7 104 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4857 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 315 → positive (val t A B rest) [124] := by
  intro hv
  have hr : Selector.realizes t A B 82 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 315) (rev := false) (d := 82) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 119 87 122 7 112 = [124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4860 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 316 → positive (val t A B rest) [9] := by
  intro hv
  have hr : Selector.realizes t B A 82 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 316) (rev := true) (d := 82) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 122 7 96 = [9] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5009 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 317 → positive (val t A B rest) [124, 136] := by
  intro hv
  have hr : Selector.realizes t A B 82 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 317) (rev := false) (d := 82) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 119 83 126 3 112 = [124, 136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5012 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 318 → positive (val t A B rest) [9, 22] := by
  intro hv
  have hr : Selector.realizes t B A 82 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 318) (rev := true) (d := 82) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 83 126 3 96 = [9, 22] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5019 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 317 → positive (val t A B rest) [166, 169, 172] := by
  intro hv
  have hr : Selector.realizes t A B 82 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 317) (rev := false) (d := 82) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 119 83 126 17 70 = [166, 169, 172] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5020 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 318 → positive (val t A B rest) [47, 50, 53] := by
  intro hv
  have hr : Selector.realizes t B A 82 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 318) (rev := true) (d := 82) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 83 126 17 70 = [47, 50, 53] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5113 (agree : Realizes G t 39856) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [303, 305, 307, 309, 311, 313, 315, 317] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 82, ∀ j ∉ Joint.decode 82, Census.bit 39856 i j = true →
      (41 : Nat).testBit i.val ≠ (41 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 82) :=
    ⟨by decide,fun i => (41 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 82).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 82 →
      (univ \ Joint.decode 82).min' (by decide) ∈ J →
      ∃ i ∈ ([45, 41, 37, 33, 13, 9, 5, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 303) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 303) (rev := false) (d := 82) (i := 45) (by decide) rfl).mpr
      (show Selector.realizes t A B 82 45 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 305) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 305) (rev := false) (d := 82) (i := 41) (by decide) rfl).mpr
      (show Selector.realizes t A B 82 41 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 307) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 307) (rev := false) (d := 82) (i := 37) (by decide) rfl).mpr
      (show Selector.realizes t A B 82 37 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 309) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 309) (rev := false) (d := 82) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t A B 82 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 311) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 311) (rev := false) (d := 82) (i := 13) (by decide) rfl).mpr
      (show Selector.realizes t A B 82 13 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 313) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 313) (rev := false) (d := 82) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t A B 82 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 315) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 315) (rev := false) (d := 82) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t A B 82 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 317) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 317) (rev := false) (d := 82) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 82 1 from ⟨z,hi⟩)

theorem row5114 (agree : Realizes G t 39856) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [304, 306, 308, 310, 312, 314, 316, 318] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 82, ∀ j ∉ Joint.decode 82, Census.bit 39856 i j = true →
      (41 : Nat).testBit i.val ≠ (41 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 82) :=
    ⟨by decide,fun i => (41 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 82).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 82 →
      (univ \ Joint.decode 82).min' (by decide) ∈ J →
      ∃ i ∈ ([45, 41, 37, 33, 13, 9, 5, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 304) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 304) (rev := true) (d := 82) (i := 45) (by decide) rfl).mpr
      (show Selector.realizes t B A 82 45 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 306) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 306) (rev := true) (d := 82) (i := 41) (by decide) rfl).mpr
      (show Selector.realizes t B A 82 41 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 308) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 308) (rev := true) (d := 82) (i := 37) (by decide) rfl).mpr
      (show Selector.realizes t B A 82 37 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 310) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 310) (rev := true) (d := 82) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t B A 82 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 312) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 312) (rev := true) (d := 82) (i := 13) (by decide) rfl).mpr
      (show Selector.realizes t B A 82 13 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 314) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 314) (rev := true) (d := 82) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t B A 82 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 316) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 316) (rev := true) (d := 82) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t B A 82 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 318) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 318) (rev := true) (d := 82) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 82 1 from ⟨z,hi⟩)

theorem row5124 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 320 → positive (val t A B rest) [2, 5, 8] := by
  intro hv
  have hr : Selector.realizes t B A 81 46 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 320) (rev := true) (d := 81) (i := 46) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 81 7 80 = [2, 5, 8] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5232 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 322 → positive (val t A B rest) [2, 8, 26, 34] := by
  intro hv
  have hr : Selector.realizes t B A 81 42 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 322) (rev := true) (d := 81) (i := 42) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 85 80 5 = [2, 8, 26, 34] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5334 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 324 → positive (val t A B rest) [2, 5, 8] := by
  intro hv
  have hr : Selector.realizes t B A 81 38 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 324) (rev := true) (d := 81) (i := 38) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 89 7 80 = [2, 5, 8] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5460 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 326 → positive (val t A B rest) [2, 8, 26, 34] := by
  intro hv
  have hr : Selector.realizes t B A 81 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 326) (rev := true) (d := 81) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 93 80 5 = [2, 8, 26, 34] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5552 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 328 → positive (val t A B rest) [5] := by
  intro hv
  have hr : Selector.realizes t B A 81 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 328) (rev := true) (d := 81) (i := 14) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 113 7 112 = [5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5698 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 330 → positive (val t A B rest) [2, 8, 13, 21] := by
  intro hv
  have hr : Selector.realizes t B A 81 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 330) (rev := true) (d := 81) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 0 91 117 3 80 = [2, 8, 13, 21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5792 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 332 → positive (val t A B rest) [5] := by
  intro hv
  have hr : Selector.realizes t B A 81 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 332) (rev := true) (d := 81) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 121 7 112 = [5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6018 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 334 → positive (val t A B rest) [2, 8, 13, 21] := by
  intro hv
  have hr : Selector.realizes t B A 81 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 334) (rev := true) (d := 81) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 83 125 3 80 = [2, 8, 13, 21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6110 (agree : Realizes G t 39856) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [320, 322, 324, 326, 328, 330, 332, 334] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 81, ∀ j ∉ Joint.decode 81, Census.bit 39856 i j = true →
      (40 : Nat).testBit i.val ≠ (40 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 81) :=
    ⟨by decide,fun i => (40 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 81).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 81 →
      (univ \ Joint.decode 81).min' (by decide) ∈ J →
      ∃ i ∈ ([46, 42, 38, 34, 14, 10, 6, 2] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 320) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 320) (rev := true) (d := 81) (i := 46) (by decide) rfl).mpr
      (show Selector.realizes t B A 81 46 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 322) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 322) (rev := true) (d := 81) (i := 42) (by decide) rfl).mpr
      (show Selector.realizes t B A 81 42 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 324) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 324) (rev := true) (d := 81) (i := 38) (by decide) rfl).mpr
      (show Selector.realizes t B A 81 38 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 326) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 326) (rev := true) (d := 81) (i := 34) (by decide) rfl).mpr
      (show Selector.realizes t B A 81 34 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 328) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 328) (rev := true) (d := 81) (i := 14) (by decide) rfl).mpr
      (show Selector.realizes t B A 81 14 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 330) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 330) (rev := true) (d := 81) (i := 10) (by decide) rfl).mpr
      (show Selector.realizes t B A 81 10 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 332) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 332) (rev := true) (d := 81) (i := 6) (by decide) rfl).mpr
      (show Selector.realizes t B A 81 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 334) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 334) (rev := true) (d := 81) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t B A 81 2 from ⟨z,hi⟩)

theorem row6111 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 335 → positive (val t A B rest) [156, 194] := by
  intro hv
  have hr : Selector.realizes t A B 76 51 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 335) (rev := false) (d := 76) (i := 51) (by decide) rfl).mp hv
  have h : rowsFast raw 119 127 76 41 68 = [156, 194] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6112 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 336 → positive (val t A B rest) [37, 75] := by
  intro hv
  have hr : Selector.realizes t B A 76 51 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 336) (rev := true) (d := 76) (i := 51) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 76 41 68 = [37, 75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6114 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 336 → positive (val t A B rest) [47, 88] := by
  intro hv
  have hr : Selector.realizes t B A 76 51 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 336) (rev := true) (d := 76) (i := 51) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 76 49 68 = [47, 88] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6118 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 336 → positive (val t A B rest) [57, 101] := by
  intro hv
  have hr : Selector.realizes t B A 76 51 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 336) (rev := true) (d := 76) (i := 51) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 76 33 68 = [57, 101] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6121 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 335 → positive (val t A B rest) [120, 123, 126] := by
  intro hv
  have hr : Selector.realizes t A B 76 51 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 335) (rev := false) (d := 76) (i := 51) (by decide) rfl).mp hv
  have h : rowsFast raw 119 127 76 7 72 = [120, 123, 126] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6122 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 336 → positive (val t A B rest) [1, 4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 76 51 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 336) (rev := true) (d := 76) (i := 51) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 76 7 72 = [1, 4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6197 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 337 → positive (val t A B rest) [156] := by
  intro hv
  have hr : Selector.realizes t A B 76 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 337) (rev := false) (d := 76) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 119 125 78 41 70 = [156] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6198 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 338 → positive (val t A B rest) [37] := by
  intro hv
  have hr : Selector.realizes t B A 76 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 338) (rev := true) (d := 76) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 78 41 70 = [37] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6200 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 338 → positive (val t A B rest) [47] := by
  intro hv
  have hr : Selector.realizes t B A 76 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 338) (rev := true) (d := 76) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 78 49 70 = [47] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6201 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 337 → positive (val t A B rest) [176] := by
  intro hv
  have hr : Selector.realizes t A B 76 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 337) (rev := false) (d := 76) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 119 125 78 33 70 = [176] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6205 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 337 → positive (val t A B rest) [194] := by
  intro hv
  have hr : Selector.realizes t A B 76 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 337) (rev := false) (d := 76) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 119 125 78 41 68 = [194] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6206 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 338 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t B A 76 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 338) (rev := true) (d := 76) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 78 41 68 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6217 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 337 → positive (val t A B rest) [159, 162] := by
  intro hv
  have hr : Selector.realizes t A B 76 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 337) (rev := false) (d := 76) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 119 125 78 9 70 = [159, 162] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6219 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 337 → positive (val t A B rest) [167, 168] := by
  intro hv
  have hr : Selector.realizes t A B 76 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 337) (rev := false) (d := 76) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 119 125 78 49 6 = [167, 168] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6335 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 339 → positive (val t A B rest) [156, 194] := by
  intro hv
  have hr : Selector.realizes t A B 76 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 339) (rev := false) (d := 76) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 119 111 92 41 68 = [156, 194] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6336 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 340 → positive (val t A B rest) [37, 75] := by
  intro hv
  have hr : Selector.realizes t B A 76 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 340) (rev := true) (d := 76) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 92 41 68 = [37, 75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6341 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 339 → positive (val t A B rest) [120, 123, 126] := by
  intro hv
  have hr : Selector.realizes t A B 76 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 339) (rev := false) (d := 76) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 119 111 92 7 72 = [120, 123, 126] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6342 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 340 → positive (val t A B rest) [1, 4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 76 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 340) (rev := true) (d := 76) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 92 7 72 = [1, 4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6344 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 340 → positive (val t A B rest) [2, 5, 8] := by
  intro hv
  have hr : Selector.realizes t B A 76 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 340) (rev := true) (d := 76) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 92 7 80 = [2, 5, 8] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6421 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 341 → positive (val t A B rest) [156] := by
  intro hv
  have hr : Selector.realizes t A B 76 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 341) (rev := false) (d := 76) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 119 109 94 41 70 = [156] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6422 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 342 → positive (val t A B rest) [37] := by
  intro hv
  have hr : Selector.realizes t B A 76 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 342) (rev := true) (d := 76) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 94 41 70 = [37] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6424 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 342 → positive (val t A B rest) [74] := by
  intro hv
  have hr : Selector.realizes t B A 76 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 342) (rev := true) (d := 76) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 94 41 66 = [74] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6425 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 341 → positive (val t A B rest) [194] := by
  intro hv
  have hr : Selector.realizes t A B 76 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 341) (rev := false) (d := 76) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 119 109 94 41 68 = [194] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6426 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 342 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t B A 76 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 342) (rev := true) (d := 76) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 94 41 68 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6430 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 342 → positive (val t A B rest) [40, 43] := by
  intro hv
  have hr : Selector.realizes t B A 76 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 342) (rev := true) (d := 76) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 94 9 70 = [40, 43] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6527 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 343 → positive (val t A B rest) [120] := by
  intro hv
  have hr : Selector.realizes t A B 76 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 343) (rev := false) (d := 76) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 119 95 108 7 104 = [120] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6528 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 344 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 76 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 344) (rev := true) (d := 76) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 108 7 104 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6531 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 343 → positive (val t A B rest) [144] := by
  intro hv
  have hr : Selector.realizes t A B 76 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 343) (rev := false) (d := 76) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 119 95 108 5 104 = [144] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6532 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 344 → positive (val t A B rest) [25] := by
  intro hv
  have hr : Selector.realizes t B A 76 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 344) (rev := true) (d := 76) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 108 5 104 = [25] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6535 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 343 → positive (val t A B rest) [123, 126] := by
  intro hv
  have hr : Selector.realizes t A B 76 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 343) (rev := false) (d := 76) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 119 95 108 7 72 = [123, 126] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6536 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 344 → positive (val t A B rest) [4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 76 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 344) (rev := true) (d := 76) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 108 7 72 = [4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6537 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 343 → positive (val t A B rest) [124, 128] := by
  intro hv
  have hr : Selector.realizes t A B 76 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 343) (rev := false) (d := 76) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 119 95 108 7 96 = [124, 128] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6637 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 345 → positive (val t A B rest) [120, 144] := by
  intro hv
  have hr : Selector.realizes t A B 76 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 345) (rev := false) (d := 76) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 119 93 110 5 104 = [120, 144] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6638 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 346 → positive (val t A B rest) [1, 25] := by
  intro hv
  have hr : Selector.realizes t B A 76 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 346) (rev := true) (d := 76) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 93 110 5 104 = [1, 25] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6645 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 345 → positive (val t A B rest) [156, 159, 162] := by
  intro hv
  have hr : Selector.realizes t A B 76 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 345) (rev := false) (d := 76) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 119 93 110 9 70 = [156, 159, 162] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6646 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 346 → positive (val t A B rest) [37, 40, 43] := by
  intro hv
  have hr : Selector.realizes t B A 76 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 346) (rev := true) (d := 76) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 93 110 9 70 = [37, 40, 43] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6749 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 347 → positive (val t A B rest) [120] := by
  intro hv
  have hr : Selector.realizes t A B 76 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 347) (rev := false) (d := 76) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 119 79 124 7 104 = [120] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6750 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 348 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 76 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 348) (rev := true) (d := 76) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 124 7 104 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6751 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 347 → positive (val t A B rest) [124] := by
  intro hv
  have hr : Selector.realizes t A B 76 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 347) (rev := false) (d := 76) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 119 79 124 7 112 = [124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6752 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 348 → positive (val t A B rest) [5] := by
  intro hv
  have hr : Selector.realizes t B A 76 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 348) (rev := true) (d := 76) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 124 7 112 = [5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6761 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 347 → positive (val t A B rest) [144] := by
  intro hv
  have hr : Selector.realizes t A B 76 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 347) (rev := false) (d := 76) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 119 79 124 5 104 = [144] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6764 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 348 → positive (val t A B rest) [30] := by
  intro hv
  have hr : Selector.realizes t B A 76 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 348) (rev := true) (d := 76) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 124 5 112 = [30] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6771 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 347 → positive (val t A B rest) [123, 126] := by
  intro hv
  have hr : Selector.realizes t A B 76 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 347) (rev := false) (d := 76) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 119 79 124 7 72 = [123, 126] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6772 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 348 → positive (val t A B rest) [4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 76 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 348) (rev := true) (d := 76) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 124 7 72 = [4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6901 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 349 → positive (val t A B rest) [120, 144] := by
  intro hv
  have hr : Selector.realizes t A B 76 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 349) (rev := false) (d := 76) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 119 77 126 5 104 = [120, 144] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6902 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 350 → positive (val t A B rest) [1, 25] := by
  intro hv
  have hr : Selector.realizes t B A 76 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 350) (rev := true) (d := 76) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 77 126 5 104 = [1, 25] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6904 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 350 → positive (val t A B rest) [5, 30] := by
  intro hv
  have hr : Selector.realizes t B A 76 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 350) (rev := true) (d := 76) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 77 126 5 112 = [5, 30] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6913 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 349 → positive (val t A B rest) [156, 159, 162] := by
  intro hv
  have hr : Selector.realizes t A B 76 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 349) (rev := false) (d := 76) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 119 77 126 9 70 = [156, 159, 162] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6914 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 350 → positive (val t A B rest) [37, 40, 43] := by
  intro hv
  have hr : Selector.realizes t B A 76 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 350) (rev := true) (d := 76) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 77 126 9 70 = [37, 40, 43] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7007 (agree : Realizes G t 39856) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [335, 337, 339, 341, 343, 345, 347, 349] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 76, ∀ j ∉ Joint.decode 76, Census.bit 39856 i j = true →
      (49 : Nat).testBit i.val ≠ (49 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 76) :=
    ⟨by decide,fun i => (49 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 76).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 76 →
      (univ \ Joint.decode 76).min' (by decide) ∈ J →
      ∃ i ∈ ([51, 49, 35, 33, 19, 17, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 335) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 335) (rev := false) (d := 76) (i := 51) (by decide) rfl).mpr
      (show Selector.realizes t A B 76 51 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 337) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 337) (rev := false) (d := 76) (i := 49) (by decide) rfl).mpr
      (show Selector.realizes t A B 76 49 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 339) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 339) (rev := false) (d := 76) (i := 35) (by decide) rfl).mpr
      (show Selector.realizes t A B 76 35 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 341) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 341) (rev := false) (d := 76) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t A B 76 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 343) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 343) (rev := false) (d := 76) (i := 19) (by decide) rfl).mpr
      (show Selector.realizes t A B 76 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 345) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 345) (rev := false) (d := 76) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t A B 76 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 347) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 347) (rev := false) (d := 76) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t A B 76 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 349) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 349) (rev := false) (d := 76) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 76 1 from ⟨z,hi⟩)

theorem row7008 (agree : Realizes G t 39856) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [336, 338, 340, 342, 344, 346, 348, 350] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 76, ∀ j ∉ Joint.decode 76, Census.bit 39856 i j = true →
      (49 : Nat).testBit i.val ≠ (49 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 76) :=
    ⟨by decide,fun i => (49 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 76).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 76 →
      (univ \ Joint.decode 76).min' (by decide) ∈ J →
      ∃ i ∈ ([51, 49, 35, 33, 19, 17, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 336) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 336) (rev := true) (d := 76) (i := 51) (by decide) rfl).mpr
      (show Selector.realizes t B A 76 51 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 338) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 338) (rev := true) (d := 76) (i := 49) (by decide) rfl).mpr
      (show Selector.realizes t B A 76 49 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 340) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 340) (rev := true) (d := 76) (i := 35) (by decide) rfl).mpr
      (show Selector.realizes t B A 76 35 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 342) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 342) (rev := true) (d := 76) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t B A 76 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 344) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 344) (rev := true) (d := 76) (i := 19) (by decide) rfl).mpr
      (show Selector.realizes t B A 76 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 346) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 346) (rev := true) (d := 76) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t B A 76 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 348) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 348) (rev := true) (d := 76) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t B A 76 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 350) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 350) (rev := true) (d := 76) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 76 1 from ⟨z,hi⟩)

theorem row7009 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 351 → positive (val t A B rest) [156, 193] := by
  intro hv
  have hr : Selector.realizes t A B 74 53 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 351) (rev := false) (d := 74) (i := 53) (by decide) rfl).mp hv
  have h : rowsFast raw 119 127 74 41 66 = [156, 193] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7010 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 352 → positive (val t A B rest) [37, 74] := by
  intro hv
  have hr : Selector.realizes t B A 74 53 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 352) (rev := true) (d := 74) (i := 53) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 74 41 66 = [37, 74] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7012 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 352 → positive (val t A B rest) [47, 87] := by
  intro hv
  have hr : Selector.realizes t B A 74 53 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 352) (rev := true) (d := 74) (i := 53) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 74 49 66 = [47, 87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7020 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 352 → positive (val t A B rest) [1, 4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 74 53 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 352) (rev := true) (d := 74) (i := 53) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 74 7 72 = [1, 4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7095 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 353 → positive (val t A B rest) [156] := by
  intro hv
  have hr : Selector.realizes t A B 74 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 353) (rev := false) (d := 74) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 119 123 78 41 70 = [156] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7096 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 354 → positive (val t A B rest) [37] := by
  intro hv
  have hr : Selector.realizes t B A 74 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 354) (rev := true) (d := 74) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 78 41 70 = [37] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7098 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 354 → positive (val t A B rest) [47] := by
  intro hv
  have hr : Selector.realizes t B A 74 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 354) (rev := true) (d := 74) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 78 49 70 = [47] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7101 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 353 → positive (val t A B rest) [193] := by
  intro hv
  have hr : Selector.realizes t A B 74 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 353) (rev := false) (d := 74) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 119 123 78 41 66 = [193] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7113 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 353 → positive (val t A B rest) [157, 158] := by
  intro hv
  have hr : Selector.realizes t A B 74 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 353) (rev := false) (d := 74) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 119 123 78 41 6 = [157, 158] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7115 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 353 → positive (val t A B rest) [159, 162] := by
  intro hv
  have hr : Selector.realizes t A B 74 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 353) (rev := false) (d := 74) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 119 123 78 9 70 = [159, 162] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7143 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 353 → positive (val t A B rest) [120, 170, 181] := by
  intro hv
  have hr : Selector.realizes t A B 74 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 353) (rev := false) (d := 74) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 119 123 78 104 6 = [120, 170, 181] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7233 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 355 → positive (val t A B rest) [156, 193] := by
  intro hv
  have hr : Selector.realizes t A B 74 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 355) (rev := false) (d := 74) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 119 111 90 41 66 = [156, 193] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7234 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 356 → positive (val t A B rest) [37, 74] := by
  intro hv
  have hr : Selector.realizes t B A 74 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 356) (rev := true) (d := 74) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 90 41 66 = [37, 74] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7240 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 356 → positive (val t A B rest) [1, 4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 74 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 356) (rev := true) (d := 74) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 90 7 72 = [1, 4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7319 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 357 → positive (val t A B rest) [156] := by
  intro hv
  have hr : Selector.realizes t A B 74 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 357) (rev := false) (d := 74) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 119 107 94 41 70 = [156] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7320 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 358 → positive (val t A B rest) [37] := by
  intro hv
  have hr : Selector.realizes t B A 74 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 358) (rev := true) (d := 74) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 94 41 70 = [37] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7321 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 357 → positive (val t A B rest) [193] := by
  intro hv
  have hr : Selector.realizes t A B 74 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 357) (rev := false) (d := 74) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 119 107 94 41 66 = [193] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7325 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 357 → positive (val t A B rest) [157, 158] := by
  intro hv
  have hr : Selector.realizes t A B 74 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 357) (rev := false) (d := 74) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 119 107 94 41 6 = [157, 158] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7327 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 357 → positive (val t A B rest) [159, 162] := by
  intro hv
  have hr : Selector.realizes t A B 74 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 357) (rev := false) (d := 74) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 119 107 94 9 70 = [159, 162] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7328 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 358 → positive (val t A B rest) [40, 43] := by
  intro hv
  have hr : Selector.realizes t B A 74 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 358) (rev := true) (d := 74) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 94 9 70 = [40, 43] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7349 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 357 → positive (val t A B rest) [120, 170, 181] := by
  intro hv
  have hr : Selector.realizes t A B 74 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 357) (rev := false) (d := 74) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 119 107 94 104 6 = [120, 170, 181] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7425 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 359 → positive (val t A B rest) [120] := by
  intro hv
  have hr : Selector.realizes t A B 74 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 359) (rev := false) (d := 74) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 119 95 106 7 104 = [120] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7426 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 360 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 74 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 360) (rev := true) (d := 74) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 106 7 104 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7428 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 360 → positive (val t A B rest) [12] := by
  intro hv
  have hr : Selector.realizes t B A 74 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 360) (rev := true) (d := 74) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 106 3 104 = [12] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7429 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 359 → positive (val t A B rest) [144] := by
  intro hv
  have hr : Selector.realizes t A B 74 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 359) (rev := false) (d := 74) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 119 95 106 5 104 = [144] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7430 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 360 → positive (val t A B rest) [25] := by
  intro hv
  have hr : Selector.realizes t B A 74 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 360) (rev := true) (d := 74) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 106 5 104 = [25] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7536 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 362 → positive (val t A B rest) [1, 12] := by
  intro hv
  have hr : Selector.realizes t B A 74 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 362) (rev := true) (d := 74) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 91 110 3 104 = [1, 12] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7543 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 361 → positive (val t A B rest) [156, 159, 162] := by
  intro hv
  have hr : Selector.realizes t A B 74 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 361) (rev := false) (d := 74) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 119 91 110 9 70 = [156, 159, 162] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7544 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 362 → positive (val t A B rest) [37, 40, 43] := by
  intro hv
  have hr : Selector.realizes t B A 74 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 362) (rev := true) (d := 74) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 91 110 9 70 = [37, 40, 43] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7647 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 363 → positive (val t A B rest) [120] := by
  intro hv
  have hr : Selector.realizes t A B 74 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 363) (rev := false) (d := 74) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 119 79 122 7 104 = [120] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7648 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 364 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 74 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 364) (rev := true) (d := 74) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 122 7 104 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7649 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 363 → positive (val t A B rest) [124] := by
  intro hv
  have hr : Selector.realizes t A B 74 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 363) (rev := false) (d := 74) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 119 79 122 7 112 = [124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7654 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 364 → positive (val t A B rest) [12] := by
  intro hv
  have hr : Selector.realizes t B A 74 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 364) (rev := true) (d := 74) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 122 3 104 = [12] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7659 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 363 → positive (val t A B rest) [144] := by
  intro hv
  have hr : Selector.realizes t A B 74 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 363) (rev := false) (d := 74) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 119 79 122 5 104 = [144] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7660 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 364 → positive (val t A B rest) [25] := by
  intro hv
  have hr : Selector.realizes t B A 74 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 364) (rev := true) (d := 74) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 122 5 104 = [25] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7800 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 366 → positive (val t A B rest) [1, 12] := by
  intro hv
  have hr : Selector.realizes t B A 74 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 366) (rev := true) (d := 74) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 75 126 3 104 = [1, 12] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7811 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 365 → positive (val t A B rest) [156, 159, 162] := by
  intro hv
  have hr : Selector.realizes t A B 74 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 365) (rev := false) (d := 74) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 119 75 126 9 70 = [156, 159, 162] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7812 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 366 → positive (val t A B rest) [37, 40, 43] := by
  intro hv
  have hr : Selector.realizes t B A 74 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 366) (rev := true) (d := 74) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 75 126 9 70 = [37, 40, 43] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7905 (agree : Realizes G t 39856) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [351, 353, 355, 357, 359, 361, 363, 365] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 74, ∀ j ∉ Joint.decode 74, Census.bit 39856 i j = true →
      (49 : Nat).testBit i.val ≠ (49 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 74) :=
    ⟨by decide,fun i => (49 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 74).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 74 →
      (univ \ Joint.decode 74).min' (by decide) ∈ J →
      ∃ i ∈ ([53, 49, 37, 33, 21, 17, 5, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 351) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 351) (rev := false) (d := 74) (i := 53) (by decide) rfl).mpr
      (show Selector.realizes t A B 74 53 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 353) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 353) (rev := false) (d := 74) (i := 49) (by decide) rfl).mpr
      (show Selector.realizes t A B 74 49 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 355) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 355) (rev := false) (d := 74) (i := 37) (by decide) rfl).mpr
      (show Selector.realizes t A B 74 37 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 357) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 357) (rev := false) (d := 74) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t A B 74 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 359) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 359) (rev := false) (d := 74) (i := 21) (by decide) rfl).mpr
      (show Selector.realizes t A B 74 21 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 361) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 361) (rev := false) (d := 74) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t A B 74 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 363) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 363) (rev := false) (d := 74) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t A B 74 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 365) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 365) (rev := false) (d := 74) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 74 1 from ⟨z,hi⟩)

theorem row7906 (agree : Realizes G t 39856) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [352, 354, 356, 358, 360, 362, 364, 366] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 74, ∀ j ∉ Joint.decode 74, Census.bit 39856 i j = true →
      (49 : Nat).testBit i.val ≠ (49 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 74) :=
    ⟨by decide,fun i => (49 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 74).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 74 →
      (univ \ Joint.decode 74).min' (by decide) ∈ J →
      ∃ i ∈ ([53, 49, 37, 33, 21, 17, 5, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 352) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 352) (rev := true) (d := 74) (i := 53) (by decide) rfl).mpr
      (show Selector.realizes t B A 74 53 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 354) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 354) (rev := true) (d := 74) (i := 49) (by decide) rfl).mpr
      (show Selector.realizes t B A 74 49 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 356) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 356) (rev := true) (d := 74) (i := 37) (by decide) rfl).mpr
      (show Selector.realizes t B A 74 37 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 358) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 358) (rev := true) (d := 74) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t B A 74 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 360) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 360) (rev := true) (d := 74) (i := 21) (by decide) rfl).mpr
      (show Selector.realizes t B A 74 21 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 362) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 362) (rev := true) (d := 74) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t B A 74 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 364) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 364) (rev := true) (d := 74) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t B A 74 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 366) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 366) (rev := true) (d := 74) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 74 1 from ⟨z,hi⟩)

theorem row7915 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 367 → positive (val t A B rest) [120, 123, 126] := by
  intro hv
  have hr : Selector.realizes t A B 73 54 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 367) (rev := false) (d := 73) (i := 54) (by decide) rfl).mp hv
  have h : rowsFast raw 119 127 73 7 72 = [120, 123, 126] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7916 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 368 → positive (val t A B rest) [1, 4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 73 54 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 368) (rev := true) (d := 73) (i := 54) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 73 7 72 = [1, 4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7921 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 367 → positive (val t A B rest) [156, 159, 162] := by
  intro hv
  have hr : Selector.realizes t A B 73 54 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 367) (rev := false) (d := 73) (i := 54) (by decide) rfl).mp hv
  have h : rowsFast raw 119 127 73 70 9 = [156, 159, 162] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7993 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 369 → positive (val t A B rest) [120, 144] := by
  intro hv
  have hr : Selector.realizes t A B 73 50 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 369) (rev := false) (d := 73) (i := 50) (by decide) rfl).mp hv
  have h : rowsFast raw 119 123 77 104 5 = [120, 144] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7994 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 370 → positive (val t A B rest) [1, 25] := by
  intro hv
  have hr : Selector.realizes t B A 73 50 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 370) (rev := true) (d := 73) (i := 50) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 77 104 5 = [1, 25] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7996 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 370 → positive (val t A B rest) [5, 30] := by
  intro hv
  have hr : Selector.realizes t B A 73 50 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 370) (rev := true) (d := 73) (i := 50) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 77 112 5 = [5, 30] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7999 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 369 → positive (val t A B rest) [156, 194] := by
  intro hv
  have hr : Selector.realizes t A B 73 50 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 369) (rev := false) (d := 73) (i := 50) (by decide) rfl).mp hv
  have h : rowsFast raw 119 123 77 41 68 = [156, 194] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8000 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 370 → positive (val t A B rest) [37, 75] := by
  intro hv
  have hr : Selector.realizes t B A 73 50 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 370) (rev := true) (d := 73) (i := 50) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 77 41 68 = [37, 75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8021 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 369 → positive (val t A B rest) [123, 126, 148, 152] := by
  intro hv
  have hr : Selector.realizes t A B 73 50 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 369) (rev := false) (d := 73) (i := 50) (by decide) rfl).mp hv
  have h : rowsFast raw 119 123 77 72 5 = [123, 126, 148, 152] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8022 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 370 → positive (val t A B rest) [4, 7, 29, 33] := by
  intro hv
  have hr : Selector.realizes t B A 73 50 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 370) (rev := true) (d := 73) (i := 50) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 77 72 5 = [4, 7, 29, 33] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8123 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 371 → positive (val t A B rest) [120, 123, 126] := by
  intro hv
  have hr : Selector.realizes t A B 73 38 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 371) (rev := false) (d := 73) (i := 38) (by decide) rfl).mp hv
  have h : rowsFast raw 119 111 89 7 72 = [120, 123, 126] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8124 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 372 → positive (val t A B rest) [1, 4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 73 38 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 372) (rev := true) (d := 73) (i := 38) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 89 7 72 = [1, 4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8135 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 371 → positive (val t A B rest) [156, 159, 162] := by
  intro hv
  have hr : Selector.realizes t A B 73 38 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 371) (rev := false) (d := 73) (i := 38) (by decide) rfl).mp hv
  have h : rowsFast raw 119 111 89 70 9 = [156, 159, 162] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8231 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 373 → positive (val t A B rest) [120, 144] := by
  intro hv
  have hr : Selector.realizes t A B 73 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 373) (rev := false) (d := 73) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 119 107 93 104 5 = [120, 144] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8232 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 374 → positive (val t A B rest) [1, 25] := by
  intro hv
  have hr : Selector.realizes t B A 73 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 374) (rev := true) (d := 73) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 93 104 5 = [1, 25] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8233 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 373 → positive (val t A B rest) [156, 194] := by
  intro hv
  have hr : Selector.realizes t A B 73 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 373) (rev := false) (d := 73) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 119 107 93 41 68 = [156, 194] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8234 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 374 → positive (val t A B rest) [37, 75] := by
  intro hv
  have hr : Selector.realizes t B A 73 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 374) (rev := true) (d := 73) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 93 41 68 = [37, 75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8251 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 373 → positive (val t A B rest) [123, 126, 148, 152] := by
  intro hv
  have hr : Selector.realizes t A B 73 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 373) (rev := false) (d := 73) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 119 107 93 72 5 = [123, 126, 148, 152] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8252 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 374 → positive (val t A B rest) [4, 7, 29, 33] := by
  intro hv
  have hr : Selector.realizes t B A 73 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 374) (rev := true) (d := 73) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 93 72 5 = [4, 7, 29, 33] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8343 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 375 → positive (val t A B rest) [120] := by
  intro hv
  have hr : Selector.realizes t A B 73 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 375) (rev := false) (d := 73) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 119 95 105 7 104 = [120] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8344 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 376 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 73 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 376) (rev := true) (d := 73) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 105 7 104 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8347 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 375 → positive (val t A B rest) [144] := by
  intro hv
  have hr : Selector.realizes t A B 73 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 375) (rev := false) (d := 73) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 119 95 105 5 104 = [144] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8350 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 376 → positive (val t A B rest) [37] := by
  intro hv
  have hr : Selector.realizes t B A 73 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 376) (rev := true) (d := 73) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 105 70 41 = [37] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8358 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 376 → positive (val t A B rest) [4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 73 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 376) (rev := true) (d := 73) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 105 7 72 = [4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8469 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 377 → positive (val t A B rest) [120, 131] := by
  intro hv
  have hr : Selector.realizes t A B 73 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 377) (rev := false) (d := 73) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 119 91 109 3 104 = [120, 131] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8470 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 378 → positive (val t A B rest) [1, 12] := by
  intro hv
  have hr : Selector.realizes t B A 73 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 378) (rev := true) (d := 73) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 91 109 3 104 = [1, 12] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8471 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 377 → positive (val t A B rest) [156, 193] := by
  intro hv
  have hr : Selector.realizes t A B 73 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 377) (rev := false) (d := 73) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 119 91 109 66 41 = [156, 193] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8472 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 378 → positive (val t A B rest) [37, 74] := by
  intro hv
  have hr : Selector.realizes t B A 73 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 378) (rev := true) (d := 73) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 91 109 66 41 = [37, 74] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8490 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 378 → positive (val t A B rest) [4, 7, 16, 20] := by
  intro hv
  have hr : Selector.realizes t B A 73 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 378) (rev := true) (d := 73) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 91 109 3 72 = [4, 7, 16, 20] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8582 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 380 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 73 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 380) (rev := true) (d := 73) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 121 7 104 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8584 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 380 → positive (val t A B rest) [5] := by
  intro hv
  have hr : Selector.realizes t B A 73 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 380) (rev := true) (d := 73) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 121 7 112 = [5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8587 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 379 → positive (val t A B rest) [131] := by
  intro hv
  have hr : Selector.realizes t A B 73 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 379) (rev := false) (d := 73) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 119 79 121 3 104 = [131] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8593 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 379 → positive (val t A B rest) [144] := by
  intro hv
  have hr : Selector.realizes t A B 73 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 379) (rev := false) (d := 73) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 119 79 121 5 104 = [144] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8602 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 380 → positive (val t A B rest) [47] := by
  intro hv
  have hr : Selector.realizes t B A 73 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 380) (rev := true) (d := 73) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 121 70 49 = [47] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8779 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 381 → positive (val t A B rest) [120, 131] := by
  intro hv
  have hr : Selector.realizes t A B 73 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 381) (rev := false) (d := 73) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 119 75 125 3 104 = [120, 131] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8780 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 382 → positive (val t A B rest) [1, 12] := by
  intro hv
  have hr : Selector.realizes t B A 73 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 382) (rev := true) (d := 73) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 75 125 3 104 = [1, 12] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8785 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 381 → positive (val t A B rest) [156, 193] := by
  intro hv
  have hr : Selector.realizes t A B 73 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 381) (rev := false) (d := 73) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 119 75 125 66 41 = [156, 193] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8792 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 382 → positive (val t A B rest) [47, 87] := by
  intro hv
  have hr : Selector.realizes t B A 73 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 382) (rev := true) (d := 73) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 75 125 66 49 = [47, 87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8808 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 382 → positive (val t A B rest) [4, 7, 16, 20] := by
  intro hv
  have hr : Selector.realizes t B A 73 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 382) (rev := true) (d := 73) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 75 125 3 72 = [4, 7, 16, 20] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8901 (agree : Realizes G t 39856) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [367, 369, 371, 373, 375, 377, 379, 381] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 73, ∀ j ∉ Joint.decode 73, Census.bit 39856 i j = true →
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
  · refine positive_of_mem (i := 367) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 367) (rev := false) (d := 73) (i := 54) (by decide) rfl).mpr
      (show Selector.realizes t A B 73 54 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 369) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 369) (rev := false) (d := 73) (i := 50) (by decide) rfl).mpr
      (show Selector.realizes t A B 73 50 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 371) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 371) (rev := false) (d := 73) (i := 38) (by decide) rfl).mpr
      (show Selector.realizes t A B 73 38 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 373) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 373) (rev := false) (d := 73) (i := 34) (by decide) rfl).mpr
      (show Selector.realizes t A B 73 34 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 375) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 375) (rev := false) (d := 73) (i := 22) (by decide) rfl).mpr
      (show Selector.realizes t A B 73 22 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 377) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 377) (rev := false) (d := 73) (i := 18) (by decide) rfl).mpr
      (show Selector.realizes t A B 73 18 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 379) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 379) (rev := false) (d := 73) (i := 6) (by decide) rfl).mpr
      (show Selector.realizes t A B 73 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 381) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 381) (rev := false) (d := 73) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t A B 73 2 from ⟨z,hi⟩)

theorem row8902 (agree : Realizes G t 39856) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [368, 370, 372, 374, 376, 378, 380, 382] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 73, ∀ j ∉ Joint.decode 73, Census.bit 39856 i j = true →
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
  · refine positive_of_mem (i := 368) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 368) (rev := true) (d := 73) (i := 54) (by decide) rfl).mpr
      (show Selector.realizes t B A 73 54 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 370) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 370) (rev := true) (d := 73) (i := 50) (by decide) rfl).mpr
      (show Selector.realizes t B A 73 50 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 372) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 372) (rev := true) (d := 73) (i := 38) (by decide) rfl).mpr
      (show Selector.realizes t B A 73 38 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 374) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 374) (rev := true) (d := 73) (i := 34) (by decide) rfl).mpr
      (show Selector.realizes t B A 73 34 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 376) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 376) (rev := true) (d := 73) (i := 22) (by decide) rfl).mpr
      (show Selector.realizes t B A 73 22 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 378) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 378) (rev := true) (d := 73) (i := 18) (by decide) rfl).mpr
      (show Selector.realizes t B A 73 18 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 380) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 380) (rev := true) (d := 73) (i := 6) (by decide) rfl).mpr
      (show Selector.realizes t B A 73 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 382) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 382) (rev := true) (d := 73) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t B A 73 2 from ⟨z,hi⟩)

theorem row8904 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 384 → positive (val t A B rest) [37] := by
  intro hv
  have hr : Selector.realizes t B A 70 57 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 384) (rev := true) (d := 70) (i := 57) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 70 41 70 = [37] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8906 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 384 → positive (val t A B rest) [47] := by
  intro hv
  have hr : Selector.realizes t B A 70 57 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 384) (rev := true) (d := 70) (i := 57) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 70 49 70 = [47] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8907 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 383 → positive (val t A B rest) [176] := by
  intro hv
  have hr : Selector.realizes t A B 70 57 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 383) (rev := false) (d := 70) (i := 57) (by decide) rfl).mp hv
  have h : rowsFast raw 119 127 70 33 70 = [176] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8908 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 384 → positive (val t A B rest) [57] := by
  intro hv
  have hr : Selector.realizes t B A 70 57 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 384) (rev := true) (d := 70) (i := 57) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 70 33 70 = [57] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8911 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 383 → positive (val t A B rest) [194] := by
  intro hv
  have hr : Selector.realizes t A B 70 57 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 383) (rev := false) (d := 70) (i := 57) (by decide) rfl).mp hv
  have h : rowsFast raw 119 127 70 41 68 = [194] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8913 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 383 → positive (val t A B rest) [206] := by
  intro hv
  have hr : Selector.realizes t A B 70 57 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 383) (rev := false) (d := 70) (i := 57) (by decide) rfl).mp hv
  have h : rowsFast raw 119 127 70 49 66 = [206] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8915 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 383 → positive (val t A B rest) [207] := by
  intro hv
  have hr : Selector.realizes t A B 70 57 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 383) (rev := false) (d := 70) (i := 57) (by decide) rfl).mp hv
  have h : rowsFast raw 119 127 70 49 68 = [207] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8925 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 383 → positive (val t A B rest) [167, 168] := by
  intro hv
  have hr : Selector.realizes t A B 70 57 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 383) (rev := false) (d := 70) (i := 57) (by decide) rfl).mp hv
  have h : rowsFast raw 119 127 70 49 6 = [167, 168] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8947 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 383 → positive (val t A B rest) [120, 170, 181] := by
  intro hv
  have hr : Selector.realizes t A B 70 57 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 383) (rev := false) (d := 70) (i := 57) (by decide) rfl).mp hv
  have h : rowsFast raw 119 127 70 104 6 = [120, 170, 181] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8948 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 384 → positive (val t A B rest) [1, 51, 62] := by
  intro hv
  have hr : Selector.realizes t B A 70 57 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 384) (rev := true) (d := 70) (i := 57) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 70 104 6 = [1, 51, 62] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9014 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 386 → positive (val t A B rest) [47] := by
  intro hv
  have hr : Selector.realizes t B A 70 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 386) (rev := true) (d := 70) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 78 49 70 = [47] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9015 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 385 → positive (val t A B rest) [206] := by
  intro hv
  have hr : Selector.realizes t A B 70 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 385) (rev := false) (d := 70) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 119 119 78 49 66 = [206] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9016 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 386 → positive (val t A B rest) [87] := by
  intro hv
  have hr : Selector.realizes t B A 70 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 386) (rev := true) (d := 70) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 78 49 66 = [87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9017 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 385 → positive (val t A B rest) [207] := by
  intro hv
  have hr : Selector.realizes t A B 70 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 385) (rev := false) (d := 70) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 119 119 78 49 68 = [207] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9018 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 386 → positive (val t A B rest) [88] := by
  intro hv
  have hr : Selector.realizes t B A 70 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 386) (rev := true) (d := 70) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 78 49 68 = [88] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9019 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 385 → positive (val t A B rest) [167, 168] := by
  intro hv
  have hr : Selector.realizes t A B 70 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 385) (rev := false) (d := 70) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 119 119 78 49 6 = [167, 168] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9023 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 385 → positive (val t A B rest) [156, 176] := by
  intro hv
  have hr : Selector.realizes t A B 70 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 385) (rev := false) (d := 70) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 119 119 78 33 70 = [156, 176] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9042 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 386 → positive (val t A B rest) [1, 4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 70 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 386) (rev := true) (d := 70) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 78 7 72 = [1, 4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9052 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 386 → positive (val t A B rest) [5, 41, 67] := by
  intro hv
  have hr : Selector.realizes t B A 70 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 386) (rev := true) (d := 70) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 78 112 6 = [5, 41, 67] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9123 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 387 → positive (val t A B rest) [156] := by
  intro hv
  have hr : Selector.realizes t A B 70 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 387) (rev := false) (d := 70) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 119 111 86 41 70 = [156] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9124 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 388 → positive (val t A B rest) [37] := by
  intro hv
  have hr : Selector.realizes t B A 70 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 388) (rev := true) (d := 70) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 86 41 70 = [37] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9126 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 388 → positive (val t A B rest) [74] := by
  intro hv
  have hr : Selector.realizes t B A 70 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 388) (rev := true) (d := 70) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 86 41 66 = [74] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9127 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 387 → positive (val t A B rest) [194] := by
  intro hv
  have hr : Selector.realizes t A B 70 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 387) (rev := false) (d := 70) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 119 111 86 41 68 = [194] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9129 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 387 → positive (val t A B rest) [157, 158] := by
  intro hv
  have hr : Selector.realizes t A B 70 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 387) (rev := false) (d := 70) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 119 111 86 41 6 = [157, 158] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9132 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 388 → positive (val t A B rest) [40, 43] := by
  intro hv
  have hr : Selector.realizes t B A 70 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 388) (rev := true) (d := 70) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 86 9 70 = [40, 43] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9133 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 387 → positive (val t A B rest) [166, 176] := by
  intro hv
  have hr : Selector.realizes t A B 70 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 387) (rev := false) (d := 70) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 119 111 86 33 70 = [166, 176] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9134 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 388 → positive (val t A B rest) [47, 57] := by
  intro hv
  have hr : Selector.realizes t B A 70 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 388) (rev := true) (d := 70) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 86 33 70 = [47, 57] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9135 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 387 → positive (val t A B rest) [169, 180] := by
  intro hv
  have hr : Selector.realizes t A B 70 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 387) (rev := false) (d := 70) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 119 111 86 40 70 = [169, 180] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9136 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 388 → positive (val t A B rest) [50, 61] := by
  intro hv
  have hr : Selector.realizes t B A 70 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 388) (rev := true) (d := 70) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 86 40 70 = [50, 61] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9161 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 387 → positive (val t A B rest) [120, 170, 181] := by
  intro hv
  have hr : Selector.realizes t A B 70 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 387) (rev := false) (d := 70) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 119 111 86 104 6 = [120, 170, 181] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9162 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 388 → positive (val t A B rest) [1, 51, 62] := by
  intro hv
  have hr : Selector.realizes t B A 70 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 388) (rev := true) (d := 70) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 86 104 6 = [1, 51, 62] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9233 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 389 → positive (val t A B rest) [120, 123, 126] := by
  intro hv
  have hr : Selector.realizes t A B 70 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 389) (rev := false) (d := 70) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 119 103 94 7 72 = [120, 123, 126] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9234 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 390 → positive (val t A B rest) [1, 4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 70 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 390) (rev := true) (d := 70) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 103 94 7 72 = [1, 4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9235 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 389 → positive (val t A B rest) [121, 124, 127] := by
  intro hv
  have hr : Selector.realizes t A B 70 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 389) (rev := false) (d := 70) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 119 103 94 7 80 = [121, 124, 127] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9236 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 390 → positive (val t A B rest) [2, 5, 8] := by
  intro hv
  have hr : Selector.realizes t B A 70 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 390) (rev := true) (d := 70) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 103 94 7 80 = [2, 5, 8] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9249 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 389 → positive (val t A B rest) [156, 166, 176] := by
  intro hv
  have hr : Selector.realizes t A B 70 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 389) (rev := false) (d := 70) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 119 103 94 33 70 = [156, 166, 176] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9250 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 390 → positive (val t A B rest) [37, 47, 57] := by
  intro hv
  have hr : Selector.realizes t B A 70 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 390) (rev := true) (d := 70) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 103 94 33 70 = [37, 47, 57] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9252 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 390 → positive (val t A B rest) [74, 87, 100] := by
  intro hv
  have hr : Selector.realizes t B A 70 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 390) (rev := true) (d := 70) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 103 94 33 66 = [74, 87, 100] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9253 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 389 → positive (val t A B rest) [194, 207, 220] := by
  intro hv
  have hr : Selector.realizes t A B 70 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 389) (rev := false) (d := 70) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 119 103 94 33 68 = [194, 207, 220] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9319 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 391 → positive (val t A B rest) [120, 124, 128] := by
  intro hv
  have hr : Selector.realizes t A B 70 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 391) (rev := false) (d := 70) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 119 95 102 7 96 = [120, 124, 128] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9320 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 392 → positive (val t A B rest) [1, 5, 9] := by
  intro hv
  have hr : Selector.realizes t B A 70 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 392) (rev := true) (d := 70) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 102 7 96 = [1, 5, 9] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9323 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 391 → positive (val t A B rest) [131, 136, 141] := by
  intro hv
  have hr : Selector.realizes t A B 70 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 391) (rev := false) (d := 70) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 119 95 102 3 96 = [131, 136, 141] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9327 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 391 → positive (val t A B rest) [144, 149, 154] := by
  intro hv
  have hr : Selector.realizes t A B 70 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 391) (rev := false) (d := 70) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 119 95 102 5 96 = [144, 149, 154] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9328 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 392 → positive (val t A B rest) [25, 30, 35] := by
  intro hv
  have hr : Selector.realizes t B A 70 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 392) (rev := true) (d := 70) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 102 5 96 = [25, 30, 35] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9329 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 391 → positive (val t A B rest) [156, 159, 162] := by
  intro hv
  have hr : Selector.realizes t A B 70 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 391) (rev := false) (d := 70) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 119 95 102 9 70 = [156, 159, 162] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9330 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 392 → positive (val t A B rest) [37, 40, 43] := by
  intro hv
  have hr : Selector.realizes t B A 70 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 392) (rev := true) (d := 70) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 102 9 70 = [37, 40, 43] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9332 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 392 → positive (val t A B rest) [47, 50, 53] := by
  intro hv
  have hr : Selector.realizes t B A 70 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 392) (rev := true) (d := 70) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 102 17 70 = [47, 50, 53] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9415 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 393 → positive (val t A B rest) [120] := by
  intro hv
  have hr : Selector.realizes t A B 70 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 393) (rev := false) (d := 70) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 119 87 110 7 104 = [120] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9416 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 394 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 70 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 394) (rev := true) (d := 70) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 110 7 104 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9417 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 393 → positive (val t A B rest) [131] := by
  intro hv
  have hr : Selector.realizes t A B 70 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 393) (rev := false) (d := 70) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 119 87 110 3 104 = [131] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9418 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 394 → positive (val t A B rest) [12] := by
  intro hv
  have hr : Selector.realizes t B A 70 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 394) (rev := true) (d := 70) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 110 3 104 = [12] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9420 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 394 → positive (val t A B rest) [25] := by
  intro hv
  have hr : Selector.realizes t B A 70 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 394) (rev := true) (d := 70) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 110 5 104 = [25] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9424 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 394 → positive (val t A B rest) [4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 70 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 394) (rev := true) (d := 70) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 110 7 72 = [4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9425 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 393 → positive (val t A B rest) [124, 128] := by
  intro hv
  have hr : Selector.realizes t A B 70 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 393) (rev := false) (d := 70) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 119 87 110 7 96 = [124, 128] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9426 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 394 → positive (val t A B rest) [5, 9] := by
  intro hv
  have hr : Selector.realizes t B A 70 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 394) (rev := true) (d := 70) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 110 7 96 = [5, 9] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9431 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 393 → positive (val t A B rest) [148, 152] := by
  intro hv
  have hr : Selector.realizes t A B 70 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 393) (rev := false) (d := 70) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 119 87 110 5 72 = [148, 152] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9435 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 393 → positive (val t A B rest) [170, 181] := by
  intro hv
  have hr : Selector.realizes t A B 70 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 393) (rev := false) (d := 70) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 119 87 110 6 104 = [170, 181] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9453 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 393 → positive (val t A B rest) [156, 169, 180] := by
  intro hv
  have hr : Selector.realizes t A B 70 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 393) (rev := false) (d := 70) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 119 87 110 70 40 = [156, 169, 180] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9531 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 395 → positive (val t A B rest) [124] := by
  intro hv
  have hr : Selector.realizes t A B 70 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 395) (rev := false) (d := 70) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 119 79 118 7 112 = [124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9532 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 396 → positive (val t A B rest) [5] := by
  intro hv
  have hr : Selector.realizes t B A 70 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 396) (rev := true) (d := 70) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 118 7 112 = [5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9534 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 396 → positive (val t A B rest) [17] := by
  intro hv
  have hr : Selector.realizes t B A 70 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 396) (rev := true) (d := 70) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 118 3 112 = [17] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9535 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 395 → positive (val t A B rest) [149] := by
  intro hv
  have hr : Selector.realizes t A B 70 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 395) (rev := false) (d := 70) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 119 79 118 5 112 = [149] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9536 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 396 → positive (val t A B rest) [30] := by
  intro hv
  have hr : Selector.realizes t B A 70 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 396) (rev := true) (d := 70) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 118 5 112 = [30] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9541 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 395 → positive (val t A B rest) [120, 128] := by
  intro hv
  have hr : Selector.realizes t A B 70 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 395) (rev := false) (d := 70) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 119 79 118 7 96 = [120, 128] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9542 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 396 → positive (val t A B rest) [1, 9] := by
  intro hv
  have hr : Selector.realizes t B A 70 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 396) (rev := true) (d := 70) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 118 7 96 = [1, 9] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9568 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 396 → positive (val t A B rest) [37, 40, 43] := by
  intro hv
  have hr : Selector.realizes t B A 70 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 396) (rev := true) (d := 70) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 118 9 70 = [37, 40, 43] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9647 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 397 → positive (val t A B rest) [120] := by
  intro hv
  have hr : Selector.realizes t A B 70 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 397) (rev := false) (d := 70) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 119 71 126 7 104 = [120] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9648 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 398 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 70 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 398) (rev := true) (d := 70) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 71 126 7 104 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9649 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 397 → positive (val t A B rest) [124] := by
  intro hv
  have hr : Selector.realizes t A B 70 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 397) (rev := false) (d := 70) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 119 71 126 7 112 = [124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9650 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 398 → positive (val t A B rest) [5] := by
  intro hv
  have hr : Selector.realizes t B A 70 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 398) (rev := true) (d := 70) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 71 126 7 112 = [5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9652 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 398 → positive (val t A B rest) [9] := by
  intro hv
  have hr : Selector.realizes t B A 70 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 398) (rev := true) (d := 70) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 71 126 7 96 = [9] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9660 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 398 → positive (val t A B rest) [25] := by
  intro hv
  have hr : Selector.realizes t B A 70 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 398) (rev := true) (d := 70) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 71 126 5 104 = [25] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9662 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 398 → positive (val t A B rest) [30] := by
  intro hv
  have hr : Selector.realizes t B A 70 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 398) (rev := true) (d := 70) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 71 126 5 112 = [30] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9677 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 397 → positive (val t A B rest) [148, 152] := by
  intro hv
  have hr : Selector.realizes t A B 70 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 397) (rev := false) (d := 70) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 119 71 126 5 72 = [148, 152] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9767 (agree : Realizes G t 39856) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [383, 385, 387, 389, 391, 393, 395, 397] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 70, ∀ j ∉ Joint.decode 70, Census.bit 39856 i j = true →
      (49 : Nat).testBit i.val ≠ (49 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 70) :=
    ⟨by decide,fun i => (49 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 70).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 70 →
      (univ \ Joint.decode 70).min' (by decide) ∈ J →
      ∃ i ∈ ([57, 49, 41, 33, 25, 17, 9, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 383) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 383) (rev := false) (d := 70) (i := 57) (by decide) rfl).mpr
      (show Selector.realizes t A B 70 57 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 385) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 385) (rev := false) (d := 70) (i := 49) (by decide) rfl).mpr
      (show Selector.realizes t A B 70 49 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 387) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 387) (rev := false) (d := 70) (i := 41) (by decide) rfl).mpr
      (show Selector.realizes t A B 70 41 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 389) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 389) (rev := false) (d := 70) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t A B 70 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 391) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 391) (rev := false) (d := 70) (i := 25) (by decide) rfl).mpr
      (show Selector.realizes t A B 70 25 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 393) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 393) (rev := false) (d := 70) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t A B 70 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 395) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 395) (rev := false) (d := 70) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t A B 70 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 397) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 397) (rev := false) (d := 70) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 70 1 from ⟨z,hi⟩)

theorem row9768 (agree : Realizes G t 39856) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [384, 386, 388, 390, 392, 394, 396, 398] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 70, ∀ j ∉ Joint.decode 70, Census.bit 39856 i j = true →
      (49 : Nat).testBit i.val ≠ (49 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 70) :=
    ⟨by decide,fun i => (49 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 70).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 70 →
      (univ \ Joint.decode 70).min' (by decide) ∈ J →
      ∃ i ∈ ([57, 49, 41, 33, 25, 17, 9, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 384) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 384) (rev := true) (d := 70) (i := 57) (by decide) rfl).mpr
      (show Selector.realizes t B A 70 57 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 386) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 386) (rev := true) (d := 70) (i := 49) (by decide) rfl).mpr
      (show Selector.realizes t B A 70 49 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 388) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 388) (rev := true) (d := 70) (i := 41) (by decide) rfl).mpr
      (show Selector.realizes t B A 70 41 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 390) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 390) (rev := true) (d := 70) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t B A 70 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 392) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 392) (rev := true) (d := 70) (i := 25) (by decide) rfl).mpr
      (show Selector.realizes t B A 70 25 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 394) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 394) (rev := true) (d := 70) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t B A 70 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 396) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 396) (rev := true) (d := 70) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t B A 70 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 398) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 398) (rev := true) (d := 70) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 70 1 from ⟨z,hi⟩)

theorem row10631 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 415 → positive (val t A B rest) [123, 124, 125] := by
  intro hv
  have hr : Selector.realizes t A B 52 75 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 415) (rev := false) (d := 52) (i := 75) (by decide) rfl).mp hv
  have h : rowsFast raw 119 127 52 7 48 = [123, 124, 125] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10632 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 416 → positive (val t A B rest) [4, 5, 6] := by
  intro hv
  have hr : Selector.realizes t B A 52 75 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 416) (rev := true) (d := 52) (i := 75) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 52 7 48 = [4, 5, 6] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10633 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 415 → positive (val t A B rest) [159, 166, 184] := by
  intro hv
  have hr : Selector.realizes t A B 52 75 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 415) (rev := false) (d := 52) (i := 75) (by decide) rfl).mp hv
  have h : rowsFast raw 119 127 52 70 48 = [159, 166, 184] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10634 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 416 → positive (val t A B rest) [40, 47, 65] := by
  intro hv
  have hr : Selector.realizes t B A 52 75 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 416) (rev := true) (d := 52) (i := 75) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 52 70 48 = [40, 47, 65] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10713 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 417 → positive (val t A B rest) [166, 167, 168] := by
  intro hv
  have hr : Selector.realizes t A B 52 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 417) (rev := false) (d := 52) (i := 73) (by decide) rfl).mp hv
  have h : rowsFast raw 119 125 54 49 6 = [166, 167, 168] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10714 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 418 → positive (val t A B rest) [47, 48, 49] := by
  intro hv
  have hr : Selector.realizes t B A 52 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 418) (rev := true) (d := 52) (i := 73) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 54 49 6 = [47, 48, 49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10718 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 418 → positive (val t A B rest) [5, 41, 67] := by
  intro hv
  have hr : Selector.realizes t B A 52 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 418) (rev := true) (d := 52) (i := 73) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 54 112 6 = [5, 41, 67] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10744 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 418 → positive (val t A B rest) [4, 6, 40, 42, 65, 66, 68] := by
  intro hv
  have hr : Selector.realizes t B A 52 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 418) (rev := true) (d := 52) (i := 73) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 54 48 6 = [4, 6, 40, 42, 65, 66, 68] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10819 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 419 → positive (val t A B rest) [123, 124, 125] := by
  intro hv
  have hr : Selector.realizes t A B 52 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 419) (rev := false) (d := 52) (i := 67) (by decide) rfl).mp hv
  have h : rowsFast raw 119 119 60 7 48 = [123, 124, 125] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10820 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 420 → positive (val t A B rest) [4, 5, 6] := by
  intro hv
  have hr : Selector.realizes t B A 52 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 420) (rev := true) (d := 52) (i := 67) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 60 7 48 = [4, 5, 6] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10823 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 419 → positive (val t A B rest) [159, 166, 184] := by
  intro hv
  have hr : Selector.realizes t A B 52 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 419) (rev := false) (d := 52) (i := 67) (by decide) rfl).mp hv
  have h : rowsFast raw 119 119 60 70 48 = [159, 166, 184] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10824 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 420 → positive (val t A B rest) [40, 47, 65] := by
  intro hv
  have hr : Selector.realizes t B A 52 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 420) (rev := true) (d := 52) (i := 67) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 60 70 48 = [40, 47, 65] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10911 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 421 → positive (val t A B rest) [166, 167, 168] := by
  intro hv
  have hr : Selector.realizes t A B 52 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 421) (rev := false) (d := 52) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 119 117 62 49 6 = [166, 167, 168] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10912 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 422 → positive (val t A B rest) [47, 48, 49] := by
  intro hv
  have hr : Selector.realizes t B A 52 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 422) (rev := true) (d := 52) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 62 49 6 = [47, 48, 49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10914 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 422 → positive (val t A B rest) [5, 41, 67] := by
  intro hv
  have hr : Selector.realizes t B A 52 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 422) (rev := true) (d := 52) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 62 112 6 = [5, 41, 67] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10928 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 422 → positive (val t A B rest) [4, 6, 40, 42, 65, 66, 68] := by
  intro hv
  have hr : Selector.realizes t B A 52 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 422) (rev := true) (d := 52) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 62 48 6 = [4, 6, 40, 42, 65, 66, 68] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11013 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 423 → positive (val t A B rest) [124] := by
  intro hv
  have hr : Selector.realizes t A B 52 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 423) (rev := false) (d := 52) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 119 63 116 7 112 = [124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11014 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 424 → positive (val t A B rest) [5] := by
  intro hv
  have hr : Selector.realizes t B A 52 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 424) (rev := true) (d := 52) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 116 7 112 = [5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11016 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 424 → positive (val t A B rest) [17] := by
  intro hv
  have hr : Selector.realizes t B A 52 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 424) (rev := true) (d := 52) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 116 3 112 = [17] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11018 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 424 → positive (val t A B rest) [30] := by
  intro hv
  have hr : Selector.realizes t B A 52 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 424) (rev := true) (d := 52) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 116 5 112 = [30] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11046 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 424 → positive (val t A B rest) [47, 88] := by
  intro hv
  have hr : Selector.realizes t B A 52 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 424) (rev := true) (d := 52) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 116 49 68 = [47, 88] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11118 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 426 → positive (val t A B rest) [37] := by
  intro hv
  have hr : Selector.realizes t B A 52 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 426) (rev := true) (d := 52) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 61 118 41 70 = [37] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11120 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 426 → positive (val t A B rest) [47] := by
  intro hv
  have hr : Selector.realizes t B A 52 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 426) (rev := true) (d := 52) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 61 118 49 70 = [47] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11126 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 426 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t B A 52 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 426) (rev := true) (d := 52) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 61 118 41 68 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11136 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 426 → positive (val t A B rest) [5, 30] := by
  intro hv
  have hr : Selector.realizes t B A 52 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 426) (rev := true) (d := 52) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 61 118 5 112 = [5, 30] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11141 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 425 → positive (val t A B rest) [167, 168] := by
  intro hv
  have hr : Selector.realizes t A B 52 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 425) (rev := false) (d := 52) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 119 61 118 49 6 = [167, 168] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11147 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 425 → positive (val t A B rest) [159, 184] := by
  intro hv
  have hr : Selector.realizes t A B 52 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 425) (rev := false) (d := 52) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 119 61 118 48 70 = [159, 184] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11250 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 428 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 52 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 428) (rev := true) (d := 52) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 124 7 104 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11251 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 427 → positive (val t A B rest) [124] := by
  intro hv
  have hr : Selector.realizes t A B 52 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 427) (rev := false) (d := 52) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 119 55 124 7 112 = [124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11252 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 428 → positive (val t A B rest) [5] := by
  intro hv
  have hr : Selector.realizes t B A 52 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 428) (rev := true) (d := 52) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 124 7 112 = [5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11262 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 428 → positive (val t A B rest) [25] := by
  intro hv
  have hr : Selector.realizes t B A 52 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 428) (rev := true) (d := 52) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 124 5 104 = [25] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11264 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 428 → positive (val t A B rest) [30] := by
  intro hv
  have hr : Selector.realizes t B A 52 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 428) (rev := true) (d := 52) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 124 5 112 = [30] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11272 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 428 → positive (val t A B rest) [4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 52 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 428) (rev := true) (d := 52) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 124 7 72 = [4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11382 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 430 → positive (val t A B rest) [47] := by
  intro hv
  have hr : Selector.realizes t B A 52 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 430) (rev := true) (d := 52) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 53 126 49 70 = [47] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11390 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 430 → positive (val t A B rest) [5, 30] := by
  intro hv
  have hr : Selector.realizes t B A 52 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 430) (rev := true) (d := 52) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 53 126 5 112 = [5, 30] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11393 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 429 → positive (val t A B rest) [167, 168] := by
  intro hv
  have hr : Selector.realizes t A B 52 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 429) (rev := false) (d := 52) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 119 53 126 49 6 = [167, 168] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11399 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 429 → positive (val t A B rest) [159, 184] := by
  intro hv
  have hr : Selector.realizes t A B 52 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 429) (rev := false) (d := 52) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 119 53 126 48 70 = [159, 184] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11400 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 430 → positive (val t A B rest) [40, 65] := by
  intro hv
  have hr : Selector.realizes t B A 52 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 430) (rev := true) (d := 52) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 53 126 48 70 = [40, 65] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11485 (agree : Realizes G t 39856) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [415, 417, 419, 421, 423, 425, 427, 429] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 52, ∀ j ∉ Joint.decode 52, Census.bit 39856 i j = true →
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
  · refine positive_of_mem (i := 415) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 415) (rev := false) (d := 52) (i := 75) (by decide) rfl).mpr
      (show Selector.realizes t A B 52 75 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 417) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 417) (rev := false) (d := 52) (i := 73) (by decide) rfl).mpr
      (show Selector.realizes t A B 52 73 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 419) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 419) (rev := false) (d := 52) (i := 67) (by decide) rfl).mpr
      (show Selector.realizes t A B 52 67 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 421) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 421) (rev := false) (d := 52) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t A B 52 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 423) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 423) (rev := false) (d := 52) (i := 11) (by decide) rfl).mpr
      (show Selector.realizes t A B 52 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 425) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 425) (rev := false) (d := 52) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t A B 52 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 427) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 427) (rev := false) (d := 52) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t A B 52 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 429) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 429) (rev := false) (d := 52) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 52 1 from ⟨z,hi⟩)

theorem row11486 (agree : Realizes G t 39856) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [416, 418, 420, 422, 424, 426, 428, 430] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 52, ∀ j ∉ Joint.decode 52, Census.bit 39856 i j = true →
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
  · refine positive_of_mem (i := 416) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 416) (rev := true) (d := 52) (i := 75) (by decide) rfl).mpr
      (show Selector.realizes t B A 52 75 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 418) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 418) (rev := true) (d := 52) (i := 73) (by decide) rfl).mpr
      (show Selector.realizes t B A 52 73 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 420) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 420) (rev := true) (d := 52) (i := 67) (by decide) rfl).mpr
      (show Selector.realizes t B A 52 67 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 422) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 422) (rev := true) (d := 52) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t B A 52 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 424) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 424) (rev := true) (d := 52) (i := 11) (by decide) rfl).mpr
      (show Selector.realizes t B A 52 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 426) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 426) (rev := true) (d := 52) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t B A 52 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 428) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 428) (rev := true) (d := 52) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t B A 52 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 430) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 430) (rev := true) (d := 52) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 52 1 from ⟨z,hi⟩)

theorem row12344 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 448 → positive (val t A B rest) [47] := by
  intro hv
  have hr : Selector.realizes t B A 49 78 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 448) (rev := true) (d := 49) (i := 78) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 49 70 49 = [47] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12345 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 447 → positive (val t A B rest) [206] := by
  intro hv
  have hr : Selector.realizes t A B 49 78 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 447) (rev := false) (d := 49) (i := 78) (by decide) rfl).mp hv
  have h : rowsFast raw 119 127 49 66 49 = [206] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12347 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 447 → positive (val t A B rest) [207] := by
  intro hv
  have hr : Selector.realizes t A B 49 78 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 447) (rev := false) (d := 49) (i := 78) (by decide) rfl).mp hv
  have h : rowsFast raw 119 127 49 68 49 = [207] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12348 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 448 → positive (val t A B rest) [88] := by
  intro hv
  have hr : Selector.realizes t B A 49 78 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 448) (rev := true) (d := 49) (i := 78) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 49 68 49 = [88] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12442 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 450 → positive (val t A B rest) [1, 25] := by
  intro hv
  have hr : Selector.realizes t B A 49 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 450) (rev := true) (d := 49) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 53 104 5 = [1, 25] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12443 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 449 → positive (val t A B rest) [124, 149] := by
  intro hv
  have hr : Selector.realizes t A B 49 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 449) (rev := false) (d := 49) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 119 123 53 112 5 = [124, 149] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12444 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 450 → positive (val t A B rest) [5, 30] := by
  intro hv
  have hr : Selector.realizes t B A 49 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 450) (rev := true) (d := 49) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 53 112 5 = [5, 30] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12446 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 450 → positive (val t A B rest) [9, 35] := by
  intro hv
  have hr : Selector.realizes t B A 49 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 450) (rev := true) (d := 49) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 53 96 5 = [9, 35] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12448 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 450 → positive (val t A B rest) [47, 87] := by
  intro hv
  have hr : Selector.realizes t B A 49 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 450) (rev := true) (d := 49) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 53 66 49 = [47, 87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12547 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 451 → positive (val t A B rest) [156] := by
  intro hv
  have hr : Selector.realizes t A B 49 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 451) (rev := false) (d := 49) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 119 119 57 70 41 = [156] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12550 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 452 → positive (val t A B rest) [47] := by
  intro hv
  have hr : Selector.realizes t B A 49 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 452) (rev := true) (d := 49) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 57 70 49 = [47] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12553 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 451 → positive (val t A B rest) [193] := by
  intro hv
  have hr : Selector.realizes t A B 49 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 451) (rev := false) (d := 49) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 119 119 57 66 41 = [193] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12557 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 451 → positive (val t A B rest) [206] := by
  intro hv
  have hr : Selector.realizes t A B 49 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 451) (rev := false) (d := 49) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 119 119 57 66 49 = [206] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12560 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 452 → positive (val t A B rest) [88] := by
  intro hv
  have hr : Selector.realizes t B A 49 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 452) (rev := true) (d := 49) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 57 68 49 = [88] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12564 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 452 → positive (val t A B rest) [101] := by
  intro hv
  have hr : Selector.realizes t B A 49 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 452) (rev := true) (d := 49) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 57 68 33 = [101] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12707 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 453 → positive (val t A B rest) [124, 149] := by
  intro hv
  have hr : Selector.realizes t A B 49 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 453) (rev := false) (d := 49) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 119 115 61 112 5 = [124, 149] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12708 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 454 → positive (val t A B rest) [5, 30] := by
  intro hv
  have hr : Selector.realizes t B A 49 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 454) (rev := true) (d := 49) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 61 112 5 = [5, 30] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12710 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 454 → positive (val t A B rest) [37, 74] := by
  intro hv
  have hr : Selector.realizes t B A 49 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 454) (rev := true) (d := 49) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 61 66 41 = [37, 74] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12720 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 454 → positive (val t A B rest) [47, 87] := by
  intro hv
  have hr : Selector.realizes t B A 49 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 454) (rev := true) (d := 49) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 61 66 49 = [47, 87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12817 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 455 → positive (val t A B rest) [136] := by
  intro hv
  have hr : Selector.realizes t A B 49 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 455) (rev := false) (d := 49) (i := 14) (by decide) rfl).mp hv
  have h : rowsFast raw 119 63 113 3 112 = [136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12854 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 456 → positive (val t A B rest) [47, 48, 49] := by
  intro hv
  have hr : Selector.realizes t B A 49 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 456) (rev := true) (d := 49) (i := 14) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 113 6 49 = [47, 48, 49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12915 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 457 → positive (val t A B rest) [124, 136] := by
  intro hv
  have hr : Selector.realizes t A B 49 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 457) (rev := false) (d := 49) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 119 59 117 3 112 = [124, 136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12918 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 458 → positive (val t A B rest) [37, 75] := by
  intro hv
  have hr : Selector.realizes t B A 49 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 458) (rev := true) (d := 49) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 117 41 68 = [37, 75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12928 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 458 → positive (val t A B rest) [47, 88] := by
  intro hv
  have hr : Selector.realizes t B A 49 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 458) (rev := true) (d := 49) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 117 49 68 = [47, 88] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13031 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 459 → positive (val t A B rest) [136] := by
  intro hv
  have hr : Selector.realizes t A B 49 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 459) (rev := false) (d := 49) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 119 55 121 3 112 = [136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13088 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 460 → positive (val t A B rest) [47, 48, 49] := by
  intro hv
  have hr : Selector.realizes t B A 49 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 460) (rev := true) (d := 49) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 121 6 49 = [47, 48, 49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13171 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 461 → positive (val t A B rest) [124, 136] := by
  intro hv
  have hr : Selector.realizes t A B 49 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 461) (rev := false) (d := 49) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 119 51 125 3 112 = [124, 136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13176 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 462 → positive (val t A B rest) [47, 88] := by
  intro hv
  have hr : Selector.realizes t B A 49 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 462) (rev := true) (d := 49) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 51 125 49 68 = [47, 88] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13275 (agree : Realizes G t 39856) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [447, 449, 451, 453, 455, 457, 459, 461] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 49, ∀ j ∉ Joint.decode 49, Census.bit 39856 i j = true →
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
  · refine positive_of_mem (i := 447) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 447) (rev := false) (d := 49) (i := 78) (by decide) rfl).mpr
      (show Selector.realizes t A B 49 78 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 449) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 449) (rev := false) (d := 49) (i := 74) (by decide) rfl).mpr
      (show Selector.realizes t A B 49 74 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 451) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 451) (rev := false) (d := 49) (i := 70) (by decide) rfl).mpr
      (show Selector.realizes t A B 49 70 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 453) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 453) (rev := false) (d := 49) (i := 66) (by decide) rfl).mpr
      (show Selector.realizes t A B 49 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 455) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 455) (rev := false) (d := 49) (i := 14) (by decide) rfl).mpr
      (show Selector.realizes t A B 49 14 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 457) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 457) (rev := false) (d := 49) (i := 10) (by decide) rfl).mpr
      (show Selector.realizes t A B 49 10 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 459) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 459) (rev := false) (d := 49) (i := 6) (by decide) rfl).mpr
      (show Selector.realizes t A B 49 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 461) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 461) (rev := false) (d := 49) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t A B 49 2 from ⟨z,hi⟩)

theorem row13276 (agree : Realizes G t 39856) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [448, 450, 452, 454, 456, 458, 460, 462] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 49, ∀ j ∉ Joint.decode 49, Census.bit 39856 i j = true →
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
  · refine positive_of_mem (i := 448) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 448) (rev := true) (d := 49) (i := 78) (by decide) rfl).mpr
      (show Selector.realizes t B A 49 78 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 450) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 450) (rev := true) (d := 49) (i := 74) (by decide) rfl).mpr
      (show Selector.realizes t B A 49 74 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 452) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 452) (rev := true) (d := 49) (i := 70) (by decide) rfl).mpr
      (show Selector.realizes t B A 49 70 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 454) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 454) (rev := true) (d := 49) (i := 66) (by decide) rfl).mpr
      (show Selector.realizes t B A 49 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 456) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 456) (rev := true) (d := 49) (i := 14) (by decide) rfl).mpr
      (show Selector.realizes t B A 49 14 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 458) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 458) (rev := true) (d := 49) (i := 10) (by decide) rfl).mpr
      (show Selector.realizes t B A 49 10 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 460) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 460) (rev := true) (d := 49) (i := 6) (by decide) rfl).mpr
      (show Selector.realizes t B A 49 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 462) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 462) (rev := true) (d := 49) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t B A 49 2 from ⟨z,hi⟩)

theorem row13279 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 463 → positive (val t A B rest) [156, 169, 180] := by
  intro hv
  have hr : Selector.realizes t A B 44 83 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 463) (rev := false) (d := 44) (i := 83) (by decide) rfl).mp hv
  have h : rowsFast raw 119 127 44 70 40 = [156, 169, 180] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13280 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 464 → positive (val t A B rest) [37, 50, 61] := by
  intro hv
  have hr : Selector.realizes t B A 44 83 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 464) (rev := true) (d := 44) (i := 83) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 44 70 40 = [37, 50, 61] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13357 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 465 → positive (val t A B rest) [156, 157, 158] := by
  intro hv
  have hr : Selector.realizes t A B 44 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 465) (rev := false) (d := 44) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 119 125 46 41 6 = [156, 157, 158] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13358 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 466 → positive (val t A B rest) [37, 38, 39] := by
  intro hv
  have hr : Selector.realizes t B A 44 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 466) (rev := true) (d := 44) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 46 41 6 = [37, 38, 39] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13360 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 466 → positive (val t A B rest) [47, 48, 49] := by
  intro hv
  have hr : Selector.realizes t B A 44 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 466) (rev := true) (d := 44) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 46 49 6 = [47, 48, 49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13467 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 467 → positive (val t A B rest) [156, 169, 180] := by
  intro hv
  have hr : Selector.realizes t A B 44 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 467) (rev := false) (d := 44) (i := 67) (by decide) rfl).mp hv
  have h : rowsFast raw 119 111 60 70 40 = [156, 169, 180] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13468 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 468 → positive (val t A B rest) [37, 50, 61] := by
  intro hv
  have hr : Selector.realizes t B A 44 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 468) (rev := true) (d := 44) (i := 67) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 60 70 40 = [37, 50, 61] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13557 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 469 → positive (val t A B rest) [156, 157, 158] := by
  intro hv
  have hr : Selector.realizes t A B 44 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 469) (rev := false) (d := 44) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 119 109 62 41 6 = [156, 157, 158] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13558 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 470 → positive (val t A B rest) [37, 38, 39] := by
  intro hv
  have hr : Selector.realizes t B A 44 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 470) (rev := true) (d := 44) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 62 41 6 = [37, 38, 39] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13574 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 470 → positive (val t A B rest) [2, 3, 50, 52, 61, 63, 64] := by
  intro hv
  have hr : Selector.realizes t B A 44 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 470) (rev := true) (d := 44) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 62 40 6 = [2, 3, 50, 52, 61, 63, 64] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13659 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 471 → positive (val t A B rest) [120] := by
  intro hv
  have hr : Selector.realizes t A B 44 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 471) (rev := false) (d := 44) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 119 63 108 7 104 = [120] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13660 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 472 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 44 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 472) (rev := true) (d := 44) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 108 7 104 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13664 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 472 → positive (val t A B rest) [25] := by
  intro hv
  have hr : Selector.realizes t B A 44 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 472) (rev := true) (d := 44) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 108 5 104 = [25] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13766 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 474 → positive (val t A B rest) [47] := by
  intro hv
  have hr : Selector.realizes t B A 44 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 474) (rev := true) (d := 44) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 61 110 49 70 = [47] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13768 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 474 → positive (val t A B rest) [57] := by
  intro hv
  have hr : Selector.realizes t B A 44 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 474) (rev := true) (d := 44) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 61 110 33 70 = [57] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13773 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 473 → positive (val t A B rest) [206] := by
  intro hv
  have hr : Selector.realizes t A B 44 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 473) (rev := false) (d := 44) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 119 61 110 49 66 = [206] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13895 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 475 → positive (val t A B rest) [120] := by
  intro hv
  have hr : Selector.realizes t A B 44 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 475) (rev := false) (d := 44) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 119 47 124 7 104 = [120] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13908 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 476 → positive (val t A B rest) [25] := by
  intro hv
  have hr : Selector.realizes t B A 44 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 476) (rev := true) (d := 44) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 124 5 104 = [25] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13910 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 476 → positive (val t A B rest) [30] := by
  intro hv
  have hr : Selector.realizes t B A 44 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 476) (rev := true) (d := 44) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 124 5 112 = [30] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14035 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 477 → positive (val t A B rest) [124, 149] := by
  intro hv
  have hr : Selector.realizes t A B 44 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 477) (rev := false) (d := 44) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 119 45 126 5 112 = [124, 149] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14046 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 478 → positive (val t A B rest) [50, 61] := by
  intro hv
  have hr : Selector.realizes t B A 44 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 478) (rev := true) (d := 44) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 45 126 40 70 = [50, 61] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14131 (agree : Realizes G t 39856) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [463, 465, 467, 469, 471, 473, 475, 477] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 44, ∀ j ∉ Joint.decode 44, Census.bit 39856 i j = true →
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
  · refine positive_of_mem (i := 463) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 463) (rev := false) (d := 44) (i := 83) (by decide) rfl).mpr
      (show Selector.realizes t A B 44 83 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 465) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 465) (rev := false) (d := 44) (i := 81) (by decide) rfl).mpr
      (show Selector.realizes t A B 44 81 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 467) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 467) (rev := false) (d := 44) (i := 67) (by decide) rfl).mpr
      (show Selector.realizes t A B 44 67 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 469) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 469) (rev := false) (d := 44) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t A B 44 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 471) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 471) (rev := false) (d := 44) (i := 19) (by decide) rfl).mpr
      (show Selector.realizes t A B 44 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 473) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 473) (rev := false) (d := 44) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t A B 44 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 475) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 475) (rev := false) (d := 44) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t A B 44 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 477) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 477) (rev := false) (d := 44) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 44 1 from ⟨z,hi⟩)

theorem row14132 (agree : Realizes G t 39856) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [464, 466, 468, 470, 472, 474, 476, 478] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 44, ∀ j ∉ Joint.decode 44, Census.bit 39856 i j = true →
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
  · refine positive_of_mem (i := 464) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 464) (rev := true) (d := 44) (i := 83) (by decide) rfl).mpr
      (show Selector.realizes t B A 44 83 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 466) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 466) (rev := true) (d := 44) (i := 81) (by decide) rfl).mpr
      (show Selector.realizes t B A 44 81 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 468) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 468) (rev := true) (d := 44) (i := 67) (by decide) rfl).mpr
      (show Selector.realizes t B A 44 67 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 470) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 470) (rev := true) (d := 44) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t B A 44 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 472) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 472) (rev := true) (d := 44) (i := 19) (by decide) rfl).mpr
      (show Selector.realizes t B A 44 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 474) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 474) (rev := true) (d := 44) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t B A 44 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 476) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 476) (rev := true) (d := 44) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t B A 44 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 478) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 478) (rev := true) (d := 44) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 44 1 from ⟨z,hi⟩)

theorem row14989 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 495 → positive (val t A B rest) [156] := by
  intro hv
  have hr : Selector.realizes t A B 41 86 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 495) (rev := false) (d := 41) (i := 86) (by decide) rfl).mp hv
  have h : rowsFast raw 119 127 41 70 41 = [156] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14990 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 496 → positive (val t A B rest) [37] := by
  intro hv
  have hr : Selector.realizes t B A 41 86 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 496) (rev := true) (d := 41) (i := 86) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 41 70 41 = [37] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14993 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 495 → positive (val t A B rest) [194] := by
  intro hv
  have hr : Selector.realizes t A B 41 86 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 495) (rev := false) (d := 41) (i := 86) (by decide) rfl).mp hv
  have h : rowsFast raw 119 127 41 68 41 = [194] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15020 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 496 → positive (val t A B rest) [88, 101] := by
  intro hv
  have hr : Selector.realizes t B A 41 86 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 496) (rev := true) (d := 41) (i := 86) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 41 68 33 = [88, 101] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15087 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 497 → positive (val t A B rest) [120, 144] := by
  intro hv
  have hr : Selector.realizes t A B 41 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 497) (rev := false) (d := 41) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 119 123 45 104 5 = [120, 144] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15093 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 497 → positive (val t A B rest) [156, 193] := by
  intro hv
  have hr : Selector.realizes t A B 41 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 497) (rev := false) (d := 41) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 119 123 45 66 41 = [156, 193] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15094 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 498 → positive (val t A B rest) [37, 74] := by
  intro hv
  have hr : Selector.realizes t B A 41 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 498) (rev := true) (d := 41) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 45 66 41 = [37, 74] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15111 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 497 → positive (val t A B rest) [123, 126, 148, 152] := by
  intro hv
  have hr : Selector.realizes t A B 41 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 497) (rev := false) (d := 41) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 119 123 45 72 5 = [123, 126, 148, 152] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15140 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 498 → positive (val t A B rest) [49, 60, 88, 90, 101, 104] := by
  intro hv
  have hr : Selector.realizes t B A 41 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 498) (rev := true) (d := 41) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 45 64 33 = [49, 60, 88, 90, 101, 104] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15193 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 499 → positive (val t A B rest) [156] := by
  intro hv
  have hr : Selector.realizes t A B 41 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 499) (rev := false) (d := 41) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 119 111 57 70 41 = [156] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15196 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 500 → positive (val t A B rest) [47] := by
  intro hv
  have hr : Selector.realizes t B A 41 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 500) (rev := true) (d := 41) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 57 70 49 = [47] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15197 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 499 → positive (val t A B rest) [176] := by
  intro hv
  have hr : Selector.realizes t A B 41 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 499) (rev := false) (d := 41) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 119 111 57 70 33 = [176] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15199 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 499 → positive (val t A B rest) [193] := by
  intro hv
  have hr : Selector.realizes t A B 41 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 499) (rev := false) (d := 41) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 119 111 57 66 41 = [193] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15203 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 499 → positive (val t A B rest) [206] := by
  intro hv
  have hr : Selector.realizes t A B 41 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 499) (rev := false) (d := 41) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 119 111 57 66 49 = [206] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15205 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 499 → positive (val t A B rest) [207] := by
  intro hv
  have hr : Selector.realizes t A B 41 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 499) (rev := false) (d := 41) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 119 111 57 68 49 = [207] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15210 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 500 → positive (val t A B rest) [101] := by
  intro hv
  have hr : Selector.realizes t B A 41 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 500) (rev := true) (d := 41) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 57 68 33 = [101] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15215 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 499 → positive (val t A B rest) [167, 168] := by
  intro hv
  have hr : Selector.realizes t A B 41 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 499) (rev := false) (d := 41) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 119 111 57 6 49 = [167, 168] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15353 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 501 → positive (val t A B rest) [120, 144] := by
  intro hv
  have hr : Selector.realizes t A B 41 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 501) (rev := false) (d := 41) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 119 107 61 104 5 = [120, 144] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15355 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 501 → positive (val t A B rest) [156, 193] := by
  intro hv
  have hr : Selector.realizes t A B 41 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 501) (rev := false) (d := 41) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 119 107 61 66 41 = [156, 193] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15356 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 502 → positive (val t A B rest) [37, 74] := by
  intro hv
  have hr : Selector.realizes t B A 41 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 502) (rev := true) (d := 41) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 61 66 41 = [37, 74] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15374 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 502 → positive (val t A B rest) [49, 88, 90] := by
  intro hv
  have hr : Selector.realizes t B A 41 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 502) (rev := true) (d := 41) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 61 64 49 = [49, 88, 90] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15377 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 501 → positive (val t A B rest) [123, 126, 148, 152] := by
  intro hv
  have hr : Selector.realizes t A B 41 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 501) (rev := false) (d := 41) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 119 107 61 72 5 = [123, 126, 148, 152] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15461 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 503 → positive (val t A B rest) [120] := by
  intro hv
  have hr : Selector.realizes t A B 41 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 503) (rev := false) (d := 41) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 119 63 105 7 104 = [120] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15463 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 503 → positive (val t A B rest) [131] := by
  intro hv
  have hr : Selector.realizes t A B 41 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 503) (rev := false) (d := 41) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 119 63 105 3 104 = [131] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15465 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 503 → positive (val t A B rest) [144] := by
  intro hv
  have hr : Selector.realizes t A B 41 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 503) (rev := false) (d := 41) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 119 63 105 5 104 = [144] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15469 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 503 → positive (val t A B rest) [123, 126] := by
  intro hv
  have hr : Selector.realizes t A B 41 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 503) (rev := false) (d := 41) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 119 63 105 7 72 = [123, 126] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15471 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 503 → positive (val t A B rest) [124, 128] := by
  intro hv
  have hr : Selector.realizes t A B 41 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 503) (rev := false) (d := 41) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 119 63 105 7 96 = [124, 128] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15477 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 503 → positive (val t A B rest) [148, 152] := by
  intro hv
  have hr : Selector.realizes t A B 41 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 503) (rev := false) (d := 41) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 119 63 105 5 72 = [148, 152] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15481 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 503 → positive (val t A B rest) [170, 181] := by
  intro hv
  have hr : Selector.realizes t A B 41 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 503) (rev := false) (d := 41) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 119 63 105 6 104 = [170, 181] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15499 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 503 → positive (val t A B rest) [156, 157, 158] := by
  intro hv
  have hr : Selector.realizes t A B 41 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 503) (rev := false) (d := 41) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 119 63 105 6 41 = [156, 157, 158] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15500 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 504 → positive (val t A B rest) [37, 38, 39] := by
  intro hv
  have hr : Selector.realizes t B A 41 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 504) (rev := true) (d := 41) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 105 6 41 = [37, 38, 39] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15516 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 504 → positive (val t A B rest) [47, 49, 87, 88, 90] := by
  intro hv
  have hr : Selector.realizes t B A 41 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 504) (rev := true) (d := 41) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 105 49 64 = [47, 49, 87, 88, 90] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15561 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 505 → positive (val t A B rest) [120, 131] := by
  intro hv
  have hr : Selector.realizes t A B 41 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 505) (rev := false) (d := 41) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 119 59 109 3 104 = [120, 131] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15563 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 505 → positive (val t A B rest) [156, 194] := by
  intro hv
  have hr : Selector.realizes t A B 41 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 505) (rev := false) (d := 41) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 119 59 109 41 68 = [156, 194] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15564 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 506 → positive (val t A B rest) [37, 75] := by
  intro hv
  have hr : Selector.realizes t B A 41 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 506) (rev := true) (d := 41) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 109 41 68 = [37, 75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15565 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 505 → positive (val t A B rest) [166, 207] := by
  intro hv
  have hr : Selector.realizes t A B 41 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 505) (rev := false) (d := 41) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 119 59 109 49 68 = [166, 207] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15582 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 506 → positive (val t A B rest) [49, 87, 90] := by
  intro hv
  have hr : Selector.realizes t B A 41 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 506) (rev := true) (d := 41) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 109 49 64 = [49, 87, 90] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15669 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 507 → positive (val t A B rest) [120] := by
  intro hv
  have hr : Selector.realizes t A B 41 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 507) (rev := false) (d := 41) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 119 47 121 7 104 = [120] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15671 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 507 → positive (val t A B rest) [124] := by
  intro hv
  have hr : Selector.realizes t A B 41 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 507) (rev := false) (d := 41) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 119 47 121 7 112 = [124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15675 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 507 → positive (val t A B rest) [131] := by
  intro hv
  have hr : Selector.realizes t A B 41 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 507) (rev := false) (d := 41) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 119 47 121 3 104 = [131] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15681 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 507 → positive (val t A B rest) [144] := by
  intro hv
  have hr : Selector.realizes t A B 41 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 507) (rev := false) (d := 41) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 119 47 121 5 104 = [144] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15691 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 507 → positive (val t A B rest) [123, 126] := by
  intro hv
  have hr : Selector.realizes t A B 41 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 507) (rev := false) (d := 41) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 119 47 121 7 72 = [123, 126] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15699 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 507 → positive (val t A B rest) [148, 152] := by
  intro hv
  have hr : Selector.realizes t A B 41 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 507) (rev := false) (d := 41) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 119 47 121 5 72 = [148, 152] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15731 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 507 → positive (val t A B rest) [156, 157, 158] := by
  intro hv
  have hr : Selector.realizes t A B 41 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 507) (rev := false) (d := 41) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 119 47 121 6 41 = [156, 157, 158] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15733 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 507 → positive (val t A B rest) [166, 167, 168] := by
  intro hv
  have hr : Selector.realizes t A B 41 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 507) (rev := false) (d := 41) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 119 47 121 6 49 = [166, 167, 168] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15734 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 508 → positive (val t A B rest) [47, 48, 49] := by
  intro hv
  have hr : Selector.realizes t B A 41 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 508) (rev := true) (d := 41) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 121 6 49 = [47, 48, 49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15815 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 509 → positive (val t A B rest) [120, 131] := by
  intro hv
  have hr : Selector.realizes t A B 41 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 509) (rev := false) (d := 41) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 119 43 125 3 104 = [120, 131] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15821 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 509 → positive (val t A B rest) [156, 194] := by
  intro hv
  have hr : Selector.realizes t A B 41 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 509) (rev := false) (d := 41) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 119 43 125 41 68 = [156, 194] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15822 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 510 → positive (val t A B rest) [37, 75] := by
  intro hv
  have hr : Selector.realizes t B A 41 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 510) (rev := true) (d := 41) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 43 125 41 68 = [37, 75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15868 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 510 → positive (val t A B rest) [49, 60, 87, 90, 100, 104] := by
  intro hv
  have hr : Selector.realizes t B A 41 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 510) (rev := true) (d := 41) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 43 125 33 64 = [49, 60, 87, 90, 100, 104] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15921 (agree : Realizes G t 39856) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [495, 497, 499, 501, 503, 505, 507, 509] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 41, ∀ j ∉ Joint.decode 41, Census.bit 39856 i j = true →
      (80 : Nat).testBit i.val ≠ (80 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 41) :=
    ⟨by decide,fun i => (80 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 41).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 41 →
      (univ \ Joint.decode 41).min' (by decide) ∈ J →
      ∃ i ∈ ([86, 82, 70, 66, 22, 18, 6, 2] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 495) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 495) (rev := false) (d := 41) (i := 86) (by decide) rfl).mpr
      (show Selector.realizes t A B 41 86 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 497) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 497) (rev := false) (d := 41) (i := 82) (by decide) rfl).mpr
      (show Selector.realizes t A B 41 82 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 499) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 499) (rev := false) (d := 41) (i := 70) (by decide) rfl).mpr
      (show Selector.realizes t A B 41 70 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 501) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 501) (rev := false) (d := 41) (i := 66) (by decide) rfl).mpr
      (show Selector.realizes t A B 41 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 503) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 503) (rev := false) (d := 41) (i := 22) (by decide) rfl).mpr
      (show Selector.realizes t A B 41 22 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 505) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 505) (rev := false) (d := 41) (i := 18) (by decide) rfl).mpr
      (show Selector.realizes t A B 41 18 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 507) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 507) (rev := false) (d := 41) (i := 6) (by decide) rfl).mpr
      (show Selector.realizes t A B 41 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 509) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 509) (rev := false) (d := 41) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t A B 41 2 from ⟨z,hi⟩)

theorem row15922 (agree : Realizes G t 39856) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [496, 498, 500, 502, 504, 506, 508, 510] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 41, ∀ j ∉ Joint.decode 41, Census.bit 39856 i j = true →
      (80 : Nat).testBit i.val ≠ (80 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 41) :=
    ⟨by decide,fun i => (80 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 41).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 41 →
      (univ \ Joint.decode 41).min' (by decide) ∈ J →
      ∃ i ∈ ([86, 82, 70, 66, 22, 18, 6, 2] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 496) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 496) (rev := true) (d := 41) (i := 86) (by decide) rfl).mpr
      (show Selector.realizes t B A 41 86 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 498) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 498) (rev := true) (d := 41) (i := 82) (by decide) rfl).mpr
      (show Selector.realizes t B A 41 82 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 500) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 500) (rev := true) (d := 41) (i := 70) (by decide) rfl).mpr
      (show Selector.realizes t B A 41 70 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 502) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 502) (rev := true) (d := 41) (i := 66) (by decide) rfl).mpr
      (show Selector.realizes t B A 41 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 504) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 504) (rev := true) (d := 41) (i := 22) (by decide) rfl).mpr
      (show Selector.realizes t B A 41 22 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 506) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 506) (rev := true) (d := 41) (i := 18) (by decide) rfl).mpr
      (show Selector.realizes t B A 41 18 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 508) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 508) (rev := true) (d := 41) (i := 6) (by decide) rfl).mpr
      (show Selector.realizes t B A 41 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 510) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 510) (rev := true) (d := 41) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t B A 41 2 from ⟨z,hi⟩)

theorem row15923 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 511 → positive (val t A B rest) [156, 157, 158] := by
  intro hv
  have hr : Selector.realizes t A B 38 89 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 511) (rev := false) (d := 38) (i := 89) (by decide) rfl).mp hv
  have h : rowsFast raw 119 127 38 41 6 = [156, 157, 158] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15925 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 511 → positive (val t A B rest) [166, 167, 168] := by
  intro hv
  have hr : Selector.realizes t A B 38 89 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 511) (rev := false) (d := 38) (i := 89) (by decide) rfl).mp hv
  have h : rowsFast raw 119 127 38 49 6 = [166, 167, 168] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15926 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 512 → positive (val t A B rest) [47, 48, 49] := by
  intro hv
  have hr : Selector.realizes t B A 38 89 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 512) (rev := true) (d := 38) (i := 89) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 38 49 6 = [47, 48, 49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15929 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 511 → positive (val t A B rest) [124, 160, 186] := by
  intro hv
  have hr : Selector.realizes t A B 38 89 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 511) (rev := false) (d := 38) (i := 89) (by decide) rfl).mp hv
  have h : rowsFast raw 119 127 38 112 6 = [124, 160, 186] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15930 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 512 → positive (val t A B rest) [5, 41, 67] := by
  intro hv
  have hr : Selector.realizes t B A 38 89 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 512) (rev := true) (d := 38) (i := 89) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 38 112 6 = [5, 41, 67] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15953 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 511 → positive (val t A B rest) [123, 125, 159, 161, 184, 185, 187] := by
  intro hv
  have hr : Selector.realizes t A B 38 89 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 511) (rev := false) (d := 38) (i := 89) (by decide) rfl).mp hv
  have h : rowsFast raw 119 127 38 48 6 = [123, 125, 159, 161, 184, 185, 187] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16009 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 513 → positive (val t A B rest) [120, 121, 122] := by
  intro hv
  have hr : Selector.realizes t A B 38 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 513) (rev := false) (d := 38) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 119 119 46 7 40 = [120, 121, 122] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16011 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 513 → positive (val t A B rest) [166, 167, 168] := by
  intro hv
  have hr : Selector.realizes t A B 38 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 513) (rev := false) (d := 38) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 119 119 46 49 6 = [166, 167, 168] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16012 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 514 → positive (val t A B rest) [47, 48, 49] := by
  intro hv
  have hr : Selector.realizes t B A 38 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 514) (rev := true) (d := 38) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 46 49 6 = [47, 48, 49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16013 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 513 → positive (val t A B rest) [156, 169, 180] := by
  intro hv
  have hr : Selector.realizes t A B 38 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 513) (rev := false) (d := 38) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 119 119 46 70 40 = [156, 169, 180] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16015 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 513 → positive (val t A B rest) [124, 160, 186] := by
  intro hv
  have hr : Selector.realizes t A B 38 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 513) (rev := false) (d := 38) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 119 119 46 112 6 = [124, 160, 186] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16016 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 514 → positive (val t A B rest) [5, 41, 67] := by
  intro hv
  have hr : Selector.realizes t B A 38 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 514) (rev := true) (d := 38) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 46 112 6 = [5, 41, 67] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16037 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 513 → positive (val t A B rest) [123, 125, 159, 161, 184, 185, 187] := by
  intro hv
  have hr : Selector.realizes t A B 38 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 513) (rev := false) (d := 38) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 119 119 46 48 6 = [123, 125, 159, 161, 184, 185, 187] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16115 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 515 → positive (val t A B rest) [123, 124, 125] := by
  intro hv
  have hr : Selector.realizes t A B 38 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 515) (rev := false) (d := 38) (i := 73) (by decide) rfl).mp hv
  have h : rowsFast raw 119 111 54 7 48 = [123, 124, 125] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16116 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 516 → positive (val t A B rest) [4, 5, 6] := by
  intro hv
  have hr : Selector.realizes t B A 38 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 516) (rev := true) (d := 38) (i := 73) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 54 7 48 = [4, 5, 6] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16117 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 515 → positive (val t A B rest) [156, 157, 158] := by
  intro hv
  have hr : Selector.realizes t A B 38 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 515) (rev := false) (d := 38) (i := 73) (by decide) rfl).mp hv
  have h : rowsFast raw 119 111 54 41 6 = [156, 157, 158] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16118 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 516 → positive (val t A B rest) [37, 38, 39] := by
  intro hv
  have hr : Selector.realizes t B A 38 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 516) (rev := true) (d := 38) (i := 73) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 54 41 6 = [37, 38, 39] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16119 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 515 → positive (val t A B rest) [120, 170, 181] := by
  intro hv
  have hr : Selector.realizes t A B 38 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 515) (rev := false) (d := 38) (i := 73) (by decide) rfl).mp hv
  have h : rowsFast raw 119 111 54 104 6 = [120, 170, 181] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16120 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 516 → positive (val t A B rest) [1, 51, 62] := by
  intro hv
  have hr : Selector.realizes t B A 38 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 516) (rev := true) (d := 38) (i := 73) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 54 104 6 = [1, 51, 62] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16122 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 516 → positive (val t A B rest) [40, 47, 65] := by
  intro hv
  have hr : Selector.realizes t B A 38 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 516) (rev := true) (d := 38) (i := 73) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 54 70 48 = [40, 47, 65] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16221 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 517 → positive (val t A B rest) [120, 121, 122] := by
  intro hv
  have hr : Selector.realizes t A B 38 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 517) (rev := false) (d := 38) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 119 103 62 7 40 = [120, 121, 122] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16222 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 518 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 38 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 518) (rev := true) (d := 38) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 0 103 62 7 40 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16223 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 517 → positive (val t A B rest) [123, 124, 125] := by
  intro hv
  have hr : Selector.realizes t A B 38 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 517) (rev := false) (d := 38) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 119 103 62 7 48 = [123, 124, 125] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16224 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 518 → positive (val t A B rest) [4, 5, 6] := by
  intro hv
  have hr : Selector.realizes t B A 38 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 518) (rev := true) (d := 38) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 0 103 62 7 48 = [4, 5, 6] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16225 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 517 → positive (val t A B rest) [156, 169, 180] := by
  intro hv
  have hr : Selector.realizes t A B 38 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 517) (rev := false) (d := 38) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 119 103 62 70 40 = [156, 169, 180] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16226 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 518 → positive (val t A B rest) [37, 50, 61] := by
  intro hv
  have hr : Selector.realizes t B A 38 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 518) (rev := true) (d := 38) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 0 103 62 70 40 = [37, 50, 61] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16228 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 518 → positive (val t A B rest) [40, 47, 65] := by
  intro hv
  have hr : Selector.realizes t B A 38 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 518) (rev := true) (d := 38) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 0 103 62 70 48 = [40, 47, 65] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16327 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 519 → positive (val t A B rest) [156] := by
  intro hv
  have hr : Selector.realizes t A B 38 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 519) (rev := false) (d := 38) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 119 63 102 41 70 = [156] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16330 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 520 → positive (val t A B rest) [47] := by
  intro hv
  have hr : Selector.realizes t B A 38 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 520) (rev := true) (d := 38) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 102 49 70 = [47] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16331 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 519 → positive (val t A B rest) [176] := by
  intro hv
  have hr : Selector.realizes t A B 38 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 519) (rev := false) (d := 38) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 119 63 102 33 70 = [176] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16333 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 519 → positive (val t A B rest) [193] := by
  intro hv
  have hr : Selector.realizes t A B 38 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 519) (rev := false) (d := 38) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 119 63 102 41 66 = [193] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16335 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 519 → positive (val t A B rest) [194] := by
  intro hv
  have hr : Selector.realizes t A B 38 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 519) (rev := false) (d := 38) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 119 63 102 41 68 = [194] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16345 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 519 → positive (val t A B rest) [157, 158] := by
  intro hv
  have hr : Selector.realizes t A B 38 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 519) (rev := false) (d := 38) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 119 63 102 41 6 = [157, 158] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16349 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 519 → positive (val t A B rest) [167, 168] := by
  intro hv
  have hr : Selector.realizes t A B 38 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 519) (rev := false) (d := 38) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 119 63 102 49 6 = [167, 168] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16366 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 520 → positive (val t A B rest) [1, 5, 9] := by
  intro hv
  have hr : Selector.realizes t B A 38 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 520) (rev := true) (d := 38) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 102 7 96 = [1, 5, 9] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16443 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 521 → positive (val t A B rest) [120] := by
  intro hv
  have hr : Selector.realizes t A B 38 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 521) (rev := false) (d := 38) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 119 55 110 7 104 = [120] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16447 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 521 → positive (val t A B rest) [144] := by
  intro hv
  have hr : Selector.realizes t A B 38 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 521) (rev := false) (d := 38) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 119 55 110 5 104 = [144] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16450 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 522 → positive (val t A B rest) [47] := by
  intro hv
  have hr : Selector.realizes t B A 38 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 522) (rev := true) (d := 38) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 110 49 70 = [47] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16453 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 521 → positive (val t A B rest) [207] := by
  intro hv
  have hr : Selector.realizes t A B 38 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 521) (rev := false) (d := 38) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 119 55 110 49 68 = [207] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16459 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 521 → positive (val t A B rest) [124, 128] := by
  intro hv
  have hr : Selector.realizes t A B 38 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 521) (rev := false) (d := 38) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 119 55 110 7 96 = [124, 128] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16460 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 522 → positive (val t A B rest) [5, 9] := by
  intro hv
  have hr : Selector.realizes t B A 38 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 522) (rev := true) (d := 38) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 110 7 96 = [5, 9] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16465 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 521 → positive (val t A B rest) [148, 152] := by
  intro hv
  have hr : Selector.realizes t A B 38 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 521) (rev := false) (d := 38) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 119 55 110 5 72 = [148, 152] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16469 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 521 → positive (val t A B rest) [167, 168] := by
  intro hv
  have hr : Selector.realizes t A B 38 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 521) (rev := false) (d := 38) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 119 55 110 49 6 = [167, 168] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16473 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 521 → positive (val t A B rest) [156, 176] := by
  intro hv
  have hr : Selector.realizes t A B 38 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 521) (rev := false) (d := 38) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 119 55 110 33 70 = [156, 176] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16563 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 523 → positive (val t A B rest) [124] := by
  intro hv
  have hr : Selector.realizes t A B 38 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 523) (rev := false) (d := 38) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 119 47 118 7 112 = [124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16564 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 524 → positive (val t A B rest) [5] := by
  intro hv
  have hr : Selector.realizes t B A 38 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 524) (rev := true) (d := 38) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 118 7 112 = [5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16568 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 524 → positive (val t A B rest) [30] := by
  intro hv
  have hr : Selector.realizes t B A 38 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 524) (rev := true) (d := 38) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 118 5 112 = [30] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16569 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 523 → positive (val t A B rest) [156] := by
  intro hv
  have hr : Selector.realizes t A B 38 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 523) (rev := false) (d := 38) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 119 47 118 41 70 = [156] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16570 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 524 → positive (val t A B rest) [37] := by
  intro hv
  have hr : Selector.realizes t B A 38 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 524) (rev := true) (d := 38) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 118 41 70 = [37] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16571 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 523 → positive (val t A B rest) [193] := by
  intro hv
  have hr : Selector.realizes t A B 38 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 523) (rev := false) (d := 38) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 119 47 118 41 66 = [193] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16574 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 524 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t B A 38 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 524) (rev := true) (d := 38) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 118 41 68 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16575 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 523 → positive (val t A B rest) [123, 125] := by
  intro hv
  have hr : Selector.realizes t A B 38 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 523) (rev := false) (d := 38) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 119 47 118 7 48 = [123, 125] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16589 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 523 → positive (val t A B rest) [157, 158] := by
  intro hv
  have hr : Selector.realizes t A B 38 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 523) (rev := false) (d := 38) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 119 47 118 41 6 = [157, 158] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16596 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 524 → positive (val t A B rest) [50, 61] := by
  intro hv
  have hr : Selector.realizes t B A 38 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 524) (rev := true) (d := 38) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 118 40 70 = [50, 61] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16683 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 525 → positive (val t A B rest) [120] := by
  intro hv
  have hr : Selector.realizes t A B 38 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 525) (rev := false) (d := 38) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 119 39 126 7 104 = [120] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16684 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 526 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 38 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 526) (rev := true) (d := 38) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 39 126 7 104 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16685 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 525 → positive (val t A B rest) [124] := by
  intro hv
  have hr : Selector.realizes t A B 38 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 525) (rev := false) (d := 38) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 119 39 126 7 112 = [124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16686 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 526 → positive (val t A B rest) [5] := by
  intro hv
  have hr : Selector.realizes t B A 38 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 526) (rev := true) (d := 38) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 39 126 7 112 = [5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16690 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 526 → positive (val t A B rest) [12] := by
  intro hv
  have hr : Selector.realizes t B A 38 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 526) (rev := true) (d := 38) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 39 126 3 104 = [12] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16695 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 525 → positive (val t A B rest) [144] := by
  intro hv
  have hr : Selector.realizes t A B 38 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 525) (rev := false) (d := 38) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 119 39 126 5 104 = [144] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16696 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 526 → positive (val t A B rest) [25] := by
  intro hv
  have hr : Selector.realizes t B A 38 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 526) (rev := true) (d := 38) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 39 126 5 104 = [25] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16698 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 526 → positive (val t A B rest) [30] := by
  intro hv
  have hr : Selector.realizes t B A 38 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 526) (rev := true) (d := 38) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 39 126 5 112 = [30] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16699 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 525 → positive (val t A B rest) [154] := by
  intro hv
  have hr : Selector.realizes t A B 38 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 525) (rev := false) (d := 38) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 119 39 126 5 96 = [154] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16703 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 525 → positive (val t A B rest) [123, 125] := by
  intro hv
  have hr : Selector.realizes t A B 38 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 525) (rev := false) (d := 38) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 119 39 126 7 48 = [123, 125] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16713 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 525 → positive (val t A B rest) [148, 152] := by
  intro hv
  have hr : Selector.realizes t A B 38 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 525) (rev := false) (d := 38) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 119 39 126 5 72 = [148, 152] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16741 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 525 → positive (val t A B rest) [156, 166, 176] := by
  intro hv
  have hr : Selector.realizes t A B 38 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 525) (rev := false) (d := 38) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 119 39 126 33 70 = [156, 166, 176] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16799 (agree : Realizes G t 39856) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [511, 513, 515, 517, 519, 521, 523, 525] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 38, ∀ j ∉ Joint.decode 38, Census.bit 39856 i j = true →
      (80 : Nat).testBit i.val ≠ (80 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 38) :=
    ⟨by decide,fun i => (80 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 38).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 38 →
      (univ \ Joint.decode 38).min' (by decide) ∈ J →
      ∃ i ∈ ([89, 81, 73, 65, 25, 17, 9, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 511) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 511) (rev := false) (d := 38) (i := 89) (by decide) rfl).mpr
      (show Selector.realizes t A B 38 89 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 513) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 513) (rev := false) (d := 38) (i := 81) (by decide) rfl).mpr
      (show Selector.realizes t A B 38 81 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 515) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 515) (rev := false) (d := 38) (i := 73) (by decide) rfl).mpr
      (show Selector.realizes t A B 38 73 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 517) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 517) (rev := false) (d := 38) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t A B 38 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 519) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 519) (rev := false) (d := 38) (i := 25) (by decide) rfl).mpr
      (show Selector.realizes t A B 38 25 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 521) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 521) (rev := false) (d := 38) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t A B 38 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 523) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 523) (rev := false) (d := 38) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t A B 38 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 525) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 525) (rev := false) (d := 38) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 38 1 from ⟨z,hi⟩)

theorem row16800 (agree : Realizes G t 39856) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [512, 514, 516, 518, 520, 522, 524, 526] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 38, ∀ j ∉ Joint.decode 38, Census.bit 39856 i j = true →
      (80 : Nat).testBit i.val ≠ (80 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 38) :=
    ⟨by decide,fun i => (80 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 38).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 38 →
      (univ \ Joint.decode 38).min' (by decide) ∈ J →
      ∃ i ∈ ([89, 81, 73, 65, 25, 17, 9, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 512) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 512) (rev := true) (d := 38) (i := 89) (by decide) rfl).mpr
      (show Selector.realizes t B A 38 89 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 514) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 514) (rev := true) (d := 38) (i := 81) (by decide) rfl).mpr
      (show Selector.realizes t B A 38 81 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 516) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 516) (rev := true) (d := 38) (i := 73) (by decide) rfl).mpr
      (show Selector.realizes t B A 38 73 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 518) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 518) (rev := true) (d := 38) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t B A 38 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 520) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 520) (rev := true) (d := 38) (i := 25) (by decide) rfl).mpr
      (show Selector.realizes t B A 38 25 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 522) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 522) (rev := true) (d := 38) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t B A 38 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 524) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 524) (rev := true) (d := 38) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t B A 38 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 526) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 526) (rev := true) (d := 38) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 38 1 from ⟨z,hi⟩)

theorem row22584 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 640 → positive (val t A B rest) [37, 40, 43] := by
  intro hv
  have hr : Selector.realizes t B A 13 114 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 640) (rev := true) (d := 13) (i := 114) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 13 70 9 = [37, 40, 43] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row22591 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 639 → positive (val t A B rest) [123, 126, 148, 152] := by
  intro hv
  have hr : Selector.realizes t A B 13 114 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 639) (rev := false) (d := 13) (i := 114) (by decide) rfl).mp hv
  have h : rowsFast raw 119 127 13 72 5 = [123, 126, 148, 152] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row22666 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 642 → positive (val t A B rest) [37, 40, 43] := by
  intro hv
  have hr : Selector.realizes t B A 13 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 642) (rev := true) (d := 13) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 29 70 9 = [37, 40, 43] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row22679 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 641 → positive (val t A B rest) [123, 126, 148, 152] := by
  intro hv
  have hr : Selector.realizes t A B 13 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 641) (rev := false) (d := 13) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 119 111 29 72 5 = [123, 126, 148, 152] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row22752 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 644 → positive (val t A B rest) [40, 43] := by
  intro hv
  have hr : Selector.realizes t B A 13 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 644) (rev := true) (d := 13) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 45 70 9 = [40, 43] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row22771 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 643 → positive (val t A B rest) [120, 121, 122] := by
  intro hv
  have hr : Selector.realizes t A B 13 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 643) (rev := false) (d := 13) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 119 95 45 7 40 = [120, 121, 122] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row22874 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 646 → positive (val t A B rest) [40, 43] := by
  intro hv
  have hr : Selector.realizes t B A 13 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 646) (rev := true) (d := 13) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 61 70 9 = [40, 43] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row22875 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 645 → positive (val t A B rest) [167, 168] := by
  intro hv
  have hr : Selector.realizes t A B 13 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 645) (rev := false) (d := 13) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 119 79 61 6 49 = [167, 168] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23006 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 648 → positive (val t A B rest) [37, 75] := by
  intro hv
  have hr : Selector.realizes t B A 13 50 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 648) (rev := true) (d := 13) (i := 50) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 77 41 68 = [37, 75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23015 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 647 → positive (val t A B rest) [120, 123, 126] := by
  intro hv
  have hr : Selector.realizes t A B 13 50 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 647) (rev := false) (d := 13) (i := 50) (by decide) rfl).mp hv
  have h : rowsFast raw 119 63 77 7 72 = [120, 123, 126] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23112 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 650 → positive (val t A B rest) [37, 75] := by
  intro hv
  have hr : Selector.realizes t B A 13 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 650) (rev := true) (d := 13) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 93 41 68 = [37, 75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23117 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 649 → positive (val t A B rest) [120, 123, 126] := by
  intro hv
  have hr : Selector.realizes t A B 13 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 649) (rev := false) (d := 13) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 119 47 93 7 72 = [120, 123, 126] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23224 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 652 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 13 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 652) (rev := true) (d := 13) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 109 7 104 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23226 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 652 → positive (val t A B rest) [12] := by
  intro hv
  have hr : Selector.realizes t B A 13 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 652) (rev := true) (d := 13) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 109 3 104 = [12] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23228 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 652 → positive (val t A B rest) [25] := by
  intro hv
  have hr : Selector.realizes t B A 13 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 652) (rev := true) (d := 13) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 109 5 104 = [25] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23231 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 651 → positive (val t A B rest) [123, 126] := by
  intro hv
  have hr : Selector.realizes t A B 13 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 651) (rev := false) (d := 13) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 119 31 109 7 72 = [123, 126] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23330 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 654 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 654) (rev := true) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 125 7 104 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23351 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 653 → positive (val t A B rest) [123, 126] := by
  intro hv
  have hr : Selector.realizes t A B 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 653) (rev := false) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 119 15 125 7 72 = [123, 126] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23392 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 654 → positive (val t A B rest) [47, 48, 49] := by
  intro hv
  have hr : Selector.realizes t B A 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 654) (rev := true) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 125 6 49 = [47, 48, 49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23467 (agree : Realizes G t 39856) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [639, 641, 643, 645, 647, 649, 651, 653] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 13, ∀ j ∉ Joint.decode 13, Census.bit 39856 i j = true →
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
  · refine positive_of_mem (i := 639) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 639) (rev := false) (d := 13) (i := 114) (by decide) rfl).mpr
      (show Selector.realizes t A B 13 114 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 641) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 641) (rev := false) (d := 13) (i := 98) (by decide) rfl).mpr
      (show Selector.realizes t A B 13 98 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 643) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 643) (rev := false) (d := 13) (i := 82) (by decide) rfl).mpr
      (show Selector.realizes t A B 13 82 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 645) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 645) (rev := false) (d := 13) (i := 66) (by decide) rfl).mpr
      (show Selector.realizes t A B 13 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 647) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 647) (rev := false) (d := 13) (i := 50) (by decide) rfl).mpr
      (show Selector.realizes t A B 13 50 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 649) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 649) (rev := false) (d := 13) (i := 34) (by decide) rfl).mpr
      (show Selector.realizes t A B 13 34 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 651) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 651) (rev := false) (d := 13) (i := 18) (by decide) rfl).mpr
      (show Selector.realizes t A B 13 18 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 653) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 653) (rev := false) (d := 13) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t A B 13 2 from ⟨z,hi⟩)

theorem row23468 (agree : Realizes G t 39856) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [640, 642, 644, 646, 648, 650, 652, 654] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 13, ∀ j ∉ Joint.decode 13, Census.bit 39856 i j = true →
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
  · refine positive_of_mem (i := 640) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 640) (rev := true) (d := 13) (i := 114) (by decide) rfl).mpr
      (show Selector.realizes t B A 13 114 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 642) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 642) (rev := true) (d := 13) (i := 98) (by decide) rfl).mpr
      (show Selector.realizes t B A 13 98 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 644) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 644) (rev := true) (d := 13) (i := 82) (by decide) rfl).mpr
      (show Selector.realizes t B A 13 82 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 646) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 646) (rev := true) (d := 13) (i := 66) (by decide) rfl).mpr
      (show Selector.realizes t B A 13 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 648) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 648) (rev := true) (d := 13) (i := 50) (by decide) rfl).mpr
      (show Selector.realizes t B A 13 50 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 650) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 650) (rev := true) (d := 13) (i := 34) (by decide) rfl).mpr
      (show Selector.realizes t B A 13 34 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 652) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 652) (rev := true) (d := 13) (i := 18) (by decide) rfl).mpr
      (show Selector.realizes t B A 13 18 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 654) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 654) (rev := true) (d := 13) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t B A 13 2 from ⟨z,hi⟩)

theorem row23482 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 656 → positive (val t A B rest) [37, 40, 43] := by
  intro hv
  have hr : Selector.realizes t B A 11 116 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 656) (rev := true) (d := 11) (i := 116) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 11 70 9 = [37, 40, 43] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23564 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 658 → positive (val t A B rest) [37, 40, 43] := by
  intro hv
  have hr : Selector.realizes t B A 11 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 658) (rev := true) (d := 11) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 27 70 9 = [37, 40, 43] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23642 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 660 → positive (val t A B rest) [37] := by
  intro hv
  have hr : Selector.realizes t B A 11 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 660) (rev := true) (d := 11) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 43 70 41 = [37] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23754 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 662 → positive (val t A B rest) [47] := by
  intro hv
  have hr : Selector.realizes t B A 11 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 662) (rev := true) (d := 11) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 59 70 49 = [47] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23904 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 664 → positive (val t A B rest) [37, 74] := by
  intro hv
  have hr : Selector.realizes t B A 11 52 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 664) (rev := true) (d := 11) (i := 52) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 75 41 66 = [37, 74] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24010 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 666 → positive (val t A B rest) [37, 74] := by
  intro hv
  have hr : Selector.realizes t B A 11 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 666) (rev := true) (d := 11) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 91 41 66 = [37, 74] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24132 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 668 → positive (val t A B rest) [5, 9] := by
  intro hv
  have hr : Selector.realizes t B A 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 668) (rev := true) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 107 7 96 = [5, 9] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24290 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 670 → positive (val t A B rest) [47, 48, 49] := by
  intro hv
  have hr : Selector.realizes t B A 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 670) (rev := true) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 123 6 49 = [47, 48, 49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24366 (agree : Realizes G t 39856) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [656, 658, 660, 662, 664, 666, 668, 670] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 11, ∀ j ∉ Joint.decode 11, Census.bit 39856 i j = true →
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
  · refine positive_of_mem (i := 656) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 656) (rev := true) (d := 11) (i := 116) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 116 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 658) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 658) (rev := true) (d := 11) (i := 100) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 100 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 660) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 660) (rev := true) (d := 11) (i := 84) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 84 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 662) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 662) (rev := true) (d := 11) (i := 68) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 68 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 664) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 664) (rev := true) (d := 11) (i := 52) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 52 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 666) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 666) (rev := true) (d := 11) (i := 36) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 36 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 668) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 668) (rev := true) (d := 11) (i := 20) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 20 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 670) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 670) (rev := true) (d := 11) (i := 4) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 4 from ⟨z,hi⟩)

theorem row24367 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 671 → positive (val t A B rest) [120] := by
  intro hv
  have hr : Selector.realizes t A B 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 671) (rev := false) (d := 7) (i := 120) (by decide) rfl).mp hv
  have h : rowsFast raw 119 127 7 104 7 = [120] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row24369 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 671 → positive (val t A B rest) [124] := by
  intro hv
  have hr : Selector.realizes t A B 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 671) (rev := false) (d := 7) (i := 120) (by decide) rfl).mp hv
  have h : rowsFast raw 119 127 7 112 7 = [124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row24427 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 671 → positive (val t A B rest) [166, 167, 168] := by
  intro hv
  have hr : Selector.realizes t A B 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 671) (rev := false) (d := 7) (i := 120) (by decide) rfl).mp hv
  have h : rowsFast raw 119 127 7 49 6 = [166, 167, 168] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row24428 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 672 → positive (val t A B rest) [47, 48, 49] := by
  intro hv
  have hr : Selector.realizes t B A 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 672) (rev := true) (d := 7) (i := 120) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 7 49 6 = [47, 48, 49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24477 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 673 → positive (val t A B rest) [120] := by
  intro hv
  have hr : Selector.realizes t A B 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 673) (rev := false) (d := 7) (i := 104) (by decide) rfl).mp hv
  have h : rowsFast raw 119 111 23 104 7 = [120] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row24478 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 674 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 674) (rev := true) (d := 7) (i := 104) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 23 104 7 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24513 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 673 → positive (val t A B rest) [156, 157, 158] := by
  intro hv
  have hr : Selector.realizes t A B 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 673) (rev := false) (d := 7) (i := 104) (by decide) rfl).mp hv
  have h : rowsFast raw 119 111 23 41 6 = [156, 157, 158] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row24589 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 675 → positive (val t A B rest) [121, 124, 127] := by
  intro hv
  have hr : Selector.realizes t A B 7 88 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 675) (rev := false) (d := 7) (i := 88) (by decide) rfl).mp hv
  have h : rowsFast raw 119 95 39 80 7 = [121, 124, 127] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row24603 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 675 → positive (val t A B rest) [156, 166, 176] := by
  intro hv
  have hr : Selector.realizes t A B 7 88 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 675) (rev := false) (d := 7) (i := 88) (by decide) rfl).mp hv
  have h : rowsFast raw 119 95 39 70 33 = [156, 166, 176] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row24604 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 676 → positive (val t A B rest) [37, 47, 57] := by
  intro hv
  have hr : Selector.realizes t B A 7 88 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 676) (rev := true) (d := 7) (i := 88) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 39 70 33 = [37, 47, 57] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24684 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 678 → positive (val t A B rest) [47] := by
  intro hv
  have hr : Selector.realizes t B A 7 72 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 678) (rev := true) (d := 7) (i := 72) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 55 70 49 = [47] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24687 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 677 → positive (val t A B rest) [207] := by
  intro hv
  have hr : Selector.realizes t A B 7 72 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 677) (rev := false) (d := 7) (i := 72) (by decide) rfl).mp hv
  have h : rowsFast raw 119 79 55 68 49 = [207] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row24689 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 677 → positive (val t A B rest) [167, 168] := by
  intro hv
  have hr : Selector.realizes t A B 7 72 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 677) (rev := false) (d := 7) (i := 72) (by decide) rfl).mp hv
  have h : rowsFast raw 119 79 55 6 49 = [167, 168] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row24693 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 677 → positive (val t A B rest) [156, 176] := by
  intro hv
  have hr : Selector.realizes t A B 7 72 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 677) (rev := false) (d := 7) (i := 72) (by decide) rfl).mp hv
  have h : rowsFast raw 119 79 55 70 33 = [156, 176] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row24711 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 677 → positive (val t A B rest) [123, 124, 125] := by
  intro hv
  have hr : Selector.realizes t A B 7 72 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 677) (rev := false) (d := 7) (i := 72) (by decide) rfl).mp hv
  have h : rowsFast raw 119 79 55 7 48 = [123, 124, 125] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row24799 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 679 → positive (val t A B rest) [156] := by
  intro hv
  have hr : Selector.realizes t A B 7 56 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 679) (rev := false) (d := 7) (i := 56) (by decide) rfl).mp hv
  have h : rowsFast raw 119 63 71 41 70 = [156] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row24802 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 680 → positive (val t A B rest) [47] := by
  intro hv
  have hr : Selector.realizes t B A 7 56 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 680) (rev := true) (d := 7) (i := 56) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 71 49 70 = [47] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24817 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 679 → positive (val t A B rest) [157, 158] := by
  intro hv
  have hr : Selector.realizes t A B 7 56 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 679) (rev := false) (d := 7) (i := 56) (by decide) rfl).mp hv
  have h : rowsFast raw 119 63 71 41 6 = [157, 158] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row24919 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 681 → positive (val t A B rest) [156] := by
  intro hv
  have hr : Selector.realizes t A B 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 681) (rev := false) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 119 47 87 41 70 = [156] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row24920 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 682 → positive (val t A B rest) [37] := by
  intro hv
  have hr : Selector.realizes t B A 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 682) (rev := true) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 87 41 70 = [37] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24925 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 681 → positive (val t A B rest) [157, 158] := by
  intro hv
  have hr : Selector.realizes t A B 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 681) (rev := false) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 119 47 87 41 6 = [157, 158] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row25035 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 683 → positive (val t A B rest) [120, 124, 128] := by
  intro hv
  have hr : Selector.realizes t A B 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 683) (rev := false) (d := 7) (i := 24) (by decide) rfl).mp hv
  have h : rowsFast raw 119 31 103 7 96 = [120, 124, 128] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row25045 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 683 → positive (val t A B rest) [156, 159, 162] := by
  intro hv
  have hr : Selector.realizes t A B 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 683) (rev := false) (d := 7) (i := 24) (by decide) rfl).mp hv
  have h : rowsFast raw 119 31 103 9 70 = [156, 159, 162] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row25048 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 684 → positive (val t A B rest) [47, 50, 53] := by
  intro hv
  have hr : Selector.realizes t B A 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 684) (rev := true) (d := 7) (i := 24) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 103 17 70 = [47, 50, 53] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row25121 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 685 → positive (val t A B rest) [124] := by
  intro hv
  have hr : Selector.realizes t A B 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 685) (rev := false) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 119 15 119 7 112 = [124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row25127 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 685 → positive (val t A B rest) [123, 125] := by
  intro hv
  have hr : Selector.realizes t A B 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 685) (rev := false) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 119 15 119 7 48 = [123, 125] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row25159 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 685 → positive (val t A B rest) [166, 167, 168] := by
  intro hv
  have hr : Selector.realizes t A B 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 685) (rev := false) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 119 15 119 6 49 = [166, 167, 168] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row25160 (agree : Realizes G t 39856) (rest : Nat → Prop) :
    val t A B rest 686 → positive (val t A B rest) [47, 48, 49] := by
  intro hv
  have hr : Selector.realizes t B A 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 686) (rev := true) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 119 6 49 = [47, 48, 49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row25231 (agree : Realizes G t 39856) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [671, 673, 675, 677, 679, 681, 683, 685] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 7, ∀ j ∉ Joint.decode 7, Census.bit 39856 i j = true →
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
  · refine positive_of_mem (i := 671) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 671) (rev := false) (d := 7) (i := 120) (by decide) rfl).mpr
      (show Selector.realizes t A B 7 120 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 673) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 673) (rev := false) (d := 7) (i := 104) (by decide) rfl).mpr
      (show Selector.realizes t A B 7 104 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 675) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 675) (rev := false) (d := 7) (i := 88) (by decide) rfl).mpr
      (show Selector.realizes t A B 7 88 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 677) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 677) (rev := false) (d := 7) (i := 72) (by decide) rfl).mpr
      (show Selector.realizes t A B 7 72 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 679) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 679) (rev := false) (d := 7) (i := 56) (by decide) rfl).mpr
      (show Selector.realizes t A B 7 56 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 681) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 681) (rev := false) (d := 7) (i := 40) (by decide) rfl).mpr
      (show Selector.realizes t A B 7 40 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 683) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 683) (rev := false) (d := 7) (i := 24) (by decide) rfl).mpr
      (show Selector.realizes t A B 7 24 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 685) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 685) (rev := false) (d := 7) (i := 8) (by decide) rfl).mpr
      (show Selector.realizes t A B 7 8 from ⟨z,hi⟩)

theorem row25232 (agree : Realizes G t 39856) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [672, 674, 676, 678, 680, 682, 684, 686] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 7, ∀ j ∉ Joint.decode 7, Census.bit 39856 i j = true →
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
  · refine positive_of_mem (i := 672) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 672) (rev := true) (d := 7) (i := 120) (by decide) rfl).mpr
      (show Selector.realizes t B A 7 120 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 674) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 674) (rev := true) (d := 7) (i := 104) (by decide) rfl).mpr
      (show Selector.realizes t B A 7 104 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 676) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 676) (rev := true) (d := 7) (i := 88) (by decide) rfl).mpr
      (show Selector.realizes t B A 7 88 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 678) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 678) (rev := true) (d := 7) (i := 72) (by decide) rfl).mpr
      (show Selector.realizes t B A 7 72 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 680) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 680) (rev := true) (d := 7) (i := 56) (by decide) rfl).mpr
      (show Selector.realizes t B A 7 56 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 682) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 682) (rev := true) (d := 7) (i := 40) (by decide) rfl).mpr
      (show Selector.realizes t B A 7 40 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 684) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 684) (rev := true) (d := 7) (i := 24) (by decide) rfl).mpr
      (show Selector.realizes t B A 7 24 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 686) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 686) (rev := true) (d := 7) (i := 8) (by decide) rfl).mpr
      (show Selector.realizes t B A 7 8 from ⟨z,hi⟩)

#print axioms matched
end Section6Pilot.Attach39856
